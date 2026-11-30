package kvasir

import (
	"errors"
	"os"
	"reflect"
	"slices"
	"testing"
)

// Spilled (Whole.Dir), the exploration is the one in memory: on the random systems and stages, the second checker
// confirms it (the same states, edges, states at rest, conditions broken, states that can't come to rest; a stage's
// interfaces the same language, minimal, with the same weights), it counts what the exploration in memory counts, and
// the ignoring pass on its kept exploration (the nodes mapped from disk) is the exploration again.
func TestSpilledIsTheExplorationInMemory(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	mem := Whole{Workers: 2, MaxStates: rmax}
	disk := mem
	disk.Dir = dir
	same := func(a, b WholeReport) bool {
		return a.States == b.States && a.Edges == b.Edges && a.Settled == b.Settled && a.Complete == b.Complete &&
			slices.Equal(a.Broken, b.Broken) && len(a.Bugs) == len(b.Bugs)
	}
	wholes, stages, stuck := 0, 0, 0
	for seed := range seeds {
		sys := rsystem(seed)
		if small(sys) {
			rep, _, err := ConfirmWhole(Naive{Raw: true, MaxStates: 20 * rmax}, disk, sys)
			if errors.Is(err, ErrDisagree) {
				t.Errorf("seed %d, the whole spilled: %s", seed, disagreement(err))
			}
			if want, _ := CheckWhole(mem, sys); !same(rep, want) {
				t.Errorf("seed %d: spilled %+v, in memory %+v", seed, rep, want)
			}
			if slices.Contains(rep.Broken, "comes to rest") {
				stuck++
			}
			wholes++
		}
		st := rstage(seed)
		if !small(st.Sys) {
			continue
		}
		rep, ins, _, err := ConfirmStageTo(Naive{Raw: true, MaxStates: 20 * rmax}, disk, st)
		if errors.Is(err, ErrDisagree) {
			t.Errorf("seed %d, the stage spilled: %s", seed, disagreement(err))
		}
		want, wins, _ := CheckStageTo(mem, st)
		if !same(rep, want) || len(ins) != len(wins) {
			t.Errorf("seed %d: the stage spilled %+v, in memory %+v", seed, rep, want)
		}
		for i := range ins {
			if ins[i].Raw != wins[i].Raw || len(ins[i].Next) != len(wins[i].Next) || ins[i].Whole != wins[i].Whole {
				t.Errorf("seed %d: interface %d spilled %d states (%d raw), in memory %d (%d raw)", seed, i,
					len(ins[i].Next), ins[i].Raw, len(wins[i].Next), wins[i].Raw)
			}
		}
		if _, _, kept, _ := CheckStageKept(disk, st); kept != nil && kept.rep.Complete {
			ignores := otherIgnores(st)
			got, gerr := kept.CheckIgnores(disk, ignores)
			again := st
			again.Ignores = ignores
			want, _, werr := CheckStageTo(mem, again)
			if !same(got, want) || (gerr == nil) != (werr == nil) {
				t.Errorf("seed %d: the ignoring pass spilled %+v, explored again in memory %+v", seed, got, want)
			}
		}
		stages++
	}
	if left, err := os.ReadDir(dir); err != nil || len(left) > 0 {
		t.Errorf("the spilled files are left in the directory: %v %v", left, err)
	}
	t.Logf("%d random systems and %d random stages spilled, %d systems that don't always come to rest", wholes, stages,
		stuck)
	if stuck == 0 {
		t.Errorf("no random system fails to come to rest: the passes over the records (restByPasses) see nothing")
	}
	if wholes < int(seeds)*3/4 || stages < int(seeds)*3/4 {
		t.Errorf("only %d systems and %d stages small enough", wholes, stages)
	}
}

// The passes after the exploration (tail.go) give, on eight workers, what they give on one: each worker's log read at
// once, the subsets expanded by batches (or, as on a stage too large for more than one closure at a time, each closure
// on every worker: wideClosure), the arrays by node by chunks. On the random stages, spilled and in memory: the
// same states, edges, states at rest, conditions broken, the same interfaces to the last field (an exploration's
// numbering of its states differs with its workers; an interface is numbered by its labels, the same whatever it), and
// the ignoring pass the same conditions broken.
func TestTheTailOnEightWorkersIsTheTailOnOne(t *testing.T) {
	t.Parallel()
	interfaces := 0
	for seed := range seeds {
		st := rstage(seed)
		if !small(st.Sys) {
			continue
		}
		for k, dir := range []string{"", t.TempDir(), "", t.TempDir()} {
			one := Whole{Workers: 1, MaxStates: rmax, Dir: dir}
			eight := one
			eight.Workers = 8
			if k >= 2 {
				eight.subsetMemory = 1
			}
			rep1, ins1, kept1, _ := CheckStageKept(one, st)
			rep8, ins8, kept8, _ := CheckStageKept(eight, st)
			if rep1.States != rep8.States || rep1.Edges != rep8.Edges || rep1.Settled != rep8.Settled ||
				rep1.Complete != rep8.Complete || !slices.Equal(rep1.Broken, rep8.Broken) {
				t.Errorf("seed %d, spilled %v: on eight workers %+v, on one %+v", seed, dir != "", rep8, rep1)
				continue
			}
			if len(ins1) != len(ins8) {
				t.Errorf("seed %d, spilled %v: %d interfaces on eight workers, %d on one", seed, dir != "", len(ins8),
					len(ins1))
				continue
			}
			for i := range ins1 {
				if ins1[i].Next == nil { // no Obs: only the labels, in the order the workers found them
					continue
				}
				a, b := ins1[i], ins8[i]
				if a.Start != b.Start || a.Raw != b.Raw || a.Whole != b.Whole || !reflect.DeepEqual(a.Next, b.Next) ||
					!slices.Equal(a.End, b.End) || !slices.Equal(a.Weight, b.Weight) ||
					!reflect.DeepEqual(a.Labels, b.Labels) || !reflect.DeepEqual(a.Obs, b.Obs) {
					t.Errorf("seed %d, spilled %v: interface %d on eight workers\n%+v\non one\n%+v", seed, dir != "", i,
						*b, *a)
				}
				interfaces++
			}
			if kept1 != nil && kept1.rep.Complete {
				got1, _ := kept1.CheckIgnores(one, otherIgnores(st))
				got8, _ := kept8.CheckIgnores(eight, otherIgnores(st))
				if !slices.Equal(got1.Broken, got8.Broken) || got1.States != got8.States {
					t.Errorf("seed %d, spilled %v: the ignoring pass on eight workers %+v, on one %+v", seed, dir != "",
						got8, got1)
				}
			}
		}
	}
	if interfaces < int(seeds) {
		t.Errorf("only %d interfaces compared", interfaces)
	}
}
