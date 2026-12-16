package kvasir

import (
	"fmt"
	"math/rand/v2"

	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/internal/longtest"
)

// Fused runs (fused.go) checked against the explorer without them, which the second checker confirms: on random
// one-member systems and stages, the same conditions broken, the same interfaces, the same ignoring pass.

// fstage is rstage(seed) with one member, fused; the outside, half the time, moves the member's part too.
func fstage(seed uint64) (st Stage[rworld], ok bool) {
	r := rand.New(rand.NewPCG(seed, 3))
	st = rstage(seed)
	st.Harmless = nil // refused with Fused (fusable)
	sys := st.Sys
	if len(sys.Members) > 1 {
		m := sys.Members[r.IntN(len(sys.Members))]
		if m.shares != "" {
			m.name, m.shares = m.shares, ""
		}
		sys.Members = []Member[rworld]{m}
	}
	sys.Footprints = nil
	env, moves := sys.Env, r.IntN(2) == 0
	stops := sys.Crashes < 0 && r.IntN(2) == 0 // the stage before may stop at its even places, in two ways
	said := r.IntN(4) > 0                      // with a Stop step (without, the outside first must not be taken)
	const stopping, stopped = 80, 90
	if stops {
		auto := env
		env = func(w rworld) []EnvEvent[rworld] {
			if w.Up >= stopping {
				return nil
			}
			return auto(w)
		}
		bad := r.IntN(3)
		sys.Settled = append(sys.Settled, macchina.Invariant[rworld]{Name: "where it stopped", Check: func(w rworld) error {
			if w.Up == stopped+1 && w.V[0] == bad {
				return fmt.Errorf("stopped the second way, v0 %d", bad)
			}
			return nil
		}})
	}
	j, v := r.IntN(3), r.IntN(3)
	sys.Env = func(w rworld) []EnvEvent[rworld] {
		evs := env(w)
		for i := range evs {
			if stops { // these are the stage before's, gone once it has stopped (keepsSteps)
				evs[i].Input = true
			}
			if moves && i%2 == 0 {
				if evs[i].World.V[j] == v { // changes nothing in some worlds
					evs[i].World.V[j] = (v + 1) % 3
				}
			}
		}
		at := func(up int, last, stop bool) {
			n := w
			n.Up = up
			evs = append(evs, EnvEvent[rworld]{World: n, Input: true, Last: last, Stop: stop})
		}
		if stops && (w.Up == stopping || w.Up < stopping && w.Up%2 == 0 && len(evs) > 0) { // it may stop, in two ways
			at(stopped, true, false)
			at(stopped+1, true, false)
		}
		if stops && w.Up < stopping && w.Up%2 == 0 && len(evs) > 2 && said {
			at(stopping, false, true) // which not said yet
		}
		return evs
	}
	last := func(w rworld) bool { return len(sys.Env(w)) == 0 }
	for i, c := range sys.Settled { // asked once the outside is done
		sys.Settled[i] = macchina.Invariant[rworld]{Name: c.Name, Check: func(w rworld) error {
			if !last(w) {
				return nil
			}
			return c.Check(w)
		}}
	}
	labels := st.Shows != nil || st.Signals != nil || len(st.To) > 0
	// the crashes the outside may still bring
	var more func(w rworld) int
	more = func(w rworld) int {
		n := 0
		for _, e := range env(w) {
			k := more(rworld{Env: e.World.Env, Up: e.World.Up})
			if e.Crash {
				k++
			}
			n = max(n, k)
		}
		return n
	}
	sys.Fused = &Fused[rworld]{
		Same: func(a, b rworld) bool { return a.V == b.V },
		With: func(dst, src rworld) rworld { dst.V = src.V; return dst },
		Moves: func(e EnvEvent[rworld]) bool { // a label reads V[0]
			return moves && !e.Last || labels && (e.Msg.Type != "" || len(e.More) > 0)
		},
		Audit:        seed%2 == 0,
		OutsideFirst: r.IntN(2) == 0,
		Quiet:        r.IntN(2) == 0,
	}
	if r.IntN(2) == 0 && (sys.Reliable || sys.BoundFaults) {
		sys.Fused.MoreCrashes = more
	}
	return st, true
}

// fusedDisagrees is a disagreement of the fused exploration of fstage(seed), if any; skipped: its Quiet or MoreCrashes
// doesn't hold, and the explorer said so.
func fusedDisagrees(seed uint64, sv *saved) (skipped bool, err error) {
	st, _ := fstage(seed)
	o := Whole{Workers: 2, MaxStates: rmax}
	fs := *st.Sys
	fs.Fused = nil
	fst := st
	fst.Sys = &fs
	full, fins, fkept, ferr := CheckStageKept(o, fst)
	if !full.Complete {
		return true, nil
	}
	red, rins, rkept, rerr := CheckStageKept(o, st)
	for rerr != nil && (strings.Contains(rerr.Error(), "Quiet") || strings.Contains(rerr.Error(), "fails by itself")) {
		if strings.Contains(rerr.Error(), "Quiet") {
			st.Sys.Fused.Quiet = false
		} else {
			st.Sys.Fused.MoreCrashes = nil
		}
		red, rins, rkept, rerr = CheckStageKept(o, st)
	}
	if sv != nil {
		sv.add(full, red)
	}
	if err := sameVerdict(full, red, ferr, rerr); err != nil {
		return false, fmt.Errorf("%w\n%v", err, rerr)
	}
	if len(fins) != len(rins) {
		return false, fmt.Errorf("%d interfaces, fused %d", len(fins), len(rins))
	}
	for i := range fins {
		if err := sameLanguage(fins[i], rins[i]); err != nil {
			return false, fmt.Errorf("audience %d: %w", i, err)
		}
	}
	a, aerr := fkept.CheckIgnores(o, otherIgnores(fst))
	b, berr := rkept.CheckIgnores(o, otherIgnores(st))
	if err := sameVerdict(a, b, aerr, berr); err != nil {
		return false, fmt.Errorf("the ignoring pass: %w", err)
	}
	return false, nil
}

// fusedSeeds are the random systems compared: all 3,000 under MACCHINA_LONG=1.
var fusedSeeds = longtest.Size(250, 3000)

func TestFusedRunsFindWhatTheWholeFinds(t *testing.T) {
	t.Parallel()
	var sv saved
	for seed := range uint64(fusedSeeds) {
		if _, err := fusedDisagrees(seed, &sv); err != nil {
			t.Errorf("seed %d: %v", seed, err)
			return
		}
	}
	t.Logf("%v", sv)
}

// Each mistake put in the fused runs on purpose is caught by the comparison above.
func TestTheFusedComparisonSeesAPlantedMistake(t *testing.T) {
	defer func(old string) { planted = old }(planted)
	for _, c := range []struct {
		p     string
		first uint64 // the first seed to show it: where the search starts, unless MACCHINA_LONG=1
	}{{plantedFusedCrash, 195}, {plantedFusedSame, 308}, {plantedFusedLoud, 2}} {
		p := c.p
		planted = p
		caught := []uint64{}
		for seed := longtest.Size(c.first, 0); seed < 3000; seed++ {
			if _, err := fusedDisagrees(seed, nil); err != nil {
				if caught = append(caught, seed); len(caught) == longtest.Size(1, 3) {
					break
				}
			}
		}
		t.Logf("%s: seeds %v", p, caught)
		if len(caught) == 0 {
			t.Errorf("%s: never caught", p)
		}
	}
}
