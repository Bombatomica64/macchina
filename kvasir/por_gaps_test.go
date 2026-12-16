package kvasir

import (
	"fmt"
	"slices"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// The reduction's conditions against the published errors (docs/por.md, "Against the literature").

// tellWorld is two members' world: A is what one writes and the label of the other's event reads.
type tellWorld struct {
	A   int `json:"a,omitempty"`
	Env int `json:"env,omitempty"`
}

// teller is a stage of two members: the teller, on "go", publishes "set" then "told"; the setter, on "set", writes A.
// The stage shows "told" only where A is set (Shows reads the world just before it), so whether the setter goes before
// the teller's last answer decides what the next stage hears.
func teller() Stage[tellWorld] {
	member := func(name, takes string, outs ...Out) *Consumer[int] {
		return &Consumer[int]{Name: name, Takes: []string{takes}, Initial: []int{0},
			Machine: macchina.StepFunc[int, In, Out](func(n int, in In) (int, []Out) {
				if in.Name == Deliver {
					return n, outs
				}
				return n, nil
			})}
	}
	load := func(_ tellWorld, m Msg) (int, In) { return 0, Delivery(m.Type, nil) }
	sys := &System[tellWorld]{Name: "a teller and a setter", Initial: []tellWorld{{Env: 1}}, Reliable: true, Crashes: -1,
		Members: []Member[tellWorld]{
			Join(member("teller", "go", Publish("set", "set", nil), Publish("told", "told", nil)), load, nil),
			Join(member("setter", "set", Do("set", nil)), load, func(w tellWorld, _ int, _ Out) []Outcome[tellWorld] {
				w.A = 1
				return []Outcome[tellWorld]{{Fact: Fact("done", nil), World: w}}
			})}}
	sys.Env = func(w tellWorld) []EnvEvent[tellWorld] {
		if w.Env == 0 {
			return nil
		}
		w.Env--
		return []EnvEvent[tellWorld]{{Msg: Msg{Type: "go", ID: "go"}, World: w}}
	}
	sys.Footprints = &Footprints[tellWorld]{Members: map[string]Footprint{"teller": {}, "setter": {Writes: []string{"a"}}},
		Env: Footprint{Reads: []string{"env"}, Writes: []string{"env"}}, Checks: []string{"a"}} // Shows reads a
	return Stage[tellWorld]{Sys: sys, Obs: func(w tellWorld) tellWorld { return w },
		Shows: func(before tellWorld, m Msg) (Msg, bool) { return m, m.Type == "told" && before.A == 1 }}
}

// An answer whose label is internal here but not after another member's step is not invisible: taken alone, the
// interface loses the word where the event is shown.
func TestTheReductionReadsWhatALabelReads(t *testing.T) {
	_, full, ferr := CheckStageTo(Whole{Workers: 2}, teller())
	rep, red, rerr := CheckStageTo(Whole{Workers: 2, Reduce: true}, teller())
	if ferr != nil || rerr != nil {
		t.Fatal(ferr, rerr)
	}
	t.Logf("%d states reduced", rep.Reduced)
	if err := sameLanguage(full[0], red[0]); err != nil {
		t.Error(err)
	}
}

// The same comparison sees the gap where it is put back.
func TestTheLabelTestSeesTheGap(t *testing.T) {
	defer func(old string) { planted = old }(planted)
	planted = plantedPORLabelUnread
	_, full, _ := CheckStageTo(Whole{Workers: 2}, teller())
	_, red, _ := CheckStageTo(Whole{Workers: 2, Reduce: true}, teller())
	if sameLanguage(full[0], red[0]) == nil {
		t.Error("the interfaces are the same")
	}
}

// Siegel's counterexample to on-the-fly reduction (CAV 2019, fig. 1; the gap Brunner and Lammich met in the classic
// proof): one operation that does nothing for ever (alpha, invisible), one that makes p true (beta). There the reduced
// set is chosen for a pair of a state and a place of the property's automaton, so each place may put beta off on the
// other's account. Here a state is expanded once, whatever is checked on it: beta is never put off for ever, in any
// order of the workers.
func TestTheReductionOnSiegelsCounterexample(t *testing.T) {
	for range 50 {
		for _, workers := range []int{1, 2, 4} {
			sys := poller()
			full, ferr := CheckWhole(Whole{Workers: workers}, sys)
			red, rerr := CheckWhole(Whole{Workers: workers, Reduce: true}, sys)
			if err := sameVerdict(full, red, ferr, rerr); err != nil || red.Reduced == 0 {
				t.Fatalf("%d workers, %d reduced: %v", workers, red.Reduced, err)
			}
		}
	}
}

// ring is a run that goes round a cycle of k worlds for ever, every step invisible, while another member's event waits
// to break the invariant: every state of the cycle but one may be reduced, whichever worker closes it (the ignoring
// problem, in a parallel search).
func ring(k int) *System[cworld] {
	sys := poller()
	sys.Name = fmt.Sprintf("a ring of %d and a setter", k)
	old := sys.Members[0]
	turn := old
	turn.effect = func(w cworld, run any, o Out) []Outcome[cworld] {
		outs := old.effect(w, run, o)
		for i := range outs {
			outs[i].World.N[0] = 1 + (w.N[0]+1)%k
		}
		return outs
	}
	sys.Members[0] = turn
	fp := sys.Footprints.Members["poller"]
	fp.Reads = []string{"n0"}
	sys.Footprints.Members["poller"] = fp
	return sys
}

func TestTheReductionIgnoresNothingAroundACycle(t *testing.T) {
	for _, k := range []int{2, 3, 7, 50} {
		for _, workers := range []int{1, 2, 4} {
			full, ferr := CheckWhole(Whole{Workers: workers}, ring(k))
			red, rerr := CheckWhole(Whole{Workers: workers, Reduce: true}, ring(k))
			if err := sameVerdict(full, red, ferr, rerr); err != nil || red.Reduced == 0 || len(red.Broken) != 2 {
				t.Errorf("ring of %d, %d workers, %d reduced, broken %q: %v", k, workers, red.Reduced, red.Broken, err)
			}
		}
	}
}

// A member whose next answers are a choice (several outcomes) is taken with all of them: no branch is lost, and the
// state where one branch can't come to rest is still reached (the branching condition C4 asks for one answer alone;
// "comes to rest" doesn't need it, docs/por.md).
func TestTheReductionKeepsEveryBranch(t *testing.T) {
	load := func(_ cworld, m Msg) (int, In) { return 0, Delivery(m.Type, nil) }
	fork := &Consumer[int]{Name: "fork", Takes: []string{"go"}, Initial: []int{0},
		Machine: macchina.StepFunc[int, In, Out](func(n int, in In) (int, []Out) {
			if in.Name == Deliver || in.Name == "stuck" {
				return n, []Out{Do("choose", nil)}
			}
			return n, nil
		})}
	sys := counters(2, 3)
	sys.Members = append(sys.Members, Join(fork, load, func(w cworld, _ int, _ Out) []Outcome[cworld] {
		if w.N[3] == 1 {
			return []Outcome[cworld]{{Fact: Fact("stuck", nil), World: w}}
		}
		bad := w
		bad.N[3] = 1
		return []Outcome[cworld]{{Fact: Fact("fine", nil), World: w}, {Fact: Fact("stuck", nil), World: bad}}
	}))
	sys.Footprints.Members["fork"] = Footprint{Reads: []string{"n3"}, Writes: []string{"n3"}}
	full, ferr := CheckWhole(Whole{Workers: 2}, sys)
	red, rerr := CheckWhole(Whole{Workers: 2, Reduce: true}, sys)
	if err := sameVerdict(full, red, ferr, rerr); err != nil || !slices.Contains(red.Broken, "comes to rest") ||
		red.States >= full.States {
		t.Errorf("states %d → %d, broken %q: %v", full.States, red.States, red.Broken, err)
	}
}
