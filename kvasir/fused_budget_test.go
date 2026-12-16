package kvasir

import (
	"fmt"
	"slices"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// A failure spent inside a fused run is the whole's budget too: the fused step ends with more failures than the state it
// started from, and the stage must come to rest without it. The smallest system: an event that comes back until its run's
// one command fails.
func TestFusedRunsComeToRestWithoutTheSharedFailure(t *testing.T) {
	c := &Consumer[struct{}]{Name: "waiter", Takes: []string{"a"},
		Machine: macchina.StepFunc[struct{}, In, Out](func(s struct{}, in In) (struct{}, []Out) {
			switch in.Name {
			case Deliver:
				return s, []Out{Do("poll", nil)}
			case "again":
				return s, []Out{{Kind: macchina.KindFact, Name: WaitFact, Payload: "not yet"}}
			}
			return s, nil
		}), Initial: []struct{}{{}}}
	m := Join(c, func(_ gapWorld, m Msg) (struct{}, In) { return struct{}{}, Delivery(m.Type, nil) },
		func(w gapWorld, _ struct{}, _ Out) []Outcome[gapWorld] {
			return []Outcome[gapWorld]{{Fact: Fact("again", nil), World: w}, {Fact: Fact("gone", nil), World: w}}
		})
	broken := func(fused bool) []string {
		sys := &System[gapWorld]{Name: fmt.Sprintf("waiter, fused %v", fused), Members: []Member[gapWorld]{m},
			Initial: []gapWorld{{Go: [2]bool{true, false}}}, Crashes: -1, Faults: 1, BoundFaults: true,
			Fault: func(f In) bool { return f.Name == "gone" },
			Env: func(w gapWorld) []EnvEvent[gapWorld] {
				if !w.Go[0] {
					return nil
				}
				w.Go[0] = false
				return []EnvEvent[gapWorld]{{Msg: Msg{Type: "a", ID: "a"}, World: w}}
			}}
		if fused {
			sys.Fused = &Fused[gapWorld]{Same: func(a, b gapWorld) bool { return true },
				With: func(dst, _ gapWorld) gapWorld { return dst }, Moves: func(EnvEvent[gapWorld]) bool { return false }}
		}
		rep, _, err := CheckStage(Whole{Workers: 1}, Stage[gapWorld]{Sys: sys, Obs: func(gapWorld) gapWorld { return gapWorld{} }})
		if !rep.Complete || fused && rep.RunSteps == 0 {
			t.Fatalf("fused %v: complete %v, %d steps inside runs: %v", fused, rep.Complete, rep.RunSteps, err)
		}
		return rep.Broken
	}
	for _, fused := range []bool{false, true} {
		if got := broken(fused); !slices.Equal(got, []string{"comes to rest"}) {
			t.Errorf("fused %v: it comes to rest only by a failure, and breaks %q", fused, got)
		}
	}
	defer func(old string) { planted = old }(planted)
	planted = plantedOwnBudget
	if got := broken(true); len(got) != 0 {
		t.Errorf("planted %q: it breaks %q (the test no longer sees the old rule)", planted, got)
	}
}
