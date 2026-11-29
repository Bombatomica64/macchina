package kvasir

// Audit (splp/audit-games): BuildArena's initial vertices when System.Initial repeats a world.

import (
	"fmt"
	"testing"

	"github.com/Bombatomica64/macchina"
)

type iw struct {
	Sent bool `json:"sent,omitempty"`
	Bad  bool `json:"bad,omitempty"`
}

// chooser: the outside publishes one job; the worker chooses good (ack) or bad (a command that breaks the world).
// The controller wins by choosing good. States, in BuildArena's order: 0 initial, 1 job queued, 2 at the choice,
// 3 at rest (good), 4 running "break" (bad), 5 at rest, broken.
func chooser(copies int) *System[iw] {
	w := Join(consumerOf("w", []string{"job"}, func(_ nothing, in In) []Out {
		switch in.Name {
		case Deliver:
			return []Out{Choose("p", nil, "good", "bad")}
		case "bad":
			return []Out{Do("break", nil)}
		}
		return nil
	}, "broken"), func(_ iw, m Msg) (nothing, In) { return nothing{}, Delivery(m.Type, nil) },
		func(w iw, _ nothing, o Out) []Outcome[iw] {
			if outs := ChoiceOutcomes(w, o); outs != nil {
				return outs
			}
			n := w
			n.Bad = true
			return []Outcome[iw]{{Fact: Fact("broken", nil), World: n}}
		})
	initial := make([]iw, copies)
	return &System[iw]{
		Name: fmt.Sprintf("chooser x%d", copies), Members: []Member[iw]{w}, Initial: initial,
		Env: func(w iw) []EnvEvent[iw] {
			if w.Sent {
				return nil
			}
			n := w
			n.Sent = true
			return []EnvEvent[iw]{{Msg: Msg{Type: "job", ID: "job:1"}, World: n}}
		},
		Reliable: true, Crashes: -1,
		Settled: []macchina.Invariant[iw]{{Name: "not broken", Check: func(w iw) error {
			if w.Bad {
				return fmt.Errorf("broken")
			}
			return nil
		}}},
	}
}

// FIXED (was CONFIRMED): BuildArena set a.Init[r] = a.vertex[r] for r ranging over System.Initial, but add
// deduplicates the initial worlds, so with a repeated world index r was whatever state was discovered r-th (5 copies
// made states 0..4 "initial", state 4 the run after the bad choice): the safe game was lost, Settle failed ("a
// counterexample not starting at an initial state"), SuccessProbability's guarantee was 0 instead of 1, and with more
// copies than states BuildArena panicked. The initial vertices are now those of the initial states, each once, as
// CheckWhole and System.Check explore a repeated world once.
func TestAuditRepeatedInitialWorlds(t *testing.T) {
	one, err := Settle(Game[iw]{Sys: chooser(1)}, SettleQuestion{Fair: Adversarial, Safe: true})
	if err != nil || !one.Wins || one.Policy == nil {
		t.Fatalf("one initial world: %v %v", err, one)
	}
	a1 := mustArena(t, chooser(1))
	for _, copies := range []int{5, 9} {
		a, err := BuildArena(Game[iw]{Sys: chooser(copies)}, false)
		if err != nil {
			t.Fatal(err)
		}
		if len(a.Init) != 1 || len(a.V) != len(a1.V) || a.Transitions != a1.Transitions {
			t.Fatalf("%d copies: Init %v, %d vertices (one copy: %d)", copies, a.Init, len(a.V), len(a1.V))
		}
		for _, v := range a.Init {
			if st := a.V[v].State; a.parent[st] != -1 {
				root, steps := a.Path(st)
				t.Fatalf("%d copies: initial vertex %d is state %d, reached from initial world %d by %d steps", copies, v, st, root, len(steps))
			}
		}
		sol, _ := SolveSettlement(&a.Arena, Adversarial, true)
		if !sol.Wins(&a.Arena) {
			t.Fatalf("%d copies: the controller loses", copies)
		}
		ans, err := Settle(Game[iw]{Sys: chooser(copies)}, SettleQuestion{Fair: Adversarial, Safe: true})
		if err != nil || !ans.Wins || ans.Policy == nil || ans.Policy[PolicyKey{Consumer: "w", Point: "p", Obs: "null"}] != "good" {
			t.Fatalf("%d copies: Settle: %v %v", copies, err, ans)
		}
		ok := func(w iw) bool { return !w.Bad }
		p, err := SuccessProbability(a, ok, QuantOptions{Solver: AcyclicSolver{}})
		if err != nil || p.Value.Cmp(ratOne()) != 0 {
			t.Fatalf("%d copies: P = %v (%v)", copies, p, err)
		}
	}
	r1, _ := CheckWhole(Whole{Workers: 1}, chooser(1))
	r9, _ := CheckWhole(Whole{Workers: 1}, chooser(9))
	if r1.States != r9.States || !r9.Complete {
		t.Fatalf("CheckWhole: %d states with one copy, %d with nine", r1.States, r9.States)
	}
}

func mustArena(t *testing.T, sys *System[iw]) *GameArena[iw] {
	t.Helper()
	a, err := BuildArena(Game[iw]{Sys: sys}, false)
	if err != nil {
		t.Fatal(err)
	}
	return a
}
