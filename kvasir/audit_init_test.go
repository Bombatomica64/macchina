package kvasir

// Audit (splp/audit-games): BuildArena's initial vertices when System.Initial repeats a world.

import (
	"fmt"
	"strings"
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

// CONFIRMED: BuildArena sets a.Init[r] = a.vertex[r] for r ranging over System.Initial, but add deduplicates the
// initial worlds, so with a repeated world index r is not the r-th initial world's state: it is whatever state was
// discovered r-th. Here 5 copies of one world make states 0..4 "initial", state 4 being the run after the bad
// choice. Then: the safe settlement game says the controller loses (it wins from the only real initial state), Settle
// fails ("a counterexample not starting at an initial state"), SuccessProbability's guarantee is 0 instead of 1, and
// with more copies than states BuildArena panics (index out of range). CheckWhole and System.Check accept repeated
// initial worlds.
func TestAuditRepeatedInitialWorlds(t *testing.T) {
	one, err := Settle(Game[iw]{Sys: chooser(1)}, SettleQuestion{Fair: Adversarial, Safe: true})
	if err != nil || !one.Wins || one.Policy == nil {
		t.Fatalf("one initial world: %v %v", err, one)
	}
	a, err := BuildArena(Game[iw]{Sys: chooser(5)}, false)
	if err != nil {
		t.Fatal(err)
	}
	for _, v := range a.Init {
		if st := a.V[v].State; a.parent[st] != -1 {
			root, steps := a.Path(st)
			t.Logf("BUG: initial vertex %d is state %d, reached from initial world %d by %d steps", v, st, root, len(steps))
		}
	}
	if len(a.Init) != 5 || a.parent[a.V[a.Init[4]].State] == -1 {
		t.Fatalf("fixed? Init %v", a.Init)
	}
	sol, _ := SolveSettlement(&a.Arena, Adversarial, true)
	if sol.Wins(&a.Arena) {
		t.Fatal("fixed? the controller now wins with 5 copies")
	}
	_, err = Settle(Game[iw]{Sys: chooser(5)}, SettleQuestion{Fair: Adversarial, Safe: true})
	if err == nil || !strings.Contains(err.Error(), "not starting at an initial state") {
		t.Fatalf("Settle: %v", err)
	}
	t.Logf("Settle with 5 copies: %v", err)

	ok := func(w iw) bool { return !w.Bad }
	p1, err := SuccessProbability(mustArena(t, chooser(1)), ok, QuantOptions{Solver: AcyclicSolver{}})
	if err != nil || p1.Value.Cmp(ratOne()) != 0 {
		t.Fatalf("one copy: %v %v", err, p1)
	}
	p5, err := SuccessProbability(mustArena(t, chooser(5)), ok, QuantOptions{Solver: AcyclicSolver{}})
	if err != nil {
		t.Fatal(err)
	}
	if p5.Value.Sign() != 0 {
		t.Fatalf("fixed? 5 copies: P = %s", p5.Value.RatString())
	}
	t.Logf("guaranteed P(not broken): 1 copy %s, 5 copies of the same world %s", p1.Value.RatString(), p5.Value.RatString())

	func() {
		defer func() {
			r := recover()
			if r == nil {
				t.Fatal("fixed? 9 copies no longer panic")
			}
			t.Logf("9 copies: BuildArena panics: %v", r)
		}()
		_, _ = BuildArena(Game[iw]{Sys: chooser(9)}, false)
	}()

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
