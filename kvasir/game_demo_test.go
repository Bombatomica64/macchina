package kvasir_test

import (
	"fmt"
	"testing"
	"time"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/kvasir"
)

// A production-shaped retry and compensation workflow, the game layer's demonstration (docs/games-kvasir.md).
//
// The planner takes Dagr's tick, plans a listing (a write) and publishes "listing". The writer takes it and pushes
// it to the marketplace: the push comes out ok, transient (a 5xx, a timeout) or rejected (the marketplace refuses the
// data). Those three are the environment's. What the writer then does is the controller's, a choice point: retry
// (the run fails, the bus redelivers, up to MaxDeliver deliveries, then the event goes to dead, where nobody acts on
// it), compensate (publish "compensate": the compensator unplans the listing) or abort (ack and stop). The writer's
// observation is the failure's kind and the attempts so far (the attempts recorded in the world by the push, read by
// its load), and with Blind, the kind alone. What the workflow is for: at rest with the outside done, a planned
// listing is pushed or compensated (never planned and left), and the cycle comes to rest.

type dw struct {
	Ticks       int  `json:"ticks,omitempty"`
	Planned     bool `json:"planned,omitempty"`
	Pushed      bool `json:"pushed,omitempty"`
	Compensated bool `json:"compensated,omitempty"`
	Attempts    int  `json:"attempts,omitempty"` // pushes that failed
	Rejecting   bool `json:"rejecting,omitempty"` // the marketplace rejects this listing (the data is bad)
}

type dplan struct{}

type dwrite struct {
	Attempts int  `json:"attempts,omitempty"`
	Blind    bool `json:"blind,omitempty"`
}

type obs struct {
	Kind     string `json:"kind"`
	Attempts int    `json:"attempts,omitempty"`
}

var dplanner = &kvasir.Consumer[dplan]{
	Name: "planner", Takes: []string{"tick"},
	Machine: macchina.StepFunc[dplan, kvasir.In, kvasir.Out](func(s dplan, in kvasir.In) (dplan, []kvasir.Out) {
		switch in.Name {
		case kvasir.Deliver:
			return s, []kvasir.Out{kvasir.Do("plan", nil)}
		case "planned":
			return s, []kvasir.Out{kvasir.Publish("listing", "listing:1", nil)}
		case kvasir.Error:
			return s, []kvasir.Out{kvasir.Fail("plan failed")}
		}
		return s, nil
	}),
	Initial:    []dplan{{}},
	Deliveries: func(dplan) []kvasir.In { return []kvasir.In{kvasir.Delivery("tick", nil)} },
	Answers:    func(dplan, kvasir.Out) []kvasir.In { return []kvasir.In{kvasir.Fact("planned", nil)} },
}

func dwriter() *kvasir.Consumer[dwrite] {
	choose := func(s dwrite, kind string) []kvasir.Out {
		o := obs{Kind: kind, Attempts: s.Attempts}
		if s.Blind {
			o.Attempts = 0
		}
		return []kvasir.Out{kvasir.Choose("recovery", o, "retry", "compensate", "abort")}
	}
	return &kvasir.Consumer[dwrite]{
		Name: "writer", Takes: []string{"listing"},
		Machine: macchina.StepFunc[dwrite, kvasir.In, kvasir.Out](func(s dwrite, in kvasir.In) (dwrite, []kvasir.Out) {
			switch in.Name {
			case kvasir.Deliver:
				return s, []kvasir.Out{kvasir.Do("push", nil)}
			case "ok":
				return s, nil
			case "transient", "rejected":
				s.Attempts++
				return s, choose(s, in.Name)
			case "retry":
				return s, []kvasir.Out{kvasir.Fail("retry")}
			case "compensate":
				return s, []kvasir.Out{kvasir.Publish("compensate", "compensate:1", nil)}
			case "abort":
				return s, nil
			case kvasir.Error:
				return s, []kvasir.Out{kvasir.Fail("push failed")}
			}
			return s, nil
		}),
		Initial:    []dwrite{{}, {Attempts: 1}, {Blind: true}},
		Deliveries: func(dwrite) []kvasir.In { return []kvasir.In{kvasir.Delivery("listing", nil)} },
		Answers: func(s dwrite, o kvasir.Out) []kvasir.In {
			if ins := kvasir.ChoiceAnswers(o); ins != nil {
				return ins
			}
			return []kvasir.In{kvasir.Fact("ok", nil), kvasir.Fact("transient", nil), kvasir.Fact("rejected", nil)}
		},
	}
}

var dcompensator = &kvasir.Consumer[struct{}]{
	Name: "compensator", Takes: []string{"compensate"},
	Machine: macchina.StepFunc[struct{}, kvasir.In, kvasir.Out](func(s struct{}, in kvasir.In) (struct{}, []kvasir.Out) {
		switch in.Name {
		case kvasir.Deliver:
			return s, []kvasir.Out{kvasir.Do("unplan", nil)}
		case kvasir.Error:
			return s, []kvasir.Out{kvasir.Fail("unplan failed")}
		}
		return s, nil
	}),
	Initial:    []struct{}{{}},
	Deliveries: func(struct{}) []kvasir.In { return []kvasir.In{kvasir.Delivery("compensate", nil)} },
	Answers:    func(struct{}, kvasir.Out) []kvasir.In { return []kvasir.In{kvasir.Fact("unplanned", nil)} },
}

// demo is the workflow over its world: ticks the outside's budget, blind the writer's observation without attempts,
// reliable the infrastructure (Postgres, NATS) working: the marketplace's outcomes stay, as they are its answers.
func demo(ticks int, blind, rejecting, reliable bool, maxDeliver int) *kvasir.System[dw] {
	planner := kvasir.Join(dplanner, func(w dw, m kvasir.Msg) (dplan, kvasir.In) {
		return dplan{}, kvasir.Delivery(m.Type, nil)
	}, func(w dw, _ dplan, o kvasir.Out) []kvasir.Outcome[dw] {
		n := w
		n.Planned = true
		return []kvasir.Outcome[dw]{{Fact: kvasir.Fact("planned", nil), World: n}, {Fact: kvasir.Fact(kvasir.Error, nil), World: w}}
	})
	writer := kvasir.Join(dwriter(), func(w dw, m kvasir.Msg) (dwrite, kvasir.In) {
		return dwrite{Attempts: w.Attempts, Blind: blind}, kvasir.Delivery(m.Type, nil)
	}, func(w dw, _ dwrite, o kvasir.Out) []kvasir.Outcome[dw] {
		if outs := kvasir.ChoiceOutcomes(w, o); outs != nil {
			return outs
		}
		ok, failed := w, w
		ok.Pushed = true
		failed.Attempts++
		if w.Rejecting {
			return []kvasir.Outcome[dw]{{Fact: kvasir.Fact("rejected", nil), World: failed}}
		}
		return []kvasir.Outcome[dw]{{Fact: kvasir.Fact("ok", nil), World: ok}, {Fact: kvasir.Fact("transient", nil), World: failed},
			{Fact: kvasir.Fact(kvasir.Error, nil), World: w}}
	})
	compensator := kvasir.Join(dcompensator, func(w dw, m kvasir.Msg) (struct{}, kvasir.In) {
		return struct{}{}, kvasir.Delivery(m.Type, nil)
	}, func(w dw, _ struct{}, o kvasir.Out) []kvasir.Outcome[dw] {
		n := w
		n.Planned, n.Compensated = false, true
		return []kvasir.Outcome[dw]{{Fact: kvasir.Fact("unplanned", nil), World: n}, {Fact: kvasir.Fact(kvasir.Error, nil), World: w}}
	})
	initial := []dw{{Ticks: ticks}}
	if rejecting {
		initial = append(initial, dw{Ticks: ticks, Rejecting: true})
	}
	return &kvasir.System[dw]{
		Name: fmt.Sprintf("listing sync (ticks %d, blind %v)", ticks, blind), Members: []kvasir.Member[dw]{planner, writer, compensator},
		Initial: initial, MaxDeliver: maxDeliver, Reliable: reliable,
		// the marketplace's answers are its own, not the infrastructure failing
		Fault: func(f kvasir.In) bool { return false },
		Env: func(w dw) []kvasir.EnvEvent[dw] {
			if w.Ticks == 0 {
				return nil
			}
			n := w
			n.Ticks--
			return []kvasir.EnvEvent[dw]{{Msg: kvasir.Msg{Type: "tick", ID: fmt.Sprintf("tick:%d", w.Ticks)}, World: n}}
		},
		Settled: []macchina.Invariant[dw]{{Name: "a planned listing is pushed or compensated", Check: func(w dw) error {
			if w.Ticks == 0 && w.Planned && !w.Pushed && !w.Compensated {
				return fmt.Errorf("planned, left")
			}
			return nil
		}}},
	}
}

func TestDemoReducersAreChecked(t *testing.T) {
	for _, c := range []interface{ Check() (kvasir.Report, error) }{dplanner, dwriter(), dcompensator} {
		if _, err := c.Check(); err != nil {
			t.Error(err)
		}
	}
}

// The controller can force settlement with a consistent end: retry a transient failure while deliveries are left,
// compensate otherwise. CheckWhole, which takes every alternative as the environment's, finds the planned listing
// left (a policy that retries a rejected listing until dead); the game finds the policy that avoids it, and checks it.
func TestDemoSettlementPolicy(t *testing.T) {
	sys := demo(1, false, true, true, 3)
	t0 := time.Now()
	rep, err := kvasir.CheckWhole(kvasir.Whole{Workers: 1}, sys)
	plain := time.Since(t0)
	if err == nil {
		t.Fatalf("CheckWhole should find the planned listing left by some policy")
	}
	for _, fair := range []kvasir.Fairness{kvasir.StrongFair, kvasir.BusFair, kvasir.Adversarial} {
		ans, err := kvasir.Settle(kvasir.Game[dw]{Sys: sys}, kvasir.SettleQuestion{Fair: fair, Safe: true})
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("%s: %d states, %d steps, %d vertices, %d edges; build %v, solve %v, check %v (CheckWhole %d states %v)",
			fair, ans.Arena.Arena.States, ans.Arena.Transitions, ans.Vertices, ans.Edges, ans.Build, ans.Solve, ans.Check, rep.States, plain)
		if !ans.Wins || ans.Policy == nil {
			t.Fatalf("%s: no winning policy; counter:\n%v", fair, ans.Counter)
		}
		t.Logf("%s policy (%s):", fair, ans.PolicySource)
		for k, v := range ans.Policy {
			t.Logf("  %s → %s", k, v)
		}
		for k, v := range ans.Policy {
			if k.Point == "recovery" && k.Obs == `{"kind":"rejected","attempts":1}` && v == "retry" {
				t.Errorf("retrying a rejected listing wins?")
			}
		}
	}
}
