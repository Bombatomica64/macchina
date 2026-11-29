package kvasir_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"os"
	"testing"
	"time"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/game"
	"github.com/Bombatomica64/macchina/internal/longtest"
	"github.com/Bombatomica64/macchina/kvasir"
	"github.com/Bombatomica64/macchina/lp"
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
	Attempts    int  `json:"attempts,omitempty"`  // pushes that failed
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
	return demoOf(ticks, blind, rejecting, false, reliable, maxDeliver)
}

// demoOf is demo, with anytime the marketplace able to reject any push (a rejection as one of a push's three
// answers, each push drawn afresh) instead of a listing it always rejects (rejecting, a world of its own).
func demoOf(ticks int, blind, rejecting, anytime, reliable bool, maxDeliver int) *kvasir.System[dw] {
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
		outs := []kvasir.Outcome[dw]{{Fact: kvasir.Fact("ok", nil), World: ok}, {Fact: kvasir.Fact("transient", nil), World: failed}}
		if anytime {
			outs = append(outs, kvasir.Outcome[dw]{Fact: kvasir.Fact("rejected", nil), World: failed})
		}
		return append(outs, kvasir.Outcome[dw]{Fact: kvasir.Fact(kvasir.Error, nil), World: w})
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

// The quantitative questions on the workflow, with the marketplace's answers given an assumed distribution
// (assumptions, not production data): the policy that maximises the guaranteed probability that the listing ends
// pushed, among those that keep the qualitative guarantee (rest, and never a listing planned and left), and the
// worst-case retries per step it costs; the writer blind to its attempts; the cost of plain exploration beside.
func TestDemoQuantitative(t *testing.T) {
	probs := map[string]map[string]string{"push": {"ok": "17/20", "transient": "1/10", "rejected": "1/20"}}
	pushed := func(w dw) bool { return w.Pushed }
	for _, c := range []struct {
		ticks int
		blind bool
	}{{1, false}, {1, true}, {2, false}} {
		sys := demoOf(c.ticks, c.blind, false, true, true, 3)
		t0 := time.Now()
		rep, _ := kvasir.CheckWhole(kvasir.Whole{Workers: 1}, sys)
		plain := time.Since(t0)
		t1 := time.Now()
		a, err := kvasir.BuildArena(kvasir.Game[dw]{Sys: sys, Probabilities: probs, Assumption: "illustrative, not measured"}, false)
		if err != nil {
			t.Fatal(err)
		}
		build := time.Since(t1)
		t2 := time.Now()
		safe, err := kvasir.SolveSettlement(&a.Arena, kvasir.StrongFair, true)
		if err != nil || kvasir.CheckSettlement(&a.Arena, safe) != nil || !safe.Wins(&a.Arena) {
			t.Fatalf("the qualitative game: %v", err)
		}
		qual := time.Since(t2)
		opt := kvasir.QuantOptions{Solver: kvasir.AcyclicSolver{}, Among: safe}
		succ, err := kvasir.SuccessProbability(a, pushed, opt)
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("ticks %d blind %v: CheckWhole %d states %d steps in %v; arena %d states %d steps, %d vertices, built in %v; settlement solved+checked in %v",
			c.ticks, c.blind, rep.States, rep.Edges, plain, a.Arena.States, a.Transitions, len(a.V), build, qual)
		t.Logf("  P(pushed) guaranteed = %s by the strategy, %v by the policy (%s, %d keys); solve %v, check %v, policy search %v",
			succ.Value.RatString(), succ.PolicyValue, succ.PolicySource, len(succ.Policy), succ.Solve, succ.Check, succ.Enumerate)
		if succ.Policy == nil {
			t.Fatalf("no policy")
		}
		if err := a.CheckPolicy(succ.Policy, kvasir.SettleQuestion{Fair: kvasir.StrongFair, Safe: true}); err != nil {
			t.Fatalf("the success-optimal policy loses the qualitative guarantee: %v", err)
		}
		under, _ := a.Under(succ.Policy)
		cost, err := kvasir.RetryOverhead(under, kvasir.Redeliveries(sys), kvasir.QuantOptions{Solver: kvasir.AcyclicSolver{}})
		if err != nil {
			t.Fatal(err)
		}
		// At 2 ticks no policy reaches the least overhead (the strategy needs the bus's delivery count), so the search
		// runs to MaxPolicies, each policy solved and certified (about 0.2 s on the 2678-vertex arena: the default
		// 4096 take a quarter of an hour). The default suite searches the first 4; MACCHINA_LONG=1 all 4096.
		leastOpt := opt
		if c.ticks == 2 {
			leastOpt.MaxPolicies = longtest.Size(4, 0)
		}
		least, err := kvasir.RetryOverhead(a, kvasir.Redeliveries(sys), leastOpt)
		if err != nil {
			t.Fatal(err)
		}
		best := "none"
		if least.PolicyValue != nil {
			best = new(big.Rat).Neg(least.PolicyValue).RatString()
		}
		t.Logf("  worst-case retries/step: %s under that policy, %s at least (solve %v, check %v); best policy %s (%s, searched in %v)",
			new(big.Rat).Neg(cost.Value).RatString(), new(big.Rat).Neg(least.Value).RatString(), least.Solve, least.Check,
			best, least.PolicySource, least.Enumerate)
		for k, v := range succ.Policy {
			t.Logf("    %s → %s", k, v)
		}
		comp := kvasir.Policy{}
		for k := range succ.Policy {
			comp[k] = "compensate"
		}
		ua, _ := a.Under(comp)
		cs, err := kvasir.SuccessProbability(ua, pushed, kvasir.QuantOptions{Solver: kvasir.AcyclicSolver{}})
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("  P(pushed) compensating at once = %s", cs.Value.RatString())
		// blind to its attempts, the writer can't retry safely: compensating at once is the best it can do
		if c.blind != (cs.Value.Cmp(succ.PolicyValue) == 0) {
			t.Errorf("blind %v: compensating at once %s, the best policy %s", c.blind, cs.Value.RatString(), succ.PolicyValue.RatString())
		}
	}
}

// The demo's questions with package game's solvers in place of the acyclic one (KVASIR_GAME_LP=1: they take
// seconds to minutes): the same values, and the cost of each route.
func TestDemoWithPackageGame(t *testing.T) {
	if os.Getenv("KVASIR_GAME_LP") == "" {
		t.Skip("KVASIR_GAME_LP=1 runs it")
	}
	probs := map[string]map[string]string{"push": {"ok": "17/20", "transient": "1/10", "rejected": "1/20"}}
	ticks := 1
	if os.Getenv("KVASIR_GAME_LP") == "2" {
		ticks = 2
	}
	sys := demoOf(ticks, false, false, true, true, 3)
	a, err := kvasir.BuildArena(kvasir.Game[dw]{Sys: sys, Probabilities: probs}, false)
	if err != nil {
		t.Fatal(err)
	}
	pushed := func(w dw) bool { return w.Pushed }
	ref, err := kvasir.SuccessProbability(a, pushed, kvasir.QuantOptions{Solver: kvasir.AcyclicSolver{}, MaxPolicies: 1})
	if err != nil {
		t.Fatal(err)
	}
	refMP, err := kvasir.RetryOverhead(a, kvasir.Redeliveries(sys), kvasir.QuantOptions{Solver: kvasir.AcyclicSolver{}, MaxPolicies: 1})
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("acyclic: P %s in %v (check %v); mean payoff %s in %v (check %v)", ref.Value.RatString(), ref.Solve, ref.Check,
		refMP.Value.RatString(), refMP.Solve, refMP.Check)
	for _, m := range []game.Method{game.StrategyIteration, game.Halving} {
		s := kvasir.GameSolver{Options: game.Options{Method: m}}
		got, err := kvasir.SuccessProbability(a, pushed, kvasir.QuantOptions{Solver: s, MaxPolicies: 1})
		if errors.Is(err, lp.ErrUnsupported) {
			t.Logf("%v: %v", m, err) // the paper's route lacks Proposition 11 in package game: said, not hidden
			continue
		}
		if err != nil {
			t.Fatalf("%v: %v", m, err)
		}
		mp, err := kvasir.RetryOverhead(a, kvasir.Redeliveries(sys), kvasir.QuantOptions{Solver: s, MaxPolicies: 1})
		if err != nil {
			t.Fatalf("%v: %v", m, err)
		}
		t.Logf("%v: P %s in %v (check %v); mean payoff %s in %v (check %v)", m, got.Value.RatString(), got.Solve, got.Check,
			mp.Value.RatString(), mp.Solve, mp.Check)
		if got.Value.Cmp(ref.Value) != 0 || mp.Value.Cmp(refMP.Value) != 0 {
			t.Errorf("%v disagrees with the acyclic solver", m)
		}
	}
}

// The policy is the host's configuration: written as JSON, read back, and asked at the choice point the way the
// writer's host answers it.
func TestDemoPolicyConfiguresTheHost(t *testing.T) {
	sys := demo(1, false, true, true, 3)
	ans, err := kvasir.Settle(kvasir.Game[dw]{Sys: sys}, kvasir.SettleQuestion{Fair: kvasir.StrongFair, Safe: true})
	if err != nil || ans.Policy == nil {
		t.Fatalf("%v", err)
	}
	b, err := json.Marshal(ans.Policy)
	if err != nil {
		t.Fatal(err)
	}
	var p kvasir.Policy
	if err := json.Unmarshal(b, &p); err != nil || len(p) != len(ans.Policy) {
		t.Fatalf("round trip: %v %d", err, len(p))
	}
	in, err := p.Answer("writer", kvasir.Choose("recovery", obs{Kind: "rejected", Attempts: 1}, "retry", "compensate", "abort"))
	if err != nil {
		t.Fatal(err)
	}
	if in.Name != ans.Policy[kvasir.PolicyKey{Consumer: "writer", Point: "recovery", Obs: `{"kind":"rejected","attempts":1}`}] {
		t.Fatalf("answered %q", in.Name)
	}
	if _, err := p.Answer("writer", kvasir.Choose("recovery", obs{Kind: "unknown"}, "retry")); err == nil {
		t.Fatal("a key the policy lacks answered")
	}
	t.Logf("%s", b)
}

// The demo's arena exported to package game through FromGraph (each step classified on its own: the push's outcomes
// chance, the recovery the controller's, the rest the environment's, all named "answer:writer" or alike): package
// game's stochastic reachability gives the guarantee SuccessProbability gives, at every initial state.
func TestDemoExport(t *testing.T) {
	probs := map[string]map[string]string{"push": {"ok": "17/20", "transient": "1/10", "rejected": "1/20"}}
	pushed := func(w dw) bool { return w.Pushed }
	sys := demoOf(1, false, false, true, true, 3)
	a, err := kvasir.BuildArena(kvasir.Game[dw]{Sys: sys, Probabilities: probs}, false)
	if err != nil {
		t.Fatal(err)
	}
	ref, err := kvasir.SuccessProbability(a, pushed, kvasir.QuantOptions{Solver: kvasir.AcyclicSolver{}, MaxPolicies: 1})
	if err != nil {
		t.Fatal(err)
	}
	x, err := a.Export()
	if err != nil {
		t.Fatal(err)
	}
	var target []int
	chance, choice := 0, 0
	for _, v := range a.V {
		switch {
		case v.Kind == kvasir.StateVertex && v.Settled && len(a.Events[v.State]) == 0 && pushed(a.States[v.State].World):
			target = append(target, x.StateVertex[v.State])
		case v.Kind == kvasir.ChanceVertex:
			chance++
		case v.Kind == kvasir.ChoiceVertex:
			choice++
		}
	}
	if chance == 0 || choice == 0 {
		t.Fatalf("%d chance and %d choice vertices: not the demo", chance, choice)
	}
	obj := game.Objective{Kind: game.StochasticReach, Target: target}
	sol, err := game.Solve(x.Arena, obj, game.Options{})
	if err != nil {
		t.Fatal(err)
	}
	if err := game.Check(x.Arena, obj, game.Probabilistic, sol); err != nil {
		t.Fatalf("package game's certificate: %v", err)
	}
	var worst *big.Rat
	for _, v := range a.Init {
		if p := sol.Values[x.StateVertex[a.V[v].State]]; worst == nil || p.Cmp(worst) < 0 {
			worst = p
		}
	}
	if worst.Cmp(ref.Value) != 0 {
		t.Fatalf("package game through Export: %s, SuccessProbability %s", worst.RatString(), ref.Value.RatString())
	}
	t.Logf("P %s on %d vertices (kvasir %d), %d chance and %d choice vertices", worst.RatString(), x.Arena.NumVertices(), len(a.V), chance, choice)
}
