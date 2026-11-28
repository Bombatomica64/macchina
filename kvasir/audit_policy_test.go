package kvasir

// Audit (splp/audit-games): what "no observation-based policy wins" means.

import (
	"fmt"
	"slices"
	"testing"

	"github.com/Bombatomica64/macchina"
)

type hw struct {
	Sent bool `json:"sent,omitempty"`
	Kind int  `json:"kind,omitempty"` // the outside's hidden state: which of a, b works
	Done bool `json:"done,omitempty"`
}

// hidden: the outside picks which of two calls works (Kind 1: a, Kind 2: b), unseen by the worker. The worker
// chooses a call with an empty observation; the wrong one answers "nope" and the run waits (NAK, not counted), so it
// is redelivered and chooses again. At rest the job must be done.
func hidden() *System[hw] {
	w := Join(consumerOf("w", []string{"job"}, func(_ nothing, in In) []Out {
		switch in.Name {
		case Deliver:
			return []Out{Choose("call", nil, "a", "b")}
		case "a", "b":
			return []Out{Do("call:"+in.Name, nil)}
		case "nope":
			return []Out{Wait("wrong call")}
		}
		return nil
	}, "ok", "nope"), func(_ hw, m Msg) (nothing, In) { return nothing{}, Delivery(m.Type, nil) },
		func(w hw, _ nothing, o Out) []Outcome[hw] {
			if outs := ChoiceOutcomes(w, o); outs != nil {
				return outs
			}
			if o.Name == fmt.Sprintf("call:%c", 'a'+w.Kind-1) {
				n := w
				n.Done = true
				return []Outcome[hw]{{Fact: Fact("ok", nil), World: n}}
			}
			return []Outcome[hw]{{Fact: Fact("nope", nil), World: w}}
		})
	return &System[hw]{
		Name: "hidden outside", Members: []Member[hw]{w}, Initial: []hw{{}},
		Env: func(w hw) []EnvEvent[hw] {
			if w.Sent {
				return nil
			}
			var evs []EnvEvent[hw]
			for k := 1; k <= 2; k++ {
				evs = append(evs, EnvEvent[hw]{Msg: Msg{Type: "job", ID: "job:1"}, World: hw{Sent: true, Kind: k}})
			}
			return evs
		},
		Reliable: true, Crashes: -1,
		Settled: []macchina.Invariant[hw]{{Name: "done", Check: func(w hw) error {
			if w.Sent && !w.Done {
				return fmt.Errorf("not done")
			}
			return nil
		}}},
	}
}

// CONFIRMED (overstated guarantee): Settle's "no policy" is "no pure memoryless observation-based policy". Here
// CheckWhole passes (every state can still come to rest), and docs/games-kvasir.md section 3 itself says a policy
// picking uniformly at random then wins with probability 1, and that policy looks at nothing, so a host can run it.
// Yet Settle (StrongFair, Safe) returns Wins (perfect information), no Policy, and a counterexample: both pure
// policies ("always a", "always b") lose. Section 4's "the enumeration is exact" and "the controller would need
// information its observation lacks" hold only for pure policies; a randomized observation-based policy (an
// implementable host) wins. The same holds for SuccessProbability: randomization can beat every pure policy.
func TestAuditRandomizedObservationPolicyWinsWhereSettleFindsNone(t *testing.T) {
	sys := hidden()
	rep, err := CheckWhole(Whole{Workers: 1}, sys)
	if err != nil || len(rep.Broken) != 0 {
		t.Fatalf("CheckWhole: %v %v", err, rep.Violations)
	}
	q := SettleQuestion{Fair: StrongFair, Safe: true}
	ans, err := Settle(Game[hw]{Sys: sys}, q)
	if err != nil {
		t.Fatal(err)
	}
	if !ans.Wins || ans.Policy != nil || ans.Counter == nil {
		t.Fatalf("fixed? wins %v policy %v (%s) counter %v", ans.Wins, ans.Policy, ans.PolicySource, ans.Counter != nil)
	}
	t.Logf("Settle: perfect information wins, %d pure policies tried, none wins; counterexample against %v:\n%s",
		ans.PoliciesTried, ans.CounterAgainst, ans.Counter)
	// the uniformly random host: every choice vertex a chance vertex (any positive probabilities: StrongFair)
	a := ans.Arena.Arena
	a.V = slices.Clone(a.V)
	for v := range a.V {
		if a.V[v].Owner == Max {
			a.V[v].Owner = Random
		}
	}
	sol, _ := SolveSettlement(&a, StrongFair, true)
	if err := CheckSettlement(&a, sol); err != nil {
		t.Fatal(err)
	}
	if !sol.Wins(&a) {
		t.Fatal("the random host loses")
	}
}

// twoWorlds: the outside picks Kind 1 or 2, unseen by the worker, which chooses a or b (empty observation). Kind 1:
// a is fine, b breaks the world. Kind 2: a takes one more command, then is fine; b is fine at once. The policy
// "always a" wins (safe); the solver's strategy picks b in Kind 2 (the shorter way to rest), so it is not uniform.
func twoWorlds() *System[hw] {
	w := Join(consumerOf("w", []string{"job"}, func(_ nothing, in In) []Out {
		switch in.Name {
		case Deliver:
			return []Out{Choose("k", nil, "a", "b")}
		case "a", "b":
			return []Out{Do("act:"+in.Name, nil)}
		case "slow":
			return []Out{Do("more", nil)}
		}
		return nil
	}, "fine", "slow", "broken"), func(_ hw, m Msg) (nothing, In) { return nothing{}, Delivery(m.Type, nil) },
		func(w hw, _ nothing, o Out) []Outcome[hw] {
			if outs := ChoiceOutcomes(w, o); outs != nil {
				return outs
			}
			n := w
			switch {
			case o.Name == "act:b" && w.Kind == 1:
				n.Done = false
				n.Kind = 9 // broken
				return []Outcome[hw]{{Fact: Fact("broken", nil), World: n}}
			case o.Name == "act:a" && w.Kind == 2:
				return []Outcome[hw]{{Fact: Fact("slow", nil), World: n}}
			}
			n.Done = true
			return []Outcome[hw]{{Fact: Fact("fine", nil), World: n}}
		})
	return &System[hw]{
		Name: "two worlds", Members: []Member[hw]{w}, Initial: []hw{{}},
		Env: func(w hw) []EnvEvent[hw] {
			if w.Sent {
				return nil
			}
			return []EnvEvent[hw]{
				{Msg: Msg{Type: "job", ID: "job:1"}, World: hw{Sent: true, Kind: 1}},
				{Msg: Msg{Type: "job", ID: "job:1"}, World: hw{Sent: true, Kind: 2}},
			}
		},
		Reliable: true, Crashes: -1,
		Invariants: []macchina.Invariant[hw]{{Name: "not broken", Check: func(w hw) error {
			if w.Kind == 9 {
				return fmt.Errorf("broken")
			}
			return nil
		}}},
	}
}

// CONFIRMED (misleading answer): when the strategy is not uniform and the policies outnumber MaxPolicies, Settle
// returns no policy and the counterexample against its best-effort policy; but that policy can win, and then there
// is no counterexample either. Here (MaxPolicies 1, two policies) the answer is Wins, Policy nil, Counter nil,
// PolicySource "none: ... the strategy needs information the observations don't carry", while the best-effort policy
// ("always a", CounterAgainst-to-be) passes CheckPolicy. The default MaxPolicies (4096) is passed by 8 keys of 3
// alternatives.
func TestAuditSettleDropsAWinningBestEffortPolicy(t *testing.T) {
	q := SettleQuestion{Fair: Adversarial, Safe: true, MaxPolicies: 1}
	ans, err := Settle(Game[hw]{Sys: twoWorlds()}, q)
	if err != nil {
		t.Fatal(err)
	}
	best := ans.Arena.strategyPolicy(ans.Sol)
	if _, uniform := ans.Arena.uniform(ans.Sol); uniform {
		t.Fatal("the strategy is uniform: the test does not reach the enumeration")
	}
	if err := ans.Arena.CheckPolicy(best, q); err != nil {
		t.Fatalf("the best-effort policy %v loses: %v", best, err)
	}
	if !ans.Wins || ans.Policy != nil || ans.Counter != nil {
		t.Fatalf("fixed? wins %v policy %v counter %v", ans.Wins, ans.Policy, ans.Counter)
	}
	t.Logf("BUG: answer without policy or counterexample (%q), though %v wins (CheckPolicy)", ans.PolicySource, best)
}
