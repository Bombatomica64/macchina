package kvasir

// Audit (splp/audit-games): what "no observation-based policy wins" means.

import (
	"fmt"
	"maps"
	"slices"
	"strings"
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

// FIXED (was CONFIRMED, overstated guarantee): Settle's "no policy" was "no pure memoryless observation-based
// policy", while a host picking uniformly at random wins here with probability 1 (CheckWhole passes, and the
// observation is empty, so a host can run it): both pure policies ("always a", "always b") lose. Settle now, under
// StrongFair, enumerates randomized memoryless policies by their supports (exact: only the support matters for an
// almost-sure objective) and returns the winning one (Randomized); under Adversarial and BusFair, where the controller
// must win every play, randomizing can't help and the verdict says exactly which policies were tried.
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
	key := PolicyKey{Consumer: "w", Point: "call", Obs: "null"}
	if !ans.Wins || ans.Policy != nil || ans.PolicySource != "randomized" || ans.Counter != nil ||
		!slices.Equal(ans.Randomized[key], []string{"a", "b"}) {
		t.Fatalf("wins %v policy %v randomized %v (%s) counter %v", ans.Wins, ans.Policy, ans.Randomized, ans.PolicySource, ans.Counter != nil)
	}
	if err := ans.Arena.CheckRandomized(ans.Randomized, q); err != nil {
		t.Fatal(err)
	}
	for _, alt := range []string{"a", "b"} {
		if ans.Arena.CheckPolicy(Policy{key: alt}, q) == nil {
			t.Fatalf("the pure policy %s wins", alt)
		}
		if ans.Arena.CheckRandomized(RandomPolicy{key: {alt}}, q) == nil {
			t.Fatalf("the support {%s} wins", alt)
		}
	}
	// the host's view: the support of the choice point it is asked
	if sup, err := ans.Randomized.Support("w", Choose("call", nil, "a", "b")); err != nil || len(sup) != 2 {
		t.Fatalf("Support: %v %v", sup, err)
	}
	// the uniformly random host by hand: every choice vertex a chance vertex (any positive probabilities: StrongFair)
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
	// against every play, randomizing does not help: no policy, and the verdict says which were tried
	adv, err := Settle(Game[hw]{Sys: sys}, SettleQuestion{Fair: Adversarial, Safe: true})
	if err != nil {
		t.Fatal(err)
	}
	if !adv.Wins || adv.Policy != nil || adv.Randomized != nil || adv.Counter == nil ||
		!strings.Contains(adv.PolicySource, "no pure memoryless observation-based policy wins (all 2 tried)") ||
		!strings.Contains(adv.PolicySource, "randomizing does not help") {
		t.Fatalf("adversarial: wins %v policy %v randomized %v (%s)", adv.Wins, adv.Policy, adv.Randomized, adv.PolicySource)
	}
	if ans.Arena.CheckRandomized(RandomPolicy{key: {"a", "b"}}, SettleQuestion{Fair: Adversarial, Safe: true}) == nil {
		t.Fatal("adversarial: the random host wins every play")
	}
	t.Logf("strong-fair: %s %v; adversarial: %s", ans.PolicySource, ans.Randomized, adv.PolicySource)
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

// FIXED (was CONFIRMED, misleading answer): when the strategy was not uniform and the policies outnumbered
// MaxPolicies, Settle returned no policy and no counterexample (the best-effort policy it would be against wins). Past
// MaxPolicies it now checks the best-effort policy (CheckPolicy) and returns it when it wins ("best effort").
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
	if !ans.Wins || !maps.Equal(ans.Policy, best) || ans.PolicySource != "best effort" || ans.Counter != nil {
		t.Fatalf("wins %v policy %v (%s) counter %v", ans.Wins, ans.Policy, ans.PolicySource, ans.Counter)
	}
	if err := ans.Arena.CheckPolicy(ans.Policy, q); err != nil {
		t.Fatal(err)
	}
}
