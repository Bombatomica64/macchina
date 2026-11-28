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
