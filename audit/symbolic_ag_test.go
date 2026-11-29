package audit

import (
	"slices"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina/symbolic"
)

// Assume-guarantee: every Proven B or joint property is checked by exhaustive exploration of the whole (Compose)
// for several parameter values; a circular pair is rejected; a broken contract proves nothing; and the "comes to
// rest" reading of the whole is compared with kvasir's (nothing queued).

func agProducer() *symbolic.Model {
	return &symbolic.Model{
		Name: "producer", Params: []string{"N"}, Vars: []string{"made"},
		Assume:    []symbolic.Constraint{jGe(jV("N"), jK(0))},
		Locations: []string{"run", "done"},
		Init:      []symbolic.Init{{Loc: "run", Set: map[string]symbolic.Expr{"made": jK(0)}}},
		Transitions: []symbolic.Transition{
			{Event: "make", From: "run", To: "run", Guard: []symbolic.Constraint{jLt(jV("made"), jV("N"))},
				Update: map[string]symbolic.Expr{"made": jV("made").Plus(1)}, Emits: []string{"item"}},
			{Event: "fin", From: "run", To: "done", Guard: []symbolic.Constraint{jGe(jV("made"), jV("N"))}},
		},
		Terminal: []string{"done"},
	}
}

func agConsumer() *symbolic.Model {
	return &symbolic.Model{
		Name: "consumer", Params: []string{"N"}, Vars: []string{"got"},
		Locations: []string{"idle"},
		Init:      []symbolic.Init{{Loc: "idle", Set: map[string]symbolic.Expr{"got": jK(0)}}},
		Transitions: []symbolic.Transition{
			{Event: "take", From: "idle", To: "idle", Input: "item", Update: map[string]symbolic.Expr{"got": jV("got").Plus(1)}},
		},
		Quiescent: []string{"idle"},
		Properties: []symbolic.Property{
			{Name: "got<=N", Must: []symbolic.Constraint{jLe(jV("got"), jV("N"))}},                    // true, needs the contract
			{Name: "got<=N-1 (false)", Must: []symbolic.Constraint{jLe(jV("got"), jV("N").Plus(-1))}}, // false for N>=0... at got=N
		},
	}
}

var agJoint = []symbolic.Property{
	{Name: "got<=made", Must: []symbolic.Constraint{jLe(jV("got"), jV("made"))}},
	{Name: "got>=made (false)", Must: []symbolic.Constraint{jGe(jV("got"), jV("made"))}},
	{Name: "queue = made - got", Must: []symbolic.Constraint{jEq(jV(symbolic.Queue("item")), jV("made").Sub(jV("got")))}},
}

func TestAGProvenAgreesWithWholeExhaustive(t *testing.T) {
	a, b := agProducer(), agConsumer()
	contract := []symbolic.Constraint{jLe(jV(symbolic.Sent("item")), jV("N"))}
	rep, err := symbolic.AssumeGuarantee(a, b, contract, agJoint, symbolic.AGOptions{})
	if err != nil {
		t.Fatal(err)
	}
	whole, err := symbolic.Compose(a, b)
	if err != nil {
		t.Fatal(err)
	}
	for _, v := range rep.Verdicts {
		t.Logf("%-40s %s %s", v.Claim, v.Status, v.Reason)
	}
	if rep.Certificate != nil {
		if err := symbolic.CheckAG(a, b, rep.Certificate, agJoint); err != nil {
			t.Errorf("CheckAG rejects the report's own certificate: %v", err)
		}
	}
	// exhaustive check of every Proven claim on the whole
	props := map[string]symbolic.Property{}
	for _, p := range whole.Properties {
		props[p.Name] = p
	}
	for _, j := range agJoint {
		props["joint: "+j.Name] = j
	}
	violatedSomewhere := map[string]bool{}
	for n := int64(0); n <= 6; n++ {
		g := ssExplore(t, whole, map[string]int64{"N": n}, 50000)
		if g == nil || !g.complete {
			t.Fatalf("N=%d: whole not explored", n)
		}
		for _, v := range rep.Verdicts {
			var p symbolic.Property
			var ok bool
			switch {
			case strings.HasPrefix(v.Claim, "b: property: "):
				p, ok = props["b: "+strings.TrimPrefix(v.Claim, "b: property: ")]
			case strings.HasPrefix(v.Claim, "joint: "):
				p, ok = props[v.Claim]
			}
			if !ok {
				continue
			}
			for _, s := range g.states {
				if whole.Holds(p, s) != nil {
					violatedSomewhere[v.Claim] = true
					if v.Status == symbolic.Proven {
						t.Errorf("AUDIT UNSOUND: %s Proven, violated on the whole at N=%d: %v", v.Claim, n, s)
					}
					break
				}
			}
		}
	}
	for _, v := range rep.Verdicts {
		if v.Status == symbolic.Disproven && !violatedSomewhere[v.Claim] {
			t.Errorf("AUDIT: %s Disproven but holds on the whole for N in 0..6", v.Claim)
		}
	}
	for _, v := range rep.Verdicts {
		if v.Status == symbolic.Disproven {
			ssReplay(t, whole, v.Counterexample)
		}
	}
	for _, want := range []string{"contract", "b: property: got<=N", "joint: got<=made", "joint: queue = made - got"} {
		if v, ok := rep.Verdict(want); !ok || v.Status != symbolic.Proven {
			t.Logf("note: %s not Proven (incompleteness, not unsoundness): %v", want, v)
		}
	}
}

// A stage that takes labels is not a first stage: the pair is circular and rejected, never "proven".
func TestAGCircularPairRejected(t *testing.T) {
	a, b := agProducer(), agConsumer()
	a.Transitions = append(a.Transitions, symbolic.Transition{Event: "back", From: "run", To: "run", Input: "ack"})
	b.Transitions[0].Emits = []string{"ack"}
	if _, err := symbolic.AssumeGuarantee(a, b, []symbolic.Constraint{jLe(jV(symbolic.Sent("item")), jV("N"))}, nil, symbolic.AGOptions{}); err == nil {
		t.Errorf("AUDIT: a circular pair was accepted")
	}
	if _, err := symbolic.Compose(a, b); err == nil {
		t.Errorf("AUDIT: Compose accepted a circular pair")
	}
}

// A contract A breaks: nothing on B's side or jointly may be Proven, and the contract is Disproven or Unknown.
func TestAGBrokenContractProvesNothing(t *testing.T) {
	a, b := agProducer(), agConsumer()
	contract := []symbolic.Constraint{jLe(jV(symbolic.Sent("item")), jV("N").Plus(-1))} // false: A emits N items
	rep, err := symbolic.AssumeGuarantee(a, b, contract, agJoint, symbolic.AGOptions{})
	if err != nil {
		t.Fatal(err)
	}
	for _, v := range rep.Verdicts {
		if v.Status == symbolic.Proven && (v.Claim == "contract" || strings.HasPrefix(v.Claim, "b: ") || strings.HasPrefix(v.Claim, "joint: ")) {
			t.Errorf("AUDIT: %s Proven under a broken contract", v.Claim)
		}
	}
	if rep.Certificate != nil {
		if err := symbolic.CheckAG(a, b, rep.Certificate, agJoint); err == nil && len(rep.Certificate.Joint) > 0 {
			t.Errorf("AUDIT: CheckAG accepts joint claims under a broken contract")
		}
	}
}

// A contract naming a counter of a label B does not take, or A's own variable, is refused.
func TestAGContractOverNonInterfaceNamesRejected(t *testing.T) {
	a, b := agProducer(), agConsumer()
	for _, c := range [][]symbolic.Constraint{
		{jLe(jV("made"), jV("N"))},                 // A's state, not the interface
		{jLe(jV(symbolic.Sent("other")), jV("N"))}, // a label B does not take
		{jLe(jV(symbolic.Queue("item")), jV("N"))}, // B side's queue
	} {
		if rep, err := symbolic.AssumeGuarantee(a, b, c, nil, symbolic.AGOptions{}); err == nil {
			if v, ok := rep.Verdict("contract"); ok && v.Status == symbolic.Proven {
				for _, w := range rep.Verdicts {
					if w.Status == symbolic.Proven && strings.HasPrefix(w.Claim, "b: ") {
						t.Errorf("AUDIT: contract %v accepted and used: %s", c, w.Claim)
					}
				}
			}
		}
	}
}

// kvasir's "comes to rest" is a state with nothing queued nor running (kvasir/system.go Settled). The whole's
// target (Compose: quiescent where both stages are at a goal location) ignores the queues, so "the target stays
// reachable (AG EF)", documented as CheckWhole's "comes to rest", is Proven on a whole whose queue never drains.
func TestAGWholeRestIgnoresQueue(t *testing.T) {
	a := agProducer()
	b := &symbolic.Model{ // takes "item" only in a location it never reaches
		Name: "deaf", Vars: []string{"got"}, Locations: []string{"idle", "busy"},
		Init: []symbolic.Init{{Loc: "idle", Set: map[string]symbolic.Expr{"got": jK(0)}}},
		Transitions: []symbolic.Transition{
			{Event: "take", From: "busy", To: "busy", Input: "item", Update: map[string]symbolic.Expr{"got": jV("got").Plus(1)}},
		},
		Quiescent: []string{"idle"},
	}
	whole, err := symbolic.Compose(a, b)
	if err != nil {
		t.Fatal(err)
	}
	rep, err := symbolic.Terminates(whole, nil, symbolic.Options{})
	if err != nil {
		t.Fatal(err)
	}
	settle := ssVerdict(t, rep, symbolic.ClaimTargetReachable)
	g := ssExplore(t, whole, map[string]int64{"N": 2}, 10000)
	qi := slices.Index(append(append([]string{}, whole.Params...), whole.Vars...), symbolic.Queue("item"))
	stuckQueued := false
	for i, s := range g.states {
		if s.Loc == "done|idle" && s.Z[qi] > 0 && len(g.succ[i]) == 0 {
			stuckQueued = true
		}
	}
	t.Logf("whole target %v; AG EF: %s (%s); a reachable end state with %s > 0 and no move: %v",
		whole.DefaultTarget(), settle.Status, settle.Reason, symbolic.Queue("item"), stuckQueued)
	// fixed by restriction: the claim is about target locations only and says so; it never presents itself as rest
	if settle.Status == symbolic.Proven && stuckQueued && (strings.Contains(settle.Claim, "rest") || !strings.Contains(settle.Claim, "location")) {
		t.Errorf("REGRESSION (fixed finding) (medium, docs/semantics): on a Compose whole, ClaimTargetReachable (documented as kvasir " +
			"CheckWhole's 'every state can still come to rest') is Proven while labels stay queued for ever; kvasir's " +
			"Settled requires empty queues. The target should require q.<label> = 0, or the docs should not equate them")
	}
}
