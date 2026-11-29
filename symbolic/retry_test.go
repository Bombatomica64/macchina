package symbolic

import (
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// retryModel is macchina's "retry with budget" example (examples_test.go) in the DSL, its constants made parameters:
// fetch something, retry with backoff up to A attempts; every event spends one unit of a budget of L events (stray
// timers too), and when it runs out the machine fails. freeStrayTimers is the README's bug: stray timers are not
// charged, so a timer storm keeps the machine alive for ever (a cycle macchina calls unfair: Fetch stays pending).
func retryModel(freeStrayTimers bool) *Model {
	A, L, att, left := V("A"), V("L"), V("attempt"), V("left")
	spend := map[string]Expr{"left": left.Plus(-1)}
	with := func(u map[string]Expr, kv ...any) map[string]Expr {
		r := map[string]Expr{}
		for k, v := range u {
			r[k] = v
		}
		for i := 0; i < len(kv); i += 2 {
			r[kv[i].(string)] = kv[i+1].(Expr)
		}
		return r
	}
	alive := Ge(left, K(2))     // after this event's unit, some budget is left
	exhausted := Le(left, K(1)) // this event spends the last unit
	fetch := []Output{{Kind: macchina.KindCommand, Name: "Fetch"}}
	ts := []Transition{
		{Event: "start", From: "idle", To: "requesting", Guard: []Constraint{alive}, Update: with(spend, "attempt", K(1)), Outputs: fetch},
		{Event: "start", From: "idle", To: "failed", Guard: []Constraint{exhausted}, Update: spend},
		{Event: "ok", From: "requesting", To: "done", Update: spend},
		{Event: "err", From: "requesting", To: "backoff", Guard: []Constraint{Lt(att, A), alive}, Update: spend},
		{Event: "err", From: "requesting", To: "failed", Guard: []Constraint{Lt(att, A), exhausted}, Update: spend},
		{Event: "err", From: "requesting", To: "failed", Guard: []Constraint{Ge(att, A)}, Update: spend},
		{Event: "timer", From: "backoff", To: "requesting", Guard: []Constraint{alive}, Update: with(spend, "attempt", att.Plus(1)), Outputs: fetch},
		{Event: "timer", From: "backoff", To: "failed", Guard: []Constraint{exhausted}, Update: spend},
	}
	for _, at := range []string{"idle", "requesting"} { // stray timers
		if freeStrayTimers {
			ts = append(ts, Transition{Event: "timer", From: at, To: at})
			continue
		}
		ts = append(ts,
			Transition{Event: "timer", From: at, To: at, Guard: []Constraint{alive}, Update: spend},
			Transition{Event: "timer", From: at, To: "failed", Guard: []Constraint{exhausted}, Update: spend})
	}
	return &Model{
		Name:        "retry with budget",
		Params:      []string{"A", "L"},
		Vars:        []string{"attempt", "left"},
		Assume:      []Constraint{Ge(A, K(1)), Ge(L, K(1))},
		Locations:   []string{"idle", "requesting", "backoff", "done", "failed"},
		Init:        []Init{{Loc: "idle", Set: map[string]Expr{"attempt": K(0), "left": L}}},
		Transitions: ts,
		Terminal:    []string{"done", "failed"},
		Quiescent:   []string{"idle"},
		Answers:     map[string][]string{"Fetch": {"ok", "err"}},
		Properties: []Property{
			{Name: "attempts", Must: []Constraint{Le(att, A)}},
			{Name: "budget never negative", Must: []Constraint{Ge(left, K(0))}},
		},
	}
}

func TestRetryPropertiesForEveryBudget(t *testing.T) {
	m := retryModel(false)
	rep, err := Check(m, Options{})
	if err != nil {
		t.Fatal(err)
	}
	t.Log(rep)
	for _, v := range rep.Verdicts {
		if v.Status != Proven {
			t.Fatalf("%s: %s %s", v.Claim, v.Status, v.Reason)
		}
	}
	if err := CheckCertificate(m, rep.Certificate); err != nil {
		t.Fatal(err)
	}
}

func TestRetryTerminatesWithinItsBudget(t *testing.T) {
	m := retryModel(false)
	rep, err := Terminates(m, nil, Options{})
	if err != nil {
		t.Fatal(err)
	}
	t.Log(rep)
	for _, v := range rep.Verdicts {
		if v.Status != Proven {
			t.Fatalf("%s: %s %s", v.Claim, v.Status, v.Reason)
		}
	}
	// every execution ends within L events, for every L: what macchina checks for L = 8 only (Budget: 8)
	rep, err = Within(m, m.Terminal, V("L"), Options{})
	if err != nil {
		t.Fatal(err)
	}
	t.Log(rep)
	if v := rep.Verdicts[0]; v.Status != Proven {
		t.Fatalf("%s: %s %s", v.Claim, v.Status, v.Reason)
	}
	// and L − 1 is not enough: a counterexample, replayed
	rep, err = Within(m, m.Terminal, V("L").Plus(-1), Options{})
	if err != nil {
		t.Fatal(err)
	}
	v := rep.Verdicts[0]
	if v.Status != Disproven || v.Counterexample == nil {
		t.Fatalf("L-1 events: %s %s", v.Status, v.Reason)
	}
	t.Log(rep)
}

// The README's bug: stray timers not charged. No execution bound exists (a timer storm), but that cycle keeps Fetch
// pending, so it is unfair: every fair execution still ends, and the target stays reachable. The three claims differ.
func TestRetryWithFreeTimersSeparatesTheThreeClaims(t *testing.T) {
	m := retryModel(true)
	rep, err := Terminates(m, nil, Options{}) // the target: done, failed and idle, as macchina's goal states
	if err != nil {
		t.Fatal(err)
	}
	t.Log(rep)
	all, _ := rep.Verdict(ClaimTerminates)
	if all.Status != Disproven || all.Counterexample == nil || all.Counterexample.Trace.LoopFrom < 0 {
		t.Fatalf("a timer storm should disprove termination: %s %s", all.Status, all.Reason)
	}
	if all.Counterexample.Fair {
		t.Fatalf("the timer storm is unfair (Fetch pending): %+v", all.Counterexample)
	}
	fair, _ := rep.Verdict(ClaimFairTerminates)
	if fair.Status == Disproven {
		t.Fatalf("no fair execution avoids the end: %+v", fair.Counterexample)
	}
	if fair.Status == Proven {
		t.Fatal("fair termination is not proven symbolically here; Proven would be unsound reporting")
	}
	settle, _ := rep.Verdict(ClaimTargetReachable)
	if settle.Status == Disproven {
		t.Fatalf("the end stays reachable: %+v", settle.Counterexample)
	}
	if !strings.Contains(fair.Reason, "no counterexample") {
		t.Fatalf("reason: %s", fair.Reason)
	}
}

// The exhaustive explorer agrees with the symbolic proof on every instance it can finish.
func TestRetryExhaustiveAgrees(t *testing.T) {
	m := retryModel(false)
	for a := int64(1); a <= 3; a++ {
		for l := int64(1); l <= 8; l++ {
			spec, err := m.Spec(map[string]int64{"A": a, "L": l})
			if err != nil {
				t.Fatal(err)
			}
			rep := macchina.Explore(spec, macchina.Options{Budget: int(l), Walks: -1})
			if err := rep.Err(); err != nil {
				t.Fatalf("A=%d L=%d: %v", a, l, err)
			}
		}
	}
}
