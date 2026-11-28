package symbolic

import (
	"slices"
	"strings"
	"testing"
)

// The AG EF claim is about target locations only. On a Compose whole, the target (both stages at a goal location)
// ignores the queues: here B takes "item" only in a location it never reaches, so the whole reaches done|idle with
// items queued for ever and nothing enabled. kvasir's "comes to rest" (nothing queued nor running) fails there; the
// claim holds, and its name says what it is about (a target location), never rest.
func TestTargetReachableIgnoresQueues(t *testing.T) {
	a := &Model{
		Name: "producer", Params: []string{"N"}, Vars: []string{"made"},
		Assume:    []Constraint{Ge(V("N"), K(0))},
		Locations: []string{"run", "done"},
		Init:      []Init{{Loc: "run", Set: map[string]Expr{"made": K(0)}}},
		Transitions: []Transition{
			{Event: "make", From: "run", To: "run", Guard: []Constraint{Lt(V("made"), V("N"))},
				Update: map[string]Expr{"made": V("made").Plus(1)}, Emits: []string{"item"}},
			{Event: "fin", From: "run", To: "done", Guard: []Constraint{Ge(V("made"), V("N"))}},
		},
		Terminal: []string{"done"},
	}
	b := &Model{
		Name: "deaf", Vars: []string{"got"}, Locations: []string{"idle", "busy"},
		Init: []Init{{Loc: "idle", Set: map[string]Expr{"got": K(0)}}},
		Transitions: []Transition{
			{Event: "take", From: "busy", To: "busy", Input: "item", Update: map[string]Expr{"got": V("got").Plus(1)}},
		},
		Quiescent: []string{"idle"},
	}
	whole, err := Compose(a, b)
	if err != nil {
		t.Fatal(err)
	}
	rep, err := Terminates(whole, nil, Options{})
	if err != nil {
		t.Fatal(err)
	}
	v, ok := rep.Verdict(ClaimTargetReachable)
	if !ok || v.Status != Proven {
		t.Fatalf("a target location is reachable from every state of the whole: %v", rep)
	}
	// the state kvasir would not call at rest: done|idle, q.item = 2, nothing enabled
	mc, err := compileMachine(whole)
	if err != nil {
		t.Fatal(err)
	}
	init, err := whole.Instance(map[string]int64{"N": 2})
	if err != nil {
		t.Fatal(err)
	}
	s := init[0]
	for _, e := range []Event{"a:make", "a:make", "a:fin"} {
		s, _ = mc.step(s, e)
	}
	q := slices.Index(mc.sp.names, Queue("item"))
	if s.Loc != "done|idle" || s.Z[q] != 2 || len(mc.events(s)) != 0 {
		t.Fatalf("want done|idle with 2 items queued and no move, got %v", s)
	}
	if !strings.Contains(v.Claim, "target location") || strings.Contains(v.Claim, "rest") || strings.Contains(v.Claim, "settle") {
		t.Errorf("the claim %q must name what it proves (a target location) and never imply kvasir's rest", v.Claim)
	}
}

// An unsatisfiable Assume makes every claim vacuously true; the checks say Vacuous, never Proven (a False property,
// an infinite loop "terminating"), with Farkas multipliers that CheckVacuity accepts.
func TestUnsatisfiableAssumeIsVacuousNotProven(t *testing.T) {
	m := &Model{
		Name: "vacuous", Params: []string{"N"}, Vars: []string{"x"},
		Assume:      []Constraint{Ge(V("N"), K(1)), Le(V("N"), K(0))},
		Locations:   []string{"l", "never"},
		Init:        []Init{{Loc: "l", Set: map[string]Expr{"x": K(0)}}},
		Transitions: []Transition{{Event: "e", From: "l", To: "l", Update: map[string]Expr{"x": V("x").Plus(1)}}},
		Properties:  []Property{{Name: "false", Must: []Constraint{False()}}},
	}
	for name, run := range map[string]func() (*Report, error){
		"Check":      func() (*Report, error) { return Check(m, Options{}) },
		"Terminates": func() (*Report, error) { return Terminates(m, []string{"never"}, Options{}) },
		"Within":     func() (*Report, error) { return Within(m, []string{"never"}, K(0), Options{}) },
	} {
		rep, err := run()
		if err != nil {
			t.Fatal(err)
		}
		if len(rep.Verdicts) == 0 || rep.Certificate != nil {
			t.Errorf("%s: %v", name, rep)
		}
		for _, v := range rep.Verdicts {
			if v.Status != Vacuous || !strings.HasPrefix(v.Reason, "vacuous: assumptions unsatisfiable") {
				t.Errorf("%s: %s is %s (%s), want vacuous", name, v.Claim, v.Status, v.Reason)
			}
		}
		if rep.Assumptions == nil || rep.Assumptions.Farkas == nil {
			t.Fatalf("%s: no Farkas certificate of the vacuity: %+v", name, rep.Assumptions)
		}
		if err := CheckVacuity(m, *rep.Assumptions.Farkas); err != nil {
			t.Errorf("%s: CheckVacuity rejects the report's own multipliers: %v", name, err)
		}
	}
	// the multipliers prove nothing about a satisfiable Assume
	rep, _ := Check(m, Options{})
	sat := *m
	sat.Assume = []Constraint{Ge(V("N"), K(1))}
	if CheckVacuity(&sat, *rep.Assumptions.Farkas) == nil {
		t.Errorf("CheckVacuity accepts a satisfiable Assume")
	}
}

// Assume with a rational point but no integer one (2N = 1): the proofs are kept but marked Conditional. Assume with
// an integer point only far from 0 (N ≥ 10⁶) finds a witness (the LP's point, rounded), which the certificate
// carries and CheckCertificate re-checks.
func TestAssumeWitnessAndConditional(t *testing.T) {
	model := func(assume ...Constraint) *Model {
		return &Model{
			Name: "count", Params: []string{"N"}, Vars: []string{"x"}, Assume: assume,
			Locations: []string{"l"}, Init: []Init{{Loc: "l", Set: map[string]Expr{"x": K(0)}}},
			Transitions: []Transition{{Event: "e", From: "l", To: "l", Guard: []Constraint{Lt(V("x"), K(5))},
				Update: map[string]Expr{"x": V("x").Plus(1)}}},
			Properties: []Property{{Name: "x<=5", Must: []Constraint{Le(V("x"), K(5))}}},
		}
	}
	half := model(Eq(V("N").Times(2), K(1)))
	rep, err := Check(half, Options{})
	if err != nil {
		t.Fatal(err)
	}
	v, _ := rep.Verdict(ClaimProperty("x<=5"))
	if v.Status != Proven || !v.Conditional || !strings.Contains(v.Reason, "conditional") {
		t.Errorf("2N = 1: want Proven, conditional, got %+v", v)
	}
	if rep.Assumptions == nil || !rep.Assumptions.Conditional || rep.Certificate == nil || rep.Certificate.Witness != nil {
		t.Errorf("2N = 1: %+v %+v", rep.Assumptions, rep.Certificate)
	}
	far := model(Ge(V("N"), K(1_000_000)))
	rep, err = Check(far, Options{})
	if err != nil {
		t.Fatal(err)
	}
	v, _ = rep.Verdict(ClaimProperty("x<=5"))
	if v.Status != Proven || v.Conditional {
		t.Errorf("N ≥ 10⁶: want Proven, not conditional, got %+v", v)
	}
	if rep.Certificate == nil || rep.Certificate.Witness["N"] < 1_000_000 {
		t.Fatalf("N ≥ 10⁶: no witness in the certificate: %+v", rep.Certificate)
	}
	if err := CheckCertificate(far, rep.Certificate); err != nil {
		t.Fatal(err)
	}
	bad := cloneCert(t, rep.Certificate)
	bad.Witness = map[string]int64{"N": 3}
	if CheckCertificate(far, bad) == nil {
		t.Errorf("a witness breaking Assume accepted")
	}
	bad.Witness = map[string]int64{"N": 1_000_000, "x": 0}
	if CheckCertificate(far, bad) == nil {
		t.Errorf("a witness naming a variable accepted")
	}
}
