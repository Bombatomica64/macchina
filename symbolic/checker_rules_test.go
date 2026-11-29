package symbolic

import (
	"testing"
)

// Hand-written certificates, each probing one rule of CheckCertificate: a certificate of a FALSE claim that is wrong
// in exactly one way the checker must catch, or a valid one an over-strict checker would refuse. Each case is the
// test whose absence let a mutant of certificate.go survive the package's suite (audit/mutants/RESULTS.md: s01 s02
// s04 s05 s07 s08 s14 s21 s22 s23 s25 s26 s27 s29 s30 s33 s34 s36).

// oneVar is x at a location a (x initially x0), each guard list a transition on "e" from a to `to`.
func oneVar(name string, x0 int64, to string, props []Property, guards ...[]Constraint) *Model {
	m := &Model{Name: name, Vars: []string{"x"}, Locations: []string{"a", "done"},
		Init: []Init{{Loc: "a", Set: map[string]Expr{"x": K(x0)}}}, Terminal: []string{"done"}, Properties: props}
	for _, g := range guards {
		m.Transitions = append(m.Transitions, Transition{Event: "e", From: "a", To: to, Guard: g})
	}
	return m
}

func ys(s ...string) Multipliers { return Multipliers{Y: s} }

func mustReject(t *testing.T, what string, m *Model, c *Certificate) {
	t.Helper()
	if err := CheckCertificate(m, c); err == nil {
		t.Errorf("%s: accepted", what)
	}
}

func mustAccept(t *testing.T, what string, m *Model, c *Certificate) {
	t.Helper()
	if err := CheckCertificate(m, c); err != nil {
		t.Errorf("%s: rejected: %v", what, err)
	}
}

// Farkas rules: multipliers ≥ 0, as many as premises, a combination equal to the goal, a vacuous bound < 0.
func TestCheckerFarkasRules(t *testing.T) {
	x := V("x")
	// x starts at -1 and decreases; invariant x ≤ 0; the property x ≥ 0 is false. The multiplier −1 on x ≤ 0
	// "derives" −x ≤ 0. (s01)
	neg := &Model{Name: "neg", Vars: []string{"x"}, Locations: []string{"a"},
		Init:        []Init{{Loc: "a", Set: map[string]Expr{"x": K(-1)}}},
		Transitions: []Transition{{Event: "e", From: "a", To: "a", Update: map[string]Expr{"x": x.Plus(-1)}}},
		Properties:  []Property{{Name: "p", Must: []Constraint{Ge(x, K(0))}}}}
	mustReject(t, "a negative multiplier deriving the false x ≥ 0", neg, &Certificate{Model: neg.Hash(),
		Invariant: Invariant{All: []Constraint{Le(x, K(0))}}, Properties: []string{"p"},
		Obligations: map[string]Multipliers{"init/0/0": ys("1", "0"), "step/0/0": ys("1"), "prop/p/a/0": ys("-1")}})

	// x = 1 always, invariant x ≥ 1 (−x ≤ −1); the property x ≤ 0 is false. y = 1 gives the combination −x, below
	// the goal's x: a combination that differs from the goal proves nothing. (s05)
	one := oneVar("one", 1, "a", []Property{{Name: "p", Must: []Constraint{Le(x, K(0))}}}, nil)
	valid := &Certificate{Model: one.Hash(), Invariant: Invariant{All: []Constraint{Ge(x, K(1))}},
		Obligations: map[string]Multipliers{"init/0/0": ys("0", "1"), "step/0/0": ys("1")}}
	mustAccept(t, "x ≥ 1 inductive", one, valid)
	bad := cloneCert(t, valid)
	bad.Properties = []string{"p"}
	bad.Obligations["prop/p/a/0"] = ys("1")
	bad.Obligations["prop/p/done/0"] = ys("0")
	mustReject(t, "a combination −x below the goal x", one, bad)

	// as many multipliers as premises: the init obligation of x ≤ 1 has two premises (x = 1 as x ≤ 1, −x ≤ −1); the
	// list without its trailing 0 still combines to the goal, and is refused all the same (s02)
	upper := &Certificate{Model: one.Hash(), Invariant: Invariant{All: []Constraint{Le(x, K(1))}},
		Obligations: map[string]Multipliers{"init/0/0": ys("1", "0"), "step/0/0": ys("1")}}
	mustAccept(t, "x ≤ 1 inductive", one, upper)
	upper.Obligations["init/0/0"] = ys("1")
	mustReject(t, "one multiplier for two premises", one, upper)

	// vacuous: guards x ≤ 0 and x ≥ 0 overlap at x = 0, so determinism is false; 0 ≤ 0 is no contradiction (s04). The
	// two transitions are adjacent (0 and 1): a checker skipping that pair or determinism accepts any claim (s21 s22).
	det := func(lo int64) (*Model, *Certificate) {
		m := oneVar("det", 0, "a", nil, []Constraint{Le(x, K(0))}, []Constraint{Ge(x, K(lo))})
		return m, &Certificate{Model: m.Hash(), Deterministic: true, Obligations: map[string]Multipliers{
			"det/0/1": {Y: []string{"1", "1"}, Vacuous: true}}}
	}
	m, c := det(0)
	mustReject(t, "determinism of overlapping guards x ≤ 0, x ≥ 0 (vacuous bound 0)", m, c)
	m, c = det(1)
	mustAccept(t, "determinism of disjoint guards x ≤ 0, x ≥ 1", m, c)
	m, c = det(0)
	c.Obligations = map[string]Multipliers{}
	mustReject(t, "determinism claimed with no det obligation", m, c)
}

// One Chvátal–Gomory rounding: floor, not truncation (valid with a negative bound: s07), and not one further (s08).
func TestCheckerRounding(t *testing.T) {
	x := V("x")
	// x = −1 always; invariant 2x ≤ −1, −2x ≤ 3; the property x ≤ bound needs ⌊−1/2⌋ = −1
	cg := func(bound int64) (*Model, *Certificate) {
		m := oneVar("cg", -1, "a", []Property{{Name: "p", Must: []Constraint{Le(x, K(bound))}}}, nil)
		return m, &Certificate{Model: m.Hash(), Invariant: Invariant{All: []Constraint{Le(x.Times(2), K(-1)), Le(x.Times(-2), K(3))}},
			Properties: []string{"p"}, Obligations: map[string]Multipliers{
				"init/0/0": ys("2", "0"), "init/0/1": ys("0", "2"),
				"step/0/0": ys("1", "0"), "step/0/1": ys("0", "1"),
				"prop/p/a/0":    {Y: []string{"1/2", "0"}, Rounded: true},
				"prop/p/done/0": {Y: []string{"1/2", "0"}, Rounded: true},
			}}
	}
	m, c := cg(-1)
	mustAccept(t, "x ≤ −1 from 2x ≤ −1 (⌊−1/2⌋ = −1)", m, c)
	c.Obligations["prop/p/a/0"] = ys("1/2", "0")
	mustReject(t, "x ≤ −1 from 2x ≤ −1 without rounding (bound −1/2)", m, c)
	m, c = cg(-2)
	mustReject(t, "the false x ≤ −2 from 2x ≤ −1", m, c)
}

// The certificate is about one model, and the model must be valid.
func TestCheckerModelIdentity(t *testing.T) {
	x := V("x")
	m := oneVar("one", 1, "a", nil, nil)
	c := &Certificate{Model: m.Hash(), Invariant: Invariant{All: []Constraint{Ge(x, K(1))}},
		Obligations: map[string]Multipliers{"init/0/0": ys("0", "1"), "step/0/0": ys("1")}}
	mustAccept(t, "x ≥ 1 inductive", m, c)
	renamed := *m
	renamed.Name = "another"
	mustReject(t, "a valid proof of another model (only its name differs)", &renamed, c) // s14
	// Assume names the state variable x (Validate forbids it): x ≤ 0 would be an unchecked premise while x grows (s34)
	bad := &Model{Name: "assume-var", Vars: []string{"x"}, Assume: []Constraint{Le(x, K(0))}, Locations: []string{"a"},
		Init:        []Init{{Loc: "a", Set: map[string]Expr{"x": K(0)}}},
		Transitions: []Transition{{Event: "e", From: "a", To: "a", Update: map[string]Expr{"x": x.Plus(1)}}},
		Properties:  []Property{{Name: "p", Must: []Constraint{Le(x, K(0))}}}}
	mustReject(t, "an invalid model (Assume on a state variable)", bad, &Certificate{Model: bad.Hash(),
		Properties: []string{"p"}, Obligations: map[string]Multipliers{"prop/p/a/0": ys("1")}})
	// an invariant naming a variable the model lacks (s33)
	// (its row would read 0 ≤ 0 with the name dropped, and the multipliers given for it are right for that row)
	ghost := cloneCert(t, c)
	ghost.Invariant.All = append(ghost.Invariant.All, Le(V("ghost"), K(0)))
	ghost.Obligations["init/0/1"] = ys("0", "0")
	ghost.Obligations["step/0/0"] = ys("1", "0") // the step premise is now both rows
	ghost.Obligations["step/0/1"] = ys("0", "0")
	mustReject(t, "an invariant naming an unknown variable", m, ghost)
}

// Ranking rules: a decrease of at least 1 (s25), f ≥ 0 before (s26), earlier components non-increasing (s27), one
// level per transition (s23), the deadlock negation over the integers (s30).
func TestCheckerRankingRules(t *testing.T) {
	x, y := V("x"), V("y")
	// a loop a → a with guard x ≥ 0 and no update never ends; f = x does not decrease
	spin := &Model{Name: "spin", Vars: []string{"x"}, Locations: []string{"a", "done"},
		Init: []Init{{Loc: "a", Set: map[string]Expr{"x": K(0)}}},
		Transitions: []Transition{{Event: "spin", From: "a", To: "a", Guard: []Constraint{Ge(x, K(0))}},
			{Event: "stop", From: "a", To: "done"}}, Terminal: []string{"done"}}
	mustReject(t, "a zero decrease (a spinning loop terminating)", spin, &Certificate{Model: spin.Hash(),
		Obligations: map[string]Multipliers{"rank/0/0/dec": ys("0"), "rank/0/0/bnd": ys("1")},
		Termination: &Termination{Target: []string{"done"}, Levels: []map[string]RatExpr{{"a": {C: map[string]string{"x": "1"}, K: "0"}}},
			Level: []int{0, -1}}})
	// x decreases for ever with no guard: f = x decreases by 1 but is not bounded below
	down := &Model{Name: "down", Vars: []string{"x"}, Locations: []string{"a", "done"},
		Init: []Init{{Loc: "a", Set: map[string]Expr{"x": K(0)}}},
		Transitions: []Transition{{Event: "dec", From: "a", To: "a", Update: map[string]Expr{"x": x.Plus(-1)}},
			{Event: "stop", From: "a", To: "done"}}, Terminal: []string{"done"}}
	downCert := &Certificate{Model: down.Hash(),
		Obligations: map[string]Multipliers{"rank/0/0/dec": ys()},
		Termination: &Termination{Target: []string{"done"}, Levels: []map[string]RatExpr{{"a": {C: map[string]string{"x": "1"}, K: "0"}}},
			Level: []int{0, -1}}}
	mustReject(t, "a ranking function unbounded below (x-- for ever terminating)", down, downCert)
	// a level per transition: two transitions into the target (levels −1, −1, nothing to prove), one level given
	two := oneVar("two", 0, "done", nil, nil, nil)
	twoCert := &Certificate{Model: two.Hash(), Obligations: map[string]Multipliers{},
		Termination: &Termination{Target: []string{"done"}, Level: []int{-1, -1}}}
	mustAccept(t, "two transitions into the target", two, twoCert)
	short := cloneCert(t, twoCert)
	short.Termination.Level = short.Termination.Level[:1]
	func() {
		defer func() {
			if p := recover(); p != nil {
				t.Errorf("a level list one short panics: %v", p)
			}
		}()
		mustReject(t, "a level list one short", two, short)
	}()
	// t1 (x ≥ 1): x--, y++ at level 0 (f0 = x); t2 (y ≥ 1): y--, x++ at level 1 (f1 = y) increases f0: t1 t2 t1 t2 …
	// from (1, 0) never ends
	lex := &Model{Name: "lex", Vars: []string{"x", "y"}, Locations: []string{"a", "done"},
		Init: []Init{{Loc: "a", Set: map[string]Expr{"x": K(1), "y": K(0)}}},
		Transitions: []Transition{
			{Event: "t1", From: "a", To: "a", Guard: []Constraint{Ge(x, K(1))}, Update: map[string]Expr{"x": x.Plus(-1), "y": y.Plus(1)}},
			{Event: "t2", From: "a", To: "a", Guard: []Constraint{Ge(y, K(1))}, Update: map[string]Expr{"y": y.Plus(-1), "x": x.Plus(1)}},
			{Event: "stop", From: "a", To: "done"},
		}, Terminal: []string{"done"}}
	mustReject(t, "a level-1 transition increasing the level-0 component", lex, &Certificate{Model: lex.Hash(),
		Obligations: map[string]Multipliers{"rank/0/0/dec": ys("0"), "rank/0/0/bnd": ys("1"),
			"rank/0/1/dec": ys("0"), "rank/1/1/dec": ys("0"), "rank/1/1/bnd": ys("1")},
		Termination: &Termination{Target: []string{"done"}, Levels: []map[string]RatExpr{
			{"a": {C: map[string]string{"x": "1"}, K: "0"}}, {"a": {C: map[string]string{"y": "1"}, K: "0"}}},
			Level: []int{0, 1, -1}}})
	// deadlock: at a the only transition goes to done with guard x ≤ 5. x0 = 5: never stuck; x0 = 6: stuck. The
	// negation of x ≤ 5 over the integers is x ≥ 6, not x ≥ 7.
	lock := func(x0 int64) (*Model, *Certificate) {
		m := oneVar("lock", x0, "done", nil, []Constraint{Le(x, K(5))})
		return m, &Certificate{Model: m.Hash(), Invariant: Invariant{All: []Constraint{Le(x, K(x0))}},
			Termination: &Termination{Target: []string{"done"}, Level: []int{-1}},
			Obligations: map[string]Multipliers{"init/0/0": ys("1", "0"), "step/0/0": ys("1", "0"),
				"lock/a/0": {Y: []string{"1", "1"}, Vacuous: true}}}
	}
	m, c := lock(5)
	mustAccept(t, "deadlock freedom with x ≤ 5 and guard x ≤ 5", m, c)
	m, c = lock(6)
	mustReject(t, "deadlock freedom although x = 6 is stuck at a (guard x ≤ 5)", m, c)
}

// Within: f + 1 ≤ bound at every initial state (s36) and f ≥ 0 before every transition into the target (s29).
func TestCheckerWithinRules(t *testing.T) {
	// one transition a → done: every execution takes one event, so "within 0 events" is false
	m := oneVar("one step", 0, "done", nil, nil)
	zero := K(0)
	within := func(k string, obs map[string]Multipliers) *Certificate {
		return &Certificate{Model: m.Hash(), Obligations: obs, Termination: &Termination{Target: []string{"done"},
			Levels: []map[string]RatExpr{{"a": {K: k}}}, Level: []int{0}, Within: &zero}}
	}
	// f = 0: f ≥ 0 before the step holds, f + 1 ≤ 0 initially does not
	mustReject(t, "within 0 events with f = 0 (initial bound missing)", m,
		within("0", map[string]Multipliers{"within/into/0": ys()}))
	// f = −1: f + 1 ≤ 0 initially holds, f ≥ 0 before the step into the target does not
	mustReject(t, "within 0 events with f = −1 (f ≥ 0 before entering the target missing)", m,
		within("-1", map[string]Multipliers{"within/init/0": ys("0", "0")}))
	// f = 0 with both obligations: f + 1 ≤ 0 is false (f ≤ 0 alone would let one event through a bound of 0)
	mustReject(t, "within 0 events with f = 0 (f + 1 ≤ bound, not f ≤ bound)", m,
		within("0", map[string]Multipliers{"within/into/0": ys(), "within/init/0": ys("0", "0")}))
	one := K(1)
	ok := within("0", map[string]Multipliers{"within/into/0": ys(), "within/init/0": ys("0", "0")})
	ok.Termination.Within = &one
	mustAccept(t, "within 1 event with f = 0", m, ok)
}

// The checker parses rationals strictly (no base prefix, no exponent, bounded length): "010" is not ten read as
// eight, and "1e999999999" is not computed.
func TestCheckerRationalSyntax(t *testing.T) {
	for _, s := range []string{"0", "-3", "7/2", "-7/2", "12345678901234567890/3"} {
		if _, err := parseRat(s); err != nil {
			t.Errorf("%q rejected: %v", s, err)
		}
	}
	for _, s := range []string{"", "-", "010", "0x10", "0b1", "0o7", "1e3", "1e999999999", "1.5", "+1", "1/0", "1/-2",
		"1/02", " 1", "1 ", "1/", "/2", "--1", string(make([]byte, maxRatLen+1))} {
		if _, err := parseRat(s); err == nil {
			t.Errorf("%q accepted", s)
		}
	}
	// in a certificate: the multiplier "01" (octal 1 to big.Rat) is refused, its plain spelling accepted
	x := V("x")
	m := oneVar("one", 1, "a", nil, nil)
	c := &Certificate{Model: m.Hash(), Invariant: Invariant{All: []Constraint{Ge(x, K(1))}},
		Obligations: map[string]Multipliers{"init/0/0": ys("0", "1"), "step/0/0": ys("01")}}
	mustReject(t, "a multiplier spelt 01", m, c)
	c.Obligations["step/0/0"] = ys("1")
	mustAccept(t, "the multiplier 1", m, c)
}
