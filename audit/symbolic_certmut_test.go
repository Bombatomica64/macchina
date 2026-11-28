package audit

import (
	"encoding/json"
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
	. "github.com/Bombatomica64/macchina/symbolic"
)

// retryModel is symbolic/retry_test.go's model (a fetch retried with a budget), copied: the audit uses the
// package's external API only.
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
	alive := Ge(left, K(2))
	exhausted := Le(left, K(1))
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
	for _, at := range []string{"idle", "requesting"} {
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

func cloneCert(t *testing.T, c *Certificate) *Certificate {
	t.Helper()
	b, err := json.Marshal(c)
	if err != nil {
		t.Fatal(err)
	}
	var d Certificate
	if err := json.Unmarshal(b, &d); err != nil {
		t.Fatal(err)
	}
	return &d
}

func cloneModel(t *testing.T, m *Model) *Model {
	t.Helper()
	b, err := json.Marshal(m)
	if err != nil {
		t.Fatal(err)
	}
	var d Model
	if err := json.Unmarshal(b, &d); err != nil {
		t.Fatal(err)
	}
	return &d
}

func provenCerts(t *testing.T) (m *Model, safe, term, within *Certificate) {
	t.Helper()
	m = retryModel(false)
	get := func(r *Report, err error) *Certificate {
		if err != nil || r.Certificate == nil {
			t.Fatalf("%v %v", err, r)
		}
		return r.Certificate
	}
	safe = get(Check(m, Options{}))
	term = get(Terminates(m, nil, Options{}))
	within = get(Within(m, m.Terminal, V("L"), Options{}))
	return
}

// TestSymbolicObligationMutations: every obligation of every certificate (properties, termination, Within) is
// corrupted one way at a time: deleted, a nonzero multiplier moved by 1/7, negated, one multiplier dropped, one
// extra, the vacuous flag flipped. All must be rejected. Rounded flips are only logged (switching rounding ON is
// sound over the integers; switching it OFF may make a valid proof fail).
func TestSymbolicObligationMutations(t *testing.T) {
	m, safe, term, within := provenCerts(t)
	total, rejected := 0, 0
	for _, cc := range []struct {
		name string
		c    *Certificate
	}{{"safety", safe}, {"termination", term}, {"within", within}} {
		if err := CheckCertificate(m, cloneCert(t, cc.c)); err != nil {
			t.Fatalf("%s: round trip: %v", cc.name, err)
		}
		for _, key := range slices.Sorted(maps.Keys(cc.c.Obligations)) {
			mu := map[string]func(o *Multipliers) bool{
				"multiplier+1/7": func(o *Multipliers) bool {
					for i, y := range o.Y {
						if y != "0" {
							o.Y[i] = addStr(y, "1/7")
							return true
						}
					}
					return false
				},
				"multiplier negated": func(o *Multipliers) bool {
					for i, y := range o.Y {
						if y != "0" {
							o.Y[i] = "-" + y
							return true
						}
					}
					return false
				},
				"a zero multiplier made 1": func(o *Multipliers) bool {
					for i, y := range o.Y {
						if y == "0" {
							o.Y[i] = "1"
							return true
						}
					}
					return false
				},
				"one multiplier dropped": func(o *Multipliers) bool { o.Y = o.Y[:len(o.Y)-1]; return len(o.Y) >= 0 },
				"one extra multiplier":   func(o *Multipliers) bool { o.Y = append(o.Y, "0"); return true },
				// a goal of 0 <= -1 (det/, dead/, lock/) is proved the same way with or without the flag
				"vacuous flipped": func(o *Multipliers) bool {
					o.Vacuous = !o.Vacuous
					return !strings.HasPrefix(key, "det/") && !strings.HasPrefix(key, "dead/") && !strings.HasPrefix(key, "lock/")
				},
				"not a rational":   func(o *Multipliers) bool { o.Y[0] = "one"; return len(o.Y) > 0 },
				"division by zero": func(o *Multipliers) bool { o.Y[0] = "1/0"; return len(o.Y) > 0 },
			}
			for mname, f := range mu {
				c := cloneCert(t, cc.c)
				o := c.Obligations[key]
				o.Y = slices.Clone(o.Y)
				if len(o.Y) == 0 && (mname == "one multiplier dropped" || mname == "not a rational" || mname == "division by zero") {
					continue
				}
				if !f(&o) {
					continue
				}
				c.Obligations[key] = o
				total++
				if err := CheckCertificate(m, c); err != nil {
					rejected++
				} else {
					t.Errorf("%s: %s: %s: accepted", cc.name, key, mname)
				}
			}
			c := cloneCert(t, cc.c)
			delete(c.Obligations, key)
			total++
			if err := CheckCertificate(m, c); err != nil {
				rejected++
			} else {
				t.Errorf("%s: %s deleted: accepted", cc.name, key)
			}
			c = cloneCert(t, cc.c)
			o := c.Obligations[key]
			o.Rounded = !o.Rounded
			c.Obligations[key] = o
			if err := CheckCertificate(m, c); err != nil && !o.Rounded {
				t.Logf("%s: %s needs its rounding: %v", cc.name, key, err)
			}
		}
	}
	t.Logf("%d obligation mutants, %d rejected", total, rejected)
}

func addStr(a, b string) string { return ratS(a).Add(ratS(a), ratS(b)).RatString() }

// TestSymbolicClaimMutations: certificates re-targeted to claims that are FALSE (checked by exploration where
// cheap) must be rejected.
func TestSymbolicClaimMutations(t *testing.T) {
	m, safe, term, within := provenCerts(t)
	type mut struct {
		name string
		f    func() (*Model, *Certificate)
	}
	rehash := func(mm *Model, c *Certificate) (*Model, *Certificate) { c.Model = mm.Hash(); return mm, c }
	muts := []mut{
		{"a false property claimed (attempt <= 0)", func() (*Model, *Certificate) {
			mm := cloneModel(t, m)
			mm.Properties = append(mm.Properties, Property{Name: "never tries", Must: []Constraint{Le(V("attempt"), K(0))}})
			c := cloneCert(t, safe)
			c.Properties = append(c.Properties, "never tries")
			return rehash(mm, c)
		}},
		{"a property claimed that the model lacks", func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			c.Properties = append(c.Properties, "no such property")
			return m, c
		}},
		{"the invariant strengthened by a false row (left <= -1)", func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			c.Invariant.All = append(c.Invariant.All, Le(V("left"), K(-1)))
			return m, c
		}},
		{"the invariant strengthened at one location (attempt <= 0 at backoff)", func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			if c.Invariant.At == nil {
				c.Invariant.At = map[string][]Constraint{}
			}
			c.Invariant.At["backoff"] = append([]Constraint{Le(V("attempt"), K(0))}, c.Invariant.At["backoff"]...)
			return m, c
		}},
		{"the invariant names an unknown variable", func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			c.Invariant.All = append(c.Invariant.All, Le(V("ghost"), K(0)))
			return m, c
		}},
		{"the invariant names an unknown location", func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			if c.Invariant.At == nil {
				c.Invariant.At = map[string][]Constraint{}
			}
			c.Invariant.At["nowhere"] = []Constraint{Le(V("left"), K(-1))}
			return m, c
		}},
		{"determinism claimed after adding an overlapping transition", func() (*Model, *Certificate) {
			mm := cloneModel(t, m)
			mm.Transitions = append(mm.Transitions, Transition{Event: "ok", From: "requesting", To: "failed"})
			c := cloneCert(t, safe)
			c.Deterministic = true
			return rehash(mm, c)
		}},
		{"termination claimed for the free-timer model (a timer storm runs forever)", func() (*Model, *Certificate) {
			return rehash(retryModel(true), cloneCert(t, term))
		}},
		{"termination target loses 'failed' (runs get stuck there)", func() (*Model, *Certificate) {
			c := cloneCert(t, term)
			c.Termination.Target = slices.DeleteFunc(slices.Clone(c.Termination.Target), func(s string) bool { return s == "failed" })
			return m, c
		}},
		{"termination target empty", func() (*Model, *Certificate) {
			c := cloneCert(t, term)
			c.Termination.Target = nil
			return m, c
		}},
		{"within bound lowered to L-1 (disproven by exploration)", func() (*Model, *Certificate) {
			c := cloneCert(t, within)
			w := V("L").Plus(-1)
			c.Termination.Within = &w
			return m, c
		}},
		{"within bound lowered to L-1, multipliers kept, ranking constant lowered too", func() (*Model, *Certificate) {
			c := cloneCert(t, within)
			w := V("L").Plus(-1)
			c.Termination.Within = &w
			for l, f := range c.Termination.Levels[0] {
				f.K = addStr(orZero(f.K), "-1")
				c.Termination.Levels[0][l] = f
			}
			return m, c
		}},
		{"ranking halved (decrease 1/2 per step)", func() (*Model, *Certificate) {
			c := cloneCert(t, term)
			for j := range c.Termination.Levels {
				for l, f := range c.Termination.Levels[j] {
					for v, s := range f.C {
						f.C[v] = ratS(s).Quo(ratS(s), ratS("2")).RatString()
					}
					f.K = ratS(orZero(f.K)).Quo(ratS(orZero(f.K)), ratS("2")).RatString()
					c.Termination.Levels[j][l] = f
				}
			}
			return m, c
		}},
		{"a level index out of range", func() (*Model, *Certificate) {
			c := cloneCert(t, term)
			for i, l := range c.Termination.Level {
				if l >= 0 {
					c.Termination.Level[i] = len(c.Termination.Levels)
					break
				}
			}
			return m, c
		}},
		{"level list one short", func() (*Model, *Certificate) {
			c := cloneCert(t, term)
			c.Termination.Level = c.Termination.Level[:len(c.Termination.Level)-1]
			return m, c
		}},
		{"within with two levels", func() (*Model, *Certificate) {
			c := cloneCert(t, within)
			c.Termination.Levels = append(c.Termination.Levels, c.Termination.Levels[0])
			return m, c
		}},
		{"ranking names an unknown variable", func() (*Model, *Certificate) {
			c := cloneCert(t, term)
			for l, f := range c.Termination.Levels[0] {
				if f.C == nil {
					f.C = map[string]string{}
				}
				f.C["ghost"] = "1"
				c.Termination.Levels[0][l] = f
				break
			}
			return m, c
		}},
		{"the model renamed (hash differs)", func() (*Model, *Certificate) {
			mm := cloneModel(t, m)
			mm.Name = "other"
			return mm, cloneCert(t, safe)
		}},
		{"the hash blanked", func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			c.Model = ""
			return m, c
		}},
		{"an update changed, hash forged (attempt += 2 on timer)", func() (*Model, *Certificate) {
			mm := cloneModel(t, m)
			mm.Transitions[6].Update = map[string]Expr{"attempt": V("attempt").Plus(2), "left": V("left").Plus(-1)}
			return rehash(mm, cloneCert(t, safe))
		}},
		{"a guard dropped, hash forged (err->backoff without attempt < A)", func() (*Model, *Certificate) {
			mm := cloneModel(t, m)
			mm.Transitions[3].Guard = mm.Transitions[3].Guard[1:]
			return rehash(mm, cloneCert(t, safe))
		}},
		{"Assume weakened, hash forged (A >= 0)", func() (*Model, *Certificate) {
			mm := cloneModel(t, m)
			mm.Assume[0] = Ge(V("A"), K(0))
			return rehash(mm, cloneCert(t, safe))
		}},
		{"an initial state added, hash forged (attempt = A + 1)", func() (*Model, *Certificate) {
			mm := cloneModel(t, m)
			mm.Init = append(mm.Init, Init{Loc: "idle", Set: map[string]Expr{"attempt": V("A").Plus(1), "left": V("L")}})
			return rehash(mm, cloneCert(t, safe))
		}},
	}
	for _, mu := range muts {
		mm, c := mu.f()
		if err := CheckCertificate(mm, c); err == nil {
			t.Errorf("%s: accepted", mu.name)
		}
	}
}

func orZero(s string) string {
	if s == "" {
		return "0"
	}
	return s
}

// tinyModel is x at one location a, x initially x0, one transition per guard list from a to `to`.
func tinyModel(name string, x0 int64, to string, props []Property, guards ...[]Constraint) *Model {
	m := &Model{Name: name, Vars: []string{"x"}, Locations: []string{"a", "done"},
		Init: []Init{{Loc: "a", Set: map[string]Expr{"x": K(x0)}}}, Terminal: []string{"done"}, Properties: props}
	for _, g := range guards {
		m.Transitions = append(m.Transitions, Transition{Event: "e", From: "a", To: to, Guard: g})
	}
	return m
}

func ys(s ...string) Multipliers { return Multipliers{Y: s} }

// TestSymbolicHandCertificatesIsolateEachRule: hand-written certificates on one-variable models, each probing one
// rule of the checker (Chvátal–Gomory rounding with negative bounds, the vacuous bound, integer negation of guards
// in the deadlock cases). Valid ones must pass, false claims must fail.
func TestSymbolicHandCertificatesIsolateEachRule(t *testing.T) {
	x := V("x")
	// (1) rounding: x = -1 always; invariant 2x <= -1, -2x <= 3; property x <= -1 needs floor(-1/2) = -1.
	cg := func(bound int64) (*Model, *Certificate) {
		m := tinyModel("cg", -1, "a", []Property{{Name: "p", Must: []Constraint{Le(x, K(bound))}}}, nil)
		c := &Certificate{Model: m.Hash(), Invariant: Invariant{All: []Constraint{Le(x.Times(2), K(-1)), Le(x.Times(-2), K(3))}},
			Properties: []string{"p"}, Obligations: map[string]Multipliers{
				// init: x - (-1) <= 0 i.e. x <= -1, and -x <= 1
				"init/0/0": ys("2", "0"), "init/0/1": ys("0", "2"),
				"step/0/0": ys("1", "0"), "step/0/1": ys("0", "1"),
				"prop/p/a/0":    {Y: []string{"1/2", "0"}, Rounded: true},
				"prop/p/done/0": {Y: []string{"1/2", "0"}, Rounded: true},
			}}
		return m, c
	}
	m, c := cg(-1)
	if err := CheckCertificate(m, c); err != nil {
		t.Errorf("CG: x <= -1 from 2x <= -1 (floor(-1/2) = -1) rejected: %v", err)
	}
	c.Obligations["prop/p/a/0"] = ys("1/2", "0")
	if err := CheckCertificate(m, c); err == nil {
		t.Errorf("CG: x <= -1 without rounding accepted (bound -1/2)")
	}
	m, c = cg(-2)
	if err := CheckCertificate(m, c); err == nil {
		t.Errorf("CG: false property x <= -2 accepted")
	}
	// rounding with a non-integral goal: claim 2x <= -1 ... as x <= -1/2 is impossible to state (integral Expr);
	// so probe via a termination ranking below.

	// (2) vacuous: two transitions on e with guards x <= 0 and x >= 0 overlap at x = 0: determinism is false.
	det := func(lo int64) (*Model, *Certificate) {
		m := tinyModel("det", 0, "a", nil, []Constraint{Le(x, K(0))}, []Constraint{Ge(x, K(lo))})
		return m, &Certificate{Model: m.Hash(), Deterministic: true, Obligations: map[string]Multipliers{
			"det/0/1": {Y: []string{"1", "1"}, Vacuous: true}}}
	}
	m, c = det(0)
	if err := CheckCertificate(m, c); err == nil {
		t.Errorf("vacuous with combined bound 0 accepted: determinism of overlapping guards x<=0, x>=0")
	}
	m, c = det(1)
	if err := CheckCertificate(m, c); err != nil {
		t.Errorf("vacuous with bound -1 rejected (guards x<=0, x>=1 are disjoint): %v", err)
	}
	// (3) deadlock: at a the only transition goes to done with guard x <= 5. x0 = 5: never stuck. x0 = 6: stuck.
	lock := func(x0 int64) (*Model, *Certificate) {
		m := tinyModel("lock", x0, "done", nil, []Constraint{Le(x, K(5))})
		inv := []Constraint{Le(x, K(x0))}
		return m, &Certificate{Model: m.Hash(), Invariant: Invariant{All: inv},
			Termination: &Termination{Target: []string{"done"}, Level: []int{-1}},
			Obligations: map[string]Multipliers{
				"init/0/0": ys("1", "0"),
				"step/0/0": ys("1", "0"),
				"lock/a/0": {Y: []string{"1", "1"}, Vacuous: true},
			}}
	}
	m, c = lock(5)
	if err := CheckCertificate(m, c); err != nil {
		t.Errorf("deadlock freedom with x <= 5 and guard x <= 5 rejected: %v", err)
	}
	m, c = lock(6)
	if err := CheckCertificate(m, c); err == nil {
		t.Errorf("termination accepted although x = 6 is stuck at a (guard x <= 5)")
	}
	// (4) a ranking with a non-integral goal marked Rounded: countdown x from N to 0.
	cd := &Model{Name: "countdown", Params: []string{"N"}, Vars: []string{"x"}, Assume: []Constraint{Ge(V("N"), K(0))},
		Locations: []string{"run", "done"}, Init: []Init{{Loc: "run", Set: map[string]Expr{"x": V("N")}}},
		Transitions: []Transition{
			{Event: "dec", From: "run", To: "run", Guard: []Constraint{Ge(x, K(1))}, Update: map[string]Expr{"x": x.Plus(-1)}},
			{Event: "fin", From: "run", To: "done", Guard: []Constraint{Le(x, K(0))}},
		}, Terminal: []string{"done"}}
	rep, err := Terminates(cd, nil, Options{})
	if err != nil || rep.Certificate == nil {
		t.Fatalf("countdown: %v %v", err, rep)
	}
	tc := rep.Certificate
	half := cloneCert(t, tc)
	for l, f := range half.Termination.Levels[0] {
		for v, s := range f.C {
			f.C[v] = ratS(s).Quo(ratS(s), ratS("2")).RatString()
		}
		f.K = ratS(orZero(f.K)).Quo(ratS(orZero(f.K)), ratS("2")).RatString()
		half.Termination.Levels[0][l] = f
	}
	for k, o := range half.Obligations {
		if strings.HasPrefix(k, "rank/") {
			o.Rounded = true
			ny := make([]string, len(o.Y))
			for i, y := range o.Y {
				ny[i] = ratS(y).Quo(ratS(y), ratS("2")).RatString()
			}
			o.Y = ny
			half.Obligations[k] = o
		}
	}
	if err := CheckCertificate(cd, half); err == nil {
		t.Errorf("a ranking x/2 (decrease 1/2) accepted with Rounded on a non-integral goal")
	}
}

// TestSymbolicCertificateTrustsAssume: Assume constrains only parameters (Validate enforces it) and is a premise of
// every obligation: a certificate proves the claims for parameter values satisfying Assume only, and nothing in
// the Certificate records the parameter values it was checked against beyond the model hash. Logged, no defect.
func TestSymbolicCertificateTrustsAssume(t *testing.T) {
	m := retryModel(false)
	m.Assume = append(m.Assume, Ge(V("attempt"), K(0)))
	if err := m.Validate(); err == nil {
		t.Errorf("Assume naming a state variable validated: it would be an unchecked premise of every step obligation")
	}
}

// TestSymbolicHandCertificatesFalseClaims: hand-written certificates for FALSE claims, each wrong in exactly one
// way the checker must catch (negative multiplier, zero decrease, a lexicographic component that increases, an
// invalid model). These are the tests whose absence let the source mutants s01, s25, s27, s34 survive.
func TestSymbolicHandCertificatesFalseClaims(t *testing.T) {
	x, y := V("x"), V("y")
	// (1) a negative multiplier: x starts at -1 and decreases; invariant x <= 0; property x >= 0 is FALSE.
	// From the premise x <= 0, the multiplier -1 "derives" -x <= 0.
	m := &Model{Name: "neg", Vars: []string{"x"}, Locations: []string{"a"},
		Init:        []Init{{Loc: "a", Set: map[string]Expr{"x": K(-1)}}},
		Transitions: []Transition{{Event: "e", From: "a", To: "a", Update: map[string]Expr{"x": x.Plus(-1)}}},
		Properties:  []Property{{Name: "p", Must: []Constraint{Ge(x, K(0))}}}}
	c := &Certificate{Model: m.Hash(), Invariant: Invariant{All: []Constraint{Le(x, K(0))}}, Properties: []string{"p"},
		Obligations: map[string]Multipliers{"init/0/0": ys("1", "0"), "step/0/0": ys("1"), "prop/p/a/0": ys("-1")}}
	if err := CheckCertificate(m, c); err == nil {
		t.Errorf("negative multiplier: the false property x >= 0 accepted")
	}
	// (2) zero decrease: a loop a -> a with guard x >= 0 and no update never ends; ranking f = x at level 0.
	loop := &Model{Name: "loop", Vars: []string{"x"}, Locations: []string{"a", "done"},
		Init: []Init{{Loc: "a", Set: map[string]Expr{"x": K(0)}}},
		Transitions: []Transition{{Event: "spin", From: "a", To: "a", Guard: []Constraint{Ge(x, K(0))}},
			{Event: "stop", From: "a", To: "done"}}, Terminal: []string{"done"}}
	c = &Certificate{Model: loop.Hash(), Obligations: map[string]Multipliers{
		"rank/0/0/dec": ys("0"), "rank/0/0/bnd": ys("1")},
		Termination: &Termination{Target: []string{"done"}, Levels: []map[string]RatExpr{{"a": {C: map[string]string{"x": "1"}, K: "0"}}},
			Level: []int{0, -1}}}
	if err := CheckCertificate(loop, c); err == nil {
		t.Errorf("zero decrease: termination of a spinning loop accepted")
	}
	// (3) lexicographic: t1 (x >= 1): x--, y++ at level 0 (f0 = x); t2 (y >= 1): y--, x++ at level 1 (f1 = y)
	// increases f0. The run t1 t2 t1 t2 ... from (1, 0) never ends.
	lex := &Model{Name: "lex", Vars: []string{"x", "y"}, Locations: []string{"a", "done"},
		Init: []Init{{Loc: "a", Set: map[string]Expr{"x": K(1), "y": K(0)}}},
		Transitions: []Transition{
			{Event: "t1", From: "a", To: "a", Guard: []Constraint{Ge(x, K(1))}, Update: map[string]Expr{"x": x.Plus(-1), "y": y.Plus(1)}},
			{Event: "t2", From: "a", To: "a", Guard: []Constraint{Ge(y, K(1))}, Update: map[string]Expr{"y": y.Plus(-1), "x": x.Plus(1)}},
			{Event: "stop", From: "a", To: "done"},
		}, Terminal: []string{"done"}}
	c = &Certificate{Model: lex.Hash(), Obligations: map[string]Multipliers{
		"rank/0/0/dec": ys("0"), "rank/0/0/bnd": ys("1"),
		"rank/0/1/dec": ys("0"), "rank/1/1/dec": ys("0"), "rank/1/1/bnd": ys("1")},
		Termination: &Termination{Target: []string{"done"}, Levels: []map[string]RatExpr{
			{"a": {C: map[string]string{"x": "1"}, K: "0"}}, {"a": {C: map[string]string{"y": "1"}, K: "0"}}},
			Level: []int{0, 1, -1}}}
	if err := CheckCertificate(lex, c); err == nil {
		t.Errorf("lexicographic: a level-1 transition increasing the level-0 component accepted (the run cycles)")
	}
	// (4) an invalid model: Assume names the state variable x (Validate forbids it) and makes x <= 0 hold
	// everywhere as an unchecked premise, while x grows.
	bad := &Model{Name: "assume-var", Vars: []string{"x"}, Assume: []Constraint{Le(x, K(0))}, Locations: []string{"a"},
		Init:        []Init{{Loc: "a", Set: map[string]Expr{"x": K(0)}}},
		Transitions: []Transition{{Event: "e", From: "a", To: "a", Update: map[string]Expr{"x": x.Plus(1)}}},
		Properties:  []Property{{Name: "p", Must: []Constraint{Le(x, K(0))}}}}
	c = &Certificate{Model: bad.Hash(), Properties: []string{"p"}, Obligations: map[string]Multipliers{"prop/p/a/0": ys("1")}}
	if err := CheckCertificate(bad, c); err == nil {
		t.Errorf("an invalid model (Assume on a state variable) accepted with a false property")
	}
}
