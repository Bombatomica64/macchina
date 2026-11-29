package symbolic

import (
	"encoding/json"
	"fmt"
	"maps"
	"math/big"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/internal/longtest"
)

func provenRetry(t *testing.T) (*Model, *Certificate, *Certificate) {
	t.Helper()
	m := retryModel(false)
	rep, err := Check(m, Options{})
	if err != nil || rep.Certificate == nil {
		t.Fatalf("%v %v", err, rep)
	}
	trep, err := Terminates(m, nil, Options{})
	if err != nil || trep.Certificate == nil {
		t.Fatalf("%v %v", err, trep)
	}
	return m, rep.Certificate, trep.Certificate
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

// Every way of breaking a certificate is rejected by the checker; the JSON round trip keeps it valid.
func TestCertificateTamperingIsRejected(t *testing.T) {
	m, safe, term := provenRetry(t)
	for _, c := range []*Certificate{safe, term} {
		if err := CheckCertificate(m, cloneCert(t, c)); err != nil {
			t.Fatalf("the JSON round trip broke the certificate: %v", err)
		}
	}
	first := func(c *Certificate, prefix string) string {
		for _, k := range slices.Sorted(maps.Keys(c.Obligations)) {
			if strings.HasPrefix(k, prefix) {
				return k
			}
		}
		t.Fatalf("no obligation %s*", prefix)
		return ""
	}
	cases := map[string]func() (*Model, *Certificate){
		"a multiplier changed": func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			k := first(c, "step/")
			o := c.Obligations[k]
			for i := range o.Y {
				if o.Y[i] != "0" {
					o.Y[i] = "1/7"
					break
				}
			}
			c.Obligations[k] = o
			return m, c
		},
		"a negative multiplier": func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			k := first(c, "prop/")
			o := c.Obligations[k]
			o.Y = slices.Clone(o.Y)
			o.Y[0] = "-1"
			c.Obligations[k] = o
			return m, c
		},
		"an obligation missing": func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			delete(c.Obligations, first(c, "init/"))
			return m, c
		},
		"a property claimed and not proven": func() (*Model, *Certificate) {
			m2 := retryModel(false)
			m2.Properties = append(m2.Properties, Property{Name: "never retries", Must: []Constraint{Le(V("attempt"), K(1))}})
			c := cloneCert(t, safe)
			c.Model = m2.Hash()
			c.Properties = append(c.Properties, "never retries")
			return m2, c
		},
		"the invariant weakened": func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			for l, cs := range c.Invariant.At {
				if len(cs) > 0 {
					c.Invariant.At[l] = cs[1:]
					break
				}
			}
			return m, c
		},
		"another model": func() (*Model, *Certificate) {
			return retryModel(true), cloneCert(t, safe)
		},
		"another model, its hash forged": func() (*Model, *Certificate) {
			m2 := retryModel(false)
			m2.Transitions[6].Update = map[string]Expr{"attempt": V("attempt").Plus(2), "left": V("left").Plus(-1)}
			c := cloneCert(t, safe)
			c.Model = m2.Hash()
			return m2, c
		},
		"a vacuous claim that is not": func() (*Model, *Certificate) {
			c := cloneCert(t, safe)
			k := first(c, "step/")
			o := c.Obligations[k]
			o.Vacuous = true
			c.Obligations[k] = o
			return m, c
		},
		"a ranking coefficient changed": func() (*Model, *Certificate) {
			c := cloneCert(t, term)
			for l, f := range c.Termination.Levels[0] {
				f.K = "-5"
				c.Termination.Levels[0][l] = f
				break
			}
			return m, c
		},
		"a transition left unranked": func() (*Model, *Certificate) {
			c := cloneCert(t, term)
			for i, l := range c.Termination.Level {
				if l >= 0 {
					c.Termination.Level[i] = -1
					break
				}
			}
			return m, c
		},
		"a deadlock case missing": func() (*Model, *Certificate) {
			c := cloneCert(t, term)
			delete(c.Obligations, first(c, "lock/"))
			return m, c
		},
	}
	for name, mk := range cases {
		mm, c := mk()
		if err := CheckCertificate(mm, c); err == nil {
			t.Errorf("%s: accepted", name)
		} else {
			t.Logf("%s: %v", name, err)
		}
	}
}

// A given invariant that is false is never validated, and true properties are then Unknown, never Disproven.
func TestFalseInvariantsNeverProve(t *testing.T) {
	m := retryModel(false)
	for _, inv := range []Invariant{
		{All: []Constraint{Le(V("attempt"), V("A").Plus(-1))}}, // false after the last retry
		{All: []Constraint{Ge(V("left"), V("L"))}},             // false after one event
		{At: map[string][]Constraint{"done": {False()}}},       // done is reachable
	} {
		rep, err := Check(m, Options{Invariant: &inv})
		if err != nil {
			t.Fatal(err)
		}
		for _, v := range rep.Verdicts {
			if v.Status != Unknown {
				t.Errorf("%v: %s is %s", inv, v.Claim, v.Status)
			}
		}
		if rep.Certificate != nil {
			t.Errorf("%v: a certificate", inv)
		}
	}
}

// Planted mistakes in the model are disproven, each with a counterexample replayed through the reducer.
func TestPlantedMistakesAreDisproven(t *testing.T) {
	type mutant struct {
		name  string
		plant func(*Model)
		claim string
		check func(*Model) (*Report, error)
	}
	check := func(m *Model) (*Report, error) { return Check(m, Options{}) }
	for _, mu := range []mutant{
		{"a retry without counting the attempts", func(m *Model) {
			m.Transitions[3].Guard = []Constraint{Ge(V("left"), K(2))} // err → backoff whatever the attempts
			m.Transitions = slices.Delete(m.Transitions, 5, 6)         // and never fails on them
		}, ClaimProperty("attempts"), check},
		{"two transitions on one event at once", func(m *Model) {
			m.Transitions[5].Guard = []Constraint{Ge(V("attempt"), V("A").Plus(-1))} // overlaps the retry
		}, ClaimDeterministic, check},
		{"a backoff timer that spends nothing", func(m *Model) {
			m.Transitions[6].Update = map[string]Expr{"attempt": V("attempt").Plus(1)}
		}, ClaimWithin(V("L")), func(m *Model) (*Report, error) { return Within(m, m.Terminal, V("L"), Options{}) }},
		{"a budget that can go negative", func(m *Model) {
			m.Transitions[2].Guard = nil
			m.Transitions[2].Update = map[string]Expr{"left": V("left").Plus(-2)}
		}, ClaimProperty("budget never negative"), check},
	} {
		m := retryModel(false)
		mu.plant(m)
		rep, err := mu.check(m)
		if err != nil {
			t.Fatalf("%s: %v", mu.name, err)
		}
		v, ok := rep.Verdict(mu.claim)
		if !ok || v.Status != Disproven || v.Counterexample == nil {
			t.Errorf("%s: %s is %s (%s)", mu.name, mu.claim, v.Status, v.Reason)
			continue
		}
		t.Logf("%s: on %v, %d steps", mu.name, v.Counterexample.Params, len(v.Counterexample.Trace.Steps))
	}
}

// Rounding: 2x ≤ 1 implies x ≤ 0 over the integers, not over the rationals.
func TestChvatalGomoryRounding(t *testing.T) {
	sp := space{names: []string{"x"}, index: map[string]int{"x": 0}}
	p := &prover{lp: Simplex{}}
	mu, _, err := p.implies(sp.rows(Le(V("x").Times(2), K(1))), sp.rows(Le(V("x"), K(0)))[0])
	if err != nil || mu == nil || !mu.Rounded {
		t.Fatalf("%v %+v", err, mu)
	}
	k := &ck{names: sp.names, idx: sp.index}
	if err := check(k.rowsOf([]Constraint{Le(V("x").Times(2), K(1))}), k.rowsOf([]Constraint{Le(V("x"), K(0))})[0], *mu, true); err != nil {
		t.Fatal(err)
	}
	// and the checker refuses rounding for a goal that is not integral
	half := ckRow{a: []*big.Rat{big.NewRat(1, 2)}, b: new(big.Rat)}
	if check(k.rowsOf([]Constraint{Le(V("x"), K(1))}), half, Multipliers{Y: []string{"1/2"}, Rounded: true}, true) == nil {
		t.Fatal("rounding a fractional goal accepted")
	}
}

// Karr's analysis finds the conservation laws with no candidates at all.
func TestKarrFindsTheConservationLaws(t *testing.T) {
	b := batcher()
	sp := b.space()
	hull := b.karr(sp)
	var eqs []string
	for _, c := range hull["run"].equalities(sp) {
		eqs = append(eqs, c.String())
	}
	t.Log(eqs)
	rep, err := Check(b, Options{NoAutoCandidates: true, Instances: []map[string]int64{}})
	if err != nil {
		t.Fatal(err)
	}
	v, _ := rep.Verdict(ClaimProperty("every product taken is accounted for"))
	if v.Status != Proven {
		t.Fatalf("conservation: %s %s", v.Status, v.Reason)
	}
	if !slices.ContainsFunc(eqs, func(s string) bool { return strings.Contains(s, "room") && strings.Contains(s, "spent") }) {
		t.Fatalf("room + spent = Cap not found: %v", eqs)
	}
}

func TestOverflowPanicsInsteadOfWrapping(t *testing.T) {
	m := &Model{Name: "doubling", Vars: []string{"x"}, Locations: []string{"l"},
		Init:        []Init{{Loc: "l", Set: map[string]Expr{"x": K(1 << 62)}}},
		Transitions: []Transition{{Event: "double", From: "l", To: "l", Update: map[string]Expr{"x": V("x").Times(2)}}}}
	defer func() {
		if r := recover(); r != ErrOverflow {
			t.Fatalf("recovered %v", r)
		}
	}()
	m.Machine()(State{Loc: "l", Z: []int64{1 << 62}}, "double")
}

// randModel is a random small model: a few locations, parameters, variables and transitions with small guards and
// updates, a property or two.
func randModel(r *rand.Rand, id int) *Model {
	nl, np, nv := 1+r.IntN(3), 1+r.IntN(2), 1+r.IntN(3)
	m := &Model{Name: fmt.Sprintf("random %d", id)}
	for i := range nl {
		m.Locations = append(m.Locations, fmt.Sprintf("l%d", i))
	}
	for i := range np {
		m.Params = append(m.Params, fmt.Sprintf("p%d", i))
		m.Assume = append(m.Assume, Ge(V(m.Params[i]), K(0)))
	}
	for i := range nv {
		m.Vars = append(m.Vars, fmt.Sprintf("x%d", i))
	}
	names := append(slices.Clone(m.Params), m.Vars...)
	term := func(onlyParams bool) Expr {
		e := K(int64(r.IntN(3)))
		pool := names
		if onlyParams {
			pool = m.Params
		}
		for range r.IntN(2) + 1 {
			e = e.Add(V(pool[r.IntN(len(pool))]).Times(int64(r.IntN(3) - 1)))
		}
		return e
	}
	set := map[string]Expr{}
	for _, v := range m.Vars {
		set[v] = term(true)
	}
	m.Init = []Init{{Loc: "l0", Set: set}}
	for range 2 + r.IntN(5) {
		t := Transition{Event: fmt.Sprintf("e%d", r.IntN(4)), From: m.Locations[r.IntN(nl)], To: m.Locations[r.IntN(nl)], Update: map[string]Expr{}}
		for range r.IntN(3) {
			t.Guard = append(t.Guard, Le(term(false), term(false)))
		}
		for range 1 + r.IntN(2) {
			v := m.Vars[r.IntN(nv)]
			t.Update[v] = V(v).Plus(int64(r.IntN(5) - 2))
			if r.IntN(4) == 0 {
				t.Update[v] = term(false)
			}
		}
		m.Transitions = append(m.Transitions, t)
	}
	for i := range 1 + r.IntN(2) {
		m.Properties = append(m.Properties, Property{Name: fmt.Sprintf("q%d", i), Must: []Constraint{Le(term(false), term(false))}})
	}
	if r.IntN(2) == 0 {
		m.Quiescent = []string{m.Locations[nl-1]}
	}
	return m
}

// Differential soundness on random models: whatever is Proven for all parameters, macchina's exhaustive exploration
// of concrete instances never contradicts; every Disproven came with a replayed counterexample (checked inside).
func TestRandomModelsSoundness(t *testing.T) {
	r := rand.New(rand.NewPCG(7, 8))
	stats := map[string]int{}
	insts := func(m *Model) []map[string]int64 {
		var out []map[string]int64
		for a := int64(0); a <= 3; a++ {
			for b := int64(0); b <= 3; b++ {
				p := map[string]int64{}
				for i, n := range m.Params {
					p[n] = []int64{a, b}[i]
				}
				out = append(out, p)
			}
		}
		return out
	}
	// 80 models in the long suite (MACCHINA_LONG=1), the first 30 by default
	for id := range longtest.Size(30, 80) {
		m := randModel(r, id)
		if m.Validate() != nil {
			continue
		}
		opt := Options{Instances: insts(m), MaxStates: 2000}
		rep, err := func() (rep *Report, err error) {
			defer func() {
				if x := recover(); x != nil {
					err = fmt.Errorf("panic: %v", x)
				}
			}()
			return Check(m, opt)
		}()
		if err != nil {
			t.Fatalf("%s: %v\nmodel %s", m.Name, err, mustJSON(m))
		}
		for _, v := range rep.Verdicts {
			stats[v.Claim[:min(8, len(v.Claim))]+" "+v.Status.String()]++
		}
		det, _ := rep.Verdict(ClaimDeterministic)
		for _, params := range opt.Instances {
			spec, err := m.Spec(params)
			if err != nil {
				continue
			}
			if det.Status != Proven {
				continue // the reducer may panic on two enabled transitions
			}
			xrep := macchina.Explore(spec, macchina.Options{MaxStates: 2000, Walks: -1, SkipLiveness: true, AllowUnanswered: true})
			for _, v := range rep.Verdicts {
				if v.Status != Proven || !strings.HasPrefix(v.Claim, "property: ") {
					continue
				}
				if x, bad := xrep.Violation("invariant:" + strings.TrimPrefix(v.Claim, "property: ")); bad {
					t.Fatalf("%s: %s proven, broken on %v:\n%s\nmodel %s", m.Name, v.Claim, params, x, mustJSON(m))
				}
			}
		}
		if det.Status != Proven {
			continue
		}
		trep, err := Terminates(m, nil, opt)
		if err != nil {
			continue
		}
		all, _ := trep.Verdict(ClaimTerminates)
		stats["terminates "+all.Status.String()]++
		if all.Status != Proven {
			continue
		}
		target := m.DefaultTarget()
		for _, params := range opt.Instances {
			spec, err := m.Spec(params)
			if err != nil {
				continue
			}
			spec.Terminal = func(s State) bool { return slices.Contains(target, s.Loc) }
			spec.Quiescent = nil
			spec.Invariants = nil
			xrep := macchina.Explore(spec, macchina.Options{MaxStates: 2000, Walks: -1, SkipLiveness: true, AllowUnanswered: true, Budget: 1 << 20})
			if v, bad := xrep.Violation(macchina.CheckBudget); bad && v.Trace.LoopFrom >= 0 {
				t.Fatalf("%s: termination proven, a cycle on %v:\n%s", m.Name, params, v)
			}
			if v, bad := xrep.Violation(macchina.CheckDeadlock); bad {
				t.Fatalf("%s: termination proven, stuck on %v:\n%s", m.Name, params, v)
			}
		}
	}
	t.Log(stats)
	if stats["property proven"] == 0 || stats["property disproven"] == 0 || stats["terminates proven"] == 0 {
		t.Fatalf("the random models should exercise every outcome: %v", stats)
	}
}

func mustJSON(v any) string { b, _ := json.Marshal(v); return string(b) }
