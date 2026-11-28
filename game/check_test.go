package game

import (
	"math/big"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina/lp"
)

// Negative tests for Check: each case breaks one condition (of the question, the arena, the solution's shape or
// the certificate) so a checker that loses that condition fails here (audit/mutants measures it).

func cloneSol(s *Solution) *Solution {
	c := *s
	c.Values = append([]*big.Rat(nil), s.Values...)
	c.MaxStrategy = append(Strategy(nil), s.MaxStrategy...)
	c.MinStrategy = append(Strategy(nil), s.MinStrategy...)
	c.Certificate.HLower = append([]*big.Rat(nil), s.Certificate.HLower...)
	c.Certificate.HUpper = append([]*big.Rat(nil), s.Certificate.HUpper...)
	c.Objective.Target = append([]int(nil), s.Objective.Target...)
	return &c
}

// choiceArena: Max at x (vertex 0) picks a (loop weight 0, priority 1) or b (loop weight 1, priority 2); Min at y
// (vertex 1) picks a or b. Edges: 0 x->a, 1 x->b, 2 a->a, 3 b->b, 4 y->a, 5 y->b.
func choiceArena() *Arena {
	a := New()
	x, y, va, vb := a.AddVertex(Max, "x"), a.AddVertex(Min, "y"), a.AddVertex(Max, "a"), a.AddVertex(Max, "b")
	a.AddEdge(x, va, nil, "")
	a.AddEdge(x, vb, nil, "")
	a.AddEdge(va, va, lp.R("0"), "")
	a.AddEdge(vb, vb, lp.R("1"), "")
	a.AddEdge(y, va, nil, "")
	a.AddEdge(y, vb, nil, "")
	a.SetPriority(va, 1)
	a.SetPriority(vb, 2)
	return a
}

func mustSolve(t *testing.T, a *Arena, obj Objective, opt Options) *Solution {
	t.Helper()
	s, err := Solve(a, obj, opt)
	if err != nil {
		t.Fatalf("%s: %v", obj, err)
	}
	if err := Check(a, obj, opt.Chance, s); err != nil {
		t.Fatalf("%s: own certificate: %v", obj, err)
	}
	return s
}

func TestCheckRejectsWrongQuestion(t *testing.T) {
	a := choiceArena()
	disc := Objective{Kind: Discounted, Lambda: lp.R("1/2")}
	ds := mustSolve(t, a, disc, Options{})
	for name, obj := range map[string]Objective{
		"lambda 1":            {Kind: Discounted, Lambda: lp.R("1")},
		"lambda 0":            {Kind: Discounted, Lambda: lp.R("0")},
		"lambda 2":            {Kind: Discounted, Lambda: lp.R("2")},
		"lambda nil":          {Kind: Discounted},
		"other lambda":        {Kind: Discounted, Lambda: lp.R("1/3")},
		"other kind":          {Kind: MeanPayoff},
		"unknown kind":        {Kind: "eventually-maybe", Lambda: lp.R("1/2")},
		"target out of range": {Kind: Discounted, Lambda: lp.R("1/2"), Target: []int{4}},
		"negative target":     {Kind: Discounted, Lambda: lp.R("1/2"), Target: []int{-1}},
	} {
		if err := Check(a, obj, Probabilistic, ds); err == nil {
			t.Errorf("%s: a lambda = 1/2 solution accepted", name)
		}
	}
	// the solution's echo differs from the question
	for name, f := range map[string]func(*Solution){
		"echoed lambda differs": func(c *Solution) { c.Objective.Lambda = lp.R("1/3") },
		"echoed lambda missing": func(c *Solution) { c.Objective.Lambda = nil },
		"echoed kind differs":   func(c *Solution) { c.Objective.Kind = MeanPayoff },
		"echoed target added":   func(c *Solution) { c.Objective.Target = []int{0} },
		"echoed chance differs": func(c *Solution) { c.Chance = Adversarial },
	} {
		c := cloneSol(ds)
		f(c)
		if err := Check(a, disc, Probabilistic, c); err == nil {
			t.Errorf("%s: accepted", name)
		}
	}
	if Check(a, disc, Chance(7), ds) == nil {
		t.Error("unknown chance reading accepted")
	}
	// targets: same set in another order and with repetition is the same question; a different set is not
	reach := Objective{Kind: Reachability, Target: []int{2, 3}}
	rs := mustSolve(t, a, reach, Options{})
	if err := Check(a, Objective{Kind: Reachability, Target: []int{3, 2, 3}}, Probabilistic, rs); err != nil {
		t.Errorf("same target set rejected: %v", err)
	}
	swapped := cloneSol(rs) // the certificate is valid for the question; only the echo names another target
	swapped.Objective.Target = []int{1, 3}
	if Check(a, reach, Probabilistic, swapped) == nil {
		t.Error("a solution echoing target {1,3} accepted for target {2,3}")
	}
	for _, tg := range [][]int{{3}, {2}, {2, 3, 1}, {1, 3}, {2, 0}, nil} {
		if Check(a, Objective{Kind: Reachability, Target: tg}, Probabilistic, rs) == nil {
			t.Errorf("solution for target {2,3} accepted for target %v", tg)
		}
	}
	// chance: a quantitative objective ignores the caller's chance, a qualitative one compares it
	if err := Check(a, disc, Cooperative, ds); err != nil {
		t.Errorf("discounted with chance Cooperative (ignored): %v", err)
	}
	coop := mustSolve(t, a, reach, Options{Chance: Cooperative})
	if Check(a, reach, Probabilistic, coop) == nil || Check(a, reach, Adversarial, coop) == nil {
		t.Error("a Cooperative reachability solution accepted for another chance reading")
	}
	if Check(a, reach, Cooperative, rs) == nil {
		t.Error("a Probabilistic reachability solution accepted for the Cooperative question")
	}
	if Check(nil, disc, Probabilistic, ds) == nil || Check(a, disc, Probabilistic, nil) == nil {
		t.Error("nil arena or solution accepted")
	}
}

// TestCheckRejectsInvalidQuestions: a question outside the model is rejected even when the solution echoes it
// and its certificate's equations hold for it (lambda = 1 or 2 makes the Bellman operator no contraction, an
// unknown target vertex or kind is no question at all).
func TestCheckRejectsInvalidQuestions(t *testing.T) {
	loop := func(w string) *Arena {
		a := New()
		v := a.AddVertex(Max, "v")
		a.AddEdge(v, v, lp.R(w), "")
		return a
	}
	bell := func(obj Objective, v string) *Solution {
		return &Solution{Objective: obj, Values: []*big.Rat{lp.R(v)}, MaxStrategy: Strategy{0}, MinStrategy: Strategy{-1},
			Certificate: Certificate{Kind: CertBellman}}
	}
	for _, c := range []struct {
		name string
		a    *Arena
		obj  Objective
		v    string
	}{
		{"lambda 1, value 5 on a weight-0 loop", loop("0"), Objective{Kind: Discounted, Lambda: lp.R("1")}, "5"},
		{"lambda 2, value -1 on a weight-1 loop", loop("1"), Objective{Kind: Discounted, Lambda: lp.R("2")}, "-1"},
		{"lambda -1, value 1/2 on a weight-1 loop", loop("1"), Objective{Kind: Discounted, Lambda: lp.R("-1")}, "1/2"},
	} {
		if Check(c.a, c.obj, Probabilistic, bell(c.obj, c.v)) == nil {
			t.Errorf("%s: accepted", c.name)
		}
	}
	if err := Check(loop("1"), Objective{Kind: Discounted, Lambda: lp.R("1/2")}, Probabilistic,
		bell(Objective{Kind: Discounted, Lambda: lp.R("1/2")}, "2")); err != nil {
		t.Errorf("the valid lambda = 1/2 certificate rejected: %v", err)
	}
	a := choiceArena()
	reach := Objective{Kind: Reachability, Target: []int{3}}
	rs := mustSolve(t, a, reach, Options{})
	bad := cloneSol(rs)
	bad.Objective.Target = []int{3, 9}
	if Check(a, bad.Objective, Probabilistic, bad) == nil {
		t.Error("target vertex 9 of a 4-vertex arena accepted")
	}
	mp := mustSolve(t, a, Objective{Kind: MeanPayoff}, Options{})
	bad = cloneSol(mp)
	bad.Objective.Kind = "average-ish"
	if Check(a, bad.Objective, Probabilistic, bad) == nil {
		t.Error("an unknown objective kind accepted with a mean-payoff certificate")
	}
	// a bellman certificate for a non-discounted question that happens to carry a lambda
	ds := mustSolve(t, a, Objective{Kind: Discounted, Lambda: lp.R("1/2")}, Options{})
	bad = cloneSol(ds)
	bad.Objective.Kind = MeanPayoff
	if Check(a, bad.Objective, Probabilistic, bad) == nil {
		t.Error("a bellman certificate accepted for a mean-payoff question with a lambda")
	}
}

// TestCheckValidatesTheArena: an arena that is not a game (probabilities off by 2^-200, a probability on a
// player edge, a vertex without moves) is rejected even with a certificate that fits its numbers.
func TestCheckValidatesTheArena(t *testing.T) {
	eps := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), 200))
	a := New()
	r, x, y := a.AddVertex(Random, "r"), a.AddVertex(Max, "a"), a.AddVertex(Max, "b")
	a.AddRandomEdge(r, x, nil, lp.R("1/2"), "")
	a.AddRandomEdge(r, y, nil, new(big.Rat).Add(lp.R("1/2"), eps), "")
	a.AddEdge(x, x, lp.R("0"), "")
	a.AddEdge(y, y, lp.R("1"), "")
	obj := Objective{Kind: Discounted, Lambda: lp.R("1/2")}
	s := &Solution{Objective: obj, Values: []*big.Rat{new(big.Rat).Add(lp.R("1/2"), eps), lp.R("0"), lp.R("2")},
		MaxStrategy: Strategy{-1, 2, 3}, MinStrategy: Strategy{-1, -1, -1}, Certificate: Certificate{Kind: CertBellman}}
	if err := Check(a, obj, Probabilistic, s); err == nil || !strings.Contains(err.Error(), "sum") {
		t.Errorf("probabilities summing to 1 + 2^-200: %v", err)
	}
	b := New()
	v := b.AddVertex(Max, "v")
	b.AddVertex(Min, "dead")
	b.AddEdge(v, v, nil, "")
	if Check(b, Objective{Kind: MeanPayoff}, Probabilistic, &Solution{Objective: Objective{Kind: MeanPayoff},
		Values: []*big.Rat{lp.R("0"), lp.R("0")}, MaxStrategy: Strategy{0, -1}, MinStrategy: Strategy{-1, -1},
		Certificate: Certificate{Kind: CertGainBias, HLower: []*big.Rat{lp.R("0"), lp.R("0")}, HUpper: []*big.Rat{lp.R("0"), lp.R("0")}}}) == nil {
		t.Error("an arena with a vertex without moves accepted")
	}
}

// TestCheckIsolatedShapeDefects: a solution's shape (lengths, missing entries, strategies) broken at one place.
func TestCheckIsolatedShapeDefects(t *testing.T) {
	a := choiceArena()
	for _, obj := range []Objective{{Kind: Discounted, Lambda: lp.R("1/2")}, {Kind: MeanPayoff}, {Kind: Parity},
		{Kind: Reachability, Target: []int{3}}} {
		s := mustSolve(t, a, obj, Options{})
		bad := map[string]func(*Solution){
			"one value too many":       func(c *Solution) { c.Values = append(c.Values, lp.R("0")) },
			"one value too few":        func(c *Solution) { c.Values = c.Values[:3] },
			"value of vertex 0 nil":    func(c *Solution) { c.Values[0] = nil },
			"value of vertex 3 nil":    func(c *Solution) { c.Values[3] = nil },
			"Max at x plays y's edge":  func(c *Solution) { c.MaxStrategy[0] = 4 },
			"Max at x plays no edge":   func(c *Solution) { c.MaxStrategy[0] = -1 },
			"Max at x plays edge 99":   func(c *Solution) { c.MaxStrategy[0] = 99 },
			"Min at y plays x's edge":  func(c *Solution) { c.MinStrategy[1] = 1 },
			"Min strategy too short":   func(c *Solution) { c.MinStrategy = c.MinStrategy[:1] },
			"Max at b plays a's loop":  func(c *Solution) { c.MaxStrategy[3] = 2 },
			"unknown certificate kind": func(c *Solution) { c.Certificate.Kind = "trust-me" },
		}
		for name, f := range bad {
			c := cloneSol(s)
			f(c)
			if err := func() (err error) {
				defer func() {
					if e := recover(); e != nil {
						t.Errorf("%s / %s: Check panics: %v", obj, name, e)
						err = nil
					}
				}()
				return Check(a, obj, Probabilistic, c)
			}(); err == nil {
				t.Errorf("%s / %s: accepted", obj, name)
			}
		}
	}
}

// TestCheckCertificateKindMustFitTheObjective: a certificate of another kind is rejected even when its own
// inequalities would hold.
func TestCheckCertificateKindMustFitTheObjective(t *testing.T) {
	a := choiceArena()
	// a bellman certificate for a parity question whose values are (by chance) a valid 0/1 fixed point
	par := Objective{Kind: Parity}
	ps := mustSolve(t, a, par, Options{})
	c := cloneSol(ps)
	c.Certificate = Certificate{Kind: CertBellman}
	if Check(a, par, Probabilistic, c) == nil {
		t.Error("bellman certificate accepted for parity")
	}
	// parity_regions for a mean-payoff question
	mp := Objective{Kind: MeanPayoff}
	ms := mustSolve(t, a, mp, Options{})
	c = cloneSol(ms)
	c.Certificate = Certificate{Kind: CertParityRegions}
	if Check(a, mp, Probabilistic, c) == nil {
		t.Error("parity_regions accepted for mean payoff")
	}
	// gain_bias with an h vector one entry too long or too short
	for name, f := range map[string]func(*Certificate){
		"h_lower long":  func(x *Certificate) { x.HLower = append(x.HLower, lp.R("0")) },
		"h_upper long":  func(x *Certificate) { x.HUpper = append(x.HUpper, lp.R("0")) },
		"h_lower short": func(x *Certificate) { x.HLower = x.HLower[:3] },
		"h_upper short": func(x *Certificate) { x.HUpper = x.HUpper[:3] },
	} {
		c := cloneSol(ms)
		f(&c.Certificate)
		if Check(a, mp, Probabilistic, c) == nil {
			t.Errorf("gain_bias %s accepted", name)
		}
	}
	// parity values must be exactly 0 or 1, at every vertex
	for _, v := range []int{0, 3} {
		for _, x := range []string{"1/2", "2", "-1"} {
			c := cloneSol(ps)
			c.Values[v] = lp.R(x)
			if Check(a, par, Probabilistic, c) == nil {
				t.Errorf("parity value %s at vertex %d accepted", x, v)
			}
		}
	}
}

// TestParseSolutionStrict: ParseSolution rejects strategy entries naming non-successors (also at forced
// vertices), unknown vertices or vertices of the other owner; forced moves may be omitted.
func TestParseSolutionStrict(t *testing.T) {
	a := choiceArena()
	par := Objective{Kind: Parity}
	head := `{"values":{"0":"1","1":"0","2":"0","3":"1"},"certificate":{"kind":"parity_regions"},`
	ok := head + `"strategy_max":{"0":3},"strategy_min":{"1":2}}`
	s, err := ParseSolution(a, par, []byte(ok))
	if err != nil {
		t.Fatal(err)
	}
	if err := Check(a, par, Probabilistic, s); err != nil {
		t.Fatalf("valid outcome with forced moves omitted: %v", err)
	}
	for name, out := range map[string]string{
		"non-successor at a forced vertex": `"strategy_max":{"0":3,"2":12345},"strategy_min":{"1":2}}`,
		"non-successor at a choice":        `"strategy_max":{"0":1},"strategy_min":{"1":2}}`,
		"unknown vertex":                   `"strategy_max":{"0":3,"9":3},"strategy_min":{"1":2}}`,
		"non-numeric vertex":               `"strategy_max":{"0":3,"x":3},"strategy_min":{"1":2}}`,
		"Min's vertex in Max's strategy":   `"strategy_max":{"0":3,"1":2},"strategy_min":{"1":2}}`,
	} {
		if _, err := ParseSolution(a, par, []byte(head+out)); err == nil {
			t.Errorf("%s: accepted", name)
		}
	}
}
