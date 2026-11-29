package audit

import (
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina/game"
)

func cloneSolution(s *game.Solution) *game.Solution {
	c := *s
	c.Objective.Target = append([]int(nil), s.Objective.Target...)
	if s.Objective.Lambda != nil {
		c.Objective.Lambda = new(big.Rat).Set(s.Objective.Lambda)
	}
	c.Values = cloneRats(s.Values)
	c.MaxStrategy = append(game.Strategy(nil), s.MaxStrategy...)
	c.MinStrategy = append(game.Strategy(nil), s.MinStrategy...)
	c.Certificate.HLower = cloneRats(s.Certificate.HLower)
	c.Certificate.HUpper = cloneRats(s.Certificate.HUpper)
	return &c
}

type gameMutant struct {
	name string
	s    *game.Solution
	// invalid: the mutated solution claims a wrong value or a non-strategy, so Check must reject it. Mutants of the
	// certificate's evidence only (h vectors) keep values and strategies correct: accepting one is harmless.
	invalid bool
}

// edgeOfOther returns an edge not leaving v, or -1.
func edgeOfOther(a *game.Arena, v int) int {
	for e := 0; e < a.NumEdges(); e++ {
		if a.Edge(e).From != v {
			return e
		}
	}
	return -1
}

func gameMutants(a *game.Arena, s *game.Solution) []gameMutant {
	var out []gameMutant
	target := map[int]bool{}
	for _, t := range s.Objective.Target {
		target[t] = true
	}
	// forced: one outgoing edge, or made absorbing by the reachability-type encoding; a malformed strategy entry
	// there names no real choice (malformed, not a wrong strategy)
	forced := func(v int) bool {
		switch s.Objective.Kind {
		case game.Reachability, game.StochasticReach:
			if target[v] {
				return true
			}
		case game.Safety:
			if !target[v] {
				return true
			}
		}
		return len(a.Out(v)) == 1
	}
	hasOwner := func(o game.Owner) bool {
		for v := 0; v < a.NumVertices(); v++ {
			if a.Owner(v) == o {
				return true
			}
		}
		return false
	}
	mk := func(name string, invalid bool, f func(c *game.Solution)) {
		c := cloneSolution(s)
		f(c)
		out = append(out, gameMutant{name, c, invalid})
	}
	n := a.NumVertices()
	for v := 0; v < n; v++ {
		v := v
		mk(fmt.Sprintf("value[%d]+eps", v), true, func(c *game.Solution) { c.Values[v] = add(c.Values[v], eps) })
		mk(fmt.Sprintf("value[%d]-eps", v), true, func(c *game.Solution) { c.Values[v] = sub(c.Values[v], eps) })
		mk(fmt.Sprintf("value[%d]+1", v), true, func(c *game.Solution) { c.Values[v] = add(c.Values[v], big.NewRat(1, 1)) })
		mk(fmt.Sprintf("value[%d] nil", v), true, func(c *game.Solution) { c.Values[v] = nil })
		for _, side := range []struct {
			name string
			o    game.Owner
			get  func(c *game.Solution) game.Strategy
		}{{"max", game.Max, func(c *game.Solution) game.Strategy { return c.MaxStrategy }},
			{"min", game.Min, func(c *game.Solution) game.Strategy { return c.MinStrategy }}} {
			if a.Owner(v) != side.o {
				continue
			}
			get := side.get
			if o := edgeOfOther(a, v); o >= 0 {
				mk(fmt.Sprintf("%s strategy at %d: another vertex's edge", side.name, v), !forced(v), func(c *game.Solution) { get(c)[v] = o })
			}
			mk(fmt.Sprintf("%s strategy at %d: -1", side.name, v), !forced(v), func(c *game.Solution) { get(c)[v] = -1 })
			mk(fmt.Sprintf("%s strategy at %d: out of range", side.name, v), !forced(v), func(c *game.Solution) { get(c)[v] = a.NumEdges() })
		}
	}
	mk("values short", true, func(c *game.Solution) { c.Values = c.Values[:n-1] })
	mk("values long", true, func(c *game.Solution) { c.Values = append(c.Values, new(big.Rat)) })
	mk("max strategy truncated", hasOwner(game.Max), func(c *game.Solution) { c.MaxStrategy = c.MaxStrategy[:0] })
	mk("min strategy truncated", hasOwner(game.Min), func(c *game.Solution) { c.MinStrategy = c.MinStrategy[:0] })
	mk("certificate kind unknown", true, func(c *game.Solution) { c.Certificate.Kind = "trust-me" })
	for _, k := range []string{game.CertBellman, game.CertGainBias, game.CertParityRegions} {
		if k != s.Certificate.Kind {
			k := k
			mk("certificate kind "+k, false, func(c *game.Solution) { c.Certificate.Kind = k })
		}
	}
	for _, h := range []struct {
		name string
		get  func(c *game.Solution) *[]*big.Rat
	}{{"h_lower", func(c *game.Solution) *[]*big.Rat { return &c.Certificate.HLower }},
		{"h_upper", func(c *game.Solution) *[]*big.Rat { return &c.Certificate.HUpper }}} {
		get := h.get
		if *get(s) == nil {
			continue
		}
		mk(h.name+" short", false, func(c *game.Solution) { *get(c) = (*get(c))[:n-1] })
		mk(h.name+" long", false, func(c *game.Solution) { *get(c) = append(*get(c), new(big.Rat)) })
		for v := 0; v < n; v++ {
			v := v
			mk(fmt.Sprintf("%s[%d]+1", h.name, v), false, func(c *game.Solution) { (*get(c))[v] = add((*get(c))[v], big.NewRat(1, 1)) })
			mk(fmt.Sprintf("%s[%d]-1", h.name, v), false, func(c *game.Solution) { (*get(c))[v] = sub((*get(c))[v], big.NewRat(1, 1)) })
		}
	}
	return out
}

// gameOutcomeJSON encodes a solution in the shared outcome format; an invalid edge index becomes successor -99.
func gameOutcomeJSON(a *game.Arena, s *game.Solution) map[string]any {
	vals, smax, smin := map[string]string{}, map[string]int{}, map[string]int{}
	for v := 0; v < a.NumVertices() && v < len(s.Values); v++ {
		if s.Values[v] != nil {
			vals[strconv.Itoa(a.Vertex(v).ID)] = s.Values[v].RatString()
		}
	}
	succ := func(st game.Strategy, v int) int {
		if v >= len(st) || st[v] < 0 || st[v] >= a.NumEdges() || a.Edge(st[v]).From != v {
			return -99
		}
		return a.Vertex(a.Edge(st[v]).To).ID
	}
	for v := 0; v < a.NumVertices(); v++ {
		id := strconv.Itoa(a.Vertex(v).ID)
		switch a.Owner(v) {
		case game.Max:
			smax[id] = succ(s.MaxStrategy, v)
		case game.Min:
			smin[id] = succ(s.MinStrategy, v)
		}
	}
	f := func(v []*big.Rat) []string {
		out := make([]string, len(v))
		for i, x := range v {
			out[i] = x.RatString()
		}
		return out
	}
	cert := map[string]any{"kind": s.Certificate.Kind}
	if s.Certificate.HLower != nil {
		cert["h_lower"] = f(s.Certificate.HLower)
	}
	if s.Certificate.HUpper != nil {
		cert["h_upper"] = f(s.Certificate.HUpper)
	}
	return map[string]any{"values": vals, "strategy_max": smax, "strategy_min": smin, "certificate": cert}
}

// TestGameCertificateMutationsOnVectors: every corruption of the solver's solution on every shared game vector that
// claims a wrong value or a non-strategy is rejected by game.Check; the Python checker is run on the same mutants
// and its disagreements logged. Evidence-only mutants (h vectors, certificate kind) are counted, not failed.
func TestGameCertificateMutationsOnVectors(t *testing.T) {
	py := pyChecker() != "" && os.Getenv("AUDIT_NO_PY") == ""
	total, rejected, harmlessAccepted := 0, 0, 0
	pyDis := map[string]int{}
	for _, f := range vectorFiles(t, "game-") {
		data, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		a, obj, _, err := game.ParseGame(data)
		if err != nil {
			t.Fatal(err)
		}
		name := strings.TrimSuffix(filepath.Base(f), ".json")
		s, err := game.Solve(a, obj, game.Options{})
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		if err := game.Check(a, obj, game.Probabilistic, s); err != nil {
			t.Fatalf("%s: own certificate: %v", name, err)
		}
		for k, mu := range gameMutants(a, s) {
			total++
			err := func() (err error) {
				defer func() {
					if e := recover(); e != nil {
						err = fmt.Errorf("PANIC %v", e)
						t.Errorf("%s: %s: game.Check panicked: %v", name, mu.name, e)
					}
				}()
				return game.Check(a, obj, game.Probabilistic, mu.s)
			}()
			if err != nil {
				rejected++
			} else if mu.invalid {
				t.Errorf("%s: %s: game.Check accepted a solution with a wrong value or strategy", name, mu.name)
			} else {
				harmlessAccepted++
			}
			if py && k%2 == 0 && !strings.HasPrefix(mu.name, "values long") {
				pv := pyVerdict(t, readJSONMap(t, f), gameOutcomeJSON(a, mu.s))
				gv := map[bool]string{true: "reject", false: "accept"}[err != nil]
				if pv != gv && !(pv == "crash" && gv == "reject") {
					key := fmt.Sprintf("%s (go %s, python %s, invalid=%v)", genericName(mu.name), gv, pv, mu.invalid)
					pyDis[key]++
					t.Logf("GO/PYTHON DISAGREE %s: %s: go %s (%v), python %s", name, mu.name, gv, err, pv)
				}
			}
		}
	}
	t.Logf("%d game mutants: %d rejected, %d evidence-only mutants accepted (values and strategies still optimal)", total, rejected, harmlessAccepted)
	for k, v := range pyDis {
		t.Logf("go/python disagreement class %-70s x%d", k, v)
	}
}

func oneVertexLoop(owner game.Owner, w string) *game.Arena {
	a := game.New()
	v := a.AddVertex(owner, "v")
	a.AddEdge(v, v, ratS(w), "loop")
	return a
}

// TestGameCheckTrustsTheSolutionsObjective (was audit finding 1, fixed): game.Check used to read the objective,
// the discount factor and the Chance reading from the Solution itself. It now takes the question (objective and
// chance) from the caller, range-checks lambda and the target ids, and rejects a Solution whose echoed Objective
// or Chance differ from the question.
func TestGameCheckTrustsTheSolutionsObjective(t *testing.T) {
	// (1) lambda = 1: one Max vertex with a weight-0 self-loop; value 5 is a fixed point of v = 0 + 1*v.
	a := oneVertexLoop(game.Max, "0")
	one := game.Objective{Kind: game.Discounted, Lambda: ratS("1")}
	s := &game.Solution{Objective: one, Values: rats("5"),
		MaxStrategy: game.Strategy{0}, MinStrategy: game.Strategy{-1}, Certificate: game.Certificate{Kind: game.CertBellman}}
	if err := game.Check(a, one, game.Probabilistic, s); err == nil {
		t.Errorf("bellman with lambda = 1 (outside (0,1)) and value 5 accepted")
	}
	inst := map[string]any{"kind": "game", "objective": "discounted", "lambda": "1",
		"vertices": []map[string]any{{"id": 0, "owner": "max"}}, "edges": []map[string]any{{"from": 0, "to": 0, "weight": "0"}}}
	if pv := pyVerdict(t, inst, gameOutcomeJSON(a, s)); pv != "" && pv != "reject" {
		t.Errorf("check_certificates.py: %s for lambda = 1, value 5", pv)
	}
	// (2) lambda = 2: weight-1 loop; v = 1 + 2v gives v = -1 although every partial sum is positive.
	a = oneVertexLoop(game.Max, "1")
	two := game.Objective{Kind: game.Discounted, Lambda: ratS("2")}
	s.Objective, s.Values = two, rats("-1")
	if err := game.Check(a, two, game.Probabilistic, s); err == nil {
		t.Errorf("bellman with lambda = 2 and value -1 accepted (the discounted sum diverges to +inf)")
	}
	inst["lambda"], inst["edges"] = "2", []map[string]any{{"from": 0, "to": 0, "weight": "1"}}
	if pv := pyVerdict(t, inst, gameOutcomeJSON(a, s)); pv != "" && pv != "reject" {
		t.Errorf("check_certificates.py: %s for lambda = 2, value -1", pv)
	}
	// a valid lambda, but the solution claims another one
	half := game.Objective{Kind: game.Discounted, Lambda: ratS("1/2")}
	s.Objective, s.Values = half, rats("2")
	if err := game.Check(a, half, game.Probabilistic, s); err != nil {
		t.Errorf("valid bellman certificate rejected: %v", err)
	}
	if err := game.Check(a, game.Objective{Kind: game.Discounted, Lambda: ratS("1/3")}, game.Probabilistic, s); err == nil {
		t.Errorf("a lambda = 1/2 solution accepted for the lambda = 1/3 question")
	}
	// (3) the target swapped: reachability of {1} asked, the solution claims reachability of {0}.
	b := game.New()
	v0, v1 := b.AddVertex(game.Max, "0"), b.AddVertex(game.Max, "1")
	b.AddEdge(v0, v0, nil, "")
	b.AddEdge(v1, v1, nil, "")
	asked := game.Objective{Kind: game.Reachability, Target: []int{v1}}
	sol, err := game.Solve(b, asked, game.Options{})
	if err != nil {
		t.Fatal(err)
	}
	forged := cloneSolution(sol)
	forged.Objective.Target = []int{v0}
	forged.Values = rats("1", "0")
	if forged.Certificate.Kind == game.CertGainBias {
		forged.Certificate.HLower, forged.Certificate.HUpper = rats("0", "0"), rats("0", "0")
	}
	if err := game.Check(b, asked, game.Probabilistic, forged); err == nil {
		t.Errorf("values (1,0) for 'reach {1}' accepted because the Solution says its target is {0}")
	}
	if err := game.Check(b, game.Objective{Kind: game.Reachability, Target: []int{7}}, game.Probabilistic, sol); err == nil {
		t.Errorf("a question naming target vertex 7 of a 2-vertex arena accepted")
	}
	// (4) Chance flipped to Cooperative on a stochastic reachability question: r -1/2-> t (target), -1/2-> d (sink).
	c := game.New()
	r, tg, d := c.AddVertex(game.Random, "r"), c.AddVertex(game.Max, "t"), c.AddVertex(game.Max, "d")
	c.AddRandomEdge(r, tg, nil, ratS("1/2"), "")
	c.AddRandomEdge(r, d, nil, ratS("1/2"), "")
	c.AddEdge(tg, tg, nil, "")
	c.AddEdge(d, d, nil, "")
	ask := game.Objective{Kind: game.Reachability, Target: []int{tg}}
	sol, err = game.Solve(c, ask, game.Options{})
	if err != nil {
		t.Fatal(err)
	}
	if sol.Values[r].Cmp(ratS("1/2")) != 0 {
		t.Fatalf("probabilistic value of r: %s", sol.Values[r].RatString())
	}
	coop, err := game.Solve(c, ask, game.Options{Chance: game.Cooperative})
	if err != nil {
		t.Fatal(err)
	}
	if err := game.Check(c, ask, game.Probabilistic, coop); err == nil {
		t.Errorf("a Cooperative solution (value 1 at r, true probability 1/2) accepted for the probabilistic question")
	}
	if err := game.Check(c, ask, game.Cooperative, coop); err != nil {
		t.Errorf("the Cooperative solution rejected for the Cooperative question: %v", err)
	}
}

// TestGameCheckDoesNotValidateTheArena (was audit finding 2, fixed): game.Check validates the arena. On an arena
// whose random probabilities sum to 1 + eps (built without Validate) a bellman certificate computed for those
// probabilities is rejected.
func TestGameCheckDoesNotValidateTheArena(t *testing.T) {
	a := game.New()
	r, x, y := a.AddVertex(game.Random, "r"), a.AddVertex(game.Max, "a"), a.AddVertex(game.Max, "b")
	a.AddRandomEdge(r, x, nil, ratS("1/2"), "")
	a.AddRandomEdge(r, y, nil, add(ratS("1/2"), eps), "")
	a.AddEdge(x, x, ratS("0"), "")
	a.AddEdge(y, y, ratS("1"), "")
	if a.Validate() == nil {
		t.Fatal("the arena should be invalid")
	}
	// lambda 1/2: a = 0, b = 2, r = (1/2+eps) * (0 + 1/2*2) = 1/2 + eps
	obj := game.Objective{Kind: game.Discounted, Lambda: ratS("1/2")}
	s := &game.Solution{Objective: obj,
		Values: []*big.Rat{add(ratS("1/2"), eps), ratS("0"), ratS("2")}, MaxStrategy: game.Strategy{-1, 2, 3},
		MinStrategy: game.Strategy{-1, -1, -1}, Certificate: game.Certificate{Kind: game.CertBellman}}
	if err := game.Check(a, obj, game.Probabilistic, s); err == nil {
		t.Errorf("game.Check accepts a bellman certificate on an arena whose probabilities sum to 1+2^-200")
	}
}

// TestGameParityIsolatedDefects: hand-built parity_regions certificates each breaking one condition.
func TestGameParityIsolatedDefects(t *testing.T) {
	type tc struct {
		name   string
		arena  func() *game.Arena
		obj    game.Objective
		values []string
		smax   game.Strategy
		smin   game.Strategy
		ok     bool
	}
	loop := func(o game.Owner, p int) func() *game.Arena {
		return func() *game.Arena {
			a := game.New()
			v := a.AddVertex(o, "v")
			a.SetPriority(v, p)
			a.AddEdge(v, v, nil, "")
			return a
		}
	}
	// two-cycle u(pu) <-> w(pw), both owned by o
	cyc := func(o game.Owner, pu, pw int) func() *game.Arena {
		return func() *game.Arena {
			a := game.New()
			u, w := a.AddVertex(o, "u"), a.AddVertex(o, "w")
			a.SetPriority(u, pu)
			a.SetPriority(w, pw)
			a.AddEdge(u, w, nil, "")
			a.AddEdge(w, u, nil, "")
			return a
		}
	}
	// Min at m chooses between a self-loop at m (priority pm) and moving to the Max vertex x (self-loop, priority px).
	choice := func(pm, px int) func() *game.Arena {
		return func() *game.Arena {
			a := game.New()
			m, x := a.AddVertex(game.Min, "m"), a.AddVertex(game.Max, "x")
			a.SetPriority(m, pm)
			a.SetPriority(x, px)
			a.AddEdge(m, m, nil, "") // edge 0
			a.AddEdge(m, x, nil, "") // edge 1
			a.AddEdge(x, x, nil, "") // edge 2
			return a
		}
	}
	par := game.Objective{Kind: game.Parity}
	cases := []tc{
		{"odd self-loop claimed won", loop(game.Max, 1), par, []string{"1"}, game.Strategy{0}, game.Strategy{-1}, false},
		{"even self-loop claimed lost", loop(game.Max, 2), par, []string{"0"}, game.Strategy{0}, game.Strategy{-1}, false},
		{"even self-loop won", loop(game.Max, 2), par, []string{"1"}, game.Strategy{0}, game.Strategy{-1}, true},
		{"odd self-loop lost", loop(game.Min, 3), par, []string{"0"}, game.Strategy{-1}, game.Strategy{0}, true},
		{"value 1/2", loop(game.Max, 2), par, []string{"1/2"}, game.Strategy{0}, game.Strategy{-1}, false},
		{"value 2", loop(game.Max, 2), par, []string{"2"}, game.Strategy{0}, game.Strategy{-1}, false},
		{"cycle 3,4 won (odd vertex below the max)", cyc(game.Max, 3, 4), par, []string{"1", "1"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, true},
		{"cycle 3,4 claimed lost", cyc(game.Max, 3, 4), par, []string{"0", "0"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, false},
		{"cycle 5,4 claimed won", cyc(game.Max, 5, 4), par, []string{"1", "1"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, false},
		{"cycle 5,4 lost", cyc(game.Max, 5, 4), par, []string{"0", "0"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, true},
		{"cycle 4,4 won (equal priorities)", cyc(game.Max, 4, 4), par, []string{"1", "1"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, true},
		{"cycle 3,3 claimed won", cyc(game.Max, 3, 3), par, []string{"1", "1"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, false},
		{"region not closed: values (1,0) on a 2,2 cycle", cyc(game.Max, 2, 2), par, []string{"1", "0"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, false},
		{"region not closed: values (0,1) on a 1,1 cycle", cyc(game.Min, 1, 1), par, []string{"0", "1"}, game.Strategy{-1, -1}, game.Strategy{0, 1}, false},
		// Min can stay at m forever (priority 1, Max loses) : m is lost, x (priority 2) won.
		{"min escape: m lost, x won", choice(1, 2), par, []string{"0", "1"}, game.Strategy{-1, 2}, game.Strategy{0, -1}, true},
		{"min escape: m claimed won", choice(1, 2), par, []string{"1", "1"}, game.Strategy{-1, 2}, game.Strategy{0, -1}, false},
		// m priority 2 self-loop: Min must leave to x (priority 1): all lost; claiming m won must fail
		{"min must leave: m claimed won", choice(2, 1), par, []string{"1", "0"}, game.Strategy{-1, 2}, game.Strategy{1, -1}, false},
		{"min must leave: all lost", choice(2, 1), par, []string{"0", "0"}, game.Strategy{-1, 2}, game.Strategy{1, -1}, true},
		{"min must leave: Min's strategy loops (wins nothing)", choice(2, 1), par, []string{"0", "0"}, game.Strategy{-1, 2}, game.Strategy{0, -1}, false},
		// Büchi / co-Büchi on the 2-cycle with target {u}
		{"buchi target visited forever", cyc(game.Max, 0, 0), game.Objective{Kind: game.Buchi, Target: []int{0}}, []string{"1", "1"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, true},
		{"cobuchi claimed won while leaving target forever", cyc(game.Max, 0, 0), game.Objective{Kind: game.CoBuchi, Target: []int{0}}, []string{"1", "1"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, false},
		{"buchi with no target claimed won", cyc(game.Max, 0, 0), game.Objective{Kind: game.Buchi}, []string{"1", "1"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, false},
		{"cobuchi all target won", cyc(game.Max, 0, 0), game.Objective{Kind: game.CoBuchi, Target: []int{0, 1}}, []string{"1", "1"}, game.Strategy{0, 1}, game.Strategy{-1, -1}, true},
		{"parity_regions for a mean-payoff objective", loop(game.Max, 2), game.Objective{Kind: game.MeanPayoff}, []string{"1"}, game.Strategy{0}, game.Strategy{-1}, false},
	}
	for _, c := range cases {
		a := c.arena()
		s := &game.Solution{Objective: c.obj, Values: rats(c.values...), MaxStrategy: c.smax, MinStrategy: c.smin,
			Certificate: game.Certificate{Kind: game.CertParityRegions}}
		err := game.Check(a, c.obj, game.Probabilistic, s)
		if (err == nil) != c.ok {
			t.Errorf("%s: err=%v, want ok=%v", c.name, err, c.ok)
		}
		// whenever the claim is valid, the solver agrees on the values
		if c.ok {
			sol, err := game.Solve(a, c.obj, game.Options{})
			if err != nil {
				t.Fatal(err)
			}
			for v := range sol.Values {
				if sol.Values[v].Cmp(ratS(c.values[v])) != 0 {
					t.Errorf("%s: solver value[%d]=%s, hand %s", c.name, v, sol.Values[v].RatString(), c.values[v])
				}
			}
		}
	}
}

// TestGameGainBiasAndBellmanIsolatedDefects: hand-built certificates breaking one inequality each.
func TestGameGainBiasAndBellmanIsolatedDefects(t *testing.T) {
	// Max at x: edge 0 to a (loop weight 0), edge 1 to b (loop weight 1). Min at y: edge 4 to a, edge 5 to b.
	mk := func() *game.Arena {
		a := game.New()
		x, y, va, vb := a.AddVertex(game.Max, "x"), a.AddVertex(game.Min, "y"), a.AddVertex(game.Max, "a"), a.AddVertex(game.Max, "b")
		a.AddEdge(x, va, nil, "")        // 0
		a.AddEdge(x, vb, nil, "")        // 1
		a.AddEdge(va, va, ratS("0"), "") // 2
		a.AddEdge(vb, vb, ratS("1"), "") // 3
		a.AddEdge(y, va, nil, "")        // 4
		a.AddEdge(y, vb, nil, "")        // 5
		return a
	}
	a := mk()
	mp := game.Objective{Kind: game.MeanPayoff}
	sol, err := game.Solve(a, mp, game.Options{})
	if err != nil {
		t.Fatal(err)
	}
	want := rats("1", "0", "0", "1")
	for v := range want {
		if sol.Values[v].Cmp(want[v]) != 0 {
			t.Fatalf("mean payoff value[%d] = %s", v, sol.Values[v].RatString())
		}
	}
	bad := map[string]func(c *game.Solution){
		"max picks the worse edge at x":   func(c *game.Solution) { c.MaxStrategy[0] = 0 },
		"min picks the worse edge at y":   func(c *game.Solution) { c.MinStrategy[1] = 5 },
		"x valued 0 (Max can get 1)":      func(c *game.Solution) { c.Values[0] = ratS("0") },
		"y valued 1 (Min can force 0)":    func(c *game.Solution) { c.Values[1] = ratS("1") },
		"swap h vectors and the all-zero": func(c *game.Solution) { c.Values = rats("1/2", "1/2", "1/2", "1/2") },
		"h_lower one entry too many":      func(c *game.Solution) { c.Certificate.HLower = append(c.Certificate.HLower, new(big.Rat)) },
		"h_upper one entry too many":      func(c *game.Solution) { c.Certificate.HUpper = append(c.Certificate.HUpper, new(big.Rat)) },
	}
	for name, f := range bad {
		c := cloneSolution(sol)
		f(c)
		if err := game.Check(a, mp, game.Probabilistic, c); err == nil {
			t.Errorf("gain_bias: %s: accepted", name)
		}
	}
	// discounted lambda 1/2: a=0, b=2, x=max(0+0, 0+1)=1, y=min(0,1)=0
	disc := game.Objective{Kind: game.Discounted, Lambda: ratS("1/2")}
	ds, err := game.Solve(a, disc, game.Options{})
	if err != nil {
		t.Fatal(err)
	}
	for name, f := range map[string]func(c *game.Solution){
		"max does not attain": func(c *game.Solution) { c.MaxStrategy[0] = 0 },
		"min does not attain": func(c *game.Solution) { c.MinStrategy[1] = 5 },
		"x off by eps":        func(c *game.Solution) { c.Values[0] = add(c.Values[0], eps) },
		"b off by eps":        func(c *game.Solution) { c.Values[3] = sub(c.Values[3], eps) },
		"y = max instead":     func(c *game.Solution) { c.Values[1] = ratS("1") },
		"x = min instead":     func(c *game.Solution) { c.Values[0] = ratS("0"); c.MaxStrategy[0] = 0 },
		"lambda nil in claim": func(c *game.Solution) { c.Objective.Lambda = nil },
		"bellman for parity":  func(c *game.Solution) { c.Objective.Kind = game.Parity },
		"gain_bias, no h":     func(c *game.Solution) { c.Certificate.Kind = game.CertGainBias },
		"parity_regions kind": func(c *game.Solution) { c.Certificate.Kind = game.CertParityRegions },
	} {
		c := cloneSolution(ds)
		f(c)
		if err := game.Check(a, disc, game.Probabilistic, c); err == nil {
			t.Errorf("bellman: %s: accepted", name)
		}
	}
	// stochastic: random r -> x (1/3), -> y (2/3); bellman at r must use the probabilities
	b := game.New()
	r, x, y := b.AddVertex(game.Random, "r"), b.AddVertex(game.Max, "x"), b.AddVertex(game.Max, "y")
	b.AddRandomEdge(r, x, ratS("3"), ratS("1/3"), "")
	b.AddRandomEdge(r, y, ratS("0"), ratS("2/3"), "")
	b.AddEdge(x, x, ratS("1"), "")
	b.AddEdge(y, y, ratS("0"), "")
	bs, err := game.Solve(b, disc, game.Options{})
	if err != nil {
		t.Fatal(err)
	}
	// x = 2, y = 0, r = 1/3 (3 + 1) + 2/3 (0) = 4/3
	if bs.Values[r].Cmp(ratS("4/3")) != 0 {
		t.Fatalf("r = %s", bs.Values[r].RatString())
	}
	for name, f := range map[string]func(c *game.Solution){
		"r as the max of its successors": func(c *game.Solution) { c.Values[0] = ratS("4") },
		"r as the uniform average":       func(c *game.Solution) { c.Values[0] = ratS("2") },
		"r off by eps":                   func(c *game.Solution) { c.Values[0] = add(c.Values[0], eps) },
	} {
		c := cloneSolution(bs)
		f(c)
		if err := game.Check(b, disc, game.Probabilistic, c); err == nil {
			t.Errorf("bellman random: %s: accepted", name)
		}
	}
	// stochastic reachability, gain_bias with probabilities: r -> t (1/3), -> d (2/3): value 1/3
	g := game.New()
	gr, gt, gd := g.AddVertex(game.Random, "r"), g.AddVertex(game.Max, "t"), g.AddVertex(game.Max, "d")
	g.AddRandomEdge(gr, gt, nil, ratS("1/3"), "")
	g.AddRandomEdge(gr, gd, nil, ratS("2/3"), "")
	g.AddEdge(gt, gt, nil, "")
	g.AddEdge(gd, gd, nil, "")
	sr := game.Objective{Kind: game.StochasticReach, Target: []int{gt}}
	gs, err := game.Solve(g, sr, game.Options{})
	if err != nil {
		t.Fatal(err)
	}
	for name, f := range map[string]func(c *game.Solution){
		"r valued 1/3+eps": func(c *game.Solution) { c.Values[0] = add(c.Values[0], eps) },
		"r valued 1/3-eps": func(c *game.Solution) { c.Values[0] = sub(c.Values[0], eps) },
		"r valued 1":       func(c *game.Solution) { c.Values[0] = ratS("1") },
		"d valued 1":       func(c *game.Solution) { c.Values[2] = ratS("1") },
		"t valued 0":       func(c *game.Solution) { c.Values[1] = ratS("0") },
		"target dropped":   func(c *game.Solution) { c.Objective.Target = nil },
	} {
		c := cloneSolution(gs)
		f(c)
		if err := game.Check(g, sr, game.Probabilistic, c); err == nil {
			t.Errorf("gain_bias stochastic: %s: accepted", name)
		}
	}
	// safety: deterministic, Max at s can stay in the safe set {s} by its loop or leave to u
	h := game.New()
	hs, hu := h.AddVertex(game.Max, "s"), h.AddVertex(game.Min, "u")
	h.AddEdge(hs, hs, nil, "") // 0
	h.AddEdge(hs, hu, nil, "") // 1
	h.AddEdge(hu, hu, nil, "") // 2
	saf := game.Objective{Kind: game.Safety, Target: []int{hs}}
	hsol, err := game.Solve(h, saf, game.Options{})
	if err != nil {
		t.Fatal(err)
	}
	if hsol.Values[0].Cmp(ratS("1")) != 0 || hsol.Values[1].Sign() != 0 {
		t.Fatalf("safety values %v", hsol.Values)
	}
	for name, f := range map[string]func(c *game.Solution){
		"s claimed unsafe":        func(c *game.Solution) { c.Values[0] = ratS("0") },
		"u claimed safe":          func(c *game.Solution) { c.Values[1] = ratS("1") },
		"max leaves the safe set": func(c *game.Solution) { c.MaxStrategy[0] = 1 },
		"objective read as reach": func(c *game.Solution) { c.Objective.Kind = game.Reachability; c.Values = rats("1", "1") },
	} {
		c := cloneSolution(hsol)
		f(c)
		if err := game.Check(h, saf, game.Probabilistic, c); err == nil {
			t.Errorf("safety: %s: accepted (cert %s)", name, c.Certificate.Kind)
		}
	}
}

// TestGameParseSolutionForcedVertexLeniency (was audit finding 5, fixed): ParseSolution used to replace a
// strategy entry naming a non-successor at a vertex with one outgoing edge (or one the encoding makes absorbing)
// by the forced edge. It now rejects the outcome.
func TestGameParseSolutionForcedVertexLeniency(t *testing.T) {
	data, err := os.ReadFile(filepath.Join("..", "testdata", "splp", "game-022-parity-min-wins-everywhere.json"))
	if err != nil {
		t.Fatal(err)
	}
	a, obj, exp, err := game.ParseGame(data)
	if err != nil {
		t.Fatal(err)
	}
	forced := -1
	for v := 0; v < a.NumVertices(); v++ {
		if len(a.Out(v)) == 1 && a.Owner(v) != game.Random {
			forced = v
			break
		}
	}
	if forced < 0 {
		t.Skip("no forced vertex in this vector")
	}
	s, err := game.ParseSolution(a, obj, exp)
	if err != nil {
		t.Fatal(err)
	}
	m := gameOutcomeJSON(a, s)
	key := map[game.Owner]string{game.Max: "strategy_max", game.Min: "strategy_min"}[a.Owner(forced)]
	m[key].(map[string]int)[strconv.Itoa(a.Vertex(forced).ID)] = 12345
	b, _ := jsonMarshal(m)
	s2, err := game.ParseSolution(a, obj, b)
	if err == nil {
		t.Errorf("strategy naming successor 12345 at forced vertex %d accepted by ParseSolution (Check: %v)", a.Vertex(forced).ID,
			game.Check(a, obj, game.Probabilistic, s2))
	}
}
