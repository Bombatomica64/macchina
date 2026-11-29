package game

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

// asWins reports, for the Markov chain of (s, t), whether Büchi(target) holds with probability 1 from each vertex:
// every bottom strongly connected component reachable from it contains a target vertex (independent of the solver).
func asWins(a *Arena, target []int, s, t Strategy) []bool {
	n := a.NumVertices()
	succ := make([][]int, n)
	for v := 0; v < n; v++ {
		for _, e := range pairEdges(a, v, s, t) {
			succ[v] = append(succ[v], a.Edge(e).To)
		}
	}
	reach := func(v int) []bool {
		seen := make([]bool, n)
		stack := []int{v}
		seen[v] = true
		for len(stack) > 0 {
			x := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			for _, y := range succ[x] {
				if !seen[y] {
					seen[y] = true
					stack = append(stack, y)
				}
			}
		}
		return seen
	}
	R := make([][]bool, n)
	for v := range R {
		R[v] = reach(v)
	}
	tg := setOf(n, target)
	bottomOK := make([]bool, n) // v lies in a bottom component (everything it reaches reaches it back) with a target
	bottom := make([]bool, n)
	for v := 0; v < n; v++ {
		bottom[v] = true
		for u := 0; u < n; u++ {
			if R[v][u] && !R[u][v] {
				bottom[v] = false
			}
		}
		if bottom[v] {
			for u := 0; u < n; u++ {
				if R[v][u] && tg[u] {
					bottomOK[v] = true
				}
			}
		}
	}
	out := make([]bool, n)
	for v := 0; v < n; v++ {
		out[v] = true
		for u := 0; u < n; u++ {
			if R[v][u] && bottom[u] && !bottomOK[u] {
				out[v] = false
			}
		}
	}
	return out
}

// asOracle: Max wins almost surely from v iff some positional strategy wins against every positional Min strategy
// (qualitative Büchi on turn-based stochastic games is positionally determined).
func asOracle(a *Arena, target []int) []bool {
	n := a.NumVertices()
	win := make([]bool, n)
	mins := oracleStrategies(a, Min)
	for _, s := range oracleStrategies(a, Max) {
		ok := make([]bool, n)
		for v := range ok {
			ok[v] = true
		}
		for _, t := range mins {
			w := asWins(a, target, s, t)
			for v := range ok {
				ok[v] = ok[v] && w[v]
			}
		}
		for v := range win {
			win[v] = win[v] || ok[v]
		}
	}
	return win
}

func TestAlmostSureBuchiAgainstOracle(t *testing.T) {
	rng := rand.New(rand.NewPCG(51, 52))
	won, lost, rejected := 0, 0, 0
	for trial := 0; trial < 150; trial++ {
		n := 2 + rng.IntN(5)
		a := randomArena(rng, n, 2, trial%4 != 0)
		var target []int
		for v := 0; v < n; v++ {
			if rng.IntN(3) == 0 {
				target = append(target, v)
			}
		}
		obj := Objective{Kind: Buchi, Target: target}
		s, err := Solve(a, obj, Options{Chance: AlmostSure})
		if err != nil {
			t.Fatalf("trial %d: %v", trial, err)
		}
		want := asOracle(a, target)
		for v := 0; v < n; v++ {
			if s.Wins(v) != want[v] {
				t.Fatalf("trial %d: vertex %d almost-sure %v, oracle %v", trial, v, s.Wins(v), want[v])
			}
			if want[v] {
				won++
			} else {
				lost++
			}
		}
		if a.Deterministic() { // almost sure = sure on deterministic arenas
			z, err := Solve(a, obj, Options{})
			if err != nil {
				t.Fatal(err)
			}
			sameValues(t, "deterministic", s.Values, z.Values)
		}
		// planted defects: every flipped value is rejected; a changed strategy is rejected or still optimal
		for v := 0; v < n; v++ {
			c := cloneSol(s)
			c.Certificate.Level = append([]int(nil), s.Certificate.Level...)
			c.Certificate.Rank = append([]int(nil), s.Certificate.Rank...)
			c.Values[v] = new(big.Rat).Sub(big.NewRat(1, 1), s.Values[v])
			if c.Values[v].Sign() == 0 {
				c.Certificate.Level[v] = 1
			} else {
				c.Certificate.Level[v] = 0
			}
			if Check(a, obj, AlmostSure, c) == nil {
				t.Fatalf("trial %d: flipped value at %d accepted", trial, v)
			}
			if o := a.Owner(v); o != Random {
				for _, e := range a.Out(v) {
					c := cloneSol(s)
					c.Certificate.Level, c.Certificate.Rank = s.Certificate.Level, s.Certificate.Rank
					st := c.MaxStrategy
					if o == Min {
						st = c.MinStrategy
					}
					if st[v] == e {
						continue
					}
					st[v] = e
					if Check(a, obj, AlmostSure, c) != nil {
						rejected++
						continue
					}
					for _, tt := range oracleStrategies(a, Min) { // Max's strategy still wins a.s. on W
						w := asWins(a, target, c.MaxStrategy, tt)
						for u := range w {
							if want[u] && !w[u] {
								t.Fatalf("trial %d: accepted a Max strategy losing at %d", trial, u)
							}
						}
					}
					for _, ss := range oracleStrategies(a, Max) { // Min's strategy still defeats Max off W
						w := asWins(a, target, ss, c.MinStrategy)
						for u := range w {
							if !want[u] && w[u] {
								t.Fatalf("trial %d: accepted a Min strategy that lets Max win at %d", trial, u)
							}
						}
					}
				}
			}
		}
	}
	t.Logf("won %d, lost %d, rejected strategy changes %d", won, lost, rejected)
	if won == 0 || lost == 0 || rejected == 0 {
		t.Fatalf("degenerate sample: won %d lost %d rejected strategy changes %d", won, lost, rejected)
	}
}

// A fair coin that may loop for ever: Max wins Büchi with probability 1 but not surely; the certificate rejects
// tampered levels and ranks, and other objectives under AlmostSure are unsupported.
func TestAlmostSureBuchiCoin(t *testing.T) {
	a := New()
	r, tg := a.AddVertex(Random, "coin"), a.AddVertex(Min, "t")
	a.AddRandomEdge(r, tg, nil, big.NewRat(1, 2), "")
	a.AddRandomEdge(r, r, nil, big.NewRat(1, 2), "")
	a.AddEdge(tg, r, nil, "")
	obj := Objective{Kind: Buchi, Target: []int{tg}}
	s := mustSolve(t, a, obj, Options{Chance: AlmostSure})
	if !s.Wins(r) || !s.Wins(tg) {
		t.Fatalf("values %v", s.Values)
	}
	sure := mustSolve(t, a, obj, Options{Chance: Adversarial})
	if sure.Wins(r) {
		t.Fatal("sure winning should fail against a coin that loops for ever")
	}
	out, err := SolutionJSON(a, s)
	if err != nil {
		t.Fatal(err)
	}
	back, err := ParseSolution(a, obj, out)
	if err != nil {
		t.Fatal(err)
	}
	back.Chance = AlmostSure
	if err := Check(a, obj, AlmostSure, back); err != nil {
		t.Errorf("round-tripped certificate: %v\n%s", err, out)
	}
	if Check(a, obj, Probabilistic, s) == nil || Check(a, obj, Adversarial, s) == nil {
		t.Error("an almost-sure solution accepted for another chance reading")
	}
	// lost side: Min at m may go to a sink (no target); Max cannot win a.s. from m
	b := New()
	m, sink, goal := b.AddVertex(Min, "m"), b.AddVertex(Max, "sink"), b.AddVertex(Max, "goal")
	b.AddEdge(m, sink, nil, "")
	b.AddEdge(m, goal, nil, "")
	b.AddEdge(sink, sink, nil, "")
	b.AddEdge(goal, goal, nil, "")
	bo := Objective{Kind: Buchi, Target: []int{goal}}
	bs := mustSolve(t, b, bo, Options{Chance: AlmostSure})
	if bs.Wins(m) || bs.Wins(sink) || !bs.Wins(goal) {
		t.Fatalf("values %v", bs.Values)
	}
	for name, f := range map[string]func(c *Certificate){
		"lost vertex at level 0":   func(c *Certificate) { c.Level[sink] = 0 },
		"won vertex at level 1":    func(c *Certificate) { c.Level[goal] = 1 },
		"sink a level above m":     func(c *Certificate) { c.Level[sink] = 2 },
		"sink ranked above m":      func(c *Certificate) { c.Rank[sink] = 5 },
		"levels missing":           func(c *Certificate) { c.Level = nil },
		"ranks short":              func(c *Certificate) { c.Rank = c.Rank[:2] },
		"negative rank":            func(c *Certificate) { c.Rank[m] = -1 },
		"target in a trap (level)": func(c *Certificate) { c.Level[goal], c.Rank[goal] = 1, 0 },
	} {
		c := cloneSol(bs)
		c.Certificate.Level = append([]int(nil), bs.Certificate.Level...)
		c.Certificate.Rank = append([]int(nil), bs.Certificate.Rank...)
		f(&c.Certificate)
		if name == "target in a trap (level)" {
			c.Values[goal] = new(big.Rat)
		}
		if Check(b, bo, AlmostSure, c) == nil {
			t.Errorf("%s: accepted", name)
		}
	}
	c := cloneSol(bs)
	c.MinStrategy[m] = 1 // Min goes to the goal: then m is not lost
	if Check(b, bo, AlmostSure, c) == nil {
		t.Error("Min's strategy into the won region accepted")
	}
	// a Random vertex claimed lost at rank 1 with no edge descending (both its outcomes are won)
	d := New()
	dr, g1, g2 := d.AddVertex(Random, "r"), d.AddVertex(Max, "g1"), d.AddVertex(Max, "g2")
	d.AddRandomEdge(dr, g1, nil, big.NewRat(1, 2), "")
	d.AddRandomEdge(dr, g2, nil, big.NewRat(1, 2), "")
	d.AddEdge(g1, g1, nil, "")
	d.AddEdge(g2, g2, nil, "")
	do := Objective{Kind: Buchi, Target: []int{g1, g2}}
	ds := mustSolve(t, d, do, Options{Chance: AlmostSure})
	forged := cloneSol(ds)
	forged.Values[dr] = new(big.Rat)
	forged.Certificate.Level, forged.Certificate.Rank = []int{1, 0, 0}, []int{1, 0, 0}
	if Check(d, do, AlmostSure, forged) == nil {
		t.Error("a Random vertex claimed lost without a descending outcome accepted")
	}
	// Max cycling between levels: x (trap of level 1) -> t (target, level 2) -> x. Both are won; a certificate
	// letting a trap's Max edge climb to a higher level would "prove" them lost.
	e := New()
	ex, et := e.AddVertex(Max, "x"), e.AddVertex(Max, "t")
	e.AddEdge(ex, et, nil, "")
	e.AddEdge(et, ex, nil, "")
	eo := Objective{Kind: Buchi, Target: []int{et}}
	es := mustSolve(t, e, eo, Options{Chance: AlmostSure})
	climb := cloneSol(es)
	climb.Values = []*big.Rat{new(big.Rat), new(big.Rat)}
	climb.Certificate.Level, climb.Certificate.Rank = []int{1, 2}, []int{0, 1}
	if Check(e, eo, AlmostSure, climb) == nil {
		t.Error("a trap whose Max edge climbs to a higher level accepted")
	}
	for _, k := range []Kind{CoBuchi, Parity, Reachability, Safety} {
		if _, err := Solve(a, Objective{Kind: k, Target: []int{tg}}, Options{Chance: AlmostSure}); err == nil {
			t.Errorf("%s under AlmostSure should be unsupported", k)
		}
	}
	// the certificate kind needs the Büchi question under AlmostSure
	if Check(a, Objective{Kind: CoBuchi, Target: []int{tg}}, AlmostSure, &Solution{Objective: Objective{Kind: CoBuchi, Target: []int{tg}},
		Chance: AlmostSure, Values: s.Values, MaxStrategy: s.MaxStrategy, MinStrategy: s.MinStrategy, Certificate: s.Certificate}) == nil {
		t.Error("almost_sure_buchi accepted for co-Büchi")
	}
}
