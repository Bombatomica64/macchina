package game

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

// The test oracle: enumerate every pair of positional strategies of a small arena, evaluate each pair's play or
// Markov chain exactly with code written here (not the solvers'), and take max over Max's strategies of min over
// Min's at every vertex (positional determinacy; min-max is asserted equal).

func oracleStrategies(a *Arena, o Owner) []Strategy {
	out := []Strategy{newStrategy(a.NumVertices())}
	for v := 0; v < a.NumVertices(); v++ {
		if a.Owner(v) != o {
			continue
		}
		var next []Strategy
		for _, s := range out {
			for _, e := range a.Out(v) {
				t := append(Strategy(nil), s...)
				t[v] = e
				next = append(next, t)
			}
		}
		out = next
	}
	return out
}

// oracleGauss solves m x = b (unique solution).
func oracleGauss(m [][]*big.Rat, b []*big.Rat) []*big.Rat {
	n := len(b)
	for c := 0; c < n; c++ {
		p := c
		for m[p][c].Sign() == 0 {
			p++
		}
		m[c], m[p], b[c], b[p] = m[p], m[c], b[p], b[c]
		for i := 0; i < n; i++ {
			if i == c || m[i][c].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Quo(m[i][c], m[c][c])
			for j := c; j < n; j++ {
				m[i][j] = new(big.Rat).Sub(m[i][j], new(big.Rat).Mul(f, m[c][j]))
			}
			b[i] = new(big.Rat).Sub(b[i], new(big.Rat).Mul(f, b[c]))
		}
	}
	x := make([]*big.Rat, n)
	for i := range x {
		x[i] = new(big.Rat).Quo(b[i], m[i][i])
	}
	return x
}

// pairEdges lists (edge, probability) played at v.
func pairEdges(a *Arena, v int, s, t Strategy) []int {
	switch a.Owner(v) {
	case Max:
		return []int{s[v]}
	case Min:
		return []int{t[v]}
	}
	return a.Out(v)
}

func edgeProb(a *Arena, e int) *big.Rat {
	if p := a.Edge(e).Prob; p != nil {
		return p
	}
	return big.NewRat(1, 1)
}

// payoff evaluates the pair (s, t) from every vertex.
func payoff(a *Arena, obj Objective, s, t Strategy) []*big.Rat {
	n := a.NumVertices()
	target := setOf(n, obj.Target)
	switch obj.Kind {
	case Discounted:
		m := make([][]*big.Rat, n)
		b := make([]*big.Rat, n)
		for v := 0; v < n; v++ {
			m[v] = make([]*big.Rat, n)
			for j := range m[v] {
				m[v][j] = new(big.Rat)
			}
			m[v][v].SetInt64(1)
			b[v] = new(big.Rat)
			for _, e := range pairEdges(a, v, s, t) {
				p := edgeProb(a, e)
				b[v].Add(b[v], new(big.Rat).Mul(p, a.Edge(e).Weight))
				to := a.Edge(e).To
				m[v][to].Sub(m[v][to], new(big.Rat).Mul(p, obj.Lambda))
			}
		}
		return oracleGauss(m, b)
	case StochasticReach:
		// vertices that reach the target in the chain; target made absorbing
		can := append([]bool(nil), target...)
		for changed := true; changed; {
			changed = false
			for v := 0; v < n; v++ {
				if can[v] {
					continue
				}
				for _, e := range pairEdges(a, v, s, t) {
					if can[a.Edge(e).To] {
						can[v], changed = true, true
						break
					}
				}
			}
		}
		m := make([][]*big.Rat, n)
		b := make([]*big.Rat, n)
		for v := 0; v < n; v++ {
			m[v] = make([]*big.Rat, n)
			for j := range m[v] {
				m[v][j] = new(big.Rat)
			}
			m[v][v].SetInt64(1)
			b[v] = new(big.Rat)
			if target[v] {
				b[v].SetInt64(1)
				continue
			}
			if !can[v] {
				continue
			}
			for _, e := range pairEdges(a, v, s, t) {
				to := a.Edge(e).To
				m[v][to].Sub(m[v][to], edgeProb(a, e))
			}
		}
		return oracleGauss(m, b)
	}
	// deterministic plays: follow the lasso
	out := make([]*big.Rat, n)
	for start := 0; start < n; start++ {
		var path, edges []int
		pos := map[int]int{}
		v := start
		for {
			if _, seen := pos[v]; seen {
				break
			}
			pos[v] = len(path)
			path = append(path, v)
			e := pairEdges(a, v, s, t)[0]
			edges = append(edges, e)
			v = a.Edge(e).To
		}
		loop := pos[v]
		switch obj.Kind {
		case MeanPayoff:
			sum := new(big.Rat)
			for _, e := range edges[loop:] {
				sum.Add(sum, a.Edge(e).Weight)
			}
			out[start] = sum.Quo(sum, big.NewRat(int64(len(edges)-loop), 1))
		case Reachability, Safety:
			hit := false
			for _, u := range path {
				hit = hit || target[u] != (obj.Kind == Safety)
			}
			if hit == (obj.Kind == Reachability) {
				out[start] = big.NewRat(1, 1)
			} else {
				out[start] = new(big.Rat)
			}
		default: // parity kinds
			pr := priorities(a, obj)
			top := -1
			for _, u := range path[loop:] {
				top = max(top, pr[u])
			}
			out[start] = big.NewRat(int64(1-top%2), 1)
		}
	}
	return out
}

func oracleValues(t *testing.T, a *Arena, obj Objective) []*big.Rat {
	n := a.NumVertices()
	maxS, minS := oracleStrategies(a, Max), oracleStrategies(a, Min)
	pay := make([][][]*big.Rat, len(maxS))
	for i, s := range maxS {
		pay[i] = make([][]*big.Rat, len(minS))
		for j, tt := range minS {
			pay[i][j] = payoff(a, obj, s, tt)
		}
	}
	vals := make([]*big.Rat, n)
	for v := 0; v < n; v++ {
		var maxmin, minmax *big.Rat
		for i := range maxS {
			var lo *big.Rat
			for j := range minS {
				if x := pay[i][j][v]; lo == nil || x.Cmp(lo) < 0 {
					lo = x
				}
			}
			if maxmin == nil || lo.Cmp(maxmin) > 0 {
				maxmin = lo
			}
		}
		for j := range minS {
			var hi *big.Rat
			for i := range maxS {
				if x := pay[i][j][v]; hi == nil || x.Cmp(hi) > 0 {
					hi = x
				}
			}
			if minmax == nil || hi.Cmp(minmax) < 0 {
				minmax = hi
			}
		}
		if maxmin.Cmp(minmax) != 0 {
			t.Fatalf("oracle: max-min %s != min-max %s at %d (no positional determinacy?)", maxmin.RatString(), minmax.RatString(), v)
		}
		vals[v] = maxmin
	}
	return vals
}

// randomArena builds a random arena with n vertices, out-degree 1..maxDeg, small integer weights, optional
// Random vertices with probabilities in {1/2, 1/3, 2/3, ...}, and priorities 0..3.
func randomArena(rng *rand.Rand, n, maxDeg int, random bool) *Arena {
	a := New()
	for v := 0; v < n; v++ {
		o := Owner(rng.IntN(2))
		if random && rng.IntN(3) == 0 {
			o = Random
		}
		a.AddVertex(o, "")
		a.SetPriority(v, rng.IntN(4))
	}
	for v := 0; v < n; v++ {
		deg := 1 + rng.IntN(maxDeg)
		if a.Owner(v) == Random && deg == 1 {
			deg = 2
		}
		succ := rng.Perm(n)[:min(deg, n)]
		if a.Owner(v) == Random {
			k := len(succ)
			rest := big.NewRat(1, 1)
			for i, u := range succ {
				p := new(big.Rat).Set(rest)
				if i < k-1 {
					p = big.NewRat(1, int64(k+rng.IntN(2)))
					rest = new(big.Rat).Sub(rest, p)
				}
				a.AddRandomEdge(v, u, big.NewRat(rng.Int64N(7)-3, 1), p, "")
			}
			continue
		}
		for _, u := range succ {
			a.AddEdge(v, u, big.NewRat(rng.Int64N(7)-3, 1+rng.Int64N(2)), "")
		}
	}
	return a
}

func sameValues(t *testing.T, label string, got, want []*big.Rat) {
	t.Helper()
	for v := range want {
		if got[v].Cmp(want[v]) != 0 {
			t.Fatalf("%s: vertex %d value %s, oracle %s", label, v, got[v].RatString(), want[v].RatString())
		}
	}
}

// Exhaustive comparison with the oracle on random small arenas, every objective, both methods where they apply.
func TestAgainstOracle(t *testing.T) {
	rng := rand.New(rand.NewPCG(7, 8))
	trials := 40
	if testing.Short() {
		trials = 12
	}
	for trial := 0; trial < trials; trial++ {
		n := 2 + rng.IntN(4)
		det := randomArena(rng, n, 2, false)
		sto := randomArena(rng, n, 2, true)
		target := []int{rng.IntN(n)}
		lambda := []*big.Rat{big.NewRat(1, 2), big.NewRat(9, 10), big.NewRat(99, 100)}[rng.IntN(3)]
		cases := []struct {
			a   *Arena
			obj Objective
		}{
			{det, Objective{Kind: Discounted, Lambda: lambda}},
			{sto, Objective{Kind: Discounted, Lambda: lambda}},
			{det, Objective{Kind: MeanPayoff}},
			{det, Objective{Kind: Parity}},
			{det, Objective{Kind: Buchi, Target: target}},
			{det, Objective{Kind: CoBuchi, Target: target}},
			{det, Objective{Kind: Reachability, Target: target}},
			{det, Objective{Kind: Safety, Target: []int{0, n - 1}}},
			{sto, Objective{Kind: StochasticReach, Target: target}},
		}
		for _, c := range cases {
			want := oracleValues(t, c.a, c.obj)
			methods := []Method{StrategyIteration}
			if c.obj.Kind == Discounted || (c.obj.Kind == MeanPayoff && trial%4 == 0) {
				methods = append(methods, Halving)
			}
			for _, m := range methods {
				s, err := Solve(c.a, c.obj, Options{Method: m})
				if err != nil {
					t.Fatalf("trial %d %s %s: %v", trial, c.obj.Kind, m, err)
				}
				sameValues(t, string(c.obj.Kind)+"/"+m.String(), s.Values, want)
			}
		}
	}
}

// Probabilistic reachability and safety on stochastic arenas equal stochastic reachability (safety through the
// complement with roles swapped), and sure winning (Chance: Adversarial) is a lower bound.
func TestChanceReadings(t *testing.T) {
	rng := rand.New(rand.NewPCG(9, 10))
	for trial := 0; trial < 15; trial++ {
		n := 3 + rng.IntN(3)
		a := randomArena(rng, n, 2, true)
		target := []int{rng.IntN(n)}
		p, err := Solve(a, Objective{Kind: Reachability, Target: target}, Options{})
		if err != nil {
			t.Fatal(err)
		}
		sameValues(t, "reachability vs oracle", p.Values, oracleValues(t, a, Objective{Kind: StochasticReach, Target: target}))
		sure, err := Solve(a, Objective{Kind: Reachability, Target: target}, Options{Chance: Adversarial})
		if err != nil {
			t.Fatal(err)
		}
		coop, err := Solve(a, Objective{Kind: Reachability, Target: target}, Options{Chance: Cooperative})
		if err != nil {
			t.Fatal(err)
		}
		for v := 0; v < n; v++ {
			if sure.Values[v].Cmp(p.Values[v]) > 0 || p.Values[v].Sign() > 0 && coop.Values[v].Sign() == 0 {
				t.Fatalf("vertex %d: sure %s, probabilistic %s, cooperative %s", v, sure.Values[v].RatString(), p.Values[v].RatString(), coop.Values[v].RatString())
			}
		}
		if _, err := Solve(a, Objective{Kind: Parity}, Options{}); a.Deterministic() == (err != nil) {
			t.Fatalf("stochastic parity: err=%v on deterministic=%v", err, a.Deterministic())
		}
	}
}
