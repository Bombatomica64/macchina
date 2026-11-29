package kvasir

import (
	"math/big"
	"math/rand/v2"
	"slices"
	"testing"
)

// brute is a reference QuantSolver for tiny arenas: every pair of positional strategies, each a Markov chain solved
// exactly (reachability: a linear system; mean payoff, without chance: the lasso's cycle). The value is max over Max's
// strategies of min over Min's (both games are positionally determined).
type brute struct{}

func (brute) enumerate(g *convGraph, owner Owner, f func([]int)) {
	var vs []int
	for v := range g.owner {
		if g.owner[v] == owner {
			vs = append(vs, v)
		}
	}
	s := make([]int, len(g.owner))
	for {
		f(s)
		i := 0
		for ; i < len(vs); i++ {
			if s[vs[i]]++; s[vs[i]] < len(g.out[vs[i]]) {
				break
			}
			s[vs[i]] = 0
		}
		if i == len(vs) {
			return
		}
	}
}

// solveGame: val(σ, τ) per vertex, the value, and strategies optimal from every vertex at once.
func (b brute) solveGame(g *convGraph, val func(sigma, tau []int) []*big.Rat) QuantOutcome {
	n := len(g.owner)
	type strat []int
	var sigmas, taus []strat
	b.enumerate(g, Max, func(s []int) { sigmas = append(sigmas, slices.Clone(s)) })
	b.enumerate(g, Min, func(s []int) { taus = append(taus, slices.Clone(s)) })
	table := make([][][]*big.Rat, len(sigmas))
	for i, s := range sigmas {
		for _, t := range taus {
			table[i] = append(table[i], val(s, t))
		}
	}
	value := make([]*big.Rat, n)
	guar := make([][]*big.Rat, len(sigmas)) // min over τ, per σ, per vertex
	for i := range sigmas {
		guar[i] = make([]*big.Rat, n)
		for v := range n {
			for j := range taus {
				if guar[i][v] == nil || table[i][j][v].Cmp(guar[i][v]) < 0 {
					guar[i][v] = table[i][j][v]
				}
			}
			if value[v] == nil || guar[i][v].Cmp(value[v]) > 0 {
				value[v] = guar[i][v]
			}
		}
	}
	o := QuantOutcome{Values: map[int]*big.Rat{}, StrategyMax: map[int]int{}, StrategyMin: map[int]int{}}
	for v := range n {
		o.Values[v] = value[v]
	}
	for i, s := range sigmas {
		if slices.EqualFunc(guar[i], value, func(a, b *big.Rat) bool { return a.Cmp(b) == 0 }) {
			for v := range n {
				if g.owner[v] == Max {
					o.StrategyMax[v] = g.out[v][s[v]].To
				}
			}
			break
		}
	}
	for j, t := range taus {
		ok := true
		for v := range n {
			for i := range sigmas {
				if table[i][j][v].Cmp(value[v]) > 0 {
					ok = false
				}
			}
		}
		if ok {
			for v := range n {
				if g.owner[v] == Min {
					o.StrategyMin[v] = g.out[v][t[v]].To
				}
			}
			break
		}
	}
	return o
}

func (b brute) StochasticReach(c ConvArena, target []int) (QuantOutcome, error) {
	g, err := parseConv(c)
	if err != nil {
		return QuantOutcome{}, err
	}
	n := len(g.owner)
	isT := make([]bool, n)
	for _, t := range target {
		isT[t] = true
	}
	return b.solveGame(g, func(sigma, tau []int) []*big.Rat {
		succ := func(v int) []QEdge {
			switch g.owner[v] {
			case Max:
				return []QEdge{{To: g.out[v][sigma[v]].To, Prob: big.NewRat(1, 1)}}
			case Min:
				return []QEdge{{To: g.out[v][tau[v]].To, Prob: big.NewRat(1, 1)}}
			}
			return g.out[v]
		}
		// vertices that reach the target
		can := slices.Clone(isT)
		for changed := true; changed; {
			changed = false
			for v := range n {
				if !can[v] && slices.ContainsFunc(succ(v), func(e QEdge) bool { return can[e.To] }) {
					can[v], changed = true, true
				}
			}
		}
		// x_v = Σ p x_w over the vertices that can, not targets: Gaussian elimination
		var idx []int
		pos := map[int]int{}
		for v := range n {
			if can[v] && !isT[v] {
				pos[v] = len(idx)
				idx = append(idx, v)
			}
		}
		m := len(idx)
		A := make([][]*big.Rat, m)
		for i, v := range idx {
			A[i] = make([]*big.Rat, m+1)
			for j := range A[i] {
				A[i][j] = new(big.Rat)
			}
			A[i][i].SetInt64(1)
			for _, e := range succ(v) {
				if isT[e.To] {
					A[i][m].Add(A[i][m], e.Prob)
				} else if j, ok := pos[e.To]; ok {
					A[i][j].Sub(A[i][j], e.Prob)
				}
			}
		}
		for c := range m {
			p := c
			for A[p][c].Sign() == 0 {
				p++
			}
			A[c], A[p] = A[p], A[c]
			for r := range m {
				if r == c || A[r][c].Sign() == 0 {
					continue
				}
				f := new(big.Rat).Quo(A[r][c], A[c][c])
				for k := c; k <= m; k++ {
					A[r][k].Sub(A[r][k], new(big.Rat).Mul(f, A[c][k]))
				}
			}
		}
		out := make([]*big.Rat, n)
		for v := range n {
			switch {
			case isT[v]:
				out[v] = big.NewRat(1, 1)
			case can[v]:
				i := pos[v]
				out[v] = new(big.Rat).Quo(A[i][m], A[i][i])
			default:
				out[v] = new(big.Rat)
			}
		}
		return out
	}), nil
}

func (b brute) MeanPayoff(c ConvArena) (QuantOutcome, error) {
	g, err := parseConv(c)
	if err != nil {
		return QuantOutcome{}, err
	}
	n := len(g.owner)
	return b.solveGame(g, func(sigma, tau []int) []*big.Rat {
		next := func(v int) QEdge {
			if g.owner[v] == Max {
				return g.out[v][sigma[v]]
			}
			return g.out[v][tau[v]]
		}
		out := make([]*big.Rat, n)
		for v := range n {
			at := map[int]int{}
			var ws []*big.Rat
			u := v
			for {
				if i, ok := at[u]; ok {
					sum := new(big.Rat)
					for _, w := range ws[i:] {
						sum.Add(sum, w)
					}
					out[v] = sum.Quo(sum, big.NewRat(int64(len(ws)-i), 1))
					break
				}
				at[u] = len(ws)
				e := next(u)
				ws = append(ws, e.Weight)
				u = e.To
			}
		}
		return out
	}), nil
}

// randomQ is a tiny quantitative arena: acyclic but for absorbing loops (acyclic) or anything (with chance only in
// reachability).
func randomQ(r *rand.Rand, acyclic, chance bool) *QArena {
	n := 2 + r.IntN(6)
	q := &QArena{Owner: make([]Owner, n), Out: make([][]QEdge, n), Target: make([]bool, n), Init: []int{0}}
	for v := range n {
		q.Owner[v] = Owner(r.IntN(2))
		if chance && r.IntN(3) == 0 {
			q.Owner[v] = Random
		}
		lo := 0
		if acyclic {
			lo = v + 1
		}
		if lo >= n || r.IntN(5) == 0 {
			q.Out[v] = []QEdge{{To: v, Weight: new(big.Rat)}}
			q.Target[v] = r.IntN(2) == 0
			if q.Owner[v] == Random {
				q.Out[v][0].Prob = big.NewRat(1, 1)
			}
			continue
		}
		k := 1 + r.IntN(3)
		if q.Owner[v] == Random {
			k = 1 + r.IntN(2)
		}
		for range k {
			e := QEdge{To: lo + r.IntN(n-lo), Weight: big.NewRat(int64(r.IntN(7)-3), 1)}
			if slices.ContainsFunc(q.Out[v], func(x QEdge) bool { return x.To == e.To }) {
				continue
			}
			q.Out[v] = append(q.Out[v], e)
		}
		if q.Owner[v] == Random {
			for i := range q.Out[v] {
				q.Out[v][i].Prob = big.NewRat(1, int64(len(q.Out[v])))
			}
		}
	}
	return q
}

func targets(q *QArena) []int {
	var t []int
	for v, x := range q.Target {
		if x {
			t = append(t, v)
		}
	}
	return t
}

func TestReachSolversAgreeAndCertify(t *testing.T) {
	for seed := range uint64(1500) {
		r := rand.New(rand.NewPCG(seed, 11))
		acyclic := r.IntN(2) == 0
		q := randomQ(r, acyclic, true)
		for v := range q.Target { // targets absorb
			if q.Target[v] {
				q.Out[v] = []QEdge{{To: v, Weight: new(big.Rat), Prob: q.Out[v][0].Prob}}
				if q.Owner[v] == Random {
					q.Out[v][0].Prob = big.NewRat(1, 1)
				}
			}
		}
		ref, err := brute{}.StochasticReach(q.Conv(), targets(q))
		if err != nil {
			t.Fatal(err)
		}
		if err := CheckReach(q, ref); err != nil {
			t.Fatalf("seed %d: the reference fails the checker: %v", seed, err)
		}
		if acyclic {
			o, err := AcyclicSolver{}.StochasticReach(q.Conv(), targets(q))
			if err != nil {
				t.Fatalf("seed %d: %v", seed, err)
			}
			if err := CheckReach(q, o); err != nil {
				t.Fatalf("seed %d: %v", seed, err)
			}
			for v := range q.Owner {
				if o.Values[v].Cmp(ref.Values[v]) != 0 {
					t.Fatalf("seed %d vertex %d: acyclic %s, brute %s", seed, v, o.Values[v].RatString(), ref.Values[v].RatString())
				}
			}
		}
		// a planted mistake: one value off by 1/7 fails the check
		v := r.IntN(len(q.Owner))
		bad := QuantOutcome{Values: map[int]*big.Rat{}, StrategyMax: ref.StrategyMax, StrategyMin: ref.StrategyMin}
		for u, x := range ref.Values {
			bad.Values[u] = x
		}
		d := big.NewRat(1, 7)
		if bad.Values[v].Cmp(big.NewRat(1, 2)) > 0 {
			d.Neg(d)
		}
		bad.Values[v] = new(big.Rat).Add(bad.Values[v], d)
		if CheckReach(q, bad) == nil {
			t.Fatalf("seed %d: a value off by %s at %d passed", seed, d.RatString(), v)
		}
	}
}

func TestMeanPayoffSolversAgreeAndCertify(t *testing.T) {
	for seed := range uint64(1500) {
		r := rand.New(rand.NewPCG(seed, 13))
		q := randomQ(r, false, false)
		ref, err := brute{}.MeanPayoff(q.Conv())
		if err != nil {
			t.Fatal(err)
		}
		if err := CheckMeanPayoff(q, ref); err != nil {
			t.Fatalf("seed %d: the reference fails the checker: %v", seed, err)
		}
		v := r.IntN(len(q.Owner))
		bad := QuantOutcome{Values: map[int]*big.Rat{}, StrategyMax: ref.StrategyMax, StrategyMin: ref.StrategyMin}
		for u, x := range ref.Values {
			bad.Values[u] = x
		}
		bad.Values[v] = new(big.Rat).Add(bad.Values[v], big.NewRat(1, 9))
		if CheckMeanPayoff(q, bad) == nil {
			t.Fatalf("seed %d: a value off at %d passed", seed, v)
		}
	}
	// hub-shaped arenas for the acyclic solver: a DAG whose sinks return to vertex 0
	for seed := range uint64(1500) {
		r := rand.New(rand.NewPCG(seed, 17))
		q := randomQ(r, true, false)
		for v := range q.Owner {
			if len(q.Out[v]) == 1 && q.Out[v][0].To == v {
				q.Out[v] = []QEdge{{To: 0, Weight: big.NewRat(int64(r.IntN(5)-2), 1)}}
			}
		}
		ref, _ := brute{}.MeanPayoff(q.Conv())
		o, err := AcyclicSolver{}.MeanPayoff(q.Conv())
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		if err := CheckMeanPayoff(q, o); err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		for v := range q.Owner {
			if o.Values[v].Cmp(ref.Values[v]) != 0 {
				t.Fatalf("seed %d vertex %d: acyclic %s, brute %s", seed, v, o.Values[v].RatString(), ref.Values[v].RatString())
			}
		}
	}
}
