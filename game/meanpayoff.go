package game

import (
	"fmt"
	"math/big"

	"github.com/Bombatomica64/macchina/lp"
)

// Mean-payoff games (and reachability-type objectives through their mean-payoff encoding), deterministic or
// stochastic.
//
// The paper reaches mean payoff by Blackwell optimality: discounted games with discount tending to one, solved
// symbolically over rational functions of t (Sections 6.1-6.3). That machinery is not implemented; instead
// (reference route, as allowed by spec/ALGORITHM_SPECIFICATIONS.md D):
//
//   - candidate strategies come from the discounted game at a discount close to one (strategy iteration, or the
//     paper's halving with Options.Method = Halving). On deterministic arenas the Zwick-Paterson discount
//     1 - 1/(4 n^3 W) (W the largest integer weight after clearing denominators) is known to suffice; smaller
//     discounts are tried first because they keep numbers short. On stochastic arenas no bound is used: discounts
//     1 - 1/(n 2^k) are tried in turn, and Blackwell optimality guarantees some discount works.
//   - a candidate is accepted only with a proof: the gain g of its Markov chain (exact multichain evaluation) and
//     biases h_lower, h_upper found by two feasibility LPs such that v_i <= P_a v, v_i + h_i <= r_a + P_a h for all
//     actions of the Min-MDP with Max's strategy fixed (so Max's strategy guarantees at least g) and the reversed
//     inequalities for the Max-MDP with Min's fixed. That is the gain_bias certificate Check verifies.
//
// So the values are exact and certified; termination on stochastic arenas relies on Blackwell optimality within the
// tried discounts (an UnsupportedError reports the rare case where it is not reached).

const maxDiscountTrials = 48

// zpLambda is the Zwick-Paterson discount for a deterministic arena.
func zpLambda(a *Arena) *big.Rat {
	l := big.NewInt(1)
	for _, e := range a.edges {
		d := e.Weight.Denom()
		g := new(big.Int).GCD(nil, nil, l, d)
		l.Mul(l, new(big.Int).Quo(d, g))
	}
	W := big.NewInt(1)
	for _, e := range a.edges {
		x := new(big.Int).Mul(e.Weight.Num(), new(big.Int).Quo(l, e.Weight.Denom()))
		x.Abs(x)
		if x.Cmp(W) > 0 {
			W = x
		}
	}
	n := big.NewInt(int64(a.NumVertices()))
	den := new(big.Int).Mul(big.NewInt(4), new(big.Int).Exp(n, big.NewInt(3), nil))
	den.Mul(den, W)
	return new(big.Rat).Sub(big.NewRat(1, 1), new(big.Rat).SetFrac(big.NewInt(1), den))
}

func solveMeanPayoff(a *Arena, opt Options) (*Solution, error) {
	s := &Solution{}
	if err := meanPayoffCore(a, opt, s); err != nil {
		return nil, err
	}
	return s, nil
}

// meanPayoffCore fills s with certified values, strategies and the gain_bias certificate.
func meanPayoffCore(a *Arena, opt Options, s *Solution) error {
	n := int64(a.NumVertices())
	var zp *big.Rat
	if a.Deterministic() {
		zp = zpLambda(a)
	}
	for k := 1; k <= maxDiscountTrials; k++ {
		lambda := new(big.Rat).Sub(big.NewRat(1, 1), new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(n), uint(k))))
		last := false
		if zp != nil && lambda.Cmp(zp) >= 0 {
			lambda, last = zp, true
		}
		s.Stats.Discounts++
		var smax, smin Strategy
		var err error
		switch opt.Method {
		case Halving:
			_, smax, smin, err = discountedHalving(a, lambda, opt, &s.Stats)
		default:
			_, smax, smin, err = discountedSI(a, lambda, opt, &s.Stats)
		}
		if err != nil {
			return err
		}
		g, err := chainGain(a, smax, smin, &s.Stats)
		if err != nil {
			return err
		}
		hl, hu, err := gainBias(a, g, smax, smin, opt, &s.Stats)
		if err == nil {
			s.Values, s.MaxStrategy, s.MinStrategy = g, smax, smin
			s.Certificate = Certificate{Kind: CertGainBias, HLower: hl, HUpper: hu}
			return nil
		}
		if !isNoCertificate(err) {
			return err
		}
		if last {
			return fmt.Errorf("game: the Zwick-Paterson discount produced strategies without a gain/bias certificate")
		}
	}
	return lp.Unsupported("no discount 1 - 1/(n 2^k), k <= %d, gave Blackwell-optimal strategies", maxDiscountTrials)
}

type noCertificate struct{ why string }

func (e *noCertificate) Error() string { return "no gain/bias certificate: " + e.why }

func isNoCertificate(err error) bool {
	_, ok := err.(*noCertificate)
	return ok
}

// solveReachType solves reachability, safety or stochastic reachability as Max's optimal probability, through the
// mean-payoff encoding.
func solveReachType(a *Arena, obj Objective, opt Options) (*Solution, error) {
	kind := obj.Kind
	if kind == StochasticReach {
		kind = Reachability
	}
	enc := encodeReach(a, kind, obj.Target)
	es := &Solution{}
	if err := meanPayoffCore(enc, opt, es); err != nil {
		return nil, err
	}
	return &Solution{
		Values:      es.Values,
		MaxStrategy: translate(enc, a, es.MaxStrategy, Max),
		MinStrategy: translate(enc, a, es.MinStrategy, Min),
		Certificate: es.Certificate,
		Stats:       es.Stats,
	}, nil
}

// chainGain returns the gain (long-run average reward) of every vertex in the Markov chain of the pair: in each
// closed class the stationary distribution's average reward, elsewhere the absorption-weighted average.
func chainGain(a *Arena, smax, smin Strategy, st *Stats) ([]*big.Rat, error) {
	n := a.NumVertices()
	succ := make([][]int, n)
	reward := make([]*big.Rat, n)
	P := make([]map[int]*big.Rat, n)
	t := new(big.Rat)
	for v := 0; v < n; v++ {
		P[v] = map[int]*big.Rat{}
		reward[v] = new(big.Rat)
		for _, e := range a.chosen(v, smax, smin) {
			ed := a.edges[e]
			p := a.prob(e)
			if P[v][ed.To] == nil {
				P[v][ed.To] = new(big.Rat)
				succ[v] = append(succ[v], ed.To)
			}
			P[v][ed.To].Add(P[v][ed.To], p)
			reward[v].Add(reward[v], t.Mul(p, ed.Weight))
		}
	}
	comp := sccs(n, succ)
	closed := map[int]bool{}
	members := map[int][]int{}
	for v := 0; v < n; v++ {
		members[comp[v]] = append(members[comp[v]], v)
	}
	for c, vs := range members {
		closed[c] = true
		for _, v := range vs {
			for _, u := range succ[v] {
				if comp[u] != c {
					closed[c] = false
				}
			}
		}
	}
	g := make([]*big.Rat, n)
	for c, vs := range members {
		if !closed[c] {
			continue
		}
		k := len(vs)
		idx := map[int]int{}
		for i, v := range vs {
			idx[v] = i
		}
		// pi (I - P) = 0 for all but the last column, sum pi = 1
		m := make([][]*big.Rat, k)
		rhs := make([]*big.Rat, k)
		for j := 0; j < k; j++ {
			m[j] = zeroVec(k)
			rhs[j] = new(big.Rat)
			if j == k-1 {
				for i := range m[j] {
					m[j][i].SetInt64(1)
				}
				rhs[j].SetInt64(1)
				continue
			}
			m[j][j].SetInt64(1)
			for i, v := range vs {
				if p := P[v][vs[j]]; p != nil {
					m[j][i].Sub(m[j][i], p)
				}
			}
		}
		st.LinearSystems++
		pi, err := solveLinear(m, rhs)
		if err != nil {
			return nil, err
		}
		gc := new(big.Rat)
		for i, v := range vs {
			gc.Add(gc, t.Mul(pi[i], reward[v]))
		}
		for _, v := range vs {
			g[v] = new(big.Rat).Set(gc)
		}
	}
	var trans []int
	tidx := map[int]int{}
	for v := 0; v < n; v++ {
		if g[v] == nil {
			tidx[v] = len(trans)
			trans = append(trans, v)
		}
	}
	if len(trans) > 0 {
		k := len(trans)
		m := make([][]*big.Rat, k)
		rhs := make([]*big.Rat, k)
		for i, v := range trans {
			m[i] = zeroVec(k)
			m[i][i].SetInt64(1)
			rhs[i] = new(big.Rat)
			for u, p := range P[v] {
				if j, ok := tidx[u]; ok {
					m[i][j].Sub(m[i][j], p)
				} else {
					rhs[i].Add(rhs[i], t.Mul(p, g[u]))
				}
			}
		}
		st.LinearSystems++
		x, err := solveLinear(m, rhs)
		if err != nil {
			return nil, err
		}
		for i, v := range trans {
			g[v] = x[i]
		}
	}
	return g, nil
}

// sccs returns the strongly connected component of each vertex (Tarjan, iterative).
func sccs(n int, succ [][]int) []int {
	index := make([]int, n)
	low := make([]int, n)
	onStack := make([]bool, n)
	comp := make([]int, n)
	for i := range index {
		index[i] = -1
	}
	var stack []int
	next, ncomp := 0, 0
	type frame struct{ v, i int }
	for root := 0; root < n; root++ {
		if index[root] >= 0 {
			continue
		}
		call := []frame{{root, 0}}
		index[root], low[root] = next, next
		next++
		stack = append(stack, root)
		onStack[root] = true
		for len(call) > 0 {
			f := &call[len(call)-1]
			if f.i < len(succ[f.v]) {
				u := succ[f.v][f.i]
				f.i++
				if index[u] < 0 {
					index[u], low[u] = next, next
					next++
					stack = append(stack, u)
					onStack[u] = true
					call = append(call, frame{u, 0})
				} else if onStack[u] {
					low[f.v] = min(low[f.v], index[u])
				}
				continue
			}
			v := f.v
			call = call[:len(call)-1]
			if len(call) > 0 {
				p := call[len(call)-1].v
				low[p] = min(low[p], low[v])
			}
			if low[v] == index[v] {
				for {
					u := stack[len(stack)-1]
					stack = stack[:len(stack)-1]
					onStack[u] = false
					comp[u] = ncomp
					if u == v {
						break
					}
				}
				ncomp++
			}
		}
	}
	return comp
}

// gainBias finds the biases of the gain_bias certificate for values g: h_lower for the Min-MDP with smax fixed,
// h_upper for the Max-MDP with smin fixed, each by one feasibility LP. A *noCertificate error means g is not the
// value of that pair (a gain inequality fails or a bias LP is infeasible).
func gainBias(a *Arena, g []*big.Rat, smax, smin Strategy, opt Options, st *Stats) (hl, hu []*big.Rat, err error) {
	acts := actions(a)
	side := func(fixed Strategy, free Owner) ([]*big.Rat, error) {
		n := a.NumVertices()
		p := &lp.Problem{C: zeroVec(n)}
		sgn := ratI(1) // lower (free Min): h_i - P_a h <= r_a - g_i
		if free == Max {
			sgn = ratI(-1) // upper: -h_i + P_a h <= g_i - r_a
		}
		for v := 0; v < n; v++ {
			for _, ac := range acts[v] {
				if o := a.Owner(v); o != Random && o != free && ac.edges[0] != fixed[v] {
					continue
				}
				d := new(big.Rat).Sub(a.pdot(ac, g), g[v])
				if d.Mul(d, sgn).Sign() < 0 {
					return nil, &noCertificate{fmt.Sprintf("gain inequality fails at vertex %d", v)}
				}
				row := zeroVec(n)
				row[v].SetInt64(1)
				a.prow(ac, ratI(-1), row)
				for j := range row {
					row[j].Mul(row[j], sgn)
				}
				rhs := new(big.Rat).Sub(a.reward(ac), g[v])
				p.A = append(p.A, row)
				p.B = append(p.B, rhs.Mul(rhs, sgn))
			}
		}
		r, err := lp.Solve(p, opt.LP)
		if err != nil {
			return nil, err
		}
		st.LPs++
		st.LP.Add(r.Stats)
		if r.Status == lp.Infeasible {
			return nil, &noCertificate{"bias LP infeasible"}
		}
		return r.X, nil
	}
	if hl, err = side(smax, Min); err != nil {
		return nil, nil, err
	}
	if hu, err = side(smin, Max); err != nil {
		return nil, nil, err
	}
	return hl, hu, nil
}
