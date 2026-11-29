package game

import (
	"fmt"
	"math/big"

	"github.com/Bombatomica64/macchina/lp"
)

// Discounted games: the value satisfies the Shapley equations
//
//	v_i = max/min over edges e of i of (w_e + lambda v_{to(e)})      at Max / Min vertices
//	v_i = sum_e p_e (w_e + lambda v_{to(e)})                        at Random vertices
//
// (the paper's operator (6.1) with a uniform discount beta_e = lambda). The baseline is two-level strategy
// iteration (Hoffman-Karp): Max improves its strategy against Min's best response, which Min computes by its own
// policy iteration; every evaluation solves the linear system of a fixed strategy pair exactly.

// solveLinear returns the unique solution of m x = b (m square, invertible) by exact elimination.
func solveLinear(m [][]*big.Rat, b []*big.Rat) ([]*big.Rat, error) {
	n := len(m)
	aug := make([][]*big.Rat, n)
	for i := range m {
		aug[i] = make([]*big.Rat, n+1)
		for j := 0; j < n; j++ {
			aug[i][j] = new(big.Rat).Set(m[i][j])
		}
		aug[i][n] = new(big.Rat).Set(b[i])
	}
	t := new(big.Rat)
	for c := 0; c < n; c++ {
		p := -1
		for i := c; i < n; i++ {
			if aug[i][c].Sign() != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			return nil, fmt.Errorf("game: singular policy system")
		}
		aug[c], aug[p] = aug[p], aug[c]
		inv := new(big.Rat).Inv(aug[c][c])
		for j := c; j <= n; j++ {
			aug[c][j].Mul(aug[c][j], inv)
		}
		for i := 0; i < n; i++ {
			if i == c || aug[i][c].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Set(aug[i][c])
			for j := c; j <= n; j++ {
				if aug[c][j].Sign() != 0 {
					aug[i][j].Sub(aug[i][j], t.Mul(f, aug[c][j]))
				}
			}
		}
	}
	x := make([]*big.Rat, n)
	for i := range x {
		x[i] = aug[i][n]
	}
	return x, nil
}

// chosen returns the edges played at v under the pair (smax, smin) with their probabilities (1 for a choice).
func (a *Arena) chosen(v int, smax, smin Strategy) []int {
	switch a.Owner(v) {
	case Max:
		return []int{smax[v]}
	case Min:
		return []int{smin[v]}
	}
	return a.out[v]
}

func (a *Arena) prob(e int) *big.Rat {
	if p := a.edges[e].Prob; p != nil {
		return p
	}
	return ratI(1)
}

// evalDiscounted solves v = r + lambda P v for the Markov chain of the pair (smax, smin), by sparse elimination
// (I - lambda P is strictly diagonally dominant).
func evalDiscounted(a *Arena, lambda *big.Rat, smax, smin Strategy, st *Stats) ([]*big.Rat, error) {
	n := a.NumVertices()
	rows := make([]sparseRow, n)
	b := make([]*big.Rat, n)
	t := new(big.Rat)
	for v := 0; v < n; v++ {
		rows[v] = sparseRow{v: ratI(1)}
		b[v] = new(big.Rat)
		for _, e := range a.chosen(v, smax, smin) {
			ed := a.edges[e]
			p := a.prob(e)
			b[v].Add(b[v], t.Mul(p, ed.Weight))
			q := new(big.Rat).Mul(p, lambda)
			if x, ok := rows[v][ed.To]; ok {
				x.Sub(x, q)
			} else {
				rows[v][ed.To] = q.Neg(q)
			}
		}
	}
	st.LinearSystems++
	return solveSparse(rows, b)
}

// score is w_e + lambda v_{to(e)}.
func score(a *Arena, lambda *big.Rat, v []*big.Rat, e int) *big.Rat {
	ed := a.edges[e]
	s := new(big.Rat).Mul(lambda, v[ed.To])
	return s.Add(s, ed.Weight)
}

// improve switches, at every vertex of owner o, to an edge whose score is strictly better (for o) than the current
// one's, choosing the best (first best on ties). It reports whether anything changed.
func improve(a *Arena, o Owner, s Strategy, scoreOf func(e int) *big.Rat) bool {
	changed := false
	for v := range s {
		if a.Owner(v) != o {
			continue
		}
		best, bestScore := s[v], scoreOf(s[v])
		for _, e := range a.out[v] {
			sc := scoreOf(e)
			if c := sc.Cmp(bestScore); (o == Max && c > 0) || (o == Min && c < 0) {
				best, bestScore = e, sc
			}
		}
		if best != s[v] {
			s[v], changed = best, true
		}
	}
	return changed
}

// discountedSI is two-level strategy iteration, started from the strategies (smax0, smin0) when they are given
// (the mean-payoff reduction warm-starts each discount from the previous one's strategies), else from the first
// edges.
func discountedSI(a *Arena, lambda *big.Rat, opt Options, st *Stats, smax0, smin0 Strategy) ([]*big.Rat, Strategy, Strategy, error) {
	smax, smin := a.firstEdges(Max), a.firstEdges(Min)
	if smax0 != nil && smin0 != nil {
		smax, smin = append(Strategy(nil), smax0...), append(Strategy(nil), smin0...)
	}
	for outer := 0; ; outer++ {
		if outer >= opt.maxIter() {
			return nil, nil, nil, fmt.Errorf("game: strategy iteration exceeded %d iterations", opt.maxIter())
		}
		st.Iterations++
		var v []*big.Rat
		for inner := 0; ; inner++ {
			if inner >= opt.maxIter() {
				return nil, nil, nil, fmt.Errorf("game: best-response iteration exceeded %d iterations", opt.maxIter())
			}
			var err error
			if v, err = evalDiscounted(a, lambda, smax, smin, st); err != nil {
				return nil, nil, nil, err
			}
			st.Evaluations++
			if !improve(a, Min, smin, func(e int) *big.Rat { return score(a, lambda, v, e) }) {
				break
			}
		}
		if !improve(a, Max, smax, func(e int) *big.Rat { return score(a, lambda, v, e) }) {
			return v, smax, smin, nil
		}
	}
}

func solveDiscounted(a *Arena, lambda *big.Rat, opt Options) (*Solution, error) {
	var st Stats
	var v []*big.Rat
	var smax, smin Strategy
	var err error
	switch opt.Method {
	case StrategyIteration:
		v, smax, smin, err = discountedSI(a, lambda, opt, &st, nil, nil)
	case Halving:
		v, smax, smin, err = discountedHalving(a, lambda, opt, &st)
	default:
		err = lp.Unsupported("unknown method %d", opt.Method)
	}
	if err != nil {
		return nil, err
	}
	return &Solution{Values: v, MaxStrategy: smax, MinStrategy: smin, Certificate: Certificate{Kind: CertBellman}, Stats: st}, nil
}
