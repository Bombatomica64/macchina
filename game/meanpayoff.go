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
	if opt.Method == StrategyIteration {
		as, ok, err := acyclicMeanPayoff(a, opt, &s.Stats)
		if err != nil {
			return nil, err
		}
		if ok {
			as.Stats = s.Stats
			return as, nil
		}
	}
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
	var smax, smin Strategy // the previous discount's strategies, a warm start for the next
	for k := 1; k <= maxDiscountTrials; k++ {
		lambda := new(big.Rat).Sub(big.NewRat(1, 1), new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(n), uint(k))))
		last := false
		if zp != nil && lambda.Cmp(zp) >= 0 {
			lambda, last = zp, true
		}
		s.Stats.Discounts++
		var err error
		switch opt.Method {
		case Halving:
			_, smax, smin, err = discountedHalving(a, lambda, opt, &s.Stats)
		default:
			_, smax, smin, err = discountedSI(a, lambda, opt, &s.Stats, smax, smin)
		}
		if err != nil {
			return err
		}
		ch := newChain(a, smax, smin)
		g, err := ch.gain(&s.Stats)
		if err != nil {
			return err
		}
		hl, hu, err := gainBias(a, g, smax, smin, ch, opt, &s.Stats)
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
	es, err := solveMeanPayoff(enc, opt)
	if err != nil {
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
