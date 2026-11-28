package game

import "math/big"

// Backward induction on arenas without cycles other than self-loops: the fast path of mean payoff and, through
// the mean-payoff encoding (whose absorbing vertices are self-loops), of reachability, safety and stochastic
// reachability. kvasir's finite budgets typically produce such arenas.
//
// On such an arena every play either reaches a vertex whose only moves are self-loops, or stays for ever on one
// self-loop of a Max or Min vertex (a Random vertex leaves its self-loop with probability 1). So, successors
// first: at a Max (Min) vertex the value is the largest (smallest) over its moves of the successor's value, a
// self-loop counting its own weight (the mean payoff of staying); at a Random vertex with self-loop probability
// p < 1 it is sum_{other moves} p_e v_to / (1 - p) (the loops' average weight when p = 1). Ties may be broken arbitrarily: without cycles a play cannot
// postpone for ever what it is owed. The strategies are the maximizing (minimizing) moves; the gain_bias
// certificate's biases come from biasBySCC, whose components are then all single vertices (closed form, no LP).
// The acyclicity test is the topological sort itself: a vertex left unsorted lies on a cycle and the caller takes
// the general route.

// topoOrder returns the vertices with every successor (other than the vertex itself) before its predecessors, or
// false when the arena has a cycle that is not a self-loop.
func topoOrder(a *Arena) ([]int, bool) {
	n := a.NumVertices()
	left := make([]int, n) // successors (other than v) not yet ordered, counted per edge
	pred := make([][]int, n)
	for v := 0; v < n; v++ {
		for _, e := range a.out[v] {
			if to := a.edges[e].To; to != v {
				left[v]++
				pred[to] = append(pred[to], v)
			}
		}
	}
	order := make([]int, 0, n)
	for v := 0; v < n; v++ {
		if left[v] == 0 {
			order = append(order, v)
		}
	}
	for i := 0; i < len(order); i++ {
		for _, u := range pred[order[i]] {
			if left[u]--; left[u] == 0 {
				order = append(order, u)
			}
		}
	}
	return order, len(order) == n
}

// acyclicMeanPayoff solves mean payoff by backward induction and certifies it, or returns false when the arena has
// a cycle that is not a self-loop (or, defensively, when the certificate cannot be built).
func acyclicMeanPayoff(a *Arena, opt Options, st *Stats) (*Solution, bool, error) {
	order, ok := topoOrder(a)
	if !ok {
		return nil, false, nil
	}
	n := a.NumVertices()
	val := make([]*big.Rat, n)
	smax, smin := newStrategy(n), newStrategy(n)
	moveValue := func(v, e int) *big.Rat {
		if ed := a.edges[e]; ed.To != v {
			return val[ed.To]
		}
		return a.edges[e].Weight
	}
	for _, v := range order {
		switch o := a.Owner(v); o {
		case Random:
			sum, stay := new(big.Rat), new(big.Rat)
			t := new(big.Rat)
			for _, e := range a.out[v] {
				if a.edges[e].To == v {
					stay.Add(stay, a.prob(e))
				} else {
					sum.Add(sum, t.Mul(a.prob(e), val[a.edges[e].To]))
				}
			}
			if stay.Cmp(ratI(1)) == 0 { // only self-loops: the average reward of staying
				val[v] = a.reward(action{v, a.out[v]})
				continue
			}
			val[v] = sum.Quo(sum, stay.Sub(ratI(1), stay))
		default:
			best := a.out[v][0]
			for _, e := range a.out[v][1:] {
				if c := moveValue(v, e).Cmp(moveValue(v, best)); o == Max && c > 0 || o == Min && c < 0 {
					best = e
				}
			}
			val[v] = new(big.Rat).Set(moveValue(v, best))
			if o == Max {
				smax[v] = best
			} else {
				smin[v] = best
			}
		}
	}
	acts := actions(a)
	var hs [2][]*big.Rat
	for i, side := range []struct {
		fixed Strategy
		free  Owner
		sgn   int
	}{{smax, Min, 1}, {smin, Max, -1}} {
		allowed := func(v int, ac action) bool {
			o := a.Owner(v)
			return o == Random || o == side.free || ac.edges[0] == side.fixed[v]
		}
		h, err := biasBySCC(a, val, acts, allowed, side.sgn, opt, st)
		if isNoCertificate(err) {
			return nil, false, nil
		}
		if err != nil {
			return nil, false, err
		}
		hs[i] = h
	}
	st.Acyclic = true
	return &Solution{Values: val, MaxStrategy: smax, MinStrategy: smin,
		Certificate: Certificate{Kind: CertGainBias, HLower: hs[0], HUpper: hs[1]}}, true, nil
}
