package kvasir

import (
	"errors"
	"fmt"
	"math/big"
	"slices"
)

// AcyclicSolver solves the quantitative games exactly when the arena has no cycle but where the game is decided:
// what a kvasir System with finite budgets usually explores (Env runs out, MaxDeliver and Crashes bound the
// failures; only waits, which NAK without counting, and an outside that loops make cycles). Then no linear program is
// needed:
//
//   - stochastic reachability, every cycle a self-loop of an absorbing vertex: backward induction in topological
//     order (Max the greatest successor, Min the least, chance the expectation), linear in the arena, exact;
//   - mean payoff, every cycle through one hub (RetryOverhead's restart): the value λ* is the same everywhere, the
//     ratio of weight to length of the cycle the players force, and the unique λ at which the backward-induction value
//     G(λ) of Σ(w − λ) over one cycle from the hub is 0 (G decreases strictly in λ). λ* has denominator at most the
//     longest cycle L, so bisection to an interval shorter than 1/L² and the one fraction of denominator ≤ L in it
//     (the Stern–Brocot search) give it exactly, in O(log(L·W)) passes.
//
// Anything else is ErrCyclic: a solver from package game is needed (linear programming / strategy iteration).
type AcyclicSolver struct{}

// ErrCyclic: the arena has cycles the acyclic solver can't decide.
var ErrCyclic = errors.New("kvasir: the arena has cycles: the acyclic solver doesn't apply (use package game's solvers)")

// convGraph is a ConvArena as adjacency with exact numbers.
type convGraph struct {
	owner []Owner
	out   [][]QEdge
}

func parseConv(c ConvArena) (*convGraph, error) {
	n := len(c.Vertices)
	g := &convGraph{owner: make([]Owner, n), out: make([][]QEdge, n)}
	for i, v := range c.Vertices {
		if v.ID != i {
			return nil, fmt.Errorf("kvasir: unsupported: vertex ids must be 0..n-1 in order")
		}
		switch v.Owner {
		case "max":
			g.owner[i] = Max
		case "min":
			g.owner[i] = Min
		case "random":
			g.owner[i] = Random
		default:
			return nil, fmt.Errorf("kvasir: unsupported: owner %q", v.Owner)
		}
	}
	for _, e := range c.Edges {
		w, ok := new(big.Rat).SetString(e.Weight)
		if !ok {
			return nil, fmt.Errorf("kvasir: unsupported: weight %q", e.Weight)
		}
		qe := QEdge{To: e.To, Weight: w}
		if e.Prob != "" {
			if qe.Prob, ok = new(big.Rat).SetString(e.Prob); !ok {
				return nil, fmt.Errorf("kvasir: unsupported: probability %q", e.Prob)
			}
		}
		g.out[e.From] = append(g.out[e.From], qe)
	}
	for v := range n {
		if len(g.out[v]) == 0 {
			return nil, fmt.Errorf("kvasir: unsupported: vertex %d has no edge", v)
		}
	}
	return g, nil
}

// topo is a topological order of g without the edges skip drops (sinks last), or ErrCyclic.
func (g *convGraph) topo(skip func(v int, e QEdge) bool) ([]int, error) {
	n := len(g.owner)
	indeg := make([]int, n)
	for v := range n {
		for _, e := range g.out[v] {
			if !skip(v, e) {
				indeg[e.To]++
			}
		}
	}
	var order []int
	for v := range n {
		if indeg[v] == 0 {
			order = append(order, v)
		}
	}
	for h := 0; h < len(order); h++ {
		v := order[h]
		for _, e := range g.out[v] {
			if !skip(v, e) {
				if indeg[e.To]--; indeg[e.To] == 0 {
					order = append(order, e.To)
				}
			}
		}
	}
	if len(order) != n {
		return nil, ErrCyclic
	}
	return order, nil
}

// induct is backward induction over order: each vertex's value from its successors' (val of an edge's end, plus its
// weight minus lambda when lambda is set), with the players' choices.
func (g *convGraph) induct(order []int, skip func(int, QEdge) bool, base func(v int) (*big.Rat, bool), lambda *big.Rat) ([]*big.Rat, map[int]int, map[int]int) {
	n := len(g.owner)
	val := make([]*big.Rat, n)
	smax, smin := map[int]int{}, map[int]int{}
	for i := n - 1; i >= 0; i-- {
		v := order[i]
		if b, ok := base(v); ok {
			val[v] = b
			if g.owner[v] == Max {
				smax[v] = g.out[v][0].To
			} else if g.owner[v] == Min {
				smin[v] = g.out[v][0].To
			}
			continue
		}
		edgeVal := func(e QEdge) *big.Rat {
			x := new(big.Rat)
			if !skip(v, e) {
				x.Set(val[e.To])
			}
			if lambda != nil {
				x.Add(x, e.Weight)
				x.Sub(x, lambda)
			}
			return x
		}
		switch g.owner[v] {
		case Random:
			sum := new(big.Rat)
			for _, e := range g.out[v] {
				sum.Add(sum, new(big.Rat).Mul(e.Prob, edgeVal(e)))
			}
			val[v] = sum
		default:
			var best *big.Rat
			for _, e := range g.out[v] {
				x := edgeVal(e)
				if best == nil || g.owner[v] == Max && x.Cmp(best) > 0 || g.owner[v] == Min && x.Cmp(best) < 0 {
					best = x
					if g.owner[v] == Max {
						smax[v] = e.To
					} else {
						smin[v] = e.To
					}
				}
			}
			val[v] = best
		}
	}
	return val, smax, smin
}

// StochasticReach implements QuantSolver.
func (AcyclicSolver) StochasticReach(c ConvArena, target []int) (QuantOutcome, error) {
	g, err := parseConv(c)
	if err != nil {
		return QuantOutcome{}, err
	}
	isTarget := make([]bool, len(g.owner))
	for _, t := range target {
		isTarget[t] = true
	}
	// an absorbing vertex: its only edges loop on it
	absorbing := func(v int) bool {
		return !slices.ContainsFunc(g.out[v], func(e QEdge) bool { return e.To != v })
	}
	skip := func(v int, e QEdge) bool { return e.To == v && absorbing(v) }
	order, err := g.topo(skip)
	if err != nil {
		return QuantOutcome{}, err
	}
	base := func(v int) (*big.Rat, bool) {
		if isTarget[v] {
			return big.NewRat(1, 1), true
		}
		if absorbing(v) {
			return new(big.Rat), true
		}
		return nil, false
	}
	val, smax, smin := g.induct(order, skip, base, nil)
	o := QuantOutcome{Values: map[int]*big.Rat{}, StrategyMax: smax, StrategyMin: smin}
	for v, x := range val {
		o.Values[v] = x
	}
	return o, nil
}

// MeanPayoff implements QuantSolver for arenas whose every cycle goes through one hub.
func (AcyclicSolver) MeanPayoff(c ConvArena) (QuantOutcome, error) {
	g, err := parseConv(c)
	if err != nil {
		return QuantOutcome{}, err
	}
	n := len(g.owner)
	// the hub: the vertex whose incoming edges, dropped, leave no cycle (most incoming edges first)
	indeg := make([]int, n)
	for v := range n {
		for _, e := range g.out[v] {
			indeg[e.To]++
		}
	}
	cand := make([]int, n)
	for v := range cand {
		cand[v] = v
	}
	slices.SortStableFunc(cand, func(a, b int) int { return indeg[b] - indeg[a] })
	hub, order := -1, []int(nil)
	for _, h := range cand[:min(n, 8)] {
		skip := func(_ int, e QEdge) bool { return e.To == h }
		if o, err := g.topo(skip); err == nil {
			hub, order = h, o
			break
		}
	}
	if hub < 0 {
		return QuantOutcome{}, ErrCyclic
	}
	skip := func(_ int, e QEdge) bool { return e.To == hub }
	// every vertex must reach the hub (else a path ends: no infinite play)
	noBase := func(int) (*big.Rat, bool) { return nil, false }
	gOf := func(lambda *big.Rat) ([]*big.Rat, map[int]int, map[int]int) {
		return g.induct(order, skip, noBase, lambda)
	}
	// the longest cycle and the largest weight bound λ*
	longest := make([]int, n)
	maxW := new(big.Rat)
	for i := n - 1; i >= 0; i-- {
		v := order[i]
		for _, e := range g.out[v] {
			l := 1
			if !skip(v, e) {
				l += longest[e.To]
			}
			longest[v] = max(longest[v], l)
			if a := new(big.Rat).Abs(e.Weight); a.Cmp(maxW) > 0 {
				maxW = a
			}
			if !e.Weight.IsInt() {
				return QuantOutcome{}, fmt.Errorf("kvasir: unsupported: the acyclic mean-payoff solver takes integer weights")
			}
		}
	}
	L := int64(longest[hub])
	lo, hi := new(big.Rat).Neg(maxW), new(big.Rat).Set(maxW)
	eps := big.NewRat(1, L*L)
	sign := func(lambda *big.Rat) int {
		val, _, _ := gOf(lambda)
		return val[hub].Sign()
	}
	// invariant: G(lo) ≥ 0 ≥ G(hi); λ* in [lo, hi]
	for new(big.Rat).Sub(hi, lo).Cmp(eps) >= 0 {
		mid := new(big.Rat).Add(lo, hi)
		mid.Quo(mid, big.NewRat(2, 1))
		switch sign(mid) {
		case 0:
			lo, hi = mid, mid
		case 1:
			lo = mid
		default:
			hi = mid
		}
	}
	lambda := lo
	if lo.Cmp(hi) != 0 {
		lambda = simplest(lo, hi, L)
		if lambda == nil || sign(lambda) != 0 {
			return QuantOutcome{}, fmt.Errorf("kvasir: the ratio search found no exact value (a bug)")
		}
	}
	_, smax, smin := gOf(lambda)
	o := QuantOutcome{Values: map[int]*big.Rat{}, StrategyMax: smax, StrategyMin: smin}
	for v := range n {
		o.Values[v] = lambda
	}
	return o, nil
}

// simplest is the fraction of least denominator in [lo, hi] (Stern–Brocot), if its denominator is at most maxDen.
func simplest(lo, hi *big.Rat, maxDen int64) *big.Rat {
	// shift to positive
	shift := new(big.Int).Sub(new(big.Int).Div(lo.Num(), lo.Denom()), big.NewInt(1))
	s := new(big.Rat).SetInt(shift)
	a, b := new(big.Rat).Sub(lo, s), new(big.Rat).Sub(hi, s)
	// Stern–Brocot between p/q = 0/1 and r/t = 1/0
	p, q, r, t := big.NewInt(0), big.NewInt(1), big.NewInt(1), big.NewInt(0)
	for q.Cmp(big.NewInt(maxDen)) <= 0 {
		mn, md := new(big.Int).Add(p, r), new(big.Int).Add(q, t)
		m := new(big.Rat).SetFrac(mn, md)
		switch {
		case m.Cmp(a) < 0:
			p, q = mn, md
		case m.Cmp(b) > 0:
			r, t = mn, md
		default:
			return m.Add(m, s)
		}
	}
	return nil
}
