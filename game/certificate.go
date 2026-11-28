package game

import (
	"fmt"
	"math/big"
)

// Check verifies a Solution against the arena without trusting the solver: it fixes the positional strategies and
// checks the certificate on the induced one-player games, by local inequalities and graph search only (a port of
// spec/tools/check_certificates.py, sharing no code with the solvers).
//
//   - bellman (discounted): v_i = ext_e (w_e + lambda v_to) at player vertices, attained by the strategy, and
//     v_i = sum p_e (w_e + lambda v_to) at Random vertices. The operator is a contraction, so v is the value and
//     the strategies are optimal.
//   - gain_bias (mean payoff, and reachability, safety and stochastic reachability through their mean-payoff
//     encoding): with MaxStrategy fixed, v_i <= P_a v and v_i + hl_i <= r_a + P_a hl for every remaining action
//     (so Max's strategy guarantees at least v against every Min strategy); with MinStrategy fixed, the reversed
//     inequalities with hu (so Min's guarantees at most v).
//   - parity_regions (parity, Büchi, co-Büchi; deterministic arenas or Random vertices resolved by
//     Solution.Chance): values are 0/1; with MaxStrategy fixed, every vertex reachable from a won vertex is won
//     and lies on no cycle of the reachable part whose maximal priority is odd; symmetrically for Min.
func Check(a *Arena, s *Solution) error {
	n := a.NumVertices()
	if len(s.Values) != n {
		return fmt.Errorf("values have %d entries, want %d", len(s.Values), n)
	}
	for v, x := range s.Values {
		if x == nil {
			return fmt.Errorf("value of vertex %d missing", v)
		}
	}
	obj := s.Objective
	resolved := s.Chance != Probabilistic && obj.Kind != Discounted && obj.Kind != MeanPayoff && obj.Kind != StochasticReach
	owner := func(v int) Owner {
		o := a.Owner(v)
		if o == Random && resolved {
			if s.Chance == Cooperative {
				return Max
			}
			return Min
		}
		return o
	}
	strat := func(v int) int { // the edge chosen at v by its (read) owner
		var st Strategy
		switch owner(v) {
		case Max:
			st = s.MaxStrategy
		case Min:
			st = s.MinStrategy
		default:
			return -1
		}
		if v >= len(st) {
			return -2
		}
		return st[v]
	}
	for v := 0; v < n; v++ {
		if owner(v) == Random {
			continue
		}
		if e := strat(v); e < 0 || e >= a.NumEdges() || a.Edge(e).From != v {
			return fmt.Errorf("%s strategy at vertex %d chooses edge %d, not one of the vertex's", owner(v), a.Vertex(v).ID, e)
		}
	}
	prob := func(e int) *big.Rat {
		if p := a.Edge(e).Prob; p != nil && !resolved {
			return p
		}
		return big.NewRat(1, 1)
	}
	switch s.Certificate.Kind {
	case CertBellman:
		if obj.Kind != Discounted || obj.Lambda == nil {
			return fmt.Errorf("bellman certificate for objective %q", obj.Kind)
		}
		q := func(e int) *big.Rat {
			x := new(big.Rat).Mul(obj.Lambda, s.Values[a.Edge(e).To])
			return x.Add(x, a.Edge(e).Weight)
		}
		for v := 0; v < n; v++ {
			if owner(v) == Random {
				sum := new(big.Rat)
				for _, e := range a.Out(v) {
					sum.Add(sum, new(big.Rat).Mul(prob(e), q(e)))
				}
				if sum.Cmp(s.Values[v]) != 0 {
					return fmt.Errorf("bellman equation fails at random vertex %d", a.Vertex(v).ID)
				}
				continue
			}
			ext := q(a.Out(v)[0])
			for _, e := range a.Out(v) {
				if c := q(e).Cmp(ext); owner(v) == Max && c > 0 || owner(v) == Min && c < 0 {
					ext = q(e)
				}
			}
			if ext.Cmp(s.Values[v]) != 0 || q(strat(v)).Cmp(ext) != 0 {
				return fmt.Errorf("bellman equation or attainment fails at vertex %d", a.Vertex(v).ID)
			}
		}
	case CertGainBias:
		return checkGainBias(a, s, owner, strat, prob)
	case CertParityRegions:
		return checkParityRegions(a, s, owner, strat)
	default:
		return fmt.Errorf("unknown certificate kind %q", s.Certificate.Kind)
	}
	return nil
}

// checkGainBias checks the gain_bias certificate on the (mean-payoff-encoded) arena.
func checkGainBias(a *Arena, s *Solution, owner func(int) Owner, strat func(int) int, prob func(int) *big.Rat) error {
	n := a.NumVertices()
	obj := s.Objective
	enc := obj.Kind == Reachability || obj.Kind == Safety || obj.Kind == StochasticReach
	target := map[int]bool{}
	for _, t := range obj.Target {
		target[t] = true
	}
	absorbing := func(v int) bool {
		if !enc {
			return false
		}
		if obj.Kind == Safety {
			return !target[v]
		}
		return target[v]
	}
	weight := func(e int) *big.Rat {
		switch {
		case !enc:
			return a.Edge(e).Weight
		case obj.Kind == Safety:
			return big.NewRat(1, 1)
		}
		return new(big.Rat)
	}
	type act struct {
		to []int
		p  []*big.Rat
		r  *big.Rat
	}
	// actions at v, with the player of fixedOwner restricted to its strategy
	actsAt := func(v int, fixedOwner Owner) []act {
		if absorbing(v) {
			r := new(big.Rat)
			if obj.Kind != Safety {
				r.SetInt64(1)
			}
			return []act{{[]int{v}, []*big.Rat{big.NewRat(1, 1)}, r}}
		}
		if owner(v) == Random {
			x := act{r: new(big.Rat)}
			for _, e := range a.Out(v) {
				x.to, x.p = append(x.to, a.Edge(e).To), append(x.p, prob(e))
				x.r.Add(x.r, new(big.Rat).Mul(prob(e), weight(e)))
			}
			return []act{x}
		}
		var out []act
		for _, e := range a.Out(v) {
			if owner(v) == fixedOwner && e != strat(v) {
				continue
			}
			out = append(out, act{[]int{a.Edge(e).To}, []*big.Rat{big.NewRat(1, 1)}, weight(e)})
		}
		return out
	}
	pv := func(x act, h []*big.Rat) *big.Rat {
		s := new(big.Rat)
		for i, j := range x.to {
			s.Add(s, new(big.Rat).Mul(x.p[i], h[j]))
		}
		return s
	}
	for _, side := range []struct {
		name  string
		h     []*big.Rat
		fixed Owner
		sgn   int
	}{{"lower", s.Certificate.HLower, Max, 1}, {"upper", s.Certificate.HUpper, Min, -1}} {
		if len(side.h) != n {
			return fmt.Errorf("gain_bias: h_%s has %d entries, want %d", side.name, len(side.h), n)
		}
		for v := 0; v < n; v++ {
			for _, x := range actsAt(v, side.fixed) {
				g := new(big.Rat).Sub(pv(x, s.Values), s.Values[v])
				if g.Sign()*side.sgn < 0 {
					return fmt.Errorf("gain_bias %s: gain inequality fails at vertex %d", side.name, a.Vertex(v).ID)
				}
				b := new(big.Rat).Add(x.r, pv(x, side.h))
				b.Sub(b, s.Values[v])
				b.Sub(b, side.h[v])
				if b.Sign()*side.sgn < 0 {
					return fmt.Errorf("gain_bias %s: bias inequality fails at vertex %d", side.name, a.Vertex(v).ID)
				}
			}
		}
	}
	return nil
}

// checkParityRegions checks the parity_regions certificate (max-parity on vertex priorities).
func checkParityRegions(a *Arena, s *Solution, owner func(int) Owner, strat func(int) int) error {
	n := a.NumVertices()
	obj := s.Objective
	target := map[int]bool{}
	for _, t := range obj.Target {
		target[t] = true
	}
	prio := func(v int) int {
		switch obj.Kind {
		case Buchi:
			if target[v] {
				return 2
			}
			return 1
		case CoBuchi:
			if target[v] {
				return 0
			}
			return 1
		case Parity:
			return a.Vertex(v).Priority
		}
		return -1
	}
	if prio(0) < 0 {
		return fmt.Errorf("parity_regions certificate for objective %q", obj.Kind)
	}
	val := make([]int, n)
	for v := 0; v < n; v++ {
		if owner(v) == Random {
			return fmt.Errorf("parity_regions needs a deterministic arena (or Chance resolving random vertices)")
		}
		switch {
		case s.Values[v].Sign() == 0:
			val[v] = 0
		case s.Values[v].Cmp(big.NewRat(1, 1)) == 0:
			val[v] = 1
		default:
			return fmt.Errorf("parity value of vertex %d is not 0 or 1", a.Vertex(v).ID)
		}
	}
	for _, side := range []struct {
		win   int
		fixed Owner
		bad   int
	}{{1, Max, 1}, {0, Min, 0}} {
		succ := make([][]int, n)
		for v := 0; v < n; v++ {
			for _, e := range a.Out(v) {
				if owner(v) == side.fixed && e != strat(v) {
					continue
				}
				succ[v] = append(succ[v], a.Edge(e).To)
			}
		}
		reach := func(from []int, ok func(int) bool) []bool {
			seen := make([]bool, n)
			var stack []int
			for _, x := range from {
				if ok(x) && !seen[x] {
					seen[x] = true
					stack = append(stack, x)
				}
			}
			for len(stack) > 0 {
				x := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				for _, y := range succ[x] {
					if ok(y) && !seen[y] {
						seen[y] = true
						stack = append(stack, y)
					}
				}
			}
			return seen
		}
		var starts []int
		for v := 0; v < n; v++ {
			if val[v] == side.win {
				starts = append(starts, v)
			}
		}
		region := reach(starts, func(int) bool { return true })
		for v := 0; v < n; v++ {
			if region[v] && val[v] != side.win {
				return fmt.Errorf("region %d is not closed: vertex %d reachable", side.win, a.Vertex(v).ID)
			}
		}
		for u := 0; u < n; u++ {
			if !region[u] || prio(u)%2 != side.bad {
				continue
			}
			back := reach(succ[u], func(y int) bool { return region[y] && prio(y) <= prio(u) })
			if back[u] {
				return fmt.Errorf("region %d has a cycle through vertex %d with losing maximal priority %d", side.win, a.Vertex(u).ID, prio(u))
			}
		}
	}
	return nil
}
