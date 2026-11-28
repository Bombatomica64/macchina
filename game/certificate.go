package game

import (
	"fmt"
	"math/big"
)

// Check verifies a Solution as the answer to the caller's question (arena a, objective obj, and for the
// qualitative objectives the reading chance of Random vertices) without trusting the solver: it validates the
// arena and the objective, requires the Solution's echoed Objective and Chance to be that question, then fixes
// the positional strategies and checks the certificate on the induced one-player games, by local inequalities and
// graph search only (a port of spec/tools/check_certificates.py, sharing no code with the solvers). Nothing the
// certificate says about the question itself is trusted: the objective, discount and target come from obj.
//
//   - bellman (discounted, lambda in (0,1)): v_i = ext_e (w_e + lambda v_to) at player vertices, attained by the
//     strategy, and v_i = sum p_e (w_e + lambda v_to) at Random vertices. The operator is a contraction, so v is
//     the value and the strategies are optimal.
//   - gain_bias (mean payoff, and reachability, safety and stochastic reachability through their mean-payoff
//     encoding): with MaxStrategy fixed, v_i <= P_a v and v_i + hl_i <= r_a + P_a hl for every remaining action
//     (so Max's strategy guarantees at least v against every Min strategy); with MinStrategy fixed, the reversed
//     inequalities with hu (so Min's guarantees at most v).
//   - almost_sure_buchi (Büchi under chance AlmostSure): see checkAlmostSureBuchi.
//   - parity_regions (parity, Büchi, co-Büchi; deterministic arenas or Random vertices resolved by chance):
//     values are 0/1; with MaxStrategy fixed, every vertex reachable from a won vertex is won and lies on no cycle
//     of the reachable part whose maximal priority is odd; symmetrically for Min.
//
// chance matters only for the qualitative objectives (reachability, safety, Büchi, co-Büchi, parity), as in
// Options.Chance; for the others it is ignored and the Solution's Chance must be Probabilistic.
func Check(a *Arena, obj Objective, chance Chance, s *Solution) error {
	if a == nil || s == nil {
		return fmt.Errorf("nil arena or solution")
	}
	if err := a.Validate(); err != nil {
		return err
	}
	if err := obj.validate(a); err != nil {
		return err
	}
	if chance > AlmostSure {
		return fmt.Errorf("unknown chance reading %d", chance)
	}
	if !obj.Kind.qualitative() {
		chance = Probabilistic
	}
	if !sameObjective(obj, s.Objective) {
		return fmt.Errorf("the solution answers objective %s, not the question's %s", s.Objective, obj)
	}
	if s.Chance != chance {
		return fmt.Errorf("the solution reads random vertices as %s, the question as %s", s.Chance, chance)
	}
	n := a.NumVertices()
	if len(s.Values) != n {
		return fmt.Errorf("values have %d entries, want %d", len(s.Values), n)
	}
	for v, x := range s.Values {
		if x == nil {
			return fmt.Errorf("value of vertex %d missing", v)
		}
	}
	resolved := (chance == Adversarial || chance == Cooperative) && obj.Kind.qualitative()
	owner := func(v int) Owner {
		o := a.Owner(v)
		if o == Random && resolved {
			if chance == Cooperative {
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
		if obj.Kind != Discounted {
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
		return checkGainBias(a, obj, s, owner, strat, prob)
	case CertParityRegions:
		return checkParityRegions(a, obj, s, owner, strat)
	case CertAlmostSureBuchi:
		if obj.Kind != Buchi || chance != AlmostSure {
			return fmt.Errorf("almost_sure_buchi certificate for objective %q under chance %s", obj.Kind, chance)
		}
		return checkAlmostSureBuchi(a, obj, s, strat)
	default:
		return fmt.Errorf("unknown certificate kind %q", s.Certificate.Kind)
	}
	return nil
}

// checkGainBias checks the gain_bias certificate on the (mean-payoff-encoded) arena.
func checkGainBias(a *Arena, obj Objective, s *Solution, owner func(int) Owner, strat func(int) int, prob func(int) *big.Rat) error {
	n := a.NumVertices()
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
func checkParityRegions(a *Arena, obj Objective, s *Solution, owner func(int) Owner, strat func(int) int) error {
	n := a.NumVertices()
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

// sameObjective reports whether two objectives ask the same question: same kind, same discount (both absent or
// equal), same target set (order and repetition ignored).
func sameObjective(x, y Objective) bool {
	if x.Kind != y.Kind || (x.Lambda == nil) != (y.Lambda == nil) || x.Lambda != nil && x.Lambda.Cmp(y.Lambda) != 0 {
		return false
	}
	in := func(t []int) map[int]bool {
		m := map[int]bool{}
		for _, v := range t {
			m[v] = true
		}
		return m
	}
	tx, ty := in(x.Target), in(y.Target)
	if len(tx) != len(ty) {
		return false
	}
	for v := range tx {
		if !ty[v] {
			return false
		}
	}
	return true
}

// checkAlmostSureBuchi checks the almost_sure_buchi certificate. Values are 0/1; W is the value-1 set.
//
//   - Max side: with MaxStrategy fixed, W is closed (Max's chosen edge, every Min edge and every Random edge stay in
//     W), and every vertex of W reaches Target ∩ W in the induced graph with positive probability whatever Min
//     does: the least set containing Target ∩ W and closed under "Max's edge into it", "all Min edges into it",
//     "some Random edge into it" is W. Then from W the target is visited infinitely often with probability 1.
//   - Min side: every lost vertex has a level k >= 1 and a rank r >= 0, and with MinStrategy fixed: at rank 0 (the
//     trap) the vertex is not a target, Min's edge and every Random edge stay at (k, 0), and every Max edge goes
//     to (k, 0) or to a level below k; at rank r > 0 Min's edge, some Random edge, and every Max edge go to level k
//     with a smaller rank or to a level below k. By induction on k Max loses with positive probability.
func checkAlmostSureBuchi(a *Arena, obj Objective, s *Solution, strat func(int) int) error {
	n := a.NumVertices()
	c := s.Certificate
	if len(c.Level) != n || len(c.Rank) != n {
		return fmt.Errorf("almost_sure_buchi: %d levels and %d ranks, want %d", len(c.Level), len(c.Rank), n)
	}
	target := make([]bool, n)
	for _, t := range obj.Target {
		target[t] = true
	}
	won := make([]bool, n)
	for v := 0; v < n; v++ {
		switch {
		case s.Values[v].Cmp(big.NewRat(1, 1)) == 0:
			won[v] = true
			if c.Level[v] != 0 {
				return fmt.Errorf("almost_sure_buchi: won vertex %d has level %d", a.Vertex(v).ID, c.Level[v])
			}
		case s.Values[v].Sign() == 0:
			if c.Level[v] < 1 || c.Rank[v] < 0 {
				return fmt.Errorf("almost_sure_buchi: lost vertex %d has level %d, rank %d", a.Vertex(v).ID, c.Level[v], c.Rank[v])
			}
		default:
			return fmt.Errorf("almost_sure_buchi: value of vertex %d is not 0 or 1", a.Vertex(v).ID)
		}
	}
	succ := func(v int) []int { // the moves left once the strategies are fixed
		if a.Owner(v) == Random {
			var out []int
			for _, e := range a.Out(v) {
				out = append(out, a.Edge(e).To)
			}
			return out
		}
		if a.Owner(v) == Min && won[v] || a.Owner(v) == Max && !won[v] { // the free player at this side
			var out []int
			for _, e := range a.Out(v) {
				out = append(out, a.Edge(e).To)
			}
			return out
		}
		return []int{a.Edge(strat(v)).To}
	}
	// Max side
	in := make([]bool, n)
	for v := 0; v < n; v++ {
		if !won[v] {
			continue
		}
		for _, u := range succ(v) {
			if !won[u] {
				return fmt.Errorf("almost_sure_buchi: the won region is left from vertex %d", a.Vertex(v).ID)
			}
		}
		in[v] = target[v]
	}
	for changed := true; changed; {
		changed = false
		for v := 0; v < n; v++ {
			if !won[v] || in[v] {
				continue
			}
			some, every := false, true
			for _, u := range succ(v) {
				some = some || in[u]
				every = every && in[u]
			}
			if a.Owner(v) == Random && some || a.Owner(v) != Random && every {
				in[v], changed = true, true
			}
		}
	}
	for v := 0; v < n; v++ {
		if won[v] && !in[v] {
			return fmt.Errorf("almost_sure_buchi: from won vertex %d the target is not reached with positive probability", a.Vertex(v).ID)
		}
	}
	// Min side
	below := func(v, u int) bool { // u is at a lower level, or at v's level with a smaller rank
		return !won[u] && (c.Level[u] < c.Level[v] || c.Level[u] == c.Level[v] && c.Rank[u] < c.Rank[v])
	}
	trap := func(v, u int) bool { return !won[u] && c.Level[u] == c.Level[v] && c.Rank[u] == 0 }
	for v := 0; v < n; v++ {
		if won[v] {
			continue
		}
		next, o := succ(v), a.Owner(v)
		if c.Rank[v] == 0 && target[v] {
			return fmt.Errorf("almost_sure_buchi: target vertex %d lies in a trap", a.Vertex(v).ID)
		}
		var good func(u int) bool
		switch {
		case c.Rank[v] == 0 && o == Max:
			good = func(u int) bool { return trap(v, u) || !won[u] && c.Level[u] < c.Level[v] }
		case c.Rank[v] == 0:
			good = func(u int) bool { return trap(v, u) }
		default:
			good = func(u int) bool { return below(v, u) }
		}
		some, every := false, true
		for _, u := range next {
			some = some || good(u)
			every = every && good(u)
		}
		if o == Random && c.Rank[v] > 0 && !some || (o != Random || c.Rank[v] == 0) && !every {
			return fmt.Errorf("almost_sure_buchi: lost vertex %d (level %d, rank %d) breaks its level's conditions", a.Vertex(v).ID, c.Level[v], c.Rank[v])
		}
	}
	return nil
}
