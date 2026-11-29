package kvasir

import (
	"errors"
	"fmt"
)

// CheckSettlement is the settlement game's independent checker: it shares nothing with the solver but the arena. It
// fixes the controller's strategy on the winning vertices and checks the one-player graph that is left with plain
// graph searches (reachability, strongly connected components), and checks the loss certificate one vertex at a time
// (each vertex's condition reads only its own edges): no fixpoint is computed again.
//
// Winning (the strategy σ, every vertex reachable from Win under σ): no reachable vertex outside Win, no bad one
// (Safe); Adversarial: no cycle avoiding rest; BusFair: no strongly connected set avoiding rest in which every
// obligation is met (not pending somewhere, or answered by an edge inside); StrongFair: rest reachable from every
// reachable vertex (with σ fixed what is left is a Markov chain, and a strongly fair run of a finite chain visits rest
// infinitely often exactly when every state it reaches can still reach rest).
//
// Losing: see LossCertificate. For StrongFair the round-by-round removal is checked to be a pre-fixpoint of each
// inner least fixpoint, which, with the outer fixpoint's monotonicity, bounds the winning region from above; the
// strategy check bounds it from below.
func CheckSettlement(a *Arena, s *Settlement) error {
	n := len(a.V)
	if len(s.Win) != n || len(s.Strategy) != n {
		return errors.New("certificate: sizes differ from the arena")
	}
	settled := func(v int) bool { return a.V[v].Kind == StateVertex && a.V[v].Settled }
	// σ's graph
	next := func(v int) []GameEdge {
		if a.V[v].Owner == Max && s.Win[v] {
			return a.Out[v][s.Strategy[v] : s.Strategy[v]+1]
		}
		return a.Out[v]
	}
	for v := range n {
		if len(a.Out[v]) == 0 {
			return fmt.Errorf("certificate: vertex %d has no edge", v)
		}
		if a.V[v].Owner == Max && s.Win[v] && (s.Strategy[v] < 0 || s.Strategy[v] >= len(a.Out[v])) {
			return fmt.Errorf("certificate: winning controller vertex %d has no move", v)
		}
	}
	reach := make([]bool, n)
	var stack []int
	for v := range n {
		if s.Win[v] {
			reach[v] = true
			stack = append(stack, v)
		}
	}
	for len(stack) > 0 {
		v := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, e := range next(v) {
			if !reach[e.To] {
				reach[e.To] = true
				stack = append(stack, e.To)
			}
		}
	}
	for v := range n {
		if !reach[v] {
			continue
		}
		if !s.Win[v] {
			return fmt.Errorf("certificate: the strategy leaves the winning region at vertex %d", v)
		}
		if s.Safe && a.V[v].Bad {
			return fmt.Errorf("certificate: the strategy reaches bad vertex %d", v)
		}
	}
	switch s.Fair {
	case StrongFair:
		can := make([]bool, n)
		back := make([][]int, n)
		for v := range n {
			if !reach[v] {
				continue
			}
			for _, e := range next(v) {
				back[e.To] = append(back[e.To], v)
			}
			if settled(v) {
				can[v] = true
				stack = append(stack, v)
			}
		}
		for len(stack) > 0 {
			v := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			for _, u := range back[v] {
				if !can[u] {
					can[u] = true
					stack = append(stack, u)
				}
			}
		}
		for v := range n {
			if reach[v] && !can[v] {
				return fmt.Errorf("certificate: under the strategy, vertex %d can't reach rest", v)
			}
		}
	default:
		in := func(v int) bool { return reach[v] && !settled(v) }
		for _, comp := range components(n, in, next) {
			member := map[int]bool{}
			for _, v := range comp {
				member[v] = true
			}
			cyclic := len(comp) > 1
			var met uint64
			for _, v := range comp {
				met |= ^a.Pending[v]
				for _, e := range next(v) {
					if member[e.To] {
						cyclic = cyclic || e.To == v
						met |= e.Answers
					}
				}
			}
			if !cyclic {
				continue
			}
			all := uint64(1)<<len(a.Obligations) - 1
			if s.Fair == Adversarial || met&all == all {
				return fmt.Errorf("certificate: under the strategy, a cycle through vertex %d avoids rest%s", comp[0],
					map[bool]string{true: " and is fair", false: ""}[s.Fair == BusFair])
			}
		}
	}
	return checkLoss(a, s)
}

// checkLoss checks the loss certificate.
func checkLoss(a *Arena, s *Settlement) error {
	n := len(a.V)
	settled := func(v int) bool { return a.V[v].Kind == StateVertex && a.V[v].Settled }
	c := s.Cert
	if s.Fair == StrongFair {
		if len(c.Removed) != n {
			return errors.New("certificate: Removed's size")
		}
		in := func(u, round int) bool { return s.Win[u] || c.Removed[u] >= round }
		for v := range n {
			if s.Win[v] {
				if c.Removed[v] <= n {
					return fmt.Errorf("certificate: winning vertex %d removed", v)
				}
				continue
			}
			i := c.Removed[v]
			if i == -1 {
				if !s.Safe || !a.V[v].Bad {
					return fmt.Errorf("certificate: vertex %d removed as bad", v)
				}
				continue
			}
			if i < 0 || i > n {
				return fmt.Errorf("certificate: vertex %d removed in round %d", v, i)
			}
			// v ∉ f(Y_i, X_i), Y_i = removed at i or later, X_i = Y_{i+1}
			someY, allY, someX := false, true, false
			for _, e := range a.Out[v] {
				someY = someY || in(e.To, i)
				allY = allY && in(e.To, i)
				someX = someX || in(e.To, i+1)
			}
			var inF bool
			if a.V[v].Owner == Max {
				inF = someX
			} else {
				inF = settled(v) && allY || allY && someX
			}
			if inF {
				return fmt.Errorf("certificate: vertex %d removed in round %d is not losing then", v, i)
			}
		}
		return nil
	}
	if len(c.Layer) != n || len(c.Core) != n || len(c.Rank) != n {
		return errors.New("certificate: layer sizes")
	}
	obs := 0
	if s.Fair == BusFair {
		obs = len(a.Obligations)
		if len(c.ObRank) != obs {
			return errors.New("certificate: obligation ranks")
		}
	}
	for v := range n {
		j := c.Layer[v]
		if s.Win[v] {
			if j != -1 {
				return fmt.Errorf("certificate: winning vertex %d in a layer", v)
			}
			continue
		}
		if j < 0 {
			return fmt.Errorf("certificate: losing vertex %d in no layer", v)
		}
		lower := func(u int) bool { return c.Layer[u] >= 0 && c.Layer[u] < j }
		env := a.V[v].Owner != Max
		// holds is ∃ (environment) or ∀ (controller) over v's edges
		holds := func(ok func(k int, e GameEdge) bool) bool {
			for k, e := range a.Out[v] {
				if ok(k, e) == env {
					return env
				}
			}
			return !env
		}
		switch {
		case j == 0 && c.Core[v]:
			if !s.Safe || !a.V[v].Bad {
				return fmt.Errorf("certificate: vertex %d in layer 0's core is not bad", v)
			}
		case !c.Core[v]:
			r := c.Rank[v]
			if r < 1 || !holds(func(_ int, e GameEdge) bool {
				u := e.To
				return lower(u) || c.Layer[u] == j && (c.Core[u] || c.Rank[u] < r)
			}) {
				return fmt.Errorf("certificate: vertex %d (layer %d, rank %d) does not attract", v, j, r)
			}
		default: // a core of layer j ≥ 1
			if settled(v) {
				return fmt.Errorf("certificate: core vertex %d is at rest", v)
			}
			stays := func(u int) bool { return lower(u) || c.Layer[u] == j && c.Core[u] }
			if !holds(func(_ int, e GameEdge) bool { return stays(e.To) }) {
				return fmt.Errorf("certificate: core vertex %d does not keep the play in its core", v)
			}
			for ob := range obs {
				r := c.ObRank[ob][v]
				if a.Pending[v]&(1<<ob) == 0 {
					continue
				}
				if r < 1 || !holds(func(_ int, e GameEdge) bool {
					u := e.To
					return stays(u) && (lower(u) || e.Answers&(1<<ob) != 0 || c.ObRank[ob][u] < r)
				}) {
					return fmt.Errorf("certificate: core vertex %d does not bring obligation %s on (rank %d)", v, a.Obligations[ob], r)
				}
			}
		}
	}
	return nil
}

// components are the strongly connected components of the subgraph induced by in (Kosaraju, iterative).
func components(n int, in func(int) bool, next func(int) []GameEdge) [][]int {
	seen := make([]bool, n)
	var order []int
	type frame struct{ v, k int }
	for root := range n {
		if !in(root) || seen[root] {
			continue
		}
		seen[root] = true
		st := []frame{{root, 0}}
		for len(st) > 0 {
			f := &st[len(st)-1]
			out := next(f.v)
			if f.k < len(out) {
				u := out[f.k].To
				f.k++
				if in(u) && !seen[u] {
					seen[u] = true
					st = append(st, frame{u, 0})
				}
				continue
			}
			order = append(order, f.v)
			st = st[:len(st)-1]
		}
	}
	back := make([][]int, n)
	for v := range n {
		if !in(v) {
			continue
		}
		for _, e := range next(v) {
			if in(e.To) {
				back[e.To] = append(back[e.To], v)
			}
		}
	}
	comp := make([]int, n)
	for i := range comp {
		comp[i] = -1
	}
	var out [][]int
	for i := len(order) - 1; i >= 0; i-- {
		r := order[i]
		if comp[r] >= 0 {
			continue
		}
		id := len(out)
		c := []int{r}
		comp[r] = id
		for h := 0; h < len(c); h++ {
			for _, u := range back[c[h]] {
				if comp[u] < 0 {
					comp[u] = id
					c = append(c, u)
				}
			}
		}
		out = append(out, c)
	}
	return out
}
