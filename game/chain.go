package game

import (
	"fmt"
	"math/big"

	"github.com/Bombatomica64/macchina/lp"
)

// The Markov chain of a strategy pair, its gain and bias, and the biases of the gain_bias certificate.
//
// Gain g and bias h of a chain with transition matrix P and expected rewards r (Puterman, Section 8.2): in every
// closed class C, g is the stationary average reward pi_C r and h solves (I - P) h = r - g on C with pi_C h = 0; on
// the transient vertices T, g = P g and h solves (I - P_TT) h_T = r_T - g_T + P_TR h_R. Every system is solved by
// sparse elimination class by class (solveSparse), never densely over the whole arena.

// markovChain is the chain of a strategy pair, with its closed classes.
type markovChain struct {
	P       []map[int]*big.Rat // P[v][u]: probability of v -> u
	reward  []*big.Rat         // expected reward of the move at v
	class   []int              // index of v's closed class, -1 when v is transient
	classes [][]int
	pi      []*big.Rat // stationary probability of v within its class (set by gain)
}

func newChain(a *Arena, smax, smin Strategy) *markovChain {
	n := a.NumVertices()
	c := &markovChain{P: make([]map[int]*big.Rat, n), reward: make([]*big.Rat, n), class: make([]int, n), pi: make([]*big.Rat, n)}
	succ := make([][]int, n)
	t := new(big.Rat)
	for v := 0; v < n; v++ {
		c.P[v] = map[int]*big.Rat{}
		c.reward[v] = new(big.Rat)
		for _, e := range a.chosen(v, smax, smin) {
			ed := a.edges[e]
			p := a.prob(e)
			if c.P[v][ed.To] == nil {
				c.P[v][ed.To] = new(big.Rat)
				succ[v] = append(succ[v], ed.To)
			}
			c.P[v][ed.To].Add(c.P[v][ed.To], p)
			c.reward[v].Add(c.reward[v], t.Mul(p, ed.Weight))
		}
	}
	comp := sccs(n, succ)
	members := map[int][]int{}
	for v := 0; v < n; v++ {
		members[comp[v]] = append(members[comp[v]], v)
	}
	for v := range c.class {
		c.class[v] = -1
	}
	for k := 0; k < len(members); k++ {
		vs := members[k]
		closed := true
		for _, v := range vs {
			for _, u := range succ[v] {
				if comp[u] != k {
					closed = false
				}
			}
		}
		if closed {
			for _, v := range vs {
				c.class[v] = len(c.classes)
			}
			c.classes = append(c.classes, vs)
		}
	}
	return c
}

// gain returns the gain of every vertex (and records the stationary distributions).
func (c *markovChain) gain(st *Stats) ([]*big.Rat, error) {
	n := len(c.P)
	g := make([]*big.Rat, n)
	for _, vs := range c.classes {
		// pi_s = 1 for the first member s, and for j != s: pi_j - sum_{i != s} pi_i P_ij = P_sj (the transposed
		// system of I - P without s: a nonsingular M-matrix for an irreducible class); then normalize.
		s := vs[0]
		idx := map[int]int{}
		for i, v := range vs[1:] {
			idx[v] = i
		}
		rows := make([]sparseRow, len(vs)-1)
		rhs := make([]*big.Rat, len(vs)-1)
		for i := range rows {
			rows[i] = sparseRow{i: ratI(1)}
			rhs[i] = new(big.Rat)
		}
		for _, v := range vs {
			for u, p := range c.P[v] {
				j, ok := idx[u]
				if !ok {
					continue // u == s
				}
				if v == s {
					rhs[j].Add(rhs[j], p)
					continue
				}
				i := idx[v]
				if x, ok := rows[j][i]; ok {
					x.Sub(x, p)
				} else {
					rows[j][i] = new(big.Rat).Neg(p)
				}
			}
		}
		st.LinearSystems++
		x, err := solveSparse(rows, rhs)
		if err != nil {
			return nil, err
		}
		total := ratI(1)
		for _, xi := range x {
			total.Add(total, xi)
		}
		c.pi[s] = new(big.Rat).Inv(total)
		for i, v := range vs[1:] {
			c.pi[v] = new(big.Rat).Quo(x[i], total)
		}
		gc := new(big.Rat)
		t := new(big.Rat)
		for _, v := range vs {
			gc.Add(gc, t.Mul(c.pi[v], c.reward[v]))
		}
		for _, v := range vs {
			g[v] = new(big.Rat).Set(gc)
		}
	}
	// transient: (I - P_TT) g_T = P_TR g_R
	if err := c.transient(g, func(int) *big.Rat { return new(big.Rat) }, st); err != nil {
		return nil, err
	}
	return g, nil
}

// transient fills x on the transient vertices from (I - P_TT) x_T = b_T + P_TR x_R, x already set on the closed
// classes.
func (c *markovChain) transient(x []*big.Rat, b func(v int) *big.Rat, st *Stats) error {
	var trans []int
	tidx := map[int]int{}
	for v := range c.P {
		if c.class[v] < 0 {
			tidx[v] = len(trans)
			trans = append(trans, v)
		}
	}
	if len(trans) == 0 {
		return nil
	}
	rows := make([]sparseRow, len(trans))
	rhs := make([]*big.Rat, len(trans))
	t := new(big.Rat)
	for i, v := range trans {
		rows[i] = sparseRow{i: ratI(1)}
		rhs[i] = b(v)
		for u, p := range c.P[v] {
			if j, ok := tidx[u]; ok {
				if y, ok := rows[i][j]; ok {
					y.Sub(y, p)
				} else {
					rows[i][j] = new(big.Rat).Neg(p)
				}
			} else {
				rhs[i].Add(rhs[i], t.Mul(p, x[u]))
			}
		}
	}
	st.LinearSystems++
	y, err := solveSparse(rows, rhs)
	if err != nil {
		return err
	}
	for i, v := range trans {
		x[v] = y[i]
	}
	return nil
}

// bias returns the bias of the chain for its gain g (gain must have run).
func (c *markovChain) bias(g []*big.Rat, st *Stats) ([]*big.Rat, error) {
	n := len(c.P)
	h := make([]*big.Rat, n)
	for _, vs := range c.classes {
		// h_s = 0, then (I - P) h = r - g on the other members, then shift so that pi h = 0
		s := vs[0]
		h[s] = new(big.Rat)
		if len(vs) > 1 {
			idx := map[int]int{}
			for i, v := range vs[1:] {
				idx[v] = i
			}
			rows := make([]sparseRow, len(vs)-1)
			rhs := make([]*big.Rat, len(vs)-1)
			for i, v := range vs[1:] {
				rows[i] = sparseRow{i: ratI(1)}
				rhs[i] = new(big.Rat).Sub(c.reward[v], g[v])
				for u, p := range c.P[v] {
					if j, ok := idx[u]; ok {
						if y, ok := rows[i][j]; ok {
							y.Sub(y, p)
						} else {
							rows[i][j] = new(big.Rat).Neg(p)
						}
					}
				}
			}
			st.LinearSystems++
			x, err := solveSparse(rows, rhs)
			if err != nil {
				return nil, err
			}
			for i, v := range vs[1:] {
				h[v] = x[i]
			}
		}
		shift, t := new(big.Rat), new(big.Rat)
		for _, v := range vs {
			shift.Add(shift, t.Mul(c.pi[v], h[v]))
		}
		for _, v := range vs {
			h[v].Sub(h[v], shift)
		}
	}
	if err := c.transient(h, func(v int) *big.Rat { return new(big.Rat).Sub(c.reward[v], g[v]) }, st); err != nil {
		return nil, err
	}
	return h, nil
}

// gainBias finds the biases of the gain_bias certificate for values g: h_lower for the Min-MDP with smax fixed,
// h_upper for the Max-MDP with smin fixed. A *noCertificate error means g is not the value of that pair.
//
// First, without any LP: the bias hb of the pair's chain satisfies the bias inequality with equality on the pair's
// own actions and, when the free player's strategy is Blackwell optimal, also on every other action that keeps the
// gain (the second optimality equation, Puterman Theorem 10.4.1); on an action that strictly worsens the gain for
// the free player, adding M g to hb for a large enough rational M makes the inequality hold. So h = hb + M g with M
// the least such value is tried first. If an inequality on a gain-keeping action fails, the biases come from
// feasibility LPs, one per strongly connected component of the side's action graph, components in reverse
// topological order with the biases downstream fixed (sound: lowering, resp. raising, a component's biases keeps
// its own constraints satisfiable whatever was fixed downstream).
func gainBias(a *Arena, g []*big.Rat, smax, smin Strategy, ch *markovChain, opt Options, st *Stats) (hl, hu []*big.Rat, err error) {
	acts := actions(a)
	hb, err := ch.bias(g, st)
	if err != nil {
		return nil, nil, err
	}
	side := func(fixed Strategy, free Owner) ([]*big.Rat, error) {
		n := a.NumVertices()
		sgn := 1 // lower (free Min): g_i <= P_a g and g_i + h_i <= r_a + P_a h
		if free == Max {
			sgn = -1 // upper: the reversed inequalities
		}
		allowed := func(v int, ac action) bool {
			o := a.Owner(v)
			return o == Random || o == free || ac.edges[0] == fixed[v]
		}
		M := new(big.Rat)
		closedForm := true
		for v := 0; v < n; v++ {
			for _, ac := range acts[v] {
				if !allowed(v, ac) {
					continue
				}
				d := new(big.Rat).Sub(a.pdot(ac, g), g[v])
				if d.Sign()*sgn < 0 {
					return nil, &noCertificate{fmt.Sprintf("gain inequality fails at vertex %d", v)}
				}
				slack := new(big.Rat).Add(a.reward(ac), a.pdot(ac, hb))
				slack.Sub(slack, g[v])
				slack.Sub(slack, hb[v])
				switch {
				case d.Sign() == 0 && slack.Sign()*sgn < 0:
					closedForm = false
				case d.Sign() != 0:
					if m := slack.Quo(slack, d); m.Neg(m).Cmp(M) > 0 {
						M = m
					}
				}
			}
		}
		if closedForm {
			h := make([]*big.Rat, n)
			for v := range h {
				h[v] = new(big.Rat).Mul(M, g[v])
				h[v].Add(h[v], hb[v])
			}
			return h, nil
		}
		return biasBySCC(a, g, acts, allowed, sgn, opt, st)
	}
	if hl, err = side(smax, Min); err != nil {
		return nil, nil, err
	}
	if hu, err = side(smin, Max); err != nil {
		return nil, nil, err
	}
	return hl, hu, nil
}

// biasBySCC finds h with sgn (h_i - P_a h) <= sgn (r_a - g_i) for every allowed action, one strongly connected
// component of the allowed-action graph at a time (sccs numbers components so that successors come first), with
// one feasibility LP per component of more than one vertex and a closed form for a single vertex.
func biasBySCC(a *Arena, g []*big.Rat, acts [][]action, allowed func(int, action) bool, sgn int, opt Options, st *Stats) ([]*big.Rat, error) {
	n := a.NumVertices()
	succ := make([][]int, n)
	for v := 0; v < n; v++ {
		for _, ac := range acts[v] {
			if allowed(v, ac) {
				for _, e := range ac.edges {
					succ[v] = append(succ[v], a.edges[e].To)
				}
			}
		}
	}
	comp := sccs(n, succ)
	members := map[int][]int{}
	for v := 0; v < n; v++ {
		members[comp[v]] = append(members[comp[v]], v)
	}
	h := make([]*big.Rat, n)
	s := ratI(int64(sgn))
	for k := 0; k < len(members); k++ {
		vs := members[k]
		in := map[int]int{}
		for i, v := range vs {
			in[v] = i
		}
		// rows: sgn (h_v - sum_{u in C} p_u h_u) <= sgn (r_a - g_v + sum_{u not in C} p_u h_u)
		var A [][]*big.Rat
		var B []*big.Rat
		for _, v := range vs {
			for _, ac := range acts[v] {
				if !allowed(v, ac) {
					continue
				}
				row := zeroVec(len(vs))
				row[in[v]].SetInt64(1)
				rhs := new(big.Rat).Sub(a.reward(ac), g[v])
				t := new(big.Rat)
				for _, e := range ac.edges {
					u, p := a.edges[e].To, a.prob(e)
					if i, ok := in[u]; ok {
						row[i].Sub(row[i], p)
					} else {
						rhs.Add(rhs, t.Mul(p, h[u]))
					}
				}
				for i := range row {
					row[i].Mul(row[i], s)
				}
				A, B = append(A, row), append(B, rhs.Mul(rhs, s))
			}
		}
		if len(vs) == 1 {
			// sgn (1 - p_loop) h_v <= sgn rhs per action: the tightest bound, or 0 when every action is a pure loop
			var x *big.Rat
			for i, row := range A {
				c := row[0] // sgn (1 - p_loop)
				if c.Sign() == 0 {
					if B[i].Sign() < 0 {
						return nil, &noCertificate{fmt.Sprintf("bias inequality of a loop fails at vertex %d", vs[0])}
					}
					continue
				}
				q := new(big.Rat).Quo(B[i], c) // h_v <= q (lower) or h_v >= q (upper)
				if x == nil || q.Cmp(x)*sgn < 0 {
					x = q
				}
			}
			if x == nil {
				x = new(big.Rat)
			}
			h[vs[0]] = x
			continue
		}
		r, err := lp.Solve(&lp.Problem{A: A, B: B, C: zeroVec(len(vs))}, opt.LP)
		if err != nil {
			return nil, err
		}
		st.LPs++
		st.LP.Add(r.Stats)
		if r.Status == lp.Infeasible {
			return nil, &noCertificate{"bias LP infeasible"}
		}
		for i, v := range vs {
			h[v] = r.X[i]
		}
	}
	return h, nil
}
