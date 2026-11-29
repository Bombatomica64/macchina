package game

import "math/big"

// Arena transformations shared by the reachability-type solvers.

// twoPlayer returns a copy of a with every Random vertex owned by o and its probabilities dropped. Vertex and edge
// indices are unchanged, so strategies carry over.
func (a *Arena) twoPlayer(o Owner) *Arena {
	b := &Arena{vertices: append([]Vertex(nil), a.vertices...), out: a.out}
	b.edges = make([]Edge, len(a.edges))
	for i, e := range a.edges {
		e.Prob = nil
		b.edges[i] = e
	}
	for v := range b.vertices {
		if b.vertices[v].Owner == Random {
			b.vertices[v].Owner = o
		}
	}
	return b
}

// encodeReach is the mean-payoff encoding of a reachability-type objective (paper Section 6, "Reachability and
// parity"): for reachability, every target vertex becomes absorbing with reward 1 and every other edge pays 0;
// for safety, every vertex outside the safe set becomes absorbing with reward 0 and every other edge pays 1. The
// mean payoff of a play is then the indicator of the objective, and the value Max's optimal probability. Absorbing
// vertices are owned by Max with one self-loop; every other vertex keeps its owner and its edges in order, so an
// edge's position in its vertex's out-list identifies it in both arenas.
func encodeReach(a *Arena, kind Kind, target []int) *Arena {
	t := setOf(a.NumVertices(), target)
	b := New()
	for v, vx := range a.vertices {
		b.AddVertex(vx.Owner, vx.Label)
		b.vertices[v].ID, b.vertices[v].Priority = vx.ID, vx.Priority
	}
	absorbing := func(v int) bool {
		if kind == Safety {
			return !t[v]
		}
		return t[v]
	}
	pay := big.NewRat(0, 1)
	if kind == Safety {
		pay = big.NewRat(1, 1)
	}
	for v := range a.vertices {
		if absorbing(v) {
			b.vertices[v].Owner = Max
			w := big.NewRat(1, 1)
			if kind == Safety {
				w = big.NewRat(0, 1)
			}
			b.AddEdge(v, v, w, "absorb")
			continue
		}
		for _, e := range a.out[v] {
			ed := a.edges[e]
			if ed.Prob != nil {
				b.AddRandomEdge(v, ed.To, pay, ed.Prob, ed.Label)
			} else {
				b.AddEdge(v, ed.To, pay, ed.Label)
			}
		}
	}
	return b
}

// translate maps a strategy of arena from onto arena to by edge position at each vertex (first edge where the
// vertex's out-degree differs, i.e. at absorbing vertices), for the vertices owned by o in to.
func translate(from, to *Arena, s Strategy, o Owner) Strategy {
	out := newStrategy(to.NumVertices())
	for v := range out {
		if to.Owner(v) != o {
			continue
		}
		out[v] = to.out[v][0]
		if v < len(s) && s[v] >= 0 && len(from.out[v]) == len(to.out[v]) {
			for pos, e := range from.out[v] {
				if e == s[v] {
					out[v] = to.out[v][pos]
				}
			}
		}
	}
	return out
}
