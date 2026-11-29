package game

// Almost-sure Büchi on stochastic arenas (Options.Chance = AlmostSure): the classical attractor algorithm for
// turn-based stochastic games (Chatterjee, Jurdziński, Henzinger, "Simple stochastic parity games", 2003; de Alfaro,
// Henzinger, Kupferman for the concurrent case). W starts as every vertex and shrinks:
//
//	Z = Max's positive attractor of Target ∩ W inside W (Max: some edge into Z; Min: all edges; Random: some edge)
//	if Z = W, stop: W is where Max wins with probability 1
//	X = W \ Z: Min keeps the play in X for ever surely, and X holds no target vertex
//	Y = Min's positive attractor of X inside W (Min, Random: some edge into Y; Max: every edge that stays in W)
//	W = W \ Y, and Y is level k (the k-th round), X its rank-0 part
//
// From W, Max's attractor strategy reaches the target within |W| steps with probability bounded below while W is
// never left, so the target is visited infinitely often with probability 1. From level k Min's strategy (stay in X,
// descend the ranks of Y) makes Max lose with positive probability: by induction on k, a play either drops to a
// lower level or, staying at level k, reaches X almost surely and then avoids the target for ever.
//
// The certificate (CertAlmostSureBuchi) carries each vertex's level (0 for won vertices) and rank, and
// checkAlmostSureBuchi verifies it locally with both strategies fixed; the won region is re-derived by one attractor
// computation with Max's strategy fixed.

// posAttractor returns the vertices of the region in from which player p reaches the set target (inside in) with
// positive probability, and their ranks (0 on target; every other vertex has a move, or for p's opponent all its
// moves inside in, to a smaller rank; Random vertices count as p's), and the edge p uses at each of its vertices
// outside target (-1 elsewhere).
func posAttractor(a *Arena, in, target []bool, p Owner) ([]bool, []int, []int) {
	n := a.NumVertices()
	attr := make([]bool, n)
	rank := make([]int, n)
	via := make([]int, n)
	left := make([]int, n) // the opponent's vertices: moves inside in not yet into attr
	pred := make([][]int, n)
	for v := 0; v < n; v++ {
		via[v] = -1
		if !in[v] {
			continue
		}
		for _, e := range a.out[v] {
			if to := a.edges[e].To; in[to] {
				pred[to] = append(pred[to], e)
				left[v]++
			}
		}
	}
	var queue []int
	for v := 0; v < n; v++ {
		if in[v] && target[v] {
			attr[v] = true
			queue = append(queue, v)
		}
	}
	for i := 0; i < len(queue); i++ {
		u := queue[i]
		for _, e := range pred[u] {
			v := a.edges[e].From
			if attr[v] {
				continue
			}
			o := a.Owner(v)
			if o == p || o == Random {
				attr[v], rank[v] = true, rank[u]+1
				if o == p {
					via[v] = e
				}
				queue = append(queue, v)
				continue
			}
			if left[v]--; left[v] == 0 {
				attr[v], rank[v] = true, rank[u]+1
				queue = append(queue, v)
			}
		}
	}
	return attr, rank, via
}

// solveAlmostSureBuchi computes where Max wins Büchi(target) with probability 1, with strategies and certificate.
func solveAlmostSureBuchi(a *Arena, target []int) *Solution {
	n := a.NumVertices()
	B := setOf(n, target)
	inW := all(n)
	level, rank := make([]int, n), make([]int, n)
	smax, smin := a.firstEdges(Max), a.firstEdges(Min)
	for k := 1; ; k++ {
		bw := make([]bool, n)
		for v := range bw {
			bw[v] = inW[v] && B[v]
		}
		Z, _, _ := posAttractor(a, inW, bw, Max)
		X := make([]bool, n)
		empty := true
		for v := 0; v < n; v++ {
			if inW[v] && !Z[v] {
				X[v], empty = true, false
			}
		}
		if empty {
			break
		}
		Y, yr, via := posAttractor(a, inW, X, Min)
		for v := 0; v < n; v++ {
			if !Y[v] {
				continue
			}
			level[v], rank[v] = k, yr[v]
			if a.Owner(v) != Min {
				continue
			}
			if X[v] { // stay in X
				for _, e := range a.out[v] {
					if X[a.edges[e].To] {
						smin[v] = e
						break
					}
				}
			} else {
				smin[v] = via[v]
			}
		}
		for v := range inW {
			inW[v] = inW[v] && !Y[v]
		}
	}
	// Max in W: descend the attractor ranks to the target; at a target vertex, stay in W
	bw := make([]bool, n)
	for v := range bw {
		bw[v] = inW[v] && B[v]
	}
	_, _, via := posAttractor(a, inW, bw, Max)
	for v := 0; v < n; v++ {
		if !inW[v] || a.Owner(v) != Max {
			continue
		}
		if via[v] >= 0 {
			smax[v] = via[v]
			continue
		}
		for _, e := range a.out[v] {
			if inW[a.edges[e].To] {
				smax[v] = e
				break
			}
		}
	}
	return &Solution{Values: values01(inW), MaxStrategy: smax, MinStrategy: smin,
		Certificate: Certificate{Kind: CertAlmostSureBuchi, Level: level, Rank: rank}}
}
