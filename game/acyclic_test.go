package game

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

// randomDAG is an arena whose edges go to higher indices or back to the vertex itself (a self-loop), so it has no
// cycle but self-loops; the last vertex has only its self-loop.
func randomDAG(rng *rand.Rand, n int, random bool) *Arena {
	a := New()
	for v := 0; v < n; v++ {
		o := Owner(rng.IntN(2))
		if random && rng.IntN(3) == 0 && v < n-1 {
			o = Random
		}
		a.AddVertex(o, "")
	}
	for v := 0; v < n; v++ {
		var succ []int
		for k := 0; k < 1+rng.IntN(3); k++ {
			if u := v + rng.IntN(n-v); !contains(succ, u) {
				succ = append(succ, u)
			}
		}
		if a.Owner(v) == Random && len(succ) == 1 && succ[0] != n-1 {
			succ = append(succ, n-1)
		}
		w := func() *big.Rat { return big.NewRat(rng.Int64N(7)-3, 1+rng.Int64N(2)) }
		if a.Owner(v) != Random {
			for _, u := range succ {
				a.AddEdge(v, u, w(), "")
			}
			continue
		}
		rest := big.NewRat(1, 1)
		for i, u := range succ {
			p := new(big.Rat).Set(rest)
			if i < len(succ)-1 {
				p = big.NewRat(1, int64(len(succ)+rng.IntN(2)))
				rest.Sub(rest, p)
			}
			a.AddRandomEdge(v, u, w(), p, "")
		}
	}
	return a
}

func contains(s []int, x int) bool {
	for _, y := range s {
		if y == x {
			return true
		}
	}
	return false
}

// hasCycle is an independent cycle test (depth-first search, self-loops ignored).
func hasCycle(a *Arena) bool {
	color := make([]int, a.NumVertices())
	var dfs func(v int) bool
	dfs = func(v int) bool {
		color[v] = 1
		for _, e := range a.Out(v) {
			u := a.Edge(e).To
			if u == v {
				continue
			}
			if color[u] == 1 || color[u] == 0 && dfs(u) {
				return true
			}
		}
		color[v] = 2
		return false
	}
	for v := range color {
		if color[v] == 0 && dfs(v) {
			return true
		}
	}
	return false
}

// The acyclicity test agrees with an independent depth-first search, and its order puts successors first.
func TestTopoOrderDetectsCycles(t *testing.T) {
	rng := rand.New(rand.NewPCG(31, 32))
	cyclic := 0
	for trial := 0; trial < 400; trial++ {
		var a *Arena
		if trial%2 == 0 {
			a = randomDAG(rng, 2+rng.IntN(8), trial%4 == 0)
		} else {
			a = randomArena(rng, 2+rng.IntN(6), 2, trial%3 == 0)
		}
		order, ok := topoOrder(a)
		if ok == hasCycle(a) {
			t.Fatalf("trial %d: topoOrder ok=%v, depth-first search finds a cycle: %v", trial, ok, hasCycle(a))
		}
		if !ok {
			cyclic++
			continue
		}
		pos := make([]int, a.NumVertices())
		for i, v := range order {
			pos[v] = i
		}
		for e := 0; e < a.NumEdges(); e++ {
			if ed := a.Edge(e); ed.To != ed.From && pos[ed.To] > pos[ed.From] {
				t.Fatalf("trial %d: edge %d->%d against the order", trial, ed.From, ed.To)
			}
		}
	}
	if cyclic == 0 || cyclic == 400 {
		t.Fatalf("degenerate sample: %d cyclic arenas", cyclic)
	}
}

// On arenas without cycles but self-loops the fast path answers (Stats.Acyclic) with a certificate Check accepts,
// and its values equal the general route's (the discounted reduction, meanPayoffCore, on the same encoding) and,
// where the brute-force oracle reads the objective (stochastic reachability; the others on deterministic arenas),
// the oracle's. Method Halving keeps the general route.
func TestAcyclicFastPathAgrees(t *testing.T) {
	rng := rand.New(rand.NewPCG(41, 42))
	general := func(a *Arena, obj Objective) []*big.Rat {
		es := &Solution{}
		var err error
		switch obj.Kind {
		case MeanPayoff:
			err = meanPayoffCore(a, Options{}, es)
		case StochasticReach:
			err = meanPayoffCore(encodeReach(a, Reachability, obj.Target), Options{}, es)
		default:
			err = meanPayoffCore(encodeReach(a, obj.Kind, obj.Target), Options{}, es)
		}
		if err != nil {
			t.Fatalf("general route %s: %v", obj, err)
		}
		return es.Values
	}
	fast := 0
	for trial := 0; trial < 150; trial++ {
		n := 2 + rng.IntN(5)
		a := randomDAG(rng, n, trial%2 == 1)
		target := []int{rng.IntN(n)}
		for _, obj := range []Objective{{Kind: StochasticReach, Target: target}, {Kind: Reachability, Target: target},
			{Kind: Safety, Target: []int{0, rng.IntN(n)}}, {Kind: MeanPayoff}} {
			s, err := Solve(a, obj, Options{})
			if err != nil {
				t.Fatalf("trial %d %s: %v", trial, obj, err)
			}
			viaEncoding := obj.Kind == MeanPayoff || obj.Kind == StochasticReach || !a.Deterministic()
			if !viaEncoding {
				continue // deterministic reachability and safety: the attractor
			}
			if !s.Stats.Acyclic {
				t.Fatalf("trial %d %s: the fast path did not answer an acyclic arena", trial, obj)
			}
			fast++
			sameValues(t, string(obj.Kind)+"/general", s.Values, general(a, obj))
			if obj.Kind == StochasticReach || a.Deterministic() {
				sameValues(t, string(obj.Kind)+"/oracle", s.Values, oracleValues(t, a, obj))
			}
			if trial%30 == 0 {
				g, err := Solve(a, obj, Options{Method: Halving})
				if err == nil && g.Stats.Acyclic {
					t.Fatalf("Method Halving took the fast path")
				}
			}
		}
	}
	t.Logf("%d fast-path solves", fast)
	// a cyclic arena takes the general route
	a := New()
	x, y := a.AddVertex(Max, ""), a.AddVertex(Random, "")
	a.AddEdge(x, y, big.NewRat(1, 1), "")
	a.AddEdge(x, x, nil, "")
	a.AddRandomEdge(y, x, nil, big.NewRat(1, 2), "")
	a.AddRandomEdge(y, y, nil, big.NewRat(1, 2), "")
	s, err := Solve(a, Objective{Kind: MeanPayoff}, Options{})
	if err != nil || s.Stats.Acyclic {
		t.Fatalf("cyclic arena: %v, acyclic=%v", err, s != nil && s.Stats.Acyclic)
	}
}
