package kvasir

import (
	"math/rand/v2"
	"testing"

	"github.com/Bombatomica64/macchina/game"
)

// The adversarial settlement game is a Büchi game: package game's Büchi solver agrees with ours on random arenas.
func TestAdversarialSettlementIsPackageGamesBuchi(t *testing.T) {
	for seed := range uint64(1500) {
		r := rand.New(rand.NewPCG(seed, 7))
		a := randomArena(r)
		for _, safe := range []bool{false, true} {
			sol, _ := SolveSettlement(a, Adversarial, safe)
			g, target := a.BuchiArena(safe)
			gs, err := game.Solve(g, game.Objective{Kind: game.Buchi, Target: target}, game.Options{Chance: game.Adversarial})
			if err != nil {
				t.Fatalf("seed %d: %v", seed, err)
			}
			for v := range a.V {
				if gs.Wins(v) != sol.Win[v] {
					t.Fatalf("seed %d safe %v vertex %d: package game %v, ours %v", seed, safe, v, gs.Wins(v), sol.Win[v])
				}
			}
		}
	}
}

// Package game's solvers through the adapter: the brute-force values, and our checkers accept their certificates.
func TestGameSolverAgainstBruteForce(t *testing.T) {
	for _, m := range []game.Method{game.StrategyIteration, game.Halving} {
		s := GameSolver{Options: game.Options{Method: m}}
		for seed := range uint64(300) {
			r := rand.New(rand.NewPCG(seed, 11))
			q := randomQ(r, r.IntN(2) == 0, true)
			for v := range q.Target {
				if q.Target[v] {
					q.Out[v] = []QEdge{{To: v, Weight: q.Out[v][0].Weight, Prob: q.Out[v][0].Prob}}
					if q.Owner[v] == Random {
						q.Out[v][0].Prob = ratOne()
					}
				}
			}
			ref, _ := brute{}.StochasticReach(q.Conv(), targets(q))
			o, err := s.StochasticReach(q.Conv(), targets(q))
			if err != nil {
				t.Fatalf("%v seed %d: %v", m, seed, err)
			}
			if err := CheckReach(q, o); err != nil {
				t.Fatalf("%v seed %d: %v", m, seed, err)
			}
			for v := range q.Owner {
				if o.Values[v].Cmp(ref.Values[v]) != 0 {
					t.Fatalf("%v seed %d vertex %d: %s, brute %s", m, seed, v, o.Values[v].RatString(), ref.Values[v].RatString())
				}
			}
			q2 := randomQ(rand.New(rand.NewPCG(seed, 13)), false, false)
			ref2, _ := brute{}.MeanPayoff(q2.Conv())
			o2, err := s.MeanPayoff(q2.Conv())
			if err != nil {
				t.Fatalf("%v seed %d: %v", m, seed, err)
			}
			if err := CheckMeanPayoff(q2, o2); err != nil {
				t.Fatalf("%v seed %d: %v", m, seed, err)
			}
			for v := range q2.Owner {
				if o2.Values[v].Cmp(ref2.Values[v]) != 0 {
					t.Fatalf("%v seed %d vertex %d: mean payoff %s, brute %s", m, seed, v, o2.Values[v].RatString(), ref2.Values[v].RatString())
				}
			}
		}
	}
}

// StrongFair on an arena without cycles but at rest: almost-sure Büchi(rest) is almost-sure reachability of a state
// at rest with nothing left, which package game's stochastic reachability gives (value 1) once the environment's
// vertices are made random (uniform: only the support matters).
func TestStrongFairIsAlmostSureReachOnAcyclicArenas(t *testing.T) {
	checked := 0
	for seed := range seeds / 2 {
		sys := rsystem(seed)
		if !small(sys) {
			continue
		}
		a, err := BuildArena(Game[rworld]{Sys: sys}, false)
		if err != nil {
			t.Fatal(err)
		}
		if len(a.V) > 40 {
			continue // package game's exact strategy iteration takes seconds past a few dozen vertices here
		}
		sol, _ := SolveSettlement(&a.Arena, StrongFair, false)
		q := a.Arena.quant(nil, func(v int) Owner {
			if a.V[v].Owner == Max {
				return Max
			}
			return Min
		})
		for v := range q.Owner {
			if q.Owner[v] == Min {
				q.Owner[v] = Random
				for i := range q.Out[v] {
					q.Out[v][i].Prob = ratFrac(1, len(q.Out[v]))
				}
			}
		}
		var target []int
		for v, x := range a.V {
			if x.Kind == StateVertex && x.Settled && len(a.Events[x.State]) == 0 {
				target = append(target, v)
			}
		}
		c := q.Conv()
		if _, err := (AcyclicSolver{}).StochasticReach(c, target); err != nil {
			continue // cyclic: not this comparison
		}
		o, err := GameSolver{}.StochasticReach(c, target)
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		for v := range a.V {
			if (o.Values[v].Cmp(ratOne()) == 0) != sol.Win[v] {
				t.Fatalf("seed %d vertex %d: P = %s, strong-fair win %v", seed, v, o.Values[v].RatString(), sol.Win[v])
			}
		}
		checked++
		if checked >= 25 {
			break
		}
	}
	if checked == 0 {
		t.Fatal("no acyclic system")
	}
	t.Logf("%d systems", checked)
}

// Export builds package game's arena with game.FromGraph, each step classified on its own: on random systems the
// adversarial settlement (Büchi on the settled states) has the same winner at every System state as ours.
func TestExportIsTheKvasirArena(t *testing.T) {
	checked := 0
	for seed := range seeds {
		sys := rsystem(seed)
		if !small(sys) {
			continue
		}
		a, err := BuildArena(Game[rworld]{Sys: sys}, false)
		if err != nil {
			t.Fatal(err)
		}
		x, err := a.Export()
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		var target []int
		for st := range a.Arena.States {
			if a.V[a.vertex[st]].Settled {
				target = append(target, x.StateVertex[st])
			}
		}
		gs, err := game.Solve(x.Arena, game.Objective{Kind: game.Buchi, Target: target}, game.Options{Chance: game.Adversarial})
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		sol, _ := SolveSettlement(&a.Arena, Adversarial, false)
		for st := range a.Arena.States {
			if gs.Wins(x.StateVertex[st]) != sol.Win[a.vertex[st]] {
				t.Fatalf("seed %d state %d: package game %v, ours %v", seed, st, gs.Wins(x.StateVertex[st]), sol.Win[a.vertex[st]])
			}
		}
		checked++
	}
	if checked == 0 {
		t.Fatal("no system checked")
	}
	t.Logf("%d systems", checked)
}

// StrongFair is almost-sure Büchi on the settled states with the environment's steps chance (any positive
// probabilities: uniform here): package game's attractor algorithm (Chance AlmostSure) agrees with ours on random
// systems, cyclic ones included. The arena is the kvasir one, given to game.FromGraph vertex by vertex, each edge
// classified on its own by the owner of its vertex (its name, "answer:writer", doesn't say).
func TestStrongFairIsAlmostSureBuchi(t *testing.T) {
	checked, cyclic := 0, 0
	for seed := range seeds {
		sys := rsystem(seed)
		if !small(sys) {
			continue
		}
		a, err := BuildArena(Game[rworld]{Sys: sys}, false)
		if err != nil {
			t.Fatal(err)
		}
		g := game.Graph{States: len(a.V)}
		var classes []game.Class
		var target []int
		for v, x := range a.V {
			if x.Kind == StateVertex && x.Settled {
				target = append(target, v)
			}
			for _, e := range a.Out[v] {
				name := "rest"
				if e.Event >= 0 {
					name = a.Events[x.State][e.Event].EventName()
				}
				g.Transitions = append(g.Transitions, game.Transition{From: v, To: e.To, Event: name})
				c := game.Class{Owner: game.Random, Prob: ratFrac(1, len(a.Out[v]))}
				if x.Owner == Max {
					c = game.Class{Owner: game.Max}
				}
				classes = append(classes, c)
			}
		}
		ex, err := game.FromGraph(g, game.Classification{Transition: func(i int, _ game.Transition) game.Class { return classes[i] }})
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		gs, err := game.Solve(ex.Arena, game.Objective{Kind: game.Buchi, Target: ex.Vertices(target)},
			game.Options{Chance: game.AlmostSure})
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		if err := game.Check(ex.Arena, game.Objective{Kind: game.Buchi, Target: ex.Vertices(target)}, game.AlmostSure, gs); err != nil {
			t.Fatalf("seed %d: package game's certificate: %v", seed, err)
		}
		sol, _ := SolveSettlement(&a.Arena, StrongFair, false)
		for v := range a.V {
			if gs.Wins(ex.StateVertex[v]) != sol.Win[v] {
				t.Fatalf("seed %d vertex %d: almost-sure %v, strong-fair %v", seed, v, gs.Wins(ex.StateVertex[v]), sol.Win[v])
			}
		}
		if hasCycle(&a.Arena) {
			cyclic++
		}
		checked++
	}
	if checked == 0 || cyclic == 0 {
		t.Fatalf("%d systems, %d cyclic", checked, cyclic)
	}
	t.Logf("%d systems, %d cyclic", checked, cyclic)
}

// hasCycle: a has a cycle other than the self-loop of a state at rest.
func hasCycle(a *Arena) bool {
	color := make([]uint8, len(a.V)) // 0 new, 1 on the stack, 2 done
	var visit func(v int) bool
	visit = func(v int) bool {
		color[v] = 1
		for _, e := range a.Out[v] {
			if e.Event == -1 {
				continue
			}
			if color[e.To] == 1 || color[e.To] == 0 && visit(e.To) {
				return true
			}
		}
		color[v] = 2
		return false
	}
	for v := range a.V {
		if color[v] == 0 && visit(v) {
			return true
		}
	}
	return false
}
