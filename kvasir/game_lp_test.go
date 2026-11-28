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
