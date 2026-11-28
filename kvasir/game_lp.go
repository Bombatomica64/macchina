package kvasir

import (
	"fmt"
	"math/big"

	"github.com/Bombatomica64/macchina/game"
)

// GameSolver is the QuantSolver of package game: strategy iteration with exact evaluation (Method
// StrategyIteration) or the strongly polynomial route through discounted games (Halving). It solves cyclic arenas,
// which AcyclicSolver does not. Its own certificate is checked by package game; the answer is checked again here
// (CheckReach, CheckMeanPayoff), with nothing shared.
//
// The arena is built with package game's constructors from the kvasir arena, not with game.FromGraph: FromGraph
// classifies a step by its event's name, and a kvasir step's name ("answer:writer") is the same whether its command
// is a choice point, an assumed distribution or the environment's; nor can a state hold two independent chance
// groups there (two members answering commands with distributions). games-kvasir.md says what to change in it.
type GameSolver struct {
	Options game.Options
}

// toGame builds package game's arena from the conventions' form.
func toGame(c ConvArena) (*game.Arena, error) {
	g, err := parseConv(c)
	if err != nil {
		return nil, err
	}
	a := game.New()
	for v := range g.owner {
		a.AddVertex([...]game.Owner{game.Max, game.Min, game.Random}[g.owner[v]], "")
	}
	for v, out := range g.out {
		for _, e := range out {
			if g.owner[v] == Random {
				a.AddRandomEdge(v, e.To, e.Weight, e.Prob, "")
			} else {
				a.AddEdge(v, e.To, e.Weight, "")
			}
		}
	}
	return a, a.Validate()
}

func outcome(a *game.Arena, s *game.Solution) QuantOutcome {
	o := QuantOutcome{Values: map[int]*big.Rat{}, StrategyMax: map[int]int{}, StrategyMin: map[int]int{}}
	for v := range a.NumVertices() {
		o.Values[v] = s.Values[v]
		if x := s.MaxStrategy.Succ(a, v); x >= 0 {
			o.StrategyMax[v] = x
		}
		if x := s.MinStrategy.Succ(a, v); x >= 0 {
			o.StrategyMin[v] = x
		}
	}
	return o
}

// StochasticReach implements QuantSolver.
func (s GameSolver) StochasticReach(c ConvArena, target []int) (QuantOutcome, error) {
	a, err := toGame(c)
	if err != nil {
		return QuantOutcome{}, err
	}
	sol, err := game.Solve(a, game.Objective{Kind: game.StochasticReach, Target: target}, s.Options)
	if err != nil {
		return QuantOutcome{}, fmt.Errorf("kvasir: package game: %w", err)
	}
	return outcome(a, sol), nil
}

// MeanPayoff implements QuantSolver.
func (s GameSolver) MeanPayoff(c ConvArena) (QuantOutcome, error) {
	a, err := toGame(c)
	if err != nil {
		return QuantOutcome{}, err
	}
	sol, err := game.Solve(a, game.Objective{Kind: game.MeanPayoff}, s.Options)
	if err != nil {
		return QuantOutcome{}, fmt.Errorf("kvasir: package game: %w", err)
	}
	return outcome(a, sol), nil
}

// BuchiArena is the arena as package game's for the Adversarial settlement question, a cross-check: Büchi on the
// settled states, bad states (with safe) made absorbing outside the target, chance resolved by Min.
func (a *Arena) BuchiArena(safe bool) (*game.Arena, []int) {
	g := game.New()
	for _, x := range a.V {
		g.AddVertex([...]game.Owner{game.Max, game.Min, game.Min}[x.Owner], "")
	}
	var target []int
	for v, x := range a.V {
		if safe && x.Bad {
			g.AddEdge(v, v, nil, "")
			continue
		}
		if x.Kind == StateVertex && x.Settled {
			target = append(target, v)
		}
		for _, e := range a.Out[v] {
			g.AddEdge(v, e.To, nil, "")
		}
	}
	return g, target
}
