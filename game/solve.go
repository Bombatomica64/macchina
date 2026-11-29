// Package game solves explicit two-player (and stochastic) games on graphs exactly, with positional strategies for
// both players and certificates checked by a separate, simpler checker (Check).
//
// Objectives: reachability, safety, Büchi, co-Büchi and parity (qualitative), discounted and mean payoff
// (quantitative), and stochastic reachability (simple stochastic games). Classical algorithms are the baselines:
// linear-time attractors, Zielonka's recursive algorithm, strategy iteration with exact policy evaluation. The
// discounted solver can instead run the two-player gap-halving algorithm of OpenAI's "Strongly polynomial linear
// programming" (Nov 24 2026), Section 6.3 (MethodHalving): policy guarantees by MDP linear programs (Section 6.2)
// and exact clipped fixed points from Corollary 10's cell LPs. docs/games.md says what each solver guarantees.
//
// Almost-sure Büchi on stochastic arenas (Chance AlmostSure) uses the classical attractor algorithm. Policy
// evaluation is sparse exact elimination, and arenas without cycles but self-loops are solved by backward induction.
//
// Everything is exact (math/big). A solver's result is polynomial in the explicit arena; for a Macchina model the
// explicit arena is the explored state graph, which is exponential in the Go model.
package game

import (
	"fmt"
	"math/big"

	"github.com/Bombatomica64/macchina/lp"
)

// Kind names an objective, as in fixtures.
type Kind string

const (
	Reachability    Kind = "reachability"     // Max reaches Target (probability on stochastic arenas)
	Safety          Kind = "safety"           // Max stays in Target, the safe set (probability on stochastic arenas)
	Buchi           Kind = "buchi"            // Max visits Target infinitely often
	CoBuchi         Kind = "cobuchi"          // Max eventually stays in Target for ever
	Parity          Kind = "parity"           // the largest priority seen infinitely often is even
	MeanPayoff      Kind = "meanpayoff"       // Max maximizes the liminf average edge weight
	Discounted      Kind = "discounted"       // Max maximizes sum_k Lambda^k w(e_{k+1})
	StochasticReach Kind = "stochastic_reach" // Max maximizes the probability of reaching Target
)

// Objective is what Max wants. Min wants the opposite (zero-sum).
type Objective struct {
	Kind   Kind
	Target []int    // vertices, for reachability, safety, Büchi, co-Büchi, stochastic reachability
	Lambda *big.Rat // discount factor in (0,1), for discounted
}

// qualitative reports whether Options.Chance applies to the kind (reachability, safety, Büchi, co-Büchi, parity).
func (k Kind) qualitative() bool {
	switch k {
	case Reachability, Safety, Buchi, CoBuchi, Parity:
		return true
	}
	return false
}

// validate checks that obj is a question about a: a known kind, target vertices of a, and for discounted a
// discount factor in (0,1). Errors are lp.ErrUnsupported (the question is outside the model).
func (obj Objective) validate(a *Arena) error {
	switch obj.Kind {
	case Reachability, Safety, Buchi, CoBuchi, Parity, MeanPayoff, Discounted, StochasticReach:
	default:
		return lp.Unsupported("unknown objective %q", obj.Kind)
	}
	for _, t := range obj.Target {
		if t < 0 || t >= a.NumVertices() {
			return lp.Unsupported("target vertex %d does not exist", t)
		}
	}
	if obj.Kind == Discounted && (obj.Lambda == nil || obj.Lambda.Sign() <= 0 || obj.Lambda.Cmp(big.NewRat(1, 1)) >= 0) {
		return lp.Unsupported("discount factor must be a rational in (0,1), got %v", obj.Lambda)
	}
	return nil
}

// String renders the objective for messages.
func (obj Objective) String() string {
	s := string(obj.Kind)
	if obj.Lambda != nil {
		s += " lambda=" + obj.Lambda.RatString()
	}
	if obj.Target != nil {
		s += fmt.Sprintf(" target=%v", obj.Target)
	}
	return s
}

// Method selects the algorithm where there is a choice.
type Method int

const (
	// StrategyIteration is the classical baseline (two-level strategy iteration with exact evaluation).
	StrategyIteration Method = iota
	// Halving is the paper's gap-halving algorithm (Section 6.3) for discounted games, and for the discounted
	// games mean payoff is reduced to.
	Halving
)

func (m Method) String() string {
	if m == Halving {
		return "halving"
	}
	return "strategy-iteration"
}

// Chance says how the qualitative objectives (reachability, safety, Büchi, co-Büchi, parity) read Random vertices.
type Chance int

const (
	// Probabilistic (the default) uses the probabilities: reachability and safety values are Max's optimal
	// probabilities (spec/CONVENTIONS.md). Büchi, co-Büchi and parity on arenas with Random vertices are then
	// unsupported (quantitative stochastic parity is not implemented).
	Probabilistic Chance = iota
	// Adversarial resolves Random vertices by Min: sure winning, the conservative reading for verification.
	Adversarial
	// Cooperative resolves Random vertices by Max.
	Cooperative
	// AlmostSure keeps the probabilities and asks whether Max wins with probability 1: values are 1 where Max wins
	// almost surely and 0 where Min makes Max lose with positive probability. Supported for Büchi (the classical
	// attractor algorithm, certificate CertAlmostSureBuchi); the other objectives are unsupported under it.
	AlmostSure
)

func (c Chance) String() string {
	switch c {
	case Probabilistic:
		return "probabilistic"
	case Adversarial:
		return "adversarial"
	case Cooperative:
		return "cooperative"
	case AlmostSure:
		return "almost-sure"
	}
	return fmt.Sprintf("chance(%d)", int(c))
}

func (c Chance) owner() Owner {
	if c == Cooperative {
		return Max
	}
	return Min
}

// Options configure Solve. The zero value is sensible.
type Options struct {
	Method Method
	Chance Chance
	// LP configures the linear programs (MDP evaluations, cell LPs, certificate LPs).
	LP lp.Options
	// MaxIterations bounds the outer iterations of the iterative methods (default 10000); hitting it is an error,
	// never a silent approximate answer.
	MaxIterations int
}

func (o Options) maxIter() int {
	if o.MaxIterations > 0 {
		return o.MaxIterations
	}
	return 10000
}

// Certificate kinds (spec/CONVENTIONS.md changelog, item 4).
const (
	// CertBellman: discounted values satisfy the Bellman equations and the strategies attain them.
	CertBellman = "bellman"
	// CertGainBias: mean payoff (and reachability-type objectives after the mean-payoff encoding): HLower
	// certifies v_i <= P_a v and v_i + h_i <= r_a + P_a h for every action of the Min-MDP with MaxStrategy fixed;
	// HUpper the reversed inequalities for the Max-MDP with MinStrategy fixed.
	CertGainBias = "gain_bias"
	// CertParityRegions: deterministic (or Chance-resolved) arenas; with MaxStrategy fixed every cycle reachable
	// from a won vertex has even maximal priority, with MinStrategy fixed every cycle reachable from a lost
	// vertex has odd maximal priority.
	CertParityRegions = "parity_regions"
	// CertAlmostSureBuchi: Büchi under Chance AlmostSure. Level is 0 at won vertices; at lost ones the round k >= 1
	// of the attractor algorithm that removed it, and Rank its distance to the round's trap (rank 0: the trap,
	// which holds no target vertex). See checkAlmostSureBuchi.
	CertAlmostSureBuchi = "almost_sure_buchi"
)

// Certificate is the evidence Check verifies.
type Certificate struct {
	Kind           string
	HLower, HUpper []*big.Rat
	Level, Rank    []int // CertAlmostSureBuchi only
}

// Solution is the outcome: the value of every vertex for Max, positional strategies of both players that are
// optimal from every vertex, and a certificate. Qualitative objectives have values 1 (Max wins) and 0 (Min wins);
// reachability and safety on stochastic arenas have probabilities.
type Solution struct {
	Objective   Objective
	Chance      Chance
	Values      []*big.Rat
	MaxStrategy Strategy
	MinStrategy Strategy
	Certificate Certificate
	Stats       Stats
}

// Wins reports whether Max wins from v (value 1).
func (s *Solution) Wins(v int) bool { return s.Values[v].Cmp(big.NewRat(1, 1)) == 0 }

// Stats instruments a solve.
type Stats struct {
	Iterations    int `json:"iterations"`
	Evaluations   int `json:"evaluations"`
	LPs           int `json:"lps"`
	LinearSystems int `json:"linear_systems"`
	Discounts     int `json:"discounts"` // discount factors tried by the mean-payoff reduction
	// Acyclic is set when backward induction solved the game (no cycle but self-loops; Method StrategyIteration).
	Acyclic bool     `json:"acyclic"`
	LP      lp.Stats `json:"lp"`
}

// Solve solves the game a for objective obj, and checks its own certificate before returning.
func Solve(a *Arena, obj Objective, opt Options) (*Solution, error) {
	if err := a.Validate(); err != nil {
		return nil, err
	}
	if err := obj.validate(a); err != nil {
		return nil, err
	}
	var s *Solution
	var err error
	resolved := a.Deterministic() || opt.Chance == Adversarial || opt.Chance == Cooperative
	if opt.Chance == AlmostSure && obj.Kind.qualitative() && obj.Kind != Buchi {
		return nil, lp.Unsupported("%s under Chance AlmostSure is not implemented (Büchi is)", obj.Kind)
	}
	switch {
	case obj.Kind == Buchi && opt.Chance == AlmostSure:
		s = solveAlmostSureBuchi(a, obj.Target)
	case obj.Kind == Buchi || obj.Kind == CoBuchi || obj.Kind == Parity:
		if !resolved {
			return nil, lp.Unsupported("%s on an arena with random vertices: quantitative stochastic parity (the "+
				"paper's priority mean payoff) is not implemented; use Chance: AlmostSure (Büchi) or Adversarial", obj.Kind)
		}
		s, err = solveQualitative(a, obj, opt)
	}
	switch obj.Kind {
	case Reachability, Safety:
		if resolved {
			s, err = solveQualitative(a, obj, opt)
		} else {
			s, err = solveReachType(a, obj, opt)
		}
	case StochasticReach:
		s, err = solveReachType(a, obj, opt)
	case Buchi, CoBuchi, Parity: // above
	case Discounted:
		s, err = solveDiscounted(a, obj.Lambda, opt)
	case MeanPayoff:
		s, err = solveMeanPayoff(a, opt)
	}
	if err != nil {
		return nil, err
	}
	s.Objective = obj
	if obj.Kind.qualitative() {
		s.Chance = opt.Chance
	}
	if err := Check(a, obj, opt.Chance, s); err != nil {
		return nil, fmt.Errorf("game: internal error, the solver's own certificate fails: %w", err)
	}
	return s, nil
}

func ratI(n int64) *big.Rat { return big.NewRat(n, 1) }

func values01(win []bool) []*big.Rat {
	v := make([]*big.Rat, len(win))
	for i, w := range win {
		if w {
			v[i] = ratI(1)
		} else {
			v[i] = ratI(0)
		}
	}
	return v
}
