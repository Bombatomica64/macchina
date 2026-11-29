package symbolic

import (
	"fmt"
	"math/big"
)

// Multipliers certify one implication "premise ⇒ goal", premise a list of rows Pᵢ: aᵢ·z ≤ bᵢ and goal g·z ≤ β, z
// integer (affine Farkas lemma, with one Chvátal–Gomory rounding):
//   - default: Y ≥ 0, Σ Yᵢ aᵢ = g and Σ Yᵢ bᵢ ≤ β;
//   - Rounded: the same with g integral and ⌊Σ Yᵢ bᵢ⌋ ≤ β (g·z is an integer, at most Σ Yᵢ bᵢ, so at most its floor);
//   - Vacuous: the premise has no point: Y ≥ 0, Σ Yᵢ aᵢ = 0, Σ Yᵢ bᵢ < 0.
//
// Rationals are strings ("-3", "7/2"), as in the shared conventions.
type Multipliers struct {
	Y       []string `json:"y"`
	Rounded bool     `json:"rounded,omitempty"`
	Vacuous bool     `json:"vacuous,omitempty"`
}

// cti is why an implication could not be certified: a rational point of the premise breaking the goal (a
// counterexample to induction, possibly unreachable and possibly not integral), and with Ray the premise unbounded
// along it.
type cti struct {
	X, Ray []*big.Rat
}

func (c *cti) String() string {
	s := fmt.Sprintf("point %s", ratsString(c.X))
	if c.Ray != nil {
		s += fmt.Sprintf(" + t·%s, t → ∞", ratsString(c.Ray))
	}
	return s
}

func ratsString(v []*big.Rat) string {
	s := "("
	for i, x := range v {
		if i > 0 {
			s += ", "
		}
		s += x.RatString()
	}
	return s + ")"
}

func ratStrings(v []*big.Rat) []string {
	out := make([]string, len(v))
	for i, x := range v {
		out[i] = x.RatString()
	}
	return out
}

func integral(v []*big.Rat) bool {
	for _, x := range v {
		if !x.IsInt() {
			return false
		}
	}
	return true
}

func floorRat(x *big.Rat) *big.Int {
	q := new(big.Int)
	m := new(big.Int)
	q.DivMod(x.Num(), x.Denom(), m) // Euclidean: the remainder is ≥ 0, the denominator > 0: q is the floor
	return q
}

// prover discharges implications with an LP solver.
type prover struct {
	lp    LPSolver
	calls int
}

// implies certifies premise ⇒ goal, or says why not: max g·z over the premise.
func (p *prover) implies(premise []row, goal row) (*Multipliers, *cti, error) {
	p.calls++
	lp := LP{C: goal.a}
	for _, r := range premise {
		lp.A = append(lp.A, r.a)
		lp.B = append(lp.B, r.b)
	}
	if len(premise) == 0 {
		lp.A, lp.B = [][]*big.Rat{}, []*big.Rat{}
	}
	res, err := p.lp.Solve(lp)
	if err != nil {
		return nil, nil, err
	}
	switch res.Status {
	case Infeasible:
		return &Multipliers{Y: ratStrings(res.Y), Vacuous: true}, nil, nil
	case Unbounded:
		return nil, &cti{X: res.X, Ray: res.D}, nil
	case Optimal:
		if res.Value.Cmp(goal.b) <= 0 {
			return &Multipliers{Y: ratStrings(res.Y)}, nil, nil
		}
		if integral(goal.a) && new(big.Rat).SetInt(floorRat(res.Value)).Cmp(goal.b) <= 0 {
			return &Multipliers{Y: ratStrings(res.Y), Rounded: true}, nil, nil
		}
		return nil, &cti{X: res.X}, nil
	}
	return nil, nil, fmt.Errorf("symbolic: LP status %q", res.Status)
}

// feasible says whether the rows have a rational point; when not, the Farkas certificate.
func (p *prover) feasible(rows []row, n int) (bool, *Multipliers, error) {
	goal := row{a: zeros(n), b: new(big.Rat).SetInt64(-1)}
	m, _, err := p.implies(rows, goal)
	if err != nil {
		return false, nil, err
	}
	if m != nil && m.Vacuous {
		return false, m, nil
	}
	return true, nil, nil
}
