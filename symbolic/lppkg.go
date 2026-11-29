package symbolic

import (
	"github.com/Bombatomica64/macchina/lp"
)

// LPPackage solves the LPs with the lp package (its reference simplex, or the paper's certificate pipeline with
// Options.Backend = lp.Certificates). Its results go through the same independent certificate checker as Simplex's,
// so the choice of solver can change speed and completeness, never a Proven.
type LPPackage struct {
	Options lp.Options
}

var _ LPSolver = LPPackage{}

// Solve implements LPSolver.
func (s LPPackage) Solve(p LP) (LPResult, error) {
	r, err := lp.Solve(&lp.Problem{A: p.A, B: p.B, C: p.C}, s.Options)
	if err != nil {
		return LPResult{}, err
	}
	return LPResult{Status: string(r.Status), X: r.X, Y: r.Y, D: r.D, Value: r.Value}, nil
}
