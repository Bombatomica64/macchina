// Package lp solves linear programs exactly over the rationals and returns checkable certificates.
//
// The canonical form is the one shared with the Rust implementation (spec/CONVENTIONS.md): maximize c^T x subject
// to A x <= b with x free. Every outcome carries its certificate (optimal primal-dual pair, Farkas vector, or
// feasible point and improving ray) and Check verifies it with a deliberately small, independent checker.
//
// Two backends:
//
//   - Simplex (the default, the reference): exact two-phase Bland-rule simplex. Exact, always terminates, NOT
//     strongly polynomial.
//   - Certificates: the certificate pipeline of OpenAI's "Strongly polynomial linear programming" (Nov 24 2026),
//     Sections 3.3-3.4 and the proof of Theorem 1: side decisions on the homogenized slack space, witness circuits
//     recovered by coordinate restriction and Cramer's rule (with the paper's Newton-identity determinant),
//     Farkas certificates of support <= 1 + rank A, and a strictly complementary optimal pair from one mixed
//     strict system. The side decisions come from a SideOracle. The paper's oracle (extremal-price search with
//     calibration and logarithmic compression, Theorems 2-3) is not implemented: PriceSearchSides returns
//     ErrUnsupported, and the default oracle, SimplexSides, uses the reference simplex. So this backend is
//     faithful in its reductions and certificates, but its running time is the oracle's: it is not, and is never
//     labelled, strongly polynomial.
//
// Stats counts exact rational operations, pivots, oracle calls and the largest intermediate bit length.
package lp

// Backend selects the algorithm.
type Backend int

const (
	// Simplex is the reference exact Bland-rule simplex.
	Simplex Backend = iota
	// Certificates is the paper's certificate pipeline over a SideOracle (Options.Oracle, default SimplexSides).
	Certificates
)

func (b Backend) String() string {
	switch b {
	case Simplex:
		return "simplex-bland"
	case Certificates:
		return "certificates"
	}
	return "unknown"
}

// Options configure Solve. The zero value uses the reference simplex.
type Options struct {
	Backend Backend
	// Oracle decides sides for the Certificates backend (default SimplexSides).
	Oracle SideOracle
}

// Solve maximizes p.C^T x subject to p.A x <= p.B and returns the outcome with its certificate.
func Solve(p *Problem, opt Options) (*Result, error) {
	if err := p.Validate(); err != nil {
		return nil, err
	}
	var st Stats
	var r *Result
	var err error
	name := opt.Backend.String()
	switch opt.Backend {
	case Simplex:
		r = solveSimplex(p, &st)
	case Certificates:
		o := opt.Oracle
		if o == nil {
			o = SimplexSides{}
		}
		name += "/" + o.Name()
		r, err = solveCertificates(p, o, &st)
	default:
		return nil, Unsupported("unknown backend %d", opt.Backend)
	}
	if err != nil {
		return nil, err
	}
	r.Backend, r.Stats = name, st
	return r, nil
}
