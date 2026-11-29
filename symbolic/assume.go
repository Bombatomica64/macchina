package symbolic

import (
	"fmt"
	"maps"
	"math/big"
	"slices"
)

// Every claim is "for every parameter value satisfying Assume". When no integer satisfies Assume, every claim holds
// vacuously (a False property, an infinite loop "terminating"): true by the letter and useless. So each check first
// decides whether Assume has a point, as far as it cheaply can:
//
//   - no rational point (an LP, its Farkas multipliers re-checked by CheckVacuity): no integer point either. Every
//     claim is Vacuous, never Proven;
//   - an integer point found (a Witness, by a bounded search: the instances, the rounding of the LP's rational point,
//     a box around 0): the claims are proven of a non-empty set of instances, and the certificate carries the witness
//     (CheckCertificate re-checks it);
//   - a rational point but no integer one found: integer feasibility of a polyhedron is NP-hard in general, so the
//     search gives up; the claims Proven are marked Conditional (vacuous if Assume has no integer point after all).

// Assumptions is what a check found about Assume's satisfiability: exactly one of Witness, Farkas, Conditional.
type Assumptions struct {
	// Witness is an integer parameter value satisfying Assume.
	Witness map[string]int64 `json:"witness,omitempty"`
	// Farkas proves Assume has no rational point (so no integer one): Assume ⇒ 0 ≤ −1, checked by CheckVacuity.
	Farkas *Multipliers `json:"farkas,omitempty"`
	// Conditional: Assume has a rational point, but no integer one was found among Searched candidates.
	Conditional bool `json:"conditional,omitempty"`
	Searched    int  `json:"searched,omitempty"`
}

const vacuousWhy = "vacuous: assumptions unsatisfiable (no parameter value satisfies Assume, so the claim is about no " +
	"instance; the Farkas multipliers are in Report.Assumptions, CheckVacuity checks them)"

func conditionalWhy(searched int) string {
	return fmt.Sprintf("conditional: Assume has a rational point but no integer parameter value satisfying it was found "+
		"(%d candidates searched); if it has none, this claim is vacuous", searched)
}

// maxWitnessSearch bounds the integer witness search (candidates evaluated against Assume).
const maxWitnessSearch = 1 << 16

// CheckVacuity checks that mu proves m's Assume unsatisfiable over the rationals (so over the integers): the
// implication Assume ⇒ 0 ≤ −1, with the certificate checker's rules (Multipliers).
func CheckVacuity(m *Model, mu Multipliers) error {
	if err := m.Validate(); err != nil {
		return err
	}
	k := &ck{m: m, names: append(slices.Clone(m.Params), m.Vars...), idx: map[string]int{}}
	for i, n := range k.names {
		k.idx[n] = i
	}
	falseRow := ckRow{a: make([]*big.Rat, len(k.names)), b: big.NewRat(-1, 1)}
	for i := range falseRow.a {
		falseRow.a[i] = new(big.Rat)
	}
	if err := check(k.rowsOf(m.Assume), falseRow, mu, true); err != nil {
		return fmt.Errorf("symbolic: vacuity: %w", err)
	}
	return nil
}

// assumeHolds says whether the parameter values satisfy Assume (a missing parameter: no).
func (m *Model) assumeHolds(params map[string]int64) bool {
	val := func(v string) (*big.Int, bool) { x, ok := params[v]; return big.NewInt(x), ok }
	for _, c := range m.Assume {
		if ok, err := c.holds(val); err != nil || !ok {
			return false
		}
	}
	return true
}

// assumptions decides Assume's satisfiability as described above; instances are tried first as witnesses.
func (c *checker) assumptions() (*Assumptions, error) {
	m := c.m
	tried := 0
	try := func(params map[string]int64) bool {
		tried++
		return m.assumeHolds(params)
	}
	for _, p := range c.instances() {
		if try(p) {
			return &Assumptions{Witness: maps.Clone(p)}, nil
		}
	}
	rows := c.sp.allRows(m.Assume)
	mu, pt, err := c.p.implies(rows, falseRow(len(c.sp.names)))
	if err != nil {
		return nil, err
	}
	if mu != nil {
		if CheckVacuity(m, *mu) == nil {
			return &Assumptions{Farkas: mu}, nil
		}
		pt = nil // the solver's infeasibility proof is wrong: no information, search on
	}
	np := len(m.Params)
	cur := map[string]int64{}
	// the rounding of the LP's rational point, each parameter floor or ceil (the first 12 parameters varied)
	if pt != nil && pt.X != nil {
		base := make([]int64, np)
		ok := true
		for i := range np {
			f := floorRat(pt.X[i])
			if !f.IsInt64() {
				ok = false
				break
			}
			base[i] = f.Int64()
		}
		for mask := 0; ok && mask < 1<<min(np, 12); mask++ {
			for i, p := range m.Params {
				cur[p] = base[i]
				if i < 12 && mask>>i&1 == 1 && !pt.X[i].IsInt() {
					cur[p]++
				}
			}
			if try(cur) {
				return &Assumptions{Witness: maps.Clone(cur)}, nil
			}
		}
	}
	// a box [−r, r]^np around 0, as large as the budget allows
	if np > 0 {
		r := int64(0)
		for pow(2*(r+1)+1, np) <= maxWitnessSearch {
			r++
		}
		var rec func(i int) bool
		rec = func(i int) bool {
			if i == np {
				return try(cur)
			}
			for v := -r; v <= r; v++ {
				cur[m.Params[i]] = v
				if rec(i + 1) {
					return true
				}
			}
			return false
		}
		if rec(0) {
			return &Assumptions{Witness: maps.Clone(cur)}, nil
		}
	} else if try(cur) {
		return &Assumptions{Witness: map[string]int64{}}, nil
	}
	return &Assumptions{Conditional: true, Searched: tried}, nil
}

// pow is b^e, saturating above maxWitnessSearch.
func pow(b int64, e int) int64 {
	r := int64(1)
	for range e {
		if r *= b; r > maxWitnessSearch {
			return maxWitnessSearch + 1
		}
	}
	return r
}

// vacuous is the report of a model whose Assume is unsatisfiable: every claim Vacuous, no certificate.
func (c *checker) vacuous(rep *Report, as *Assumptions, claims []string) *Report {
	for _, cl := range claims {
		rep.Verdicts = append(rep.Verdicts, Verdict{Claim: cl, Status: Vacuous, Reason: vacuousWhy})
	}
	rep.Assumptions = as
	rep.LPs = c.p.calls
	return rep
}
