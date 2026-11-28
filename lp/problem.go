package lp

import (
	"encoding/json"
	"fmt"
	"math/big"
)

// Problem is a linear program in the shared canonical form (spec/CONVENTIONS.md):
//
//	maximize c^T x  subject to  A x <= b,  x free.
//
// Nonnegativity is written as rows -x_j <= 0. A feasibility problem has c = 0. A has M rows and N columns.
type Problem struct {
	Name string
	A    [][]*big.Rat
	B    []*big.Rat
	C    []*big.Rat
}

// M is the number of constraint rows.
func (p *Problem) M() int { return len(p.A) }

// N is the number of variables.
func (p *Problem) N() int { return len(p.C) }

// Validate checks shapes and that every entry is set.
func (p *Problem) Validate() error {
	if len(p.C) == 0 {
		return Unsupported("an LP needs at least one variable")
	}
	if len(p.B) != len(p.A) {
		return Unsupported("A has %d rows but b has %d entries", len(p.A), len(p.B))
	}
	for i, row := range p.A {
		if len(row) != len(p.C) {
			return Unsupported("row %d of A has %d entries, want n=%d", i, len(row), len(p.C))
		}
		for j, x := range row {
			if x == nil {
				return Unsupported("A[%d][%d] is missing", i, j)
			}
		}
		if p.B[i] == nil {
			return Unsupported("b[%d] is missing", i)
		}
	}
	for j, x := range p.C {
		if x == nil {
			return Unsupported("c[%d] is missing", j)
		}
	}
	return nil
}

// Status is the outcome of an LP.
type Status string

const (
	Optimal    Status = "optimal"
	Infeasible Status = "infeasible"
	Unbounded  Status = "unbounded"
)

// Result is an LP outcome with its certificate, in the shared format:
//
//	optimal:    X (primal), Y (dual), Value      A X <= b, Y >= 0, A^T Y = c, b^T Y = c^T X = Value
//	infeasible: Y (Farkas)                       Y >= 0, A^T Y = 0, b^T Y < 0
//	unbounded:  X (feasible point), D (ray)      A X <= b, A D <= 0, c^T D > 0
//
// Check verifies a Result without trusting the solver.
type Result struct {
	Status  Status
	X, Y, D []*big.Rat
	Value   *big.Rat
	// Backend names the algorithm that produced the result (see Backend).
	Backend string
	Stats   Stats
}

type problemJSON struct {
	Kind   string          `json:"kind"`
	Name   string          `json:"name"`
	N      int             `json:"n"`
	M      int             `json:"m"`
	A      [][]string      `json:"A"`
	B      []string        `json:"b"`
	C      []string        `json:"c"`
	Expect json.RawMessage `json:"expect,omitempty"`
}

func parseVec(name string, xs []string) ([]*big.Rat, error) {
	out := make([]*big.Rat, len(xs))
	for i, s := range xs {
		r, err := ParseRat(s)
		if err != nil {
			return nil, fmt.Errorf("%s[%d]: %w", name, i, err)
		}
		out[i] = r
	}
	return out, nil
}

// ParseProblem reads a fixture {"kind":"lp", "n", "m", "A", "b", "c", ...}. It returns the raw "expect" member too.
func ParseProblem(data []byte) (*Problem, json.RawMessage, error) {
	var pj problemJSON
	if err := json.Unmarshal(data, &pj); err != nil {
		return nil, nil, Unsupported("malformed LP fixture: %v", err)
	}
	if pj.Kind != "lp" {
		return nil, nil, Unsupported("fixture kind %q is not \"lp\"", pj.Kind)
	}
	if pj.N != len(pj.C) || pj.M != len(pj.A) || pj.M != len(pj.B) {
		return nil, nil, Unsupported("declared n=%d m=%d disagree with |c|=%d, |A|=%d, |b|=%d", pj.N, pj.M, len(pj.C), len(pj.A), len(pj.B))
	}
	p := &Problem{Name: pj.Name}
	var err error
	if p.C, err = parseVec("c", pj.C); err != nil {
		return nil, nil, err
	}
	if p.B, err = parseVec("b", pj.B); err != nil {
		return nil, nil, err
	}
	for i, row := range pj.A {
		r, err := parseVec(fmt.Sprintf("A[%d]", i), row)
		if err != nil {
			return nil, nil, err
		}
		p.A = append(p.A, r)
	}
	return p, pj.Expect, p.Validate()
}

// MarshalJSON writes the problem as a fixture without "expect".
func (p *Problem) MarshalJSON() ([]byte, error) {
	pj := problemJSON{Kind: "lp", Name: p.Name, N: p.N(), M: p.M(), A: [][]string{}, B: fmtVec(p.B), C: fmtVec(p.C)}
	for _, row := range p.A {
		pj.A = append(pj.A, fmtVec(row))
	}
	return json.Marshal(pj)
}

func fmtVec(v []*big.Rat) []string {
	out := make([]string, len(v))
	for i, x := range v {
		out[i] = FormatRat(x)
	}
	return out
}

type resultJSON struct {
	Status string   `json:"status"`
	X      []string `json:"x,omitempty"`
	Y      []string `json:"y,omitempty"`
	D      []string `json:"d,omitempty"`
	Value  string   `json:"value,omitempty"`
}

// MarshalJSON writes the outcome in the shared format ({"status":"optimal","x","y","value"} etc.).
func (r *Result) MarshalJSON() ([]byte, error) {
	rj := resultJSON{Status: string(r.Status)}
	switch r.Status {
	case Optimal:
		rj.X, rj.Y, rj.Value = fmtVec(r.X), fmtVec(r.Y), FormatRat(r.Value)
	case Infeasible:
		rj.Y = fmtVec(r.Y)
	case Unbounded:
		rj.X, rj.D = fmtVec(r.X), fmtVec(r.D)
	}
	return json.Marshal(rj)
}

// UnmarshalJSON reads an outcome in the shared format (used to check certificates produced elsewhere).
func (r *Result) UnmarshalJSON(data []byte) error {
	var rj resultJSON
	if err := json.Unmarshal(data, &rj); err != nil {
		return err
	}
	*r = Result{Status: Status(rj.Status)}
	var err error
	if r.X, err = parseVec("x", rj.X); err != nil {
		return err
	}
	if r.Y, err = parseVec("y", rj.Y); err != nil {
		return err
	}
	if r.D, err = parseVec("d", rj.D); err != nil {
		return err
	}
	if rj.Value != "" {
		if r.Value, err = ParseRat(rj.Value); err != nil {
			return err
		}
	}
	return nil
}
