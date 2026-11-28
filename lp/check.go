package lp

import (
	"fmt"
	"math/big"
)

// Check verifies r as a certificate for p, sharing no code with the solvers: only big.Rat arithmetic on the data.
//
//	optimal:    A x <= b, y >= 0, A^T y = c, b^T y = c^T x = value   (weak duality makes both optimal)
//	infeasible: y >= 0, A^T y = 0, b^T y < 0, |supp y| <= rank A + 1 (Farkas; the bound is spec/CONVENTIONS.md
//	            changelog item 2, Theorem 1 item 3)
//	unbounded:  A x <= b, A d <= 0, c^T d > 0
//
// A malformed problem (ragged A, missing entries) or a nil result is an error, never a panic.
func Check(p *Problem, r *Result) error {
	if p == nil || r == nil {
		return fmt.Errorf("nil problem or result")
	}
	if err := p.Validate(); err != nil {
		return err
	}
	m, n := len(p.A), len(p.C)
	vec := func(name string, v []*big.Rat, want int) error {
		if len(v) != want {
			return fmt.Errorf("%s has %d entries, want %d", name, len(v), want)
		}
		for i, x := range v {
			if x == nil {
				return fmt.Errorf("%s[%d] missing", name, i)
			}
		}
		return nil
	}
	dot := func(u, v []*big.Rat) *big.Rat {
		s, t := new(big.Rat), new(big.Rat)
		for i := range u {
			s.Add(s, t.Mul(u[i], v[i]))
		}
		return s
	}
	col := func(j int) []*big.Rat {
		c := make([]*big.Rat, m)
		for i := range p.A {
			c[i] = p.A[i][j]
		}
		return c
	}
	rowsLE := func(name string, x []*big.Rat, rhs func(i int) *big.Rat) error {
		for i := range p.A {
			if dot(p.A[i], x).Cmp(rhs(i)) > 0 {
				return fmt.Errorf("row %d of A %s is violated", i, name)
			}
		}
		return nil
	}
	nonneg := func(name string, y []*big.Rat) error {
		for i, x := range y {
			if x.Sign() < 0 {
				return fmt.Errorf("%s[%d] = %s < 0", name, i, x.RatString())
			}
		}
		return nil
	}
	switch r.Status {
	case Optimal:
		if err := vec("x", r.X, n); err != nil {
			return err
		}
		if err := vec("y", r.Y, m); err != nil {
			return err
		}
		if r.Value == nil {
			return fmt.Errorf("optimal result without value")
		}
		if err := rowsLE("x <= b", r.X, func(i int) *big.Rat { return p.B[i] }); err != nil {
			return err
		}
		if err := nonneg("y", r.Y); err != nil {
			return err
		}
		for j := 0; j < n; j++ {
			if dot(col(j), r.Y).Cmp(p.C[j]) != 0 {
				return fmt.Errorf("(A^T y)[%d] != c[%d]", j, j)
			}
		}
		if dot(p.B, r.Y).Cmp(r.Value) != 0 || dot(p.C, r.X).Cmp(r.Value) != 0 {
			return fmt.Errorf("b^T y, c^T x and value %s differ", r.Value.RatString())
		}
	case Infeasible:
		if err := vec("y", r.Y, m); err != nil {
			return err
		}
		if err := nonneg("y", r.Y); err != nil {
			return err
		}
		for j := 0; j < n; j++ {
			if dot(col(j), r.Y).Sign() != 0 {
				return fmt.Errorf("(A^T y)[%d] != 0", j)
			}
		}
		if dot(p.B, r.Y).Sign() >= 0 {
			return fmt.Errorf("b^T y >= 0")
		}
		supp := 0
		for _, x := range r.Y {
			if x.Sign() != 0 {
				supp++
			}
		}
		if k := checkRank(p.A, n); supp > k+1 {
			return fmt.Errorf("Farkas y has support %d > rank A + 1 = %d", supp, k+1)
		}
	case Unbounded:
		if err := vec("x", r.X, n); err != nil {
			return err
		}
		if err := vec("d", r.D, n); err != nil {
			return err
		}
		if err := rowsLE("x <= b", r.X, func(i int) *big.Rat { return p.B[i] }); err != nil {
			return err
		}
		if err := rowsLE("d <= 0", r.D, func(int) *big.Rat { return new(big.Rat) }); err != nil {
			return err
		}
		if dot(p.C, r.D).Sign() <= 0 {
			return fmt.Errorf("c^T d <= 0")
		}
	default:
		return fmt.Errorf("unknown status %q", r.Status)
	}
	return nil
}

// checkRank is the rank of the m x n matrix a, by exact Gaussian elimination on a copy (the checker's own, sharing no
// code with the solvers).
func checkRank(a [][]*big.Rat, n int) int {
	rows := make([][]*big.Rat, len(a))
	for i := range a {
		rows[i] = make([]*big.Rat, n)
		for j := range rows[i] {
			rows[i][j] = new(big.Rat).Set(a[i][j])
		}
	}
	r, t := 0, new(big.Rat)
	for c := 0; c < n && r < len(rows); c++ {
		p := r
		for p < len(rows) && rows[p][c].Sign() == 0 {
			p++
		}
		if p == len(rows) {
			continue
		}
		rows[r], rows[p] = rows[p], rows[r]
		for i := r + 1; i < len(rows); i++ {
			if rows[i][c].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Quo(rows[i][c], rows[r][c])
			for j := c; j < n; j++ {
				rows[i][j].Sub(rows[i][j], t.Mul(f, rows[r][j]))
			}
		}
		r++
	}
	return r
}
