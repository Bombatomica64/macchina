package lp

import (
	"fmt"
	"math/big"
)

// The paper-faithful certificate pipeline (paper Sections 2.1 and 3.2-3.4, proof of Theorem 1).
//
// For a subspace C of Q^N, every coordinate i has a unique side: + if some nonnegative v in C has v_i > 0, - if
// such a vector lies in the orthogonal complement (Farkas; orthogonality excludes both). The LP algorithm
//
//  1. decides sides with a SideOracle (the paper: extremal-price search, Theorem 2, on calibrated bases, Theorem 3,
//     with label tests by short-bit LPs; here: see the oracles below),
//  2. recovers a witness circuit on the indicated side by setting coordinates to zero one at a time while a witness
//     survives, until the subspace is a line, then reads its generator by Cramer's rule (recoverCircuit), and
//  3. applies 1-2 to the homogenized slack space C = {(alpha b - A x, alpha)} and its complement
//     C^perp = {(y, -b^T y) : A^T y = 0}: the witness at the last coordinate is a feasible point or a Farkas
//     certificate with |supp y| <= 1 + rank A; the recession and primal-dual systems give the unbounded ray and
//     a strictly complementary optimal pair (mixed strict systems are homogenized as in the paper).
//
// Steps 2 and 3 are implemented exactly as in the paper. Step 1 is pluggable: the paper's oracle is not
// implemented (PriceSearchSides returns an UnsupportedError saying why) and the reference oracle answers each side
// question with the exact simplex, so a solve through this pipeline is exact and certified but its running time is
// that of the oracle: NOT strongly polynomial.

// Subspace is {v in Q^N : K v = 0}, kept as its defining matrix so that every restriction is formed from the
// original input plus a list of zero coordinates (paper Section 3.5).
type Subspace struct {
	N int
	K [][]*big.Rat
}

// restrict returns the subspace with v_j = 0 added for every j in zeros.
func (s Subspace) restrict(zeros []int) Subspace {
	k := make([][]*big.Rat, 0, len(s.K)+len(zeros))
	k = append(k, s.K...)
	for _, j := range zeros {
		e := make([]*big.Rat, s.N)
		for c := range e {
			e[c] = zero()
		}
		e[j] = one()
		k = append(k, e)
	}
	return Subspace{N: s.N, K: k}
}

// Side is the side of a coordinate: +1 (witness in C) or -1 (witness in C^perp).
type Side int

const (
	Positive Side = 1
	Negative Side = -1
)

// SideOracle decides whether coordinate i of s is on its positive side: some v in s with v >= 0 and v_i > 0.
type SideOracle interface {
	// Name identifies the oracle in Result.Backend.
	Name() string
	// HasPositiveWitness reports whether s contains v >= 0 with v_i > 0.
	HasPositiveWitness(s Subspace, i int, st *Stats) (bool, error)
}

// SimplexSides is the reference side oracle: it decides {v >= 0 : K v = 0, v_i = 1} (homogeneous, so v_i = 1 is
// v_i > 0 up to scale) with phase 1 of the exact Bland simplex. Correct, exact, not strongly polynomial.
type SimplexSides struct{}

// Name implements SideOracle.
func (SimplexSides) Name() string { return "simplex-sides" }

// HasPositiveWitness implements SideOracle.
func (SimplexSides) HasPositiveWitness(s Subspace, i int, st *Stats) (bool, error) {
	M := make([][]*big.Rat, 0, len(s.K)+1)
	b := make([]*big.Rat, 0, len(s.K)+1)
	for _, row := range s.K {
		M = append(M, row)
		b = append(b, zero())
	}
	e := zeros(s.N)
	e[i] = one()
	M = append(M, e)
	b = append(b, one())
	return stdFeasible(M, b, s.N, st), nil
}

// PriceSearchSides stands for the paper's side oracle: Theorem 2 (extremal-price search by recursive markets of
// experts, Section 4) answering label queries from Theorem 3 (calibration of the reciprocally scaled basis, with
// logarithmic compression of minors by Frank-Tardos rounding and LLL scales, Sections 3.1 and 5). It is not
// implemented: its constants (H = 2^{100 N^2}, precision 2^{-P} = H^{-100}) put even N = 2 far beyond
// practical arithmetic, and the market and compression machinery has no executable reference to check an
// implementation against. It returns an UnsupportedError rather than silently using another method.
type PriceSearchSides struct{}

// Name implements SideOracle.
func (PriceSearchSides) Name() string { return "price-search-sides" }

// HasPositiveWitness implements SideOracle by refusing.
func (PriceSearchSides) HasPositiveWitness(Subspace, int, *Stats) (bool, error) {
	return false, Unsupported("the extremal-price side oracle (paper Theorems 2 and 3: price search, calibration, " +
		"logarithmic compression) is not implemented; use SimplexSides, the reference oracle")
}

// recoverCircuit returns a nonnegative circuit of s positive at i, given that s has such a witness (paper Section
// 3.3, "Recovering one circuit"): for each j != i, keep v_j = 0 exactly when a witness survives; the final subspace
// is a line, whose generator (Cramer's rule) is oriented positive at i.
func recoverCircuit(s Subspace, i int, o SideOracle, st *Stats) ([]*big.Rat, error) {
	var zs []int
	for j := 0; j < s.N; j++ {
		if j == i {
			continue
		}
		st.OracleCalls++
		ok, err := o.HasPositiveWitness(s.restrict(append(zs, j)), i, st)
		if err != nil {
			return nil, err
		}
		if ok {
			zs = append(zs, j)
		}
	}
	a := arith{st}
	g, ok := a.lineGenerator(s.restrict(zs).K, s.N)
	if !ok {
		return nil, fmt.Errorf("lp: witness recovery ended on a subspace that is not a line (oracle inconsistent)")
	}
	if g[i].Sign() < 0 {
		for j := range g {
			g[j].Neg(g[j])
		}
	}
	for j, x := range g {
		if x.Sign() < 0 || j == i && x.Sign() == 0 {
			return nil, fmt.Errorf("lp: recovered generator is not a witness at %d (oracle inconsistent)", i)
		}
	}
	return g, nil
}

// slackSpaces returns C = {(alpha b - A x, alpha)} and C^perp = {(y, t) : A^T y = 0, t = -b^T y} as defining
// matrices on Q^{m+1}.
func slackSpaces(a arith, A [][]*big.Rat, b []*big.Rat, n int) (Subspace, Subspace) {
	m := len(A)
	N := m + 1
	// C^perp: rows [A^T | 0] and [b^T | 1]
	var kp [][]*big.Rat
	for j := 0; j < n; j++ {
		row := zeros(N)
		for i := 0; i < m; i++ {
			row[i] = new(big.Rat).Set(A[i][j])
		}
		kp = append(kp, row)
	}
	last := zeros(N)
	for i := 0; i < m; i++ {
		last[i] = new(big.Rat).Set(b[i])
	}
	last[m] = one()
	kp = append(kp, last)
	// C = (C^perp)^perp: its defining rows are a basis of C^perp
	return Subspace{N: N, K: a.kernel(kp, N)}, Subspace{N: N, K: kp}
}

// feasible decides A x <= b through the side of the homogenizing coordinate (paper, proof of Theorem 1): it returns
// a feasible x, or a Farkas y (y >= 0, A^T y = 0, b^T y < 0) whose support has at most 1 + rank A entries.
func feasible(A [][]*big.Rat, b []*big.Rat, n int, o SideOracle, st *Stats) (x, y []*big.Rat, err error) {
	a := arith{st}
	m := len(A)
	c, cp := slackSpaces(a, A, b, n)
	st.OracleCalls++
	pos, err := o.HasPositiveWitness(c, m, st)
	if err != nil {
		return nil, nil, err
	}
	if !pos {
		w, err := recoverCircuit(cp, m, o, st)
		if err != nil {
			return nil, nil, err
		}
		return nil, w[:m], nil
	}
	w, err := recoverCircuit(c, m, o, st)
	if err != nil {
		return nil, nil, err
	}
	// w = (alpha b - A x, alpha): solve A x = b - w_{1..m}/alpha
	rhs := make([]*big.Rat, m)
	for i := 0; i < m; i++ {
		rhs[i] = a.sub(b[i], a.quo(w[i], w[m]))
	}
	x, ok := a.solve(A, rhs, n)
	if !ok {
		return nil, nil, fmt.Errorf("lp: slack witness outside the range of A")
	}
	return x, nil, nil
}

// feasibleMixed decides {A x <= b on weak rows, A x < b on strict rows} as the paper does: homogenize with alpha,
// require alpha >= 1 and every strict slack >= 1, solve the weak system and divide by alpha. It returns a solution
// or nil (the Farkas certificate of the homogenized system is dropped: callers only branch on feasibility).
func feasibleMixed(A [][]*big.Rat, b []*big.Rat, strict []bool, n int, o SideOracle, st *Stats) ([]*big.Rat, error) {
	var H [][]*big.Rat
	var h []*big.Rat
	for i, row := range A {
		r := append(cloneVec(row), neg(b[i]))
		H = append(H, r)
		if strict[i] {
			h = append(h, ri(-1))
		} else {
			h = append(h, zero())
		}
	}
	al := zeros(n + 1)
	al[n] = ri(-1)
	H = append(H, al)
	h = append(h, ri(-1))
	z, _, err := feasible(H, h, n+1, o, st)
	if err != nil || z == nil {
		return nil, err
	}
	a := arith{st}
	x := make([]*big.Rat, n)
	for j := range x {
		x[j] = a.quo(z[j], z[n])
	}
	return x, nil
}

// solveCertificates is the LP algorithm of Theorem 1 with the side oracle o.
func solveCertificates(p *Problem, o SideOracle, st *Stats) (*Result, error) {
	a := arith{st}
	m, n := p.M(), p.N()
	x, y, err := feasible(p.A, p.B, n, o, st)
	if err != nil {
		return nil, err
	}
	if x == nil {
		return &Result{Status: Infeasible, Y: y}, nil
	}
	// recession: A r <= 0, c^T r > 0 (as -c^T r < 0)
	R := cloneMat(p.A)
	rb := zeros(m)
	strict := make([]bool, m+1)
	R = append(R, func() []*big.Rat {
		v := make([]*big.Rat, n)
		for j := range v {
			v[j] = neg(p.C[j])
		}
		return v
	}())
	rb = append(rb, zero())
	strict[m] = true
	d, err := feasibleMixed(R, rb, strict, n, o, st)
	if err != nil {
		return nil, err
	}
	if d != nil {
		return &Result{Status: Unbounded, X: x, D: d}, nil
	}
	// the strictly complementary optimal pair: variables (x, y) in Q^{n+m}
	//   A x <= b; -y <= 0; A^T y <= c; -A^T y <= -c; b^T y - c^T x <= 0; c^T x - b^T y <= 0; A x - y < b
	var S [][]*big.Rat
	var sb []*big.Rat
	var ss []bool
	add := func(row []*big.Rat, rhs *big.Rat, isStrict bool) {
		S, sb, ss = append(S, row), append(sb, rhs), append(ss, isStrict)
	}
	for i := 0; i < m; i++ {
		row := zeros(n + m)
		for j := 0; j < n; j++ {
			row[j] = new(big.Rat).Set(p.A[i][j])
		}
		add(row, new(big.Rat).Set(p.B[i]), false)
	}
	for i := 0; i < m; i++ {
		row := zeros(n + m)
		row[n+i] = ri(-1)
		add(row, zero(), false)
	}
	for j := 0; j < n; j++ {
		up, down := zeros(n+m), zeros(n+m)
		for i := 0; i < m; i++ {
			up[n+i] = new(big.Rat).Set(p.A[i][j])
			down[n+i] = neg(p.A[i][j])
		}
		add(up, new(big.Rat).Set(p.C[j]), false)
		add(down, neg(p.C[j]), false)
	}
	gap, ngap := zeros(n+m), zeros(n+m)
	for j := 0; j < n; j++ {
		gap[j] = neg(p.C[j])
		ngap[j] = new(big.Rat).Set(p.C[j])
	}
	for i := 0; i < m; i++ {
		gap[n+i] = new(big.Rat).Set(p.B[i])
		ngap[n+i] = neg(p.B[i])
	}
	add(gap, zero(), false)
	add(ngap, zero(), false)
	for i := 0; i < m; i++ {
		row := zeros(n + m)
		for j := 0; j < n; j++ {
			row[j] = new(big.Rat).Set(p.A[i][j])
		}
		row[n+i] = ri(-1)
		add(row, new(big.Rat).Set(p.B[i]), true)
	}
	xy, err := feasibleMixed(S, sb, ss, n+m, o, st)
	if err != nil {
		return nil, err
	}
	if xy == nil {
		return nil, fmt.Errorf("lp: bounded feasible LP without a strictly complementary pair (oracle inconsistent)")
	}
	xs, ys := xy[:n], xy[n:]
	return &Result{Status: Optimal, X: xs, Y: ys, Value: a.dot(p.C, xs)}, nil
}
