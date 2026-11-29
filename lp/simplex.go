package lp

import "math/big"

// The reference backend: a dense two-phase tableau simplex over exact rationals with Bland's rule (smallest
// improving column enters, ties in the ratio test leave by smallest basic index), which cannot cycle. It is
// correct and exact but NOT strongly polynomial: Bland's rule takes exponentially many pivots on Klee-Minty-type
// inputs. It is the baseline the paper-faithful pipeline (sides.go) and the game solvers are tested against, and
// the default side oracle (SimplexSides).
//
// Standard form: z = (x+, x-, s, a) >= 0 with x = x+ - x-, and for each row i, with sigma_i = sign(b_i) (+1 for 0),
//
//	sigma_i (A_i x+ - A_i x- + s_i) + a_i = sigma_i b_i  (>= 0).
//
// Phase 1 maximizes -sum(a); phase 2 maximizes c^T x with artificial columns barred from entering. The artificial
// columns of the tableau hold B^{-1}, so the duals w = c_B^T B^{-1} are read off their reduced costs, and the
// certificates for the original rows are y = sigma * w.
type tableau struct {
	ar     arith
	t      [][]*big.Rat
	rhs    []*big.Rat
	basis  []int
	obj    []*big.Rat // reduced costs c_j - c_B^T B^{-1} col_j; a column improves when positive
	objVal *big.Rat
	st     *Stats
}

func (tb *tableau) setCost(cost []*big.Rat) {
	cols := len(cost)
	tb.obj = make([]*big.Rat, cols)
	for j := range cost {
		tb.obj[j] = new(big.Rat).Set(cost[j])
	}
	tb.objVal = zero()
	for i, b := range tb.basis {
		cb := cost[b]
		if cb.Sign() == 0 {
			continue
		}
		for j := 0; j < cols; j++ {
			tb.obj[j] = tb.ar.mulSub(tb.obj[j], cb, tb.t[i][j])
		}
		tb.objVal = tb.ar.add(tb.objVal, tb.ar.mul(cb, tb.rhs[i]))
	}
}

func (tb *tableau) pivot(r, c int) {
	if tb.st != nil {
		tb.st.Pivots++
	}
	piv := tb.t[r][c]
	row := tb.t[r]
	for j := range row {
		if j != c && row[j].Sign() != 0 {
			row[j] = tb.ar.quo(row[j], piv)
		}
	}
	tb.rhs[r] = tb.ar.quo(tb.rhs[r], piv)
	row[c] = one()
	for i := range tb.t {
		if i == r || tb.t[i][c].Sign() == 0 {
			continue
		}
		f := tb.t[i][c]
		for j := range row {
			if row[j].Sign() != 0 {
				tb.t[i][j] = tb.ar.mulSub(tb.t[i][j], f, row[j])
			}
		}
		tb.rhs[i] = tb.ar.mulSub(tb.rhs[i], f, tb.rhs[r])
	}
	if f := tb.obj[c]; f.Sign() != 0 {
		for j := range row {
			if row[j].Sign() != 0 {
				tb.obj[j] = tb.ar.mulSub(tb.obj[j], f, row[j])
			}
		}
		tb.objVal = tb.ar.add(tb.objVal, tb.ar.mul(f, tb.rhs[r]))
	}
	tb.basis[r] = c
}

// run pivots with Bland's rule until optimal (returns -1) or unbounded (returns the entering column).
func (tb *tableau) run(allowed func(int) bool) int {
	isBasic := make([]bool, len(tb.obj))
	for _, b := range tb.basis {
		isBasic[b] = true
	}
	for {
		enter := -1
		for j, r := range tb.obj {
			if !isBasic[j] && allowed(j) && r.Sign() > 0 {
				enter = j
				break
			}
		}
		if enter < 0 {
			return -1
		}
		leave := -1
		var best *big.Rat
		for i := range tb.t {
			a := tb.t[i][enter]
			if a.Sign() <= 0 {
				continue
			}
			ratio := tb.ar.quo(tb.rhs[i], a)
			if leave < 0 {
				leave, best = i, ratio
				continue
			}
			if c := ratio.Cmp(best); c < 0 || c == 0 && tb.basis[i] < tb.basis[leave] {
				leave, best = i, ratio
			}
		}
		if leave < 0 {
			return enter
		}
		isBasic[tb.basis[leave]] = false
		isBasic[enter] = true
		tb.pivot(leave, enter)
	}
}

func solveSimplex(p *Problem, st *Stats) *Result {
	ar := arith{st}
	m, n := p.M(), p.N()
	cols := 2*n + 2*m
	art := 2*n + m
	sigma := make([]int, m)
	tb := &tableau{ar: ar, st: st, t: make([][]*big.Rat, m), rhs: make([]*big.Rat, m), basis: make([]int, m)}
	for i := 0; i < m; i++ {
		sigma[i] = 1
		if p.B[i].Sign() < 0 {
			sigma[i] = -1
		}
		row := zeros(cols)
		for j := 0; j < n; j++ {
			a := p.A[i][j]
			if sigma[i] < 0 {
				a = neg(a)
			}
			row[j] = new(big.Rat).Set(a)
			row[n+j] = neg(a)
		}
		row[2*n+i] = ri(int64(sigma[i]))
		row[art+i] = one()
		tb.t[i] = row
		tb.rhs[i] = new(big.Rat).Abs(p.B[i])
		tb.basis[i] = art + i
	}
	// duals y_k = sigma_k * w_k with w_k = cost_k - obj_k on the artificial column k
	duals := func(cost []*big.Rat) []*big.Rat {
		y := make([]*big.Rat, m)
		for k := 0; k < m; k++ {
			w := new(big.Rat).Sub(cost[art+k], tb.obj[art+k])
			if sigma[k] < 0 {
				w.Neg(w)
			}
			y[k] = w
		}
		return y
	}
	point := func() []*big.Rat {
		z := zeros(cols)
		for i, b := range tb.basis {
			z[b] = tb.rhs[i]
		}
		x := make([]*big.Rat, n)
		for j := range x {
			x[j] = new(big.Rat).Sub(z[j], z[n+j])
		}
		return x
	}

	cost1 := zeros(cols)
	for k := 0; k < m; k++ {
		cost1[art+k] = ri(-1)
	}
	tb.setCost(cost1)
	tb.run(func(int) bool { return true })
	if tb.objVal.Sign() < 0 {
		return &Result{Status: Infeasible, Y: reduceFarkas(ar, p, duals(cost1))}
	}
	// drive artificials (all at level 0) out of the basis where a real column can replace them; a row with no
	// real nonzero is redundant and its artificial stays basic at 0 for ever (no real pivot touches it).
	for i := range tb.basis {
		if tb.basis[i] < art {
			continue
		}
		for j := 0; j < art; j++ {
			if tb.t[i][j].Sign() != 0 {
				tb.pivot(i, j)
				break
			}
		}
	}
	cost2 := zeros(cols)
	for j := 0; j < n; j++ {
		cost2[j] = new(big.Rat).Set(p.C[j])
		cost2[n+j] = neg(p.C[j])
	}
	tb.setCost(cost2)
	if enter := tb.run(func(j int) bool { return j < art }); enter >= 0 {
		dz := zeros(cols)
		dz[enter] = one()
		for i, b := range tb.basis {
			dz[b] = neg(tb.t[i][enter])
		}
		d := make([]*big.Rat, n)
		for j := range d {
			d[j] = new(big.Rat).Sub(dz[j], dz[n+j])
		}
		return &Result{Status: Unbounded, X: point(), D: d}
	}
	x := point()
	return &Result{Status: Optimal, X: x, Y: duals(cost2), Value: ar.dot(p.C, x)}
}

// stdFeasible decides whether {z >= 0 : M z = b} is nonempty by phase 1 of the same Bland tableau (artificial
// columns only). It is the reference side oracle's workhorse: the side question is already in standard form.
func stdFeasible(M [][]*big.Rat, b []*big.Rat, cols int, st *Stats) bool {
	ar := arith{st}
	m := len(M)
	tb := &tableau{ar: ar, st: st, t: make([][]*big.Rat, m), rhs: make([]*big.Rat, m), basis: make([]int, m)}
	cost := zeros(cols + m)
	for i := 0; i < m; i++ {
		row := zeros(cols + m)
		flip := b[i].Sign() < 0
		for j := 0; j < cols; j++ {
			if flip {
				row[j] = neg(M[i][j])
			} else {
				row[j] = new(big.Rat).Set(M[i][j])
			}
		}
		row[cols+i] = one()
		tb.t[i] = row
		tb.rhs[i] = new(big.Rat).Abs(b[i])
		tb.basis[i] = cols + i
		cost[cols+i] = ri(-1)
	}
	tb.setCost(cost)
	tb.run(func(int) bool { return true })
	return tb.objVal.Sign() == 0
}
