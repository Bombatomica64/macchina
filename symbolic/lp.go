package symbolic

import (
	"fmt"
	"math/big"
)

// LP is a linear program in the canonical form of the shared conventions (~/scratch/splp/spec/CONVENTIONS.md):
// maximize C·x subject to A x ≤ B, x free. A feasibility problem has C = 0.
type LP struct {
	A    [][]*big.Rat
	B, C []*big.Rat
}

// LP outcomes, with the certificates the conventions define:
//   - optimal: X with A X ≤ B, Y ≥ 0 with Aᵀ Y = C and B·Y = C·X = Value;
//   - infeasible: Y ≥ 0 with Aᵀ Y = 0 and B·Y < 0 (Farkas);
//   - unbounded: X with A X ≤ B and a ray D with A D ≤ 0, C·D > 0.
const (
	Optimal    = "optimal"
	Infeasible = "infeasible"
	Unbounded  = "unbounded"
)

// LPResult is an LP's outcome and its certificate.
type LPResult struct {
	Status string
	X, Y   []*big.Rat
	D      []*big.Rat
	Value  *big.Rat
}

// LPSolver solves an LP exactly. The checker never trusts it: every proof is re-validated from its multipliers by
// CheckCertificate, so a wrong solver can make a check return Unknown, never a wrong Proven. The default is the exact
// simplex below; the strongly polynomial solver of the lp package plugs in here.
type LPSolver interface {
	Solve(LP) (LPResult, error)
}

// Simplex is an exact primal simplex over big.Rat with Bland's rule (so it always terminates): two phases, free
// variables split in two, an artificial variable only for each row with a negative bound.
type Simplex struct{}

var _ LPSolver = Simplex{}

// Solve implements LPSolver: by the dual when the LP has many more rows than columns (an implication over a long
// premise), else by the primal (solvePrimal). The certificates are the conventions' either way.
func (sx Simplex) Solve(p LP) (LPResult, error) {
	m, n := len(p.A), len(p.C)
	if len(p.B) != m {
		return LPResult{}, fmt.Errorf("symbolic: LP has %d rows and %d bounds", m, len(p.B))
	}
	for i, r := range p.A {
		if len(r) != n {
			return LPResult{}, fmt.Errorf("symbolic: LP row %d has %d columns, want %d", i, len(r), n)
		}
	}
	if m > 3*n+4 {
		return sx.solveDual(p)
	}
	return sx.solvePrimal(p)
}

// solveDual solves P: max c·x, Ax ≤ b through its dual D: max −b·y, Aᵀy ≤ c, −Aᵀy ≤ −c, −y ≤ 0 (the last rows are
// sign bounds, so D's tableau has 2n rows). D optimal: y and P's x = v − u from D's multipliers (u, v) of its first two
// blocks. D infeasible: its Farkas multipliers give a ray d = v − u of P (A d ≤ 0, c·d > 0), and P is unbounded if
// feasible (the dual of P's feasibility problem, D0, says which: its optimum gives a point, its ray Farkas
// multipliers). D unbounded: its ray is P's Farkas certificate.
func (sx Simplex) solveDual(p LP) (LPResult, error) {
	m, n := len(p.A), len(p.C)
	dual := func(c []*big.Rat) LP {
		d := LP{}
		for j := range n {
			r, nr := zeros(m), zeros(m)
			for i := range m {
				r[i].Set(p.A[i][j])
				nr[i].Neg(p.A[i][j])
			}
			d.A = append(d.A, r)
			d.B = append(d.B, new(big.Rat).Set(c[j]))
			d.A = append(d.A, nr)
			d.B = append(d.B, new(big.Rat).Neg(c[j]))
		}
		for i := range m {
			r := zeros(m)
			r[i].SetInt64(-1)
			d.A, d.B = append(d.A, r), append(d.B, new(big.Rat))
		}
		d.C = make([]*big.Rat, m)
		for i := range m {
			d.C[i] = new(big.Rat).Neg(p.B[i])
		}
		return d
	}
	split := func(z []*big.Rat) []*big.Rat { // v − u, z = (u₀, v₀, u₁, v₁, …, w)
		x := zeros(n)
		for j := range n {
			x[j].Sub(z[2*j+1], z[2*j])
		}
		return x
	}
	dot := func(a, b []*big.Rat) *big.Rat {
		s := new(big.Rat)
		for i := range a {
			s.Add(s, new(big.Rat).Mul(a[i], b[i]))
		}
		return s
	}
	r, err := sx.solvePrimal(dual(p.C))
	if err != nil {
		return LPResult{}, err
	}
	switch r.Status {
	case Optimal:
		return LPResult{Status: Optimal, X: split(r.Y), Y: r.X, Value: dot(p.B, r.X)}, nil
	case Unbounded:
		return LPResult{Status: Infeasible, Y: r.D}, nil
	}
	ray := split(r.Y)
	r0, err := sx.solvePrimal(dual(zeros(n)))
	if err != nil {
		return LPResult{}, err
	}
	if r0.Status == Unbounded {
		return LPResult{Status: Infeasible, Y: r0.D}, nil
	}
	return LPResult{Status: Unbounded, X: split(r0.Y), D: ray}, nil
}

// solvePrimal solves the LP by the primal simplex. A row −a·x_j ≤ 0 (a > 0, one nonzero entry, bound 0) is taken as
// the sign bound x_j ≥ 0 (x_j is not split, the row is dropped and its multiplier recovered at the end): the certificates are the same.
func (Simplex) solvePrimal(p LP) (LPResult, error) {
	m, n := len(p.A), len(p.C)
	nonneg := make([]bool, n)
	bound := make([]int, m) // the variable a dropped row bounds, or -1
	var kept LP
	kept.C = p.C
	for i, r := range p.A {
		bound[i] = -1
		nz, at := 0, -1
		for j, x := range r {
			if x.Sign() != 0 {
				nz, at = nz+1, j
			}
		}
		if nz == 1 && r[at].Sign() < 0 && p.B[i].Sign() == 0 {
			bound[i], nonneg[at] = at, true
			continue
		}
		kept.A, kept.B = append(kept.A, r), append(kept.B, p.B[i])
	}
	t := newTableau(kept, nonneg)
	full := func(y []*big.Rat, c []*big.Rat) []*big.Rat {
		// the dropped rows' multipliers: the first row bounding x_j takes c_j − (Aᵀy)_j over its coefficient
		at := zeros(n)
		for k, r := range kept.A {
			for j, x := range r {
				if x.Sign() != 0 && y[k].Sign() != 0 {
					at[j].Add(at[j], new(big.Rat).Mul(x, y[k]))
				}
			}
		}
		out := make([]*big.Rat, 0, m)
		done := make([]bool, n)
		k := 0
		for i := range m {
			j := bound[i]
			switch {
			case j < 0:
				out = append(out, y[k])
				k++
			case done[j]:
				out = append(out, new(big.Rat))
			default:
				done[j] = true
				v := new(big.Rat).Sub(c[j], at[j])
				out = append(out, v.Quo(v, p.A[i][j]))
			}
		}
		return out
	}
	if t.nart > 0 {
		t.setCosts(t.phase1Costs())
		t.run(false)
		if t.objective().Sign() < 0 {
			return LPResult{Status: Infeasible, Y: full(t.duals(), zeros(n))}, nil
		}
		t.driveOut()
	}
	t.setCosts(t.phase2Costs(p.C))
	if ray, unbounded := t.run(true); unbounded {
		return LPResult{Status: Unbounded, X: t.point(), D: ray}, nil
	}
	x := t.point()
	v := new(big.Rat)
	for j := range n {
		v.Add(v, new(big.Rat).Mul(p.C[j], x[j]))
	}
	return LPResult{Status: Optimal, X: x, Y: full(t.duals(), p.C), Value: v}, nil
}

// tableau columns: x⁺ (n), x⁻ for each free variable (nx − n), slacks (m), artificials (nart), then the bound.
type tableau struct {
	m, n, nx, nart int
	minus          []int // the x⁻ column of variable j, or -1 (x_j ≥ 0)
	sign           []int // σ_i: the row was multiplied by −1 when its bound was negative
	ident          []int // the column of row i that started as e_i: its slack, or its artificial
	t              [][]*big.Rat
	basis          []int
	cost           []*big.Rat // by column
	red            []*big.Rat // reduced costs
}

func newTableau(p LP, nonneg []bool) *tableau {
	m, n := len(p.A), len(p.C)
	t := &tableau{m: m, n: n, nx: n, minus: make([]int, n), sign: make([]int, m), ident: make([]int, m), basis: make([]int, m)}
	for j := range n {
		t.minus[j] = -1
		if !nonneg[j] {
			t.minus[j] = t.nx
			t.nx++
		}
	}
	for i := range m {
		t.sign[i] = 1
		if p.B[i].Sign() < 0 {
			t.sign[i] = -1
			t.nart++
		}
	}
	cols := t.nx + m + t.nart + 1
	a := 0
	for i := range m {
		r := zeros(cols)
		s := new(big.Rat).SetInt64(int64(t.sign[i]))
		for j := range n {
			if p.A[i][j].Sign() == 0 {
				continue
			}
			r[j].Mul(s, p.A[i][j])
			if t.minus[j] >= 0 {
				r[t.minus[j]].Neg(r[j])
			}
		}
		r[t.nx+i].Set(s)
		r[cols-1].Mul(s, p.B[i])
		if t.sign[i] < 0 {
			c := t.nx + m + a
			a++
			r[c].SetInt64(1)
			t.ident[i], t.basis[i] = c, c
		} else {
			t.ident[i], t.basis[i] = t.nx+i, t.nx+i
		}
		t.t = append(t.t, r)
	}
	return t
}

func (t *tableau) cols() int { return t.nx + t.m + t.nart }

func (t *tableau) isArt(j int) bool { return j >= t.nx+t.m && j < t.cols() }

func (t *tableau) phase1Costs() []*big.Rat {
	c := zeros(t.cols())
	for j := t.nx + t.m; j < t.cols(); j++ {
		c[j].SetInt64(-1)
	}
	return c
}

func (t *tableau) phase2Costs(obj []*big.Rat) []*big.Rat {
	c := zeros(t.cols())
	for j := range t.n {
		c[j].Set(obj[j])
		if t.minus[j] >= 0 {
			c[t.minus[j]].Neg(obj[j])
		}
	}
	return c
}

func (t *tableau) setCosts(c []*big.Rat) {
	t.cost = c
	t.red = make([]*big.Rat, t.cols())
	for j := range t.cols() {
		r := new(big.Rat).Set(c[j])
		for i := range t.m {
			if t.t[i][j].Sign() != 0 && c[t.basis[i]].Sign() != 0 {
				r.Sub(r, new(big.Rat).Mul(c[t.basis[i]], t.t[i][j]))
			}
		}
		t.red[j] = r
	}
}

func (t *tableau) objective() *big.Rat {
	v := new(big.Rat)
	last := t.cols()
	for i := range t.m {
		v.Add(v, new(big.Rat).Mul(t.cost[t.basis[i]], t.t[i][last]))
	}
	return v
}

// run pivots to optimality with Bland's rule (artificials never enter); in phase 2 it returns the improving ray when
// the objective is unbounded.
func (t *tableau) run(phase2 bool) ([]*big.Rat, bool) {
	last := t.cols()
	for {
		enter := -1
		for j := range t.cols() {
			if !t.isArt(j) && t.red[j].Sign() > 0 {
				enter = j
				break
			}
		}
		if enter < 0 {
			return nil, false
		}
		leave := -1
		var best *big.Rat
		for i := range t.m {
			if t.t[i][enter].Sign() <= 0 {
				continue
			}
			ratio := new(big.Rat).Quo(t.t[i][last], t.t[i][enter])
			if leave < 0 || ratio.Cmp(best) < 0 || ratio.Cmp(best) == 0 && t.basis[i] < t.basis[leave] {
				leave, best = i, ratio
			}
		}
		if leave < 0 {
			if !phase2 {
				panic("symbolic: phase 1 unbounded") // impossible: its objective is bounded by 0
			}
			d := zeros(t.cols())
			d[enter].SetInt64(1)
			for i := range t.m {
				d[t.basis[i]].Neg(t.t[i][enter])
			}
			ray := zeros(t.n)
			for j := range t.n {
				ray[j].Set(d[j])
				if t.minus[j] >= 0 {
					ray[j].Sub(d[j], d[t.minus[j]])
				}
			}
			return ray, true
		}
		t.pivot(leave, enter)
	}
}

func (t *tableau) pivot(r, c int) {
	last := t.cols()
	piv := new(big.Rat).Set(t.t[r][c])
	inv := new(big.Rat).Inv(piv)
	for j := 0; j <= last; j++ {
		if t.t[r][j].Sign() != 0 {
			t.t[r][j].Mul(t.t[r][j], inv)
		}
	}
	for i := range t.m {
		if i == r || t.t[i][c].Sign() == 0 {
			continue
		}
		f := new(big.Rat).Set(t.t[i][c])
		for j := 0; j <= last; j++ {
			if t.t[r][j].Sign() != 0 {
				t.t[i][j].Sub(t.t[i][j], new(big.Rat).Mul(f, t.t[r][j]))
			}
		}
	}
	if t.red[c].Sign() != 0 {
		f := new(big.Rat).Set(t.red[c])
		for j := range t.cols() {
			if t.t[r][j].Sign() != 0 {
				t.red[j].Sub(t.red[j], new(big.Rat).Mul(f, t.t[r][j]))
			}
		}
	}
	t.basis[r] = c
}

// driveOut pivots every artificial still basic (at zero) out of the basis; a row with no other nonzero entry is
// redundant and keeps its artificial, which no later pivot can move.
func (t *tableau) driveOut() {
	for i := range t.m {
		if !t.isArt(t.basis[i]) {
			continue
		}
		for j := range t.nx + t.m {
			if t.t[i][j].Sign() != 0 {
				t.pivot(i, j)
				break
			}
		}
	}
}

// duals are y = σ ∘ (c_B B⁻¹): B⁻¹'s columns are the columns that started as the identity.
func (t *tableau) duals() []*big.Rat {
	y := zeros(t.m)
	for i := range t.m {
		w := new(big.Rat)
		for k := range t.m {
			if c := t.cost[t.basis[k]]; c.Sign() != 0 && t.t[k][t.ident[i]].Sign() != 0 {
				w.Add(w, new(big.Rat).Mul(c, t.t[k][t.ident[i]]))
			}
		}
		if t.sign[i] < 0 {
			w.Neg(w)
		}
		y[i] = w
	}
	return y
}

func (t *tableau) point() []*big.Rat {
	last := t.cols()
	u := zeros(t.cols())
	for i := range t.m {
		u[t.basis[i]].Set(t.t[i][last])
	}
	x := zeros(t.n)
	for j := range t.n {
		x[j].Set(u[j])
		if t.minus[j] >= 0 {
			x[j].Sub(u[j], u[t.minus[j]])
		}
	}
	return x
}
