package game

import (
	"fmt"
	"math"
	"math/big"

	"github.com/Bombatomica64/macchina/lp"
)

// The paper's algorithm for two-player discounted games with arbitrary discounts (Section 6.3, "Two players with
// arbitrary discounts"), with the uniform discount lambda:
//
//   - Policy guarantees (Section 6.2): fix Max's policy and solve the Min MDP by the linear program
//     max sum x s.t. x_i <= r_a + B_a x (one row per action), giving L <= v; fix Min's and solve the Max MDP
//     (min sum x s.t. x_i >= r_a + B_a x), giving U >= v. Width W = ||U - L||. W = 0 certifies both policies.
//   - Halving: from y = (L+U)/2 apply the clipped update three times with radii W/4, W/8, W/16; then one more
//     clipped solve at y - W/8 (resp. y + W/8) yields a Max (resp. Min) policy guaranteeing v - W/4 (resp.
//     v + W/4), so the new width is at most W/2. The paper proves the widths reach 0 after polynomially many
//     halvings (a bound on the scales of a positive gap); we check W' <= W/2 at every step and stop exactly at 0.
//   - The clipped update solves u_i = [ext_a Phi_a(u)]_{-H}^{H}, Phi_a(u) = r_a + B_a y - y_i + P_a u, a
//     nonexpansive piecewise-affine map. The paper finds its fixed point with Proposition 11 (price search on the
//     contraction, Theorem 9). Here the cell (one attaining action per state, and the clip status) is located by
//     a floating-point Krasnoselskii-Mann iteration with a bounded enumeration of near-ties, and the fixed point
//     is then computed EXACTLY by the cell LP of Corollary 10 (with a selection fixed, the fixed-point conditions
//     are linear). Floating point only proposes a cell; every returned u is verified to be an exact fixed point.
//     If no cell is found within the budget the solver returns an UnsupportedError instead of an approximation.
//
// So the outer algorithm, the guarantees and the exactness are the paper's; the strongly polynomial bound is not
// claimed (the cell search is a heuristic, and the LPs use the configured lp backend).

// action is a move of the paper's model: one per edge at Max/Min vertices, one (all outcomes) at Random vertices.
type action struct {
	v     int
	edges []int
}

func actions(a *Arena) [][]action {
	acts := make([][]action, a.NumVertices())
	for v := range acts {
		if a.Owner(v) == Random {
			acts[v] = []action{{v, a.out[v]}}
			continue
		}
		for _, e := range a.out[v] {
			acts[v] = append(acts[v], action{v, []int{e}})
		}
	}
	return acts
}

// reward is r_a = sum p_e w_e.
func (a *Arena) reward(ac action) *big.Rat {
	s, t := new(big.Rat), new(big.Rat)
	for _, e := range ac.edges {
		s.Add(s, t.Mul(a.prob(e), a.edges[e].Weight))
	}
	return s
}

// pdot is P_a x = sum p_e x_{to(e)}.
func (a *Arena) pdot(ac action, x []*big.Rat) *big.Rat {
	s, t := new(big.Rat), new(big.Rat)
	for _, e := range ac.edges {
		s.Add(s, t.Mul(a.prob(e), x[a.edges[e].To]))
	}
	return s
}

// prow returns the row P_a scaled by f, accumulated into row.
func (a *Arena) prow(ac action, f *big.Rat, row []*big.Rat) {
	t := new(big.Rat)
	for _, e := range ac.edges {
		to := a.edges[e].To
		row[to].Add(row[to], t.Mul(a.prob(e), f))
	}
}

func zeroVec(n int) []*big.Rat {
	v := make([]*big.Rat, n)
	for i := range v {
		v[i] = new(big.Rat)
	}
	return v
}

// mdpGuarantee fixes the strategy of the player opposite to free and solves the free player's discounted MDP by
// the paper's LP (Section 6.2). It returns the values (the fixed strategy's guarantee) and a best response of the
// free player (an action tight at the optimum in every state).
func mdpGuarantee(a *Arena, lambda *big.Rat, acts [][]action, fixed Strategy, free Owner, opt Options, st *Stats) ([]*big.Rat, Strategy, error) {
	n := a.NumVertices()
	p := &lp.Problem{C: make([]*big.Rat, n)}
	sign := ratI(1) // free = Min: x_i - lambda P_a x <= r_a, maximize sum x
	if free == Max {
		sign = ratI(-1) // -x_i + lambda P_a x <= -r_a, maximize -sum x
	}
	for v := 0; v < n; v++ {
		p.C[v] = new(big.Rat).Set(sign)
	}
	available := func(v int) []action {
		o := a.Owner(v)
		if o == Random || o == free {
			return acts[v]
		}
		for _, ac := range acts[v] {
			if ac.edges[0] == fixed[v] {
				return []action{ac}
			}
		}
		return nil
	}
	negLambda := new(big.Rat).Neg(lambda)
	for v := 0; v < n; v++ {
		for _, ac := range available(v) {
			row := zeroVec(n)
			row[v].SetInt64(1)
			a.prow(ac, negLambda, row)
			for j := range row {
				row[j].Mul(row[j], sign)
			}
			p.A = append(p.A, row)
			p.B = append(p.B, new(big.Rat).Mul(sign, a.reward(ac)))
		}
	}
	r, err := lp.Solve(p, opt.LP)
	if err != nil {
		return nil, nil, err
	}
	st.LPs++
	st.LP.Add(r.Stats)
	if r.Status != lp.Optimal {
		return nil, nil, fmt.Errorf("game: MDP linear program is %s", r.Status)
	}
	x := r.X
	br := newStrategy(n)
	for v := 0; v < n; v++ {
		if a.Owner(v) != free {
			continue
		}
		for _, ac := range acts[v] {
			s := new(big.Rat).Mul(lambda, a.pdot(ac, x))
			s.Add(s, a.reward(ac))
			if s.Cmp(x[v]) == 0 {
				br[v] = ac.edges[0]
				break
			}
		}
		if br[v] < 0 {
			return nil, nil, fmt.Errorf("game: no tight action at vertex %d of the MDP optimum", v)
		}
	}
	return x, br, nil
}

func width(l, u []*big.Rat) *big.Rat {
	w := new(big.Rat)
	d := new(big.Rat)
	for i := range l {
		if d.Sub(u[i], l[i]); d.Cmp(w) > 0 {
			w.Set(d)
		}
	}
	return w
}

// clipProblem is one clipped update: offsets c_a = r_a + lambda P_a y - y_i and radius h.
type clipProblem struct {
	a    *Arena
	acts [][]action
	c    [][]*big.Rat // per vertex, per action
	h    *big.Rat
}

func newClip(a *Arena, lambda *big.Rat, acts [][]action, y []*big.Rat, h *big.Rat) *clipProblem {
	cp := &clipProblem{a: a, acts: acts, h: h, c: make([][]*big.Rat, len(acts))}
	for v, as := range acts {
		for _, ac := range as {
			s := new(big.Rat).Mul(lambda, a.pdot(ac, y))
			s.Add(s, a.reward(ac))
			s.Sub(s, y[v])
			cp.c[v] = append(cp.c[v], s)
		}
	}
	return cp
}

// phi is Phi_a(u) = c_a + P_a u for the k-th action of v.
func (cp *clipProblem) phi(v, k int, u []*big.Rat) *big.Rat {
	s := cp.a.pdot(cp.acts[v][k], u)
	return s.Add(s, cp.c[v][k])
}

// ext returns the index of the extremal action at v (first on ties) and its Phi.
func (cp *clipProblem) ext(v int, u []*big.Rat) (int, *big.Rat) {
	best, bv := 0, cp.phi(v, 0, u)
	for k := 1; k < len(cp.acts[v]); k++ {
		s := cp.phi(v, k, u)
		if c := s.Cmp(bv); (cp.a.Owner(v) == Max && c > 0) || (cp.a.Owner(v) == Min && c < 0) {
			best, bv = k, s
		}
	}
	return best, bv
}

// isFixed checks u = F(u) exactly.
func (cp *clipProblem) isFixed(u []*big.Rat) bool {
	nh := new(big.Rat).Neg(cp.h)
	for v := range cp.acts {
		_, s := cp.ext(v, u)
		if s.Cmp(cp.h) > 0 {
			s = cp.h
		} else if s.Cmp(nh) < 0 {
			s = nh
		}
		if s.Cmp(u[v]) != 0 {
			return false
		}
	}
	return true
}

const (
	clipLow      = -1
	clipInterior = 0
	clipHigh     = 1
)

type cellChoice struct {
	action, status int
}

// cellLP solves the fixed-point conditions of one cell (Corollary 10): selected actions attain the extremum,
// and u_i equals the clipped value of the selected action according to its status.
func (cp *clipProblem) cellLP(sel []cellChoice, opt Options, st *Stats) ([]*big.Rat, error) {
	a := cp.a
	n := len(cp.acts)
	p := &lp.Problem{C: zeroVec(n)}
	add := func(row []*big.Rat, rhs *big.Rat) {
		p.A = append(p.A, row)
		p.B = append(p.B, rhs)
	}
	one, mone := ratI(1), ratI(-1)
	for v := 0; v < n; v++ {
		k := sel[v].action
		ck := cp.c[v][k]
		for j := range cp.acts[v] {
			if j == k {
				continue
			}
			// Max: Phi_j <= Phi_k  <=>  (P_j - P_k) u <= c_k - c_j ; Min: reversed
			row := zeroVec(n)
			a.prow(cp.acts[v][j], one, row)
			a.prow(cp.acts[v][k], mone, row)
			rhs := new(big.Rat).Sub(ck, cp.c[v][j])
			if a.Owner(v) == Min {
				for i := range row {
					row[i].Neg(row[i])
				}
				rhs.Neg(rhs)
			}
			add(row, rhs)
		}
		pk := zeroVec(n) // P_k u
		a.prow(cp.acts[v][k], one, pk)
		negRow := func(r []*big.Rat) []*big.Rat {
			out := zeroVec(n)
			for i := range r {
				out[i].Neg(r[i])
			}
			return out
		}
		unit := zeroVec(n)
		unit[v].SetInt64(1)
		switch sel[v].status {
		case clipInterior:
			// u_v - P_k u = c_k ; -h <= c_k + P_k u <= h
			eq := zeroVec(n)
			for i := range eq {
				eq[i].Sub(unit[i], pk[i])
			}
			add(eq, new(big.Rat).Set(ck))
			add(negRow(eq), new(big.Rat).Neg(ck))
			add(pk, new(big.Rat).Sub(cp.h, ck))
			add(negRow(pk), new(big.Rat).Add(cp.h, ck))
		case clipHigh:
			add(unit, new(big.Rat).Set(cp.h))
			add(negRow(unit), new(big.Rat).Neg(cp.h))
			add(negRow(pk), new(big.Rat).Sub(ck, cp.h)) // P_k u >= h - c_k
		case clipLow:
			add(unit, new(big.Rat).Neg(cp.h))
			add(negRow(unit), new(big.Rat).Set(cp.h))
			s := new(big.Rat).Add(cp.h, ck)
			add(pk, s.Neg(s)) // P_k u <= -h - c_k
		}
	}
	r, err := lp.Solve(p, opt.LP)
	if err != nil {
		return nil, err
	}
	st.LPs++
	st.LP.Add(r.Stats)
	if r.Status == lp.Infeasible {
		return nil, nil
	}
	return r.X, nil
}

// approximate runs the damped iteration u <- (u + F(u))/2 in floating point on the scaled map xi = u/h and returns
// the approximate fixed point (scaled) and the float offsets.
func (cp *clipProblem) approximate(iters int) ([]float64, [][]float64, float64) {
	n := len(cp.acts)
	hf := ratFloat(cp.h)
	cf := make([][]float64, n)
	for v := range cp.c {
		for _, c := range cp.c[v] {
			cf[v] = append(cf[v], ratFloat(c)/hf)
		}
	}
	xi := make([]float64, n)
	next := make([]float64, n)
	res := math.Inf(1)
	for it := 0; it < iters; it++ {
		res = 0.0
		for v := 0; v < n; v++ {
			_, s := cp.extF(v, xi, cf)
			s = math.Max(-1, math.Min(1, s))
			res = math.Max(res, math.Abs(s-xi[v]))
			next[v] = (xi[v] + s) / 2
		}
		xi, next = next, xi
		if res < 1e-14 {
			break
		}
	}
	return xi, cf, res
}

func (cp *clipProblem) phiF(v, k int, xi []float64, cf [][]float64) float64 {
	s := cf[v][k]
	for _, e := range cp.acts[v][k].edges {
		s += ratFloat(cp.a.prob(e)) * xi[cp.a.edges[e].To]
	}
	return s
}

func (cp *clipProblem) extF(v int, xi []float64, cf [][]float64) (int, float64) {
	best, bv := 0, cp.phiF(v, 0, xi, cf)
	for k := 1; k < len(cp.acts[v]); k++ {
		s := cp.phiF(v, k, xi, cf)
		if (cp.a.Owner(v) == Max && s > bv) || (cp.a.Owner(v) == Min && s < bv) {
			best, bv = k, s
		}
	}
	return best, bv
}

func ratFloat(r *big.Rat) float64 {
	f, _ := r.Float64()
	return f
}

// solve returns an exact fixed point of the clipped map.
func (cp *clipProblem) solve(opt Options, st *Stats) ([]*big.Rat, error) {
	const maxCells = 512
	size := 1
	for _, as := range cp.acts {
		for _, ac := range as {
			size += len(ac.edges)
		}
	}
	for _, budget := range []int{2e6, 2e8} { // float operations
		xi, cf, res := cp.approximate(max(1000, budget/size))
		for _, tol := range []float64{max(1e-12, 10*res), max(1e-10, 1000*res), 1e-6, 1e-3} {
			// candidate choices per vertex, best guess first
			cands := make([][]cellChoice, len(cp.acts))
			for v := range cp.acts {
				bk, bv := cp.extF(v, xi, cf)
				var ks []int
				ks = append(ks, bk)
				for k := range cp.acts[v] {
					if k != bk && math.Abs(cp.phiF(v, k, xi, cf)-bv) <= tol {
						ks = append(ks, k)
					}
				}
				var stats []int
				switch {
				case bv > 1+tol:
					stats = []int{clipHigh}
				case bv < -1-tol:
					stats = []int{clipLow}
				case bv >= 1-tol:
					stats = []int{clipHigh, clipInterior}
				case bv <= -1+tol:
					stats = []int{clipLow, clipInterior}
				default:
					stats = []int{clipInterior}
				}
				for _, k := range ks {
					for _, s := range stats {
						cands[v] = append(cands[v], cellChoice{k, s})
					}
				}
			}
			total := 1
			for _, c := range cands {
				total *= len(c)
				if total > maxCells {
					break
				}
			}
			if total > maxCells {
				continue
			}
			idx := make([]int, len(cands))
			sel := make([]cellChoice, len(cands))
			for {
				for v := range cands {
					sel[v] = cands[v][idx[v]]
				}
				u, err := cp.cellLP(sel, opt, st)
				if err != nil {
					return nil, err
				}
				if u != nil {
					if !cp.isFixed(u) {
						return nil, fmt.Errorf("game: cell LP returned a point that is not a fixed point")
					}
					return u, nil
				}
				// next combination
				v := 0
				for v < len(idx) {
					idx[v]++
					if idx[v] < len(cands[v]) {
						break
					}
					idx[v] = 0
					v++
				}
				if v == len(idx) {
					break
				}
			}
		}
	}
	return nil, lp.Unsupported("the clipped fixed point's cell was not located within the search budget " +
		"(the paper uses Proposition 11 here, which is not implemented)")
}

func discountedHalving(a *Arena, lambda *big.Rat, opt Options, st *Stats) ([]*big.Rat, Strategy, Strategy, error) {
	n := a.NumVertices()
	acts := actions(a)
	smax, smin := a.firstEdges(Max), a.firstEdges(Min)
	L, _, err := mdpGuarantee(a, lambda, acts, smax, Min, opt, st)
	if err != nil {
		return nil, nil, nil, err
	}
	U, _, err := mdpGuarantee(a, lambda, acts, smin, Max, opt, st)
	if err != nil {
		return nil, nil, nil, err
	}
	W := width(L, U)
	half := big.NewRat(1, 2)
	clip := func(y []*big.Rat, h *big.Rat) (*clipProblem, []*big.Rat, error) {
		cp := newClip(a, lambda, acts, y, h)
		u, err := cp.solve(opt, st)
		return cp, u, err
	}
	for W.Sign() > 0 {
		if st.Iterations >= opt.maxIter() {
			return nil, nil, nil, fmt.Errorf("game: halving exceeded %d iterations", opt.maxIter())
		}
		st.Iterations++
		y := make([]*big.Rat, n)
		for i := range y {
			y[i] = new(big.Rat).Add(L[i], U[i])
			y[i].Mul(y[i], half)
		}
		for _, d := range []int64{4, 8, 16} {
			h := new(big.Rat).Quo(W, ratI(d))
			_, u, err := clip(y, h)
			if err != nil {
				return nil, nil, nil, err
			}
			for i := range y {
				y[i].Add(y[i], u[i])
			}
		}
		h := new(big.Rat).Quo(W, ratI(8))
		yl, yu := make([]*big.Rat, n), make([]*big.Rat, n)
		for i := range y {
			yl[i] = new(big.Rat).Sub(y[i], h)
			yu[i] = new(big.Rat).Add(y[i], h)
		}
		cpl, ul, err := clip(yl, h)
		if err != nil {
			return nil, nil, nil, err
		}
		cpu, uu, err := clip(yu, h)
		if err != nil {
			return nil, nil, nil, err
		}
		nmax, nmin := newStrategy(n), newStrategy(n)
		for v := 0; v < n; v++ {
			switch a.Owner(v) {
			case Max:
				k, _ := cpl.ext(v, ul)
				nmax[v] = acts[v][k].edges[0]
			case Min:
				k, _ := cpu.ext(v, uu)
				nmin[v] = acts[v][k].edges[0]
			}
		}
		L2, _, err := mdpGuarantee(a, lambda, acts, nmax, Min, opt, st)
		if err != nil {
			return nil, nil, nil, err
		}
		U2, _, err := mdpGuarantee(a, lambda, acts, nmin, Max, opt, st)
		if err != nil {
			return nil, nil, nil, err
		}
		W2 := width(L2, U2)
		if new(big.Rat).Mul(W2, ratI(2)).Cmp(W) > 0 {
			return nil, nil, nil, fmt.Errorf("game: halving step did not halve the width (%s -> %s)", W.RatString(), W2.RatString())
		}
		smax, smin, L, U, W = nmax, nmin, L2, U2, W2
	}
	return L, smax, smin, nil
}
