package lp

import "math/big"

// reduceFarkas returns a Farkas vector with |supp y| <= rank A + 1, the bound spec/CONVENTIONS.md (changelog item
// 2, the paper's Theorem 1 item 3) makes part of the infeasibility certificate, from any Farkas vector y (y >= 0,
// A^T y = 0, b^T y < 0) of p.
//
// Carathéodory reduction on the support, exact: let S = supp y and K_S the (n+1) x |S| matrix whose columns are the
// rows (a_i, b_i), i in S. While K_S has a nonzero kernel vector z (the columns are dependent), z is turned so that
// some z_i > 0 and y moves to y - t z with t = min_{z_i > 0} y_i / z_i: A^T y and b^T y are unchanged (K_S z = 0),
// y stays >= 0, and at least one coordinate of the support becomes exactly 0. When the columns are independent,
// |S| <= rank [A b] <= rank A + 1. At most m rounds, each one kernel computation.
func reduceFarkas(ar arith, p *Problem, y []*big.Rat) []*big.Rat {
	y = cloneVec(y)
	n := p.N()
	for {
		var supp []int
		for i, x := range y {
			if x.Sign() != 0 {
				supp = append(supp, i)
			}
		}
		k := make([][]*big.Rat, n+1)
		for j := 0; j <= n; j++ {
			k[j] = make([]*big.Rat, len(supp))
			for c, i := range supp {
				if j < n {
					k[j][c] = p.A[i][j]
				} else {
					k[j][c] = p.B[i]
				}
			}
		}
		ker := ar.kernel(k, len(supp))
		if len(ker) == 0 {
			return y
		}
		z := ker[0]
		if !hasPositive(z) {
			for c := range z {
				z[c] = neg(z[c])
			}
		}
		var t *big.Rat
		arg := -1
		for c, zc := range z {
			if zc.Sign() <= 0 {
				continue
			}
			if q := ar.quo(y[supp[c]], zc); t == nil || q.Cmp(t) < 0 {
				t, arg = q, c
			}
		}
		for c, zc := range z {
			if zc.Sign() != 0 {
				y[supp[c]] = ar.mulSub(y[supp[c]], t, zc)
			}
		}
		y[supp[arg]] = zero() // exactly zero already; set it to make termination evident
	}
}

func hasPositive(v []*big.Rat) bool {
	for _, x := range v {
		if x.Sign() > 0 {
			return true
		}
	}
	return false
}
