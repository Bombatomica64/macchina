package lp

import "math/big"

// Exact linear algebra for witness recovery (paper Section 3.5, "Arithmetic and bit lengths"): rank and bases by
// elimination, particular solutions, and the determinant by Newton's identities, division-free on an integer
// matrix, which is what the paper prescribes to keep intermediate bit lengths polynomial without relying on
// fraction reduction. Line generators (the circuit at the end of witness recovery) are formed by Cramer's rule
// from those determinants, each computed from the original input and the current zero coordinates, so the
// number of successive linear-algebra layers on the scalars stays bounded.

// rref returns the reduced row echelon form of m (a copy) and its pivot columns.
func (a arith) rref(m [][]*big.Rat, cols int) ([][]*big.Rat, []int) {
	r := cloneMat(m)
	var piv []int
	row := 0
	for c := 0; c < cols && row < len(r); c++ {
		p := -1
		for i := row; i < len(r); i++ {
			if r[i][c].Sign() != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			continue
		}
		r[row], r[p] = r[p], r[row]
		inv := a.quo(one(), r[row][c])
		for j := c; j < cols; j++ {
			if r[row][j].Sign() != 0 {
				r[row][j] = a.mul(r[row][j], inv)
			}
		}
		for i := range r {
			if i == row || r[i][c].Sign() == 0 {
				continue
			}
			f := r[i][c]
			for j := c; j < cols; j++ {
				r[i][j] = a.mulSub(r[i][j], f, r[row][j])
			}
		}
		piv = append(piv, c)
		row++
	}
	return r[:row], piv
}

// kernel returns a basis of {v : m v = 0} (vectors of length cols).
func (a arith) kernel(m [][]*big.Rat, cols int) [][]*big.Rat {
	r, piv := a.rref(m, cols)
	isPiv := make([]bool, cols)
	for _, c := range piv {
		isPiv[c] = true
	}
	var basis [][]*big.Rat
	for f := 0; f < cols; f++ {
		if isPiv[f] {
			continue
		}
		v := zeros(cols)
		v[f] = one()
		for i, c := range piv {
			v[c] = neg(r[i][f])
		}
		basis = append(basis, v)
	}
	return basis
}

// solve returns some x with m x = rhs, or false when the system is inconsistent.
func (a arith) solve(m [][]*big.Rat, rhs []*big.Rat, cols int) ([]*big.Rat, bool) {
	aug := make([][]*big.Rat, len(m))
	for i := range m {
		aug[i] = append(cloneVec(m[i]), new(big.Rat).Set(rhs[i]))
	}
	r, piv := a.rref(aug, cols+1)
	x := zeros(cols)
	for i, c := range piv {
		if c == cols {
			return nil, false
		}
		x[c] = r[i][cols]
	}
	return x, true
}

// transpose of an r x c matrix.
func transpose(m [][]*big.Rat, cols int) [][]*big.Rat {
	t := make([][]*big.Rat, cols)
	for j := range t {
		t[j] = make([]*big.Rat, len(m))
		for i := range m {
			t[j][i] = m[i][j]
		}
	}
	return t
}

// DetNewton computes det(m) for a square rational matrix as the paper does (Section 3.5): scale to an integer
// matrix M = D m by the common denominator D, compute k! det M by Newton's identities from the traces of the
// powers of M with ring operations only,
//
//	i! c_i = sum_{j=1..i} (-1)^{j-1} ((i-1)!/(i-j)!) ((i-j)! c_{i-j}) tr(M^j),   det M = c_k,
//
// and divide once at the end: det m = (k! c_k) / (k! D^k). Every intermediate is an integer of polynomial size.
func DetNewton(m [][]*big.Rat, st *Stats) *big.Rat {
	k := len(m)
	if k == 0 {
		return one()
	}
	d := big.NewInt(1)
	for _, row := range m {
		for _, x := range row {
			den := x.Denom()
			g := new(big.Int).GCD(nil, nil, d, den)
			d.Mul(d, new(big.Int).Quo(den, g))
		}
	}
	ops := int64(0)
	maxBits := 0
	note := func(z *big.Int) {
		ops++
		maxBits = max(maxBits, z.BitLen())
	}
	M := make([][]*big.Int, k)
	for i, row := range m {
		M[i] = make([]*big.Int, k)
		for j, x := range row {
			v := new(big.Int).Mul(x.Num(), new(big.Int).Quo(d, x.Denom()))
			note(v)
			M[i][j] = v
		}
	}
	// traces of M^1..M^k
	tr := make([]*big.Int, k+1)
	pow := M
	for j := 1; j <= k; j++ {
		if j > 1 {
			next := make([][]*big.Int, k)
			for r := 0; r < k; r++ {
				next[r] = make([]*big.Int, k)
				for c := 0; c < k; c++ {
					s := new(big.Int)
					for t := 0; t < k; t++ {
						if pow[r][t].Sign() != 0 && M[t][c].Sign() != 0 {
							s.Add(s, new(big.Int).Mul(pow[r][t], M[t][c]))
							ops += 2
						}
					}
					note(s)
					next[r][c] = s
				}
			}
			pow = next
		}
		s := new(big.Int)
		for r := 0; r < k; r++ {
			s.Add(s, pow[r][r])
		}
		note(s)
		tr[j] = s
	}
	// f[i] = i! c_i
	f := make([]*big.Int, k+1)
	f[0] = big.NewInt(1)
	for i := 1; i <= k; i++ {
		s := new(big.Int)
		for j := 1; j <= i; j++ {
			ratio := big.NewInt(1) // (i-1)!/(i-j)! = (i-1)(i-2)...(i-j+1)
			for t := i - j + 1; t <= i-1; t++ {
				ratio.Mul(ratio, big.NewInt(int64(t)))
			}
			term := new(big.Int).Mul(ratio, f[i-j])
			term.Mul(term, tr[j])
			if j%2 == 0 {
				term.Neg(term)
			}
			s.Add(s, term)
			ops += 3
		}
		note(s)
		f[i] = s
	}
	den := new(big.Int).MulRange(1, int64(k))
	den.Mul(den, new(big.Int).Exp(d, big.NewInt(int64(k)), nil))
	out := new(big.Rat).SetFrac(f[k], den)
	if st != nil {
		st.RatOps += ops + 1
		st.MaxBits = max(st.MaxBits, maxBits, BitLen(out))
	}
	return out
}

// detElim is a plain elimination determinant (a second, independent computation for tests).
func detElim(m [][]*big.Rat) *big.Rat {
	a := arith{}
	r := cloneMat(m)
	k := len(r)
	det := one()
	for c := 0; c < k; c++ {
		p := -1
		for i := c; i < k; i++ {
			if r[i][c].Sign() != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			return zero()
		}
		if p != c {
			r[p], r[c] = r[c], r[p]
			det.Neg(det)
		}
		det = a.mul(det, r[c][c])
		for i := c + 1; i < k; i++ {
			if r[i][c].Sign() == 0 {
				continue
			}
			f := a.quo(r[i][c], r[c][c])
			for j := c; j < k; j++ {
				r[i][j] = a.mulSub(r[i][j], f, r[c][j])
			}
		}
	}
	return det
}

// lineGenerator returns a nonzero generator of {v in Q^cols : k v = 0} when that kernel is a line (ok false
// otherwise), from one elimination of the defining matrix (formed from the original input and the zero
// coordinates). lineGeneratorCramer computes the same line by the paper's cofactors; tests check they agree.
func (a arith) lineGenerator(k [][]*big.Rat, cols int) ([]*big.Rat, bool) {
	ker := a.kernel(k, cols)
	if len(ker) != 1 {
		return nil, false
	}
	return ker[0], true
}

// lineGeneratorCramer is lineGenerator by Cramer's rule, as in the paper's bit-length argument: with rows R a basis
// of k's row space (cols-1 of them), g_j = (-1)^j det(R without column j), each determinant by DetNewton.
func (a arith) lineGeneratorCramer(k [][]*big.Rat, cols int) ([]*big.Rat, bool) {
	// independent rows of k = pivot columns of k^T's echelon form
	var rows []int
	if len(k) > 0 {
		_, rows = a.rref(transpose(k, cols), len(k))
	}
	if len(rows) != cols-1 {
		return nil, false
	}
	g := make([]*big.Rat, cols)
	for j := 0; j < cols; j++ {
		minor := make([][]*big.Rat, 0, cols-1)
		for _, r := range rows {
			row := make([]*big.Rat, 0, cols-1)
			for c := 0; c < cols; c++ {
				if c != j {
					row = append(row, k[r][c])
				}
			}
			minor = append(minor, row)
		}
		g[j] = DetNewton(minor, a.st)
		if j%2 == 1 {
			g[j].Neg(g[j])
		}
	}
	return g, true
}
