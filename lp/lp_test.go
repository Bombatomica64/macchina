package lp

import (
	"errors"
	"math/big"
	"math/rand/v2"
	"testing"
)

func mat(rows ...[]string) [][]*big.Rat {
	out := make([][]*big.Rat, len(rows))
	for i, r := range rows {
		out[i] = vecOf(r...)
	}
	return out
}

func vecOf(xs ...string) []*big.Rat {
	out := make([]*big.Rat, len(xs))
	for i, s := range xs {
		out[i] = R(s)
	}
	return out
}

var backends = []Options{{Backend: Simplex}, {Backend: Certificates}}

func TestTable(t *testing.T) {
	cases := []struct {
		name   string
		p      Problem
		status Status
		value  string
	}{
		{"box", Problem{A: mat([]string{"1", "0"}, []string{"0", "1"}, []string{"-1", "0"}, []string{"0", "-1"}),
			B: vecOf("2", "3", "0", "0"), C: vecOf("1", "1")}, Optimal, "5"},
		{"fractional", Problem{A: mat([]string{"2", "1"}, []string{"1", "3"}, []string{"-1", "0"}, []string{"0", "-1"}),
			B: vecOf("4", "6", "0", "0"), C: vecOf("1", "1")}, Optimal, "14/5"},
		{"free-variable-min", Problem{A: mat([]string{"-1"}, []string{"1"}), B: vecOf("-3", "7/2"), C: vecOf("-1")}, Optimal, "-3"},
		{"infeasible", Problem{A: mat([]string{"1"}, []string{"-1"}), B: vecOf("1", "-2"), C: vecOf("0")}, Infeasible, ""},
		{"unbounded", Problem{A: mat([]string{"-1", "0"}, []string{"0", "-1"}, []string{"1", "-1"}), B: vecOf("0", "0", "1"), C: vecOf("1", "1")}, Unbounded, ""},
		{"no-rows-zero-objective", Problem{A: nil, B: nil, C: vecOf("0", "0")}, Optimal, "0"},
		{"no-rows-unbounded", Problem{A: nil, B: nil, C: vecOf("0", "1")}, Unbounded, ""},
		{"equality-redundant", Problem{A: mat([]string{"1", "1"}, []string{"-1", "-1"}, []string{"2", "2"}, []string{"-2", "-2"}, []string{"-1", "0"}, []string{"0", "-1"}),
			B: vecOf("1", "-1", "2", "-2", "0", "0"), C: vecOf("3", "1")}, Optimal, "3"},
		{"degenerate", Problem{A: mat([]string{"1", "1"}, []string{"1", "0"}, []string{"0", "1"}, []string{"-1", "0"}, []string{"0", "-1"}, []string{"1", "2"}),
			B: vecOf("1", "1", "1", "0", "0", "1"), C: vecOf("1", "1")}, Optimal, "1"},
	}
	for _, tc := range cases {
		for _, opt := range backends {
			t.Run(tc.name+"/"+opt.Backend.String(), func(t *testing.T) {
				r, err := Solve(&tc.p, opt)
				if err != nil {
					t.Fatal(err)
				}
				if r.Status != tc.status {
					t.Fatalf("status %s, want %s", r.Status, tc.status)
				}
				if tc.value != "" && r.Value.Cmp(R(tc.value)) != 0 {
					t.Fatalf("value %s, want %s", r.Value.RatString(), tc.value)
				}
				if err := Check(&tc.p, r); err != nil {
					t.Fatalf("certificate rejected: %v", err)
				}
			})
		}
	}
}

func randProblem(rng *rand.Rand, m, n int, maxAbs int64, withBox bool) *Problem {
	p := &Problem{}
	for i := 0; i < m; i++ {
		row := make([]*big.Rat, n)
		for j := range row {
			row[j] = big.NewRat(rng.Int64N(2*maxAbs+1)-maxAbs, 1+rng.Int64N(3))
		}
		p.A = append(p.A, row)
		p.B = append(p.B, big.NewRat(rng.Int64N(2*maxAbs+1)-maxAbs/2, 1+rng.Int64N(2)))
	}
	if withBox {
		for j := 0; j < n; j++ {
			up, lo := zeros(n), zeros(n)
			up[j], lo[j] = one(), ri(-1)
			p.A = append(p.A, up, lo)
			p.B = append(p.B, ri(maxAbs), ri(maxAbs))
		}
	}
	p.C = make([]*big.Rat, n)
	for j := range p.C {
		p.C[j] = big.NewRat(rng.Int64N(2*maxAbs+1)-maxAbs, 1)
	}
	return p
}

func rank(m [][]*big.Rat, cols int) int {
	_, piv := arith{}.rref(m, cols)
	return len(piv)
}

// Both backends agree on random LPs, every certificate checks, and the certificates backend meets the extra
// guarantees of Theorem 1: strict complementarity at an optimum and |supp y| <= 1 + rank A for infeasibility.
func TestRandomAgreement(t *testing.T) {
	rng := rand.New(rand.NewPCG(1, 2))
	counts := map[Status]int{}
	trials := 60
	if testing.Short() {
		trials = 20
	}
	for trial := 0; trial < trials; trial++ {
		m, n := 1+rng.IntN(4), 1+rng.IntN(3)
		p := randProblem(rng, m, n, 4, rng.IntN(3) == 0)
		rs, err := Solve(p, Options{Backend: Simplex})
		if err != nil {
			t.Fatal(err)
		}
		rc, err := Solve(p, Options{Backend: Certificates})
		if err != nil {
			t.Fatal(err)
		}
		counts[rs.Status]++
		for _, r := range []*Result{rs, rc} {
			if err := Check(p, r); err != nil {
				t.Fatalf("trial %d %s: %v", trial, r.Backend, err)
			}
		}
		if rs.Status != rc.Status {
			t.Fatalf("trial %d: simplex %s, certificates %s", trial, rs.Status, rc.Status)
		}
		switch rc.Status {
		case Optimal:
			if rs.Value.Cmp(rc.Value) != 0 {
				t.Fatalf("trial %d: values %s vs %s", trial, rs.Value.RatString(), rc.Value.RatString())
			}
			for i := range p.A {
				s := new(big.Rat).Sub(p.B[i], arith{}.dot(p.A[i], rc.X))
				if s.Sign() == 0 && rc.Y[i].Sign() == 0 {
					t.Fatalf("trial %d: row %d is not strictly complementary", trial, i)
				}
			}
		case Infeasible:
			for _, r := range []*Result{rs, rc} { // both backends meet the bound (simplex by reduceFarkas)
				supp := 0
				for _, y := range r.Y {
					if y.Sign() != 0 {
						supp++
					}
				}
				if supp > 1+rank(p.A, n) {
					t.Fatalf("trial %d %s: Farkas support %d > 1 + rank A = %d", trial, r.Backend, supp, 1+rank(p.A, n))
				}
			}
		}
	}
	for _, s := range []Status{Optimal, Infeasible, Unbounded} {
		if counts[s] == 0 {
			t.Errorf("no %s instance among the random trials: the generator is too narrow", s)
		}
	}
	t.Logf("statuses: %v", counts)
}

func TestDetNewtonMatchesElimination(t *testing.T) {
	rng := rand.New(rand.NewPCG(3, 4))
	for trial := 0; trial < 200; trial++ {
		k := rng.IntN(6)
		m := make([][]*big.Rat, k)
		for i := range m {
			m[i] = make([]*big.Rat, k)
			for j := range m[i] {
				m[i][j] = big.NewRat(rng.Int64N(11)-5, 1+rng.Int64N(4))
			}
		}
		if rng.IntN(4) == 0 && k > 1 {
			m[1] = cloneVec(m[0]) // singular
		}
		if got, want := DetNewton(m, nil), detElim(m); got.Cmp(want) != 0 {
			t.Fatalf("k=%d: Newton %s, elimination %s", k, got.RatString(), want.RatString())
		}
	}
}

func TestCheckRejectsTampering(t *testing.T) {
	p := &Problem{A: mat([]string{"2", "1"}, []string{"1", "3"}, []string{"-1", "0"}, []string{"0", "-1"}),
		B: vecOf("4", "6", "0", "0"), C: vecOf("1", "1")}
	r, err := Solve(p, Options{})
	if err != nil {
		t.Fatal(err)
	}
	bad := *r
	bad.Value = new(big.Rat).Add(r.Value, R("1/100"))
	if Check(p, &bad) == nil {
		t.Fatal("wrong value accepted")
	}
	bad = *r
	bad.Y = cloneVec(r.Y)
	bad.Y[0].Neg(bad.Y[0])
	if Check(p, &bad) == nil {
		t.Fatal("negative dual accepted")
	}
	bad = *r
	bad.X = vecOf("10", "10")
	if Check(p, &bad) == nil {
		t.Fatal("infeasible primal accepted")
	}
	inf := &Problem{A: mat([]string{"1"}, []string{"-1"}), B: vecOf("1", "-2"), C: vecOf("0")}
	if Check(inf, &Result{Status: Infeasible, Y: vecOf("1", "0")}) == nil {
		t.Fatal("bogus Farkas vector accepted")
	}
	if Check(inf, &Result{Status: Infeasible, Y: vecOf("1", "1")}) != nil {
		t.Fatal("valid Farkas vector rejected")
	}
}

func TestPriceSearchOracleIsUnsupported(t *testing.T) {
	p := &Problem{A: mat([]string{"1"}), B: vecOf("1"), C: vecOf("1")}
	_, err := Solve(p, Options{Backend: Certificates, Oracle: PriceSearchSides{}})
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("want ErrUnsupported, got %v", err)
	}
}

func TestParseRat(t *testing.T) {
	for _, s := range []string{"0", "-3", "7/2", "-7/2", "12345678901234567890/7"} {
		if _, err := ParseRat(s); err != nil {
			t.Errorf("%q rejected: %v", s, err)
		}
	}
	for _, s := range []string{"", "1.5", "1e3", "+1", "-0", "2/4", "1/0", "1/-2", "03", "0x10", " 1"} {
		if _, err := ParseRat(s); !errors.Is(err, ErrUnsupported) {
			t.Errorf("%q accepted", s)
		}
	}
}

func TestFixtureRoundTrip(t *testing.T) {
	src := `{"kind":"lp","name":"t","n":2,"m":2,"A":[["1","0"],["0","1"]],"b":["1","2"],"c":["1","1"],"expect":{"status":"optimal","value":"3"}}`
	p, exp, err := ParseProblem([]byte(src))
	if err != nil {
		t.Fatal(err)
	}
	if string(exp) != `{"status":"optimal","value":"3"}` {
		t.Fatalf("expect %s", exp)
	}
	r, err := Solve(p, Options{})
	if err != nil {
		t.Fatal(err)
	}
	out, err := r.MarshalJSON()
	if err != nil {
		t.Fatal(err)
	}
	var back Result
	if err := back.UnmarshalJSON(out); err != nil {
		t.Fatal(err)
	}
	if err := Check(p, &back); err != nil {
		t.Fatalf("round-tripped certificate rejected: %v (%s)", err, out)
	}
	for _, bad := range []string{
		`{"kind":"lp","n":1,"m":1,"A":[["1.5"]],"b":["1"],"c":["1"]}`,
		`{"kind":"lp","n":2,"m":1,"A":[["1"]],"b":["1"],"c":["1"]}`,
		`{"kind":"game"}`,
	} {
		if _, _, err := ParseProblem([]byte(bad)); !errors.Is(err, ErrUnsupported) {
			t.Errorf("%s: want ErrUnsupported, got %v", bad, err)
		}
	}
}

// Klee-Minty cubes: Bland's rule is exact but not polynomial; the pivot count is reported, not asserted small.
func kleeMinty(n int) *Problem {
	p := &Problem{C: make([]*big.Rat, n)}
	for j := 0; j < n; j++ {
		p.C[j] = new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(n-1-j)))
	}
	for i := 0; i < n; i++ {
		row := zeros(n)
		for j := 0; j < i; j++ {
			row[j] = new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(i-j+1)))
		}
		row[i] = one()
		p.A = append(p.A, row)
		p.B = append(p.B, new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(5), big.NewInt(int64(i+1)), nil)))
	}
	for j := 0; j < n; j++ {
		row := zeros(n)
		row[j] = ri(-1)
		p.A = append(p.A, row)
		p.B = append(p.B, zero())
	}
	return p
}

func TestKleeMinty(t *testing.T) {
	for n := 2; n <= 6; n++ {
		p := kleeMinty(n)
		r, err := Solve(p, Options{})
		if err != nil {
			t.Fatal(err)
		}
		want := new(big.Rat).SetInt(new(big.Int).Exp(big.NewInt(5), big.NewInt(int64(n)), nil))
		if r.Status != Optimal || r.Value.Cmp(want) != 0 {
			t.Fatalf("n=%d: %s %v", n, r.Status, r.Value)
		}
		if err := Check(p, r); err != nil {
			t.Fatal(err)
		}
		t.Logf("Klee-Minty n=%d: %d pivots, %d rational ops, max %d bits", n, r.Stats.Pivots, r.Stats.RatOps, r.Stats.MaxBits)
	}
}

// The kernel generator and the paper's Cramer/Newton cofactor generator span the same line.
func TestLineGeneratorsAgree(t *testing.T) {
	rng := rand.New(rand.NewPCG(5, 6))
	a := arith{}
	for trial := 0; trial < 100; trial++ {
		cols := 1 + rng.IntN(5)
		k := make([][]*big.Rat, cols-1+rng.IntN(2))
		for i := range k {
			k[i] = make([]*big.Rat, cols)
			for j := range k[i] {
				k[i][j] = big.NewRat(rng.Int64N(7)-3, 1+rng.Int64N(3))
			}
		}
		g1, ok1 := a.lineGenerator(k, cols)
		g2, ok2 := a.lineGeneratorCramer(k, cols)
		if ok1 != ok2 {
			t.Fatalf("trial %d: kernel says line=%v, Cramer says %v", trial, ok1, ok2)
		}
		if !ok1 {
			continue
		}
		// parallel: g1_i g2_j = g1_j g2_i for all i, j
		for i := range g1 {
			for j := range g1 {
				l, r := new(big.Rat).Mul(g1[i], g2[j]), new(big.Rat).Mul(g1[j], g2[i])
				if l.Cmp(r) != 0 {
					t.Fatalf("trial %d: generators not parallel", trial)
				}
			}
		}
	}
}
