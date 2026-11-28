package lp

import (
	"fmt"
	"math/big"
	"math/rand/v2"
	"testing"
)

// benchProblem is a feasible, bounded LP in n variables: m = 2n random rows with entries of about `bits` bits and
// right-hand sides that keep the origin feasible, plus a box.
func benchProblem(seed uint64, n, bits int) *Problem {
	rng := rand.New(rand.NewPCG(seed, uint64(n*1000+bits)))
	lim := new(big.Int).Lsh(big.NewInt(1), uint(bits))
	ri := func(signed bool) *big.Rat {
		x := new(big.Int)
		for i := 0; i < bits; i += 62 {
			x.Lsh(x, 62)
			x.Add(x, big.NewInt(rng.Int64N(1<<62)))
		}
		x.Rsh(x, uint(max(0, (bits+61)/62*62-bits)))
		x.Add(x, big.NewInt(1))
		if signed && rng.IntN(2) == 0 {
			x.Neg(x)
		}
		return new(big.Rat).SetInt(x)
	}
	p := &Problem{C: make([]*big.Rat, n)}
	for j := range p.C {
		p.C[j] = ri(true)
	}
	for i := 0; i < 2*n; i++ {
		row := make([]*big.Rat, n)
		for j := range row {
			row[j] = ri(true)
		}
		p.A = append(p.A, row)
		p.B = append(p.B, ri(false))
	}
	for j := 0; j < n; j++ {
		up, lo := zeros(n), zeros(n)
		up[j], lo[j] = one(), ri64(-1)
		p.A = append(p.A, up, lo)
		p.B = append(p.B, new(big.Rat).SetInt(lim), new(big.Rat).SetInt(lim))
	}
	return p
}

func ri64(n int64) *big.Rat { return big.NewRat(n, 1) }

func runBench(b *testing.B, p *Problem, opt Options) {
	b.ReportAllocs()
	var st Stats
	for i := 0; i < b.N; i++ {
		r, err := Solve(p, opt)
		if err != nil || r.Status != Optimal {
			b.Fatalf("%v %v", err, r)
		}
		st = r.Stats
	}
	b.ReportMetric(float64(st.RatOps), "ratops/op")
	b.ReportMetric(float64(st.Pivots), "pivots/op")
	b.ReportMetric(float64(st.OracleCalls), "oracle/op")
	b.ReportMetric(float64(st.MaxBits), "maxbits")
}

// Dimension varies, coefficient bit length fixed (8 bits).
func BenchmarkSimplexDimension(b *testing.B) {
	for _, n := range []int{2, 4, 8, 12} {
		b.Run(fmt.Sprintf("n=%d", n), func(b *testing.B) { runBench(b, benchProblem(1, n, 8), Options{}) })
	}
}

// Coefficient bit length varies, dimension fixed (n = 6).
func BenchmarkSimplexBits(b *testing.B) {
	for _, bits := range []int{4, 16, 64, 256} {
		b.Run(fmt.Sprintf("bits=%d", bits), func(b *testing.B) { runBench(b, benchProblem(2, 6, bits), Options{}) })
	}
}

// The paper's certificate pipeline over the reference oracle: dimension and bits separately.
func BenchmarkCertificatesDimension(b *testing.B) {
	for _, n := range []int{1, 2, 3, 4} {
		b.Run(fmt.Sprintf("n=%d", n), func(b *testing.B) { runBench(b, benchProblem(3, n, 8), Options{Backend: Certificates}) })
	}
}

func BenchmarkCertificatesBits(b *testing.B) {
	for _, bits := range []int{4, 32, 256} {
		b.Run(fmt.Sprintf("bits=%d", bits), func(b *testing.B) { runBench(b, benchProblem(4, 2, bits), Options{Backend: Certificates}) })
	}
}
