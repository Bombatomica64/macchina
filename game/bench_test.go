package game

import (
	"fmt"
	"math/big"
	"math/rand/v2"
	"testing"
)

// benchArena is a random arena with n vertices of out-degree 2 and integer weights of about `bits` bits.
func benchArena(seed uint64, n, bits int, random bool) *Arena {
	rng := rand.New(rand.NewPCG(seed, uint64(n*1000+bits)))
	a := New()
	for v := 0; v < n; v++ {
		o := Owner(v % 2)
		if random && v%3 == 2 {
			o = Random
		}
		a.AddVertex(o, "")
		a.SetPriority(v, rng.IntN(6))
	}
	w := func() *big.Rat {
		x := new(big.Int)
		for i := 0; i < bits; i += 32 {
			x.Lsh(x, 32)
			x.Add(x, big.NewInt(rng.Int64N(1<<32)))
		}
		x.Rsh(x, uint((bits+31)/32*32-bits))
		if rng.IntN(2) == 0 {
			x.Neg(x)
		}
		return new(big.Rat).SetInt(x)
	}
	for v := 0; v < n; v++ {
		u1, u2 := rng.IntN(n), rng.IntN(n)
		for u2 == u1 && n > 1 {
			u2 = rng.IntN(n)
		}
		if a.Owner(v) == Random {
			a.AddRandomEdge(v, u1, w(), big.NewRat(1, 3), "")
			a.AddRandomEdge(v, u2, w(), big.NewRat(2, 3), "")
			continue
		}
		a.AddEdge(v, u1, w(), "")
		a.AddEdge(v, u2, w(), "")
	}
	return a
}

func runGame(b *testing.B, a *Arena, obj Objective, opt Options) {
	b.ReportAllocs()
	var st Stats
	for i := 0; i < b.N; i++ {
		s, err := Solve(a, obj, opt)
		if err != nil {
			b.Fatal(err)
		}
		st = s.Stats
	}
	b.ReportMetric(float64(st.Iterations), "iters/op")
	b.ReportMetric(float64(st.LPs), "lps/op")
	b.ReportMetric(float64(st.LP.RatOps), "lpratops/op")
	b.ReportMetric(float64(st.LP.MaxBits), "lpmaxbits")
}

var lambda9 = big.NewRat(9, 10)

// Dimension varies (8-bit weights).
func BenchmarkDiscountedDimension(b *testing.B) {
	for _, n := range []int{4, 8, 16, 32} {
		a := benchArena(1, n, 8, false)
		b.Run(fmt.Sprintf("si/n=%d", n), func(b *testing.B) { runGame(b, a, Objective{Kind: Discounted, Lambda: lambda9}, Options{}) })
		if n <= 8 {
			b.Run(fmt.Sprintf("halving/n=%d", n), func(b *testing.B) {
				runGame(b, a, Objective{Kind: Discounted, Lambda: lambda9}, Options{Method: Halving})
			})
		}
	}
}

// Weight bit length varies (n = 8).
func BenchmarkDiscountedBits(b *testing.B) {
	for _, bits := range []int{2, 16, 64, 256} {
		a := benchArena(2, 8, bits, false)
		b.Run(fmt.Sprintf("si/bits=%d", bits), func(b *testing.B) { runGame(b, a, Objective{Kind: Discounted, Lambda: lambda9}, Options{}) })
		b.Run(fmt.Sprintf("halving/bits=%d", bits), func(b *testing.B) {
			runGame(b, a, Objective{Kind: Discounted, Lambda: lambda9}, Options{Method: Halving})
		})
	}
}

func BenchmarkMeanPayoff(b *testing.B) {
	for _, n := range []int{4, 8, 16} {
		a := benchArena(3, n, 4, false)
		b.Run(fmt.Sprintf("deterministic/n=%d", n), func(b *testing.B) { runGame(b, a, Objective{Kind: MeanPayoff}, Options{}) })
		s := benchArena(4, n, 4, true)
		b.Run(fmt.Sprintf("stochastic/n=%d", n), func(b *testing.B) { runGame(b, s, Objective{Kind: MeanPayoff}, Options{}) })
	}
}

func BenchmarkStochasticReach(b *testing.B) {
	for _, n := range []int{6, 12, 24} {
		a := benchArena(5, n, 1, true)
		b.Run(fmt.Sprintf("n=%d", n), func(b *testing.B) {
			runGame(b, a, Objective{Kind: StochasticReach, Target: []int{0}}, Options{})
		})
	}
}

// Qualitative solvers are combinatorial: larger sizes.
func BenchmarkParityZielonka(b *testing.B) {
	for _, n := range []int{100, 1000, 10000} {
		a := benchArena(6, n, 1, false)
		b.Run(fmt.Sprintf("n=%d", n), func(b *testing.B) { runGame(b, a, Objective{Kind: Parity}, Options{}) })
	}
}

func BenchmarkReachabilityAttractor(b *testing.B) {
	for _, n := range []int{1000, 10000} {
		a := benchArena(7, n, 1, false)
		b.Run(fmt.Sprintf("n=%d", n), func(b *testing.B) {
			runGame(b, a, Objective{Kind: Reachability, Target: []int{0, 1, 2}}, Options{})
		})
	}
}
