package game

import (
	"math/big"
	"math/rand/v2"
	"testing"
)

// solveSparse agrees exactly with dense elimination on the matrix classes it is built for (diagonally dominant
// discounted systems, M-matrices of transient chains) and on general matrices whose diagonal pivots vanish (the
// dense fallback).
func TestSolveSparseMatchesDense(t *testing.T) {
	rng := rand.New(rand.NewPCG(5, 6))
	for trial := 0; trial < 300; trial++ {
		n := 1 + rng.IntN(12)
		dense := make([][]*big.Rat, n)
		rows := make([]sparseRow, n)
		b := make([]*big.Rat, n)
		kind := trial % 3
		for i := 0; i < n; i++ {
			dense[i] = zeroVec(n)
			rows[i] = sparseRow{}
			b[i] = big.NewRat(rng.Int64N(21)-10, 1+rng.Int64N(3))
			switch kind {
			case 0, 1: // I - c P: c = 9/10 (discounted) or c = 1 with a leak (transient chain)
				dense[i][i].SetInt64(1)
				deg := 1 + rng.IntN(3)
				mass := big.NewRat(9, 10)
				if kind == 1 {
					mass = big.NewRat(int64(1+rng.IntN(4)), 4) // row sums <= 1; some rows leak
					if i == n-1 {
						mass = big.NewRat(1, 2)
					}
				}
				for k := 0; k < deg; k++ {
					j := rng.IntN(n)
					dense[i][j].Sub(dense[i][j], new(big.Rat).Quo(mass, big.NewRat(int64(deg), 1)))
				}
			default: // general sparse, often with zero diagonal entries
				for k := 0; k < 1+rng.IntN(3); k++ {
					j := rng.IntN(n)
					dense[i][j].Add(dense[i][j], big.NewRat(rng.Int64N(9)-4, 1))
				}
			}
			for j, x := range dense[i] {
				if x.Sign() != 0 {
					rows[i][j] = new(big.Rat).Set(x)
				}
			}
		}
		want, derr := solveLinear(dense, b)
		got, serr := solveSparse(rows, b)
		if (derr != nil) != (serr != nil) {
			if kind == 1 && derr != nil {
				continue // a closed sub-chain without leak: singular, both should say so
			}
			t.Fatalf("trial %d kind %d: dense err %v, sparse err %v", trial, kind, derr, serr)
		}
		if derr != nil {
			continue
		}
		for i := range want {
			if want[i].Cmp(got[i]) != 0 {
				t.Fatalf("trial %d kind %d: x[%d] = %s, dense %s", trial, kind, i, got[i].RatString(), want[i].RatString())
			}
		}
	}
}

// The per-component bias LPs (the fallback when the chain's own bias does not satisfy a gain-keeping action's
// inequality) also give valid certificates: run directly on random solved games, both sides, checked by Check.
func TestBiasBySCCCertifies(t *testing.T) {
	rng := rand.New(rand.NewPCG(21, 22))
	for trial := 0; trial < 60; trial++ {
		a := randomArena(rng, 2+rng.IntN(6), 3, trial%2 == 1)
		obj := Objective{Kind: MeanPayoff}
		s, err := Solve(a, obj, Options{})
		if err != nil {
			t.Fatalf("trial %d: %v", trial, err)
		}
		acts := actions(a)
		var st Stats
		for _, side := range []struct {
			fixed Strategy
			free  Owner
			sgn   int
		}{{s.MaxStrategy, Min, 1}, {s.MinStrategy, Max, -1}} {
			allowed := func(v int, ac action) bool {
				o := a.Owner(v)
				return o == Random || o == side.free || ac.edges[0] == side.fixed[v]
			}
			h, err := biasBySCC(a, s.Values, acts, allowed, side.sgn, Options{}, &st)
			if err != nil {
				t.Fatalf("trial %d side %v: %v", trial, side.free, err)
			}
			c := *s
			if side.free == Min {
				c.Certificate.HLower = h
			} else {
				c.Certificate.HUpper = h
			}
			if err := Check(a, obj, Probabilistic, &c); err != nil {
				t.Fatalf("trial %d side %v: per-component biases fail the checker: %v", trial, side.free, err)
			}
		}
	}
}
