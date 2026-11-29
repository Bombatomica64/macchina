package symbolic

import (
	"math/big"
	"math/rand/v2"
	"testing"

	"github.com/Bombatomica64/macchina/internal/longtest"
	"github.com/Bombatomica64/macchina/lp"
)

// checkLP checks an LP result's certificate as the shared conventions define it, with nothing of the solver.
func checkLP(p LP, r LPResult) string {
	m, n := len(p.A), len(p.C)
	dot := func(a, b []*big.Rat) *big.Rat {
		s := new(big.Rat)
		for i := range a {
			s.Add(s, new(big.Rat).Mul(a[i], b[i]))
		}
		return s
	}
	feasible := func(x []*big.Rat) bool {
		for i := range m {
			if dot(p.A[i], x).Cmp(p.B[i]) > 0 {
				return false
			}
		}
		return true
	}
	aty := func(y []*big.Rat) []*big.Rat {
		out := zeros(n)
		for i := range m {
			for j := range n {
				out[j].Add(out[j], new(big.Rat).Mul(p.A[i][j], y[i]))
			}
		}
		return out
	}
	nonneg := func(y []*big.Rat) bool {
		for _, v := range y {
			if v.Sign() < 0 {
				return false
			}
		}
		return len(y) == m
	}
	switch r.Status {
	case Optimal:
		if !feasible(r.X) || !nonneg(r.Y) {
			return "optimal: x infeasible or y negative"
		}
		for j, v := range aty(r.Y) {
			if v.Cmp(p.C[j]) != 0 {
				return "optimal: Aᵀy ≠ c"
			}
		}
		if dot(p.B, r.Y).Cmp(r.Value) != 0 || dot(p.C, r.X).Cmp(r.Value) != 0 {
			return "optimal: values differ"
		}
	case Infeasible:
		if !nonneg(r.Y) {
			return "infeasible: y negative"
		}
		for _, v := range aty(r.Y) {
			if v.Sign() != 0 {
				return "infeasible: Aᵀy ≠ 0"
			}
		}
		if dot(p.B, r.Y).Sign() >= 0 {
			return "infeasible: bᵀy ≥ 0"
		}
	case Unbounded:
		if !feasible(r.X) {
			return "unbounded: x infeasible"
		}
		for i := range m {
			if dot(p.A[i], r.D).Sign() > 0 {
				return "unbounded: A d > 0"
			}
		}
		if dot(p.C, r.D).Sign() <= 0 {
			return "unbounded: cᵀd ≤ 0"
		}
	default:
		return "status " + r.Status
	}
	return ""
}

func randLP(r *rand.Rand) LP {
	m, n := r.IntN(6), 1+r.IntN(4)
	q := func() *big.Rat { return big.NewRat(int64(r.IntN(7)-3), int64(1+r.IntN(2))) }
	p := LP{B: []*big.Rat{}, A: [][]*big.Rat{}}
	for range n {
		p.C = append(p.C, q())
	}
	for range m {
		row := make([]*big.Rat, n)
		for j := range row {
			row[j] = q()
		}
		p.A, p.B = append(p.A, row), append(p.B, q())
	}
	for j := range n { // some sign bounds, which the solver takes natively
		if r.IntN(2) == 0 {
			row := zeros(n)
			row[j].SetInt64(-int64(1 + r.IntN(2)))
			p.A, p.B = append(p.A, row), append(p.B, new(big.Rat))
		}
	}
	return p
}

func TestSimplexCertificatesOnRandomLPs(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	counts := map[string]int{}
	for i := range 3000 {
		p := randLP(r)
		res, err := Simplex{}.Solve(p)
		if err != nil {
			t.Fatal(err)
		}
		if why := checkLP(p, res); why != "" {
			t.Fatalf("LP %d: %s\n%+v\n%+v", i, why, p, res)
		}
		counts[res.Status]++
	}
	if counts[Optimal] == 0 || counts[Infeasible] == 0 || counts[Unbounded] == 0 {
		t.Fatalf("every outcome should show: %v", counts)
	}
}

// The dual route on its own, on random LPs: the same certificates.
func TestSimplexDualRouteCertificates(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 4))
	counts := map[string]int{}
	for i := range 2000 {
		p := randLP(r)
		for range r.IntN(8) { // more rows than columns
			row := make([]*big.Rat, len(p.C))
			for j := range row {
				row[j] = big.NewRat(int64(r.IntN(7)-3), 1)
			}
			p.A, p.B = append(p.A, row), append(p.B, big.NewRat(int64(r.IntN(9)-2), 1))
		}
		res, err := Simplex{}.solveDual(p)
		if err != nil {
			t.Fatal(err)
		}
		if why := checkLP(p, res); why != "" {
			t.Fatalf("LP %d: %s\n%+v\n%+v", i, why, p, res)
		}
		counts[res.Status]++
	}
	if counts[Optimal] == 0 || counts[Infeasible] == 0 || counts[Unbounded] == 0 {
		t.Fatalf("every outcome should show: %v", counts)
	}
}

// The lp package behind the same interface: the same certificates on the same random LPs, by both its backends.
func TestLPPackageBehindTheInterface(t *testing.T) {
	r := rand.New(rand.NewPCG(5, 6))
	for _, s := range []LPSolver{LPPackage{}, LPPackage{Options: lp.Options{Backend: lp.Certificates}}} {
		for i := range longtest.Size(100, 300) { // 300 in the long suite (MACCHINA_LONG=1)
			p := randLP(r)
			res, err := s.Solve(p)
			if err != nil {
				t.Fatalf("%T %d: %v", s, i, err)
			}
			if why := checkLP(p, res); why != "" {
				t.Fatalf("LP %d: %s", i, why)
			}
		}
	}
}
