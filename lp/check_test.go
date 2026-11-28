package lp

import (
	"math/big"
	"testing"
)

// Negative tests for Check: hand-built certificates each breaking exactly one condition, so that a checker which
// loses that one condition fails here (the source mutants of check.go are the measure: audit/mutants).

func TestCheckIsolatedDefects(t *testing.T) {
	eps := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), 200))
	e := eps.RatString()
	onePlusE := new(big.Rat).Add(one(), eps).RatString()
	// P1: max x1 s.t. x1 <= 1, x2 <= 1, -x2 <= 0, -x1 <= 5, x2 <= 1. Optimum x = (1, 0), y = (1, 0, 0, 0, 0).
	p1 := &Problem{A: mat([]string{"1", "0"}, []string{"0", "1"}, []string{"0", "-1"}, []string{"-1", "0"}, []string{"0", "1"}),
		B: vecOf("1", "1", "0", "5", "1"), C: vecOf("1", "0")}
	// P2: x <= -1, -x <= 0, 0x <= 1, 0x <= 0 (rank 1): infeasible, y = (1, 1, 0, 0).
	p2 := &Problem{A: mat([]string{"1"}, []string{"-1"}, []string{"0"}, []string{"0"}), B: vecOf("-1", "0", "1", "0"), C: vecOf("0")}
	// P3: max x1 s.t. -x1 <= 0, x2 <= 1: unbounded, x = (0, 0), d = (1, 0).
	p3 := &Problem{A: mat([]string{"-1", "0"}, []string{"0", "1"}), B: vecOf("0", "1"), C: vecOf("1", "0")}
	// P4: x1 <= 0, x2 <= 0, -x1 - x2 <= -1, -x1 <= -1 (rank 2): infeasible; support 3 = rank + 1 is allowed.
	p4 := &Problem{A: mat([]string{"1", "0"}, []string{"0", "1"}, []string{"-1", "-1"}, []string{"-1", "0"}),
		B: vecOf("0", "0", "-1", "-1"), C: vecOf("0", "0")}
	opt := func(x, y []string, v string) *Result {
		return &Result{Status: Optimal, X: vecOf(x...), Y: vecOf(y...), Value: R(v)}
	}
	inf := func(y ...string) *Result { return &Result{Status: Infeasible, Y: vecOf(y...)} }
	unb := func(x, d []string) *Result { return &Result{Status: Unbounded, X: vecOf(x...), D: vecOf(d...)} }
	type tc struct {
		name string
		p    *Problem
		r    *Result
	}
	for _, g := range []tc{
		{"P1 optimum", p1, opt([]string{"1", "0"}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"P1 optimum, other optimal x, tight last row", p1, opt([]string{"1", "1"}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"P2 Farkas", p2, inf("1", "1", "0", "0")},
		{"P2 Farkas scaled", p2, inf("2", "2", "0", "0")},
		{"P3 ray", p3, unb([]string{"0", "0"}, []string{"1", "0"})},
		{"P3 ray, tight point", p3, unb([]string{"5", "1"}, []string{"1", "-3"})},
		{"P4 Farkas, support rank + 1", p4, inf("1", "1", "1", "0")},
		{"P4 Farkas, support 2", p4, inf("1", "0", "0", "1")},
	} {
		if err := Check(g.p, g.r); err != nil {
			t.Errorf("valid %s rejected: %v", g.name, err)
		}
	}
	for _, b := range []tc{
		{"optimal: x violates row 1 by eps only", p1, opt([]string{"1", onePlusE}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"optimal: x violates row 0 only", p1, opt([]string{onePlusE, "0"}, []string{"1", "0", "0", "0", "0"}, onePlusE)},
		{"optimal: x violates the last row only", &Problem{A: mat([]string{"1", "0"}, []string{"0", "1"}), B: vecOf("1", "0"), C: vecOf("1", "0")},
			opt([]string{"1", e}, []string{"1", "0"}, "1")},
		{"optimal: y[0] negative only", &Problem{A: mat([]string{"1"}, []string{"1"}, []string{"-1"}), B: vecOf("1", "1", "-1"), C: vecOf("1")},
			opt([]string{"1"}, []string{"-1", "2", "0"}, "1")},
		{"optimal: y last entry -eps only (A^T y, b^T y kept)", p1, opt([]string{"1", "0"}, []string{"1", "0", "0", "0", "-" + e}, "1")},
		{"optimal: y one negative entry", p1, opt([]string{"1", "0"}, []string{"1", "1", "0", "0", "-1"}, "1")},
		{"optimal: A^T y != c only (second column)", p1, opt([]string{"1", "0"}, []string{"1", "0", "1", "0", "0"}, "1")},
		{"optimal: A^T y != c only (first column)", p1, opt([]string{"1", "0"}, []string{"2", "0", "0", "1", "0"}, "1")},
		{"optimal: b^T y != value only", p1, opt([]string{"1", "0"}, []string{"1", "1", "1", "0", "0"}, "1")},
		{"optimal: c^T x != value only", p1, opt([]string{"0", "0"}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"optimal: value != both", p1, opt([]string{"1", "0"}, []string{"1", "0", "0", "0", "0"}, "2")},
		{"optimal: y short", p1, opt([]string{"1", "0"}, []string{"1", "0", "0", "0"}, "1")},
		{"optimal: y long", p1, opt([]string{"1", "0"}, []string{"1", "0", "0", "0", "0", "0"}, "1")},
		{"optimal: x long", p1, opt([]string{"1", "0", "0"}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"optimal: x short", p1, opt([]string{"1"}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"optimal: nil x entry", p1, &Result{Status: Optimal, X: []*big.Rat{one(), nil}, Y: vecOf("1", "0", "0", "0", "0"), Value: one()}},
		{"optimal: nil y entry", p1, &Result{Status: Optimal, X: vecOf("1", "0"), Y: []*big.Rat{one(), zero(), zero(), zero(), nil}, Value: one()}},
		{"optimal: no value", p1, &Result{Status: Optimal, X: vecOf("1", "0"), Y: vecOf("1", "0", "0", "0", "0")}},
		{"infeasible: y negative only (zero row)", p2, inf("1", "1", "0", "-1")},
		{"infeasible: y[0] negative only (support within the bound)", &Problem{A: mat([]string{"0", "0"}, []string{"1", "0"}, []string{"-1", "0"}, []string{"0", "1"}),
			B: vecOf("1", "-1", "0", "0"), C: vecOf("0", "0")}, inf("-1", "1", "1", "0")},
		{"infeasible: y negative on the 0x <= 1 row (b^T y more negative)", p2, inf("1", "1", "-1", "0")},
		{"infeasible: A^T y != 0 only", p2, inf("1", "2", "0", "0")},
		{"infeasible: A^T y != 0 in the last column only", p4, inf("1", "2", "1", "0")},
		{"infeasible: b^T y = 0", p2, inf("0", "0", "0", "1")},
		{"infeasible: b^T y > 0", p2, inf("0", "0", "1", "0")},
		{"infeasible: y short", p2, inf("1", "1", "0")},
		{"infeasible: y long", p2, inf("1", "1", "0", "0", "0")},
		{"infeasible: nil y entry", p2, &Result{Status: Infeasible, Y: []*big.Rat{one(), one(), zero(), nil}}},
		{"infeasible: support 3 > rank A + 1 = 2 only", p2, inf("2", "2", "0", "7")},
		{"infeasible: support 4 > rank A + 1 = 3 only", p4, inf("2", "1", "1", "1")},
		{"infeasible claimed for a feasible LP", p1, inf("0", "0", "0", "0", "0")},
		{"unbounded: x violates the last row only", p3, unb([]string{"0", onePlusE}, []string{"1", "0"})},
		{"unbounded: x violates the first row only", p3, unb([]string{"-" + e, "0"}, []string{"1", "0"})},
		{"unbounded: A d <= 0 fails at the last row only", p3, unb([]string{"0", "0"}, []string{"1", e})},
		{"unbounded: A d <= 0 fails at the first row only", p3, unb([]string{"0", "0"}, []string{"-" + e, "0"})},
		{"unbounded: c^T d = 0", p3, unb([]string{"0", "0"}, []string{"0", "-1"})},
		{"unbounded: c^T d < 0", p3, unb([]string{"0", "0"}, []string{"-1", "0"})},
		{"unbounded: d short", p3, unb([]string{"0", "0"}, []string{"1"})},
		{"unbounded: x short", p3, unb([]string{"0"}, []string{"1", "0"})},
		{"unbounded: d long", p3, unb([]string{"0", "0"}, []string{"1", "0", "0"})},
		{"unknown status", p1, &Result{Status: "maybe"}},
	} {
		if err := Check(b.p, b.r); err == nil {
			t.Errorf("invalid certificate accepted: %s", b.name)
		}
	}
}

// TestCheckRejectsMalformedProblems: Check validates the problem itself (a ragged or incomplete A, b, c) and
// returns an error instead of panicking; also on a nil result.
func TestCheckRejectsMalformedProblems(t *testing.T) {
	r := &Result{Status: Optimal, X: vecOf("0", "0"), Y: vecOf("1"), Value: zero()}
	for name, p := range map[string]*Problem{
		"ragged A":     {A: mat([]string{"1"}), B: vecOf("1"), C: vecOf("1", "1")},
		"long row":     {A: mat([]string{"1", "0", "0"}), B: vecOf("1"), C: vecOf("1", "1")},
		"short b":      {A: mat([]string{"1", "0"}), C: vecOf("1", "1")},
		"nil A entry":  {A: [][]*big.Rat{{one(), nil}}, B: vecOf("1"), C: vecOf("1", "1")},
		"nil b entry":  {A: mat([]string{"1", "0"}), B: []*big.Rat{nil}, C: vecOf("1", "1")},
		"nil c entry":  {A: mat([]string{"1", "0"}), B: vecOf("1"), C: []*big.Rat{one(), nil}},
		"no variables": {A: [][]*big.Rat{{}}, B: vecOf("1")},
	} {
		func() {
			defer func() {
				if e := recover(); e != nil {
					t.Errorf("%s: Check panics: %v", name, e)
				}
			}()
			if Check(p, r) == nil {
				t.Errorf("%s: accepted", name)
			}
		}()
	}
	p := &Problem{A: mat([]string{"1"}), B: vecOf("1"), C: vecOf("1")}
	if Check(p, nil) == nil || Check(nil, r) == nil {
		t.Error("nil problem or result accepted")
	}
}

// TestReduceFarkas: the simplex's Farkas vectors meet |supp y| <= rank A + 1 (CONVENTIONS changelog item 2) even
// when the tableau's duals do not: on these systems the phase-1 duals use every row.
func TestReduceFarkas(t *testing.T) {
	for _, p := range []*Problem{
		{A: mat([]string{"2"}, []string{"-2"}, []string{"-2"}), B: vecOf("1", "-2", "-1"), C: vecOf("0")},
		{A: mat([]string{"1"}, []string{"-1"}, []string{"1"}, []string{"-1"}), B: vecOf("-1", "0", "5", "3"), C: vecOf("0")},
		{A: mat([]string{"1", "1"}, []string{"2", "2"}, []string{"-1", "-1"}, []string{"-3", "-3"}), B: vecOf("1", "2", "-2", "-7"), C: vecOf("1", "0")},
	} {
		r, err := Solve(p, Options{})
		if err != nil || r.Status != Infeasible {
			t.Fatalf("want infeasible: %v %v", r, err)
		}
		if err := Check(p, r); err != nil {
			t.Errorf("%v", err)
		}
		// the reduction itself, from the all-rows Farkas vector it must shrink
		y := zeros(p.M())
		for i := range y {
			y[i] = one()
		}
		if Check(p, &Result{Status: Infeasible, Y: y}) == nil && len(y) > rank(p.A, p.N())+1 {
			t.Fatalf("the full-support vector should violate the bound")
		}
	}
	// reduceFarkas directly on a full-support certificate of the 4-row system
	p := &Problem{A: mat([]string{"1"}, []string{"-1"}, []string{"1"}, []string{"-1"}), B: vecOf("-1", "0", "5", "3"), C: vecOf("0")}
	y := reduceFarkas(arith{}, p, vecOf("9", "9", "1", "1"))
	if err := Check(p, &Result{Status: Infeasible, Y: y}); err != nil {
		t.Errorf("reduced y %v: %v", y, err)
	}
}
