package audit

import (
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina/lp"
)

// lpValid is the audit's own statement of what makes an LP certificate mathematically valid (spec/CONVENTIONS.md),
// written apart from lp.Check: shapes exact, no missing entry, and the three certificate conditions. The Farkas
// support bound |supp y| <= rank A + 1 of the changelog is a convention, not validity; lpSupportOK reports it.
func lpValid(p *lp.Problem, r *lp.Result) bool {
	m, n := len(p.A), len(p.C)
	ok := func(v []*big.Rat, want int) bool {
		if len(v) != want {
			return false
		}
		for _, x := range v {
			if x == nil {
				return false
			}
		}
		return true
	}
	dot := func(u, v []*big.Rat) *big.Rat {
		s := new(big.Rat)
		for i := range u {
			s.Add(s, new(big.Rat).Mul(u[i], v[i]))
		}
		return s
	}
	aty := func(y []*big.Rat) []*big.Rat {
		out := make([]*big.Rat, n)
		for j := range out {
			out[j] = new(big.Rat)
			for i := 0; i < m; i++ {
				out[j].Add(out[j], new(big.Rat).Mul(p.A[i][j], y[i]))
			}
		}
		return out
	}
	feasible := func(x []*big.Rat, rhs func(int) *big.Rat) bool {
		for i := 0; i < m; i++ {
			if dot(p.A[i], x).Cmp(rhs(i)) > 0 {
				return false
			}
		}
		return true
	}
	nonneg := func(y []*big.Rat) bool {
		for _, v := range y {
			if v.Sign() < 0 {
				return false
			}
		}
		return true
	}
	b := func(i int) *big.Rat { return p.B[i] }
	z := func(int) *big.Rat { return new(big.Rat) }
	switch r.Status {
	case lp.Optimal:
		if !ok(r.X, n) || !ok(r.Y, m) || r.Value == nil || !feasible(r.X, b) || !nonneg(r.Y) {
			return false
		}
		for j, v := range aty(r.Y) {
			if v.Cmp(p.C[j]) != 0 {
				return false
			}
		}
		return dot(p.B, r.Y).Cmp(r.Value) == 0 && dot(p.C, r.X).Cmp(r.Value) == 0
	case lp.Infeasible:
		if !ok(r.Y, m) || !nonneg(r.Y) {
			return false
		}
		for _, v := range aty(r.Y) {
			if v.Sign() != 0 {
				return false
			}
		}
		return dot(p.B, r.Y).Sign() < 0 && support(r.Y) <= rankOf(p.A, n)+1 // CONVENTIONS changelog item 2
	case lp.Unbounded:
		return ok(r.X, n) && ok(r.D, n) && feasible(r.X, b) && feasible(r.D, z) && dot(p.C, r.D).Sign() > 0
	}
	return false
}

func cloneResult(r *lp.Result) *lp.Result {
	return &lp.Result{Status: r.Status, X: cloneRats(r.X), Y: cloneRats(r.Y), D: cloneRats(r.D),
		Value: func() *big.Rat {
			if r.Value == nil {
				return nil
			}
			return new(big.Rat).Set(r.Value)
		}()}
}

type lpMutant struct {
	name string
	r    *lp.Result
}

// lpMutants corrupts a valid result in every dimension the certificate has.
func lpMutants(p *lp.Problem, r *lp.Result) []lpMutant {
	var out []lpMutant
	mk := func(name string, f func(c *lp.Result)) {
		c := cloneResult(r)
		f(c)
		out = append(out, lpMutant{name, c})
	}
	vecMuts := func(field string, get func(c *lp.Result) *[]*big.Rat) {
		if *get(r) == nil {
			return
		}
		n := len(*get(r))
		for i := 0; i < n; i++ {
			mk(fmt.Sprintf("%s[%d]+eps", field, i), func(c *lp.Result) { v := *get(c); v[i] = add(v[i], eps) })
			mk(fmt.Sprintf("%s[%d]-eps", field, i), func(c *lp.Result) { v := *get(c); v[i] = sub(v[i], eps) })
			mk(fmt.Sprintf("%s[%d] negated", field, i), func(c *lp.Result) { v := *get(c); v[i] = new(big.Rat).Neg(v[i]) })
			mk(fmt.Sprintf("%s[%d]=0", field, i), func(c *lp.Result) { v := *get(c); v[i] = new(big.Rat) })
			mk(fmt.Sprintf("%s[%d] nil", field, i), func(c *lp.Result) { v := *get(c); v[i] = nil })
		}
		if n > 1 {
			mk(field+" rotated (support moved one row)", func(c *lp.Result) {
				v := *get(c)
				*get(c) = append(v[1:], v[0])
			})
		}
		mk(field+" one entry short", func(c *lp.Result) { v := *get(c); *get(c) = v[:n-1] })
		mk(field+" one extra 0 entry", func(c *lp.Result) { *get(c) = append(*get(c), new(big.Rat)) })
		mk(field+" one extra 1 entry", func(c *lp.Result) { *get(c) = append(*get(c), big.NewRat(1, 1)) })
		mk(field+" nil", func(c *lp.Result) { *get(c) = nil })
		mk(field+" doubled", func(c *lp.Result) {
			for _, x := range *get(c) {
				x.Add(x, x)
			}
		})
	}
	vecMuts("x", func(c *lp.Result) *[]*big.Rat { return &c.X })
	vecMuts("y", func(c *lp.Result) *[]*big.Rat { return &c.Y })
	vecMuts("d", func(c *lp.Result) *[]*big.Rat { return &c.D })
	if r.Value != nil {
		mk("value+eps", func(c *lp.Result) { c.Value = add(c.Value, eps) })
		mk("value-eps", func(c *lp.Result) { c.Value = sub(c.Value, eps) })
		mk("value nil", func(c *lp.Result) { c.Value = nil })
	}
	// x pushed out of each row by eps along a column that row uses
	if r.X != nil {
		for i, row := range p.A {
			for j, a := range row {
				if a.Sign() == 0 {
					continue
				}
				i, j, a := i, j, a
				mk(fmt.Sprintf("x pushed eps beyond row %d via x[%d]", i, j), func(c *lp.Result) {
					s := new(big.Rat)
					for k := range row {
						s.Add(s, new(big.Rat).Mul(row[k], c.X[k]))
					}
					slack := sub(p.B[i], s)
					c.X[j] = add(c.X[j], new(big.Rat).Quo(add(slack, eps), a))
				})
				break
			}
		}
	}
	for _, st := range []lp.Status{lp.Optimal, lp.Infeasible, lp.Unbounded, "bogus"} {
		if st != r.Status {
			mk("status relabelled "+string(st), func(c *lp.Result) { c.Status = st })
		}
	}
	switch r.Status {
	case lp.Infeasible:
		mk("Farkas y = 0 (b^T y = 0)", func(c *lp.Result) {
			for i := range c.Y {
				c.Y[i] = new(big.Rat)
			}
		})
	case lp.Unbounded:
		mk("ray d = 0 (c^T d = 0)", func(c *lp.Result) {
			for i := range c.D {
				c.D[i] = new(big.Rat)
			}
		})
	}
	return out
}

func lpOutcomeJSON(r *lp.Result) map[string]any {
	f := func(v []*big.Rat) []string {
		if v == nil {
			return nil
		}
		s := make([]string, len(v))
		for i, x := range v {
			s[i] = x.RatString()
		}
		return s
	}
	o := map[string]any{"status": string(r.Status)}
	if r.X != nil {
		o["x"] = f(r.X)
	}
	if r.Y != nil {
		o["y"] = f(r.Y)
	}
	if r.D != nil {
		o["d"] = f(r.D)
	}
	if r.Value != nil {
		o["value"] = r.Value.RatString()
	}
	return o
}

func hasNil(r *lp.Result) bool {
	for _, v := range [][]*big.Rat{r.X, r.Y, r.D} {
		for _, x := range v {
			if x == nil {
				return true
			}
		}
	}
	return false
}

// TestLPCertificateMutationsOnVectors: every corruption of a certificate produced by either backend on every shared
// LP vector is rejected by lp.Check exactly when it is invalid (lpValid), and the Python checker agrees.
// Disagreements of the Python checker are logged (and summarised), not failed: it is the spec's tool, not lp's.
func TestLPCertificateMutationsOnVectors(t *testing.T) {
	py := pyChecker() != "" && os.Getenv("AUDIT_NO_PY") == ""
	total, rejected, pyDis := 0, 0, map[string]int{}
	for _, f := range vectorFiles(t, "lp-") {
		data, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		p, _, err := lp.ParseProblem(data)
		if err != nil {
			t.Fatal(err)
		}
		name := strings.TrimSuffix(filepath.Base(f), ".json")
		for _, be := range []lp.Backend{lp.Simplex, lp.Certificates} {
			r, err := lp.Solve(p, lp.Options{Backend: be})
			if err != nil {
				t.Fatalf("%s/%s: %v", name, be, err)
			}
			if err := lp.Check(p, r); err != nil || !lpValid(p, r) {
				t.Fatalf("%s/%s: the solver's own certificate: check %v valid %v", name, be, err, lpValid(p, r))
			}
			for k, mu := range lpMutants(p, r) {
				total++
				valid := lpValid(p, mu.r)
				goErr := lp.Check(p, mu.r)
				if goErr != nil {
					rejected++
				}
				if (goErr == nil) != valid {
					t.Errorf("%s/%s: %s: lp.Check err=%v but the certificate is valid=%v", name, be, mu.name, goErr, valid)
				}
				// the Python cross-check on a sample (every mutant of the simplex backend, nil-free)
				if py && be == lp.Simplex && !hasNil(mu.r) && k%3 == 0 {
					pv := pyVerdict(t, readJSONMap(t, f), lpOutcomeJSON(mu.r))
					want := map[bool]string{true: "accept", false: "reject"}[valid]
					if pv != want {
						key := fmt.Sprintf("%s (python %s, valid=%v)", genericName(mu.name), pv, valid)
						pyDis[key]++
						t.Logf("PYTHON DISAGREES %s/%s: %s: python %s, valid=%v", name, be, mu.name, pv, valid)
					}
				}
			}
		}
	}
	t.Logf("%d LP certificate mutants, %d rejected by lp.Check (the rest valid by lpValid)", total, rejected)
	for k, v := range pyDis {
		t.Logf("python disagreement class %-60s x%d", k, v)
	}
}

func genericName(s string) string {
	var b strings.Builder
	for _, r := range s {
		if r >= '0' && r <= '9' {
			b.WriteRune('#')
		} else {
			b.WriteRune(r)
		}
	}
	return b.String()
}

func prob(A [][]string, b, c []string) *lp.Problem {
	p := &lp.Problem{B: rats(b...), C: rats(c...)}
	for _, row := range A {
		p.A = append(p.A, rats(row...))
	}
	return p
}

// TestLPCheckIsolatedDefects: hand-built certificates each breaking exactly ONE condition of lp.Check, so that a
// checker missing that one condition is caught (these are what kill the source mutants of lp/check.go).
func TestLPCheckIsolatedDefects(t *testing.T) {
	e := eps.RatString()
	onePlusE := add(big.NewRat(1, 1), eps).RatString()
	// P1: max x1 s.t. x1 <= 1, x2 <= 1, -x2 <= 0, -x1 <= 5, x2 <= 1 (duplicate). Optimum x=(1,0), y=(1,0,0,0,0).
	p1 := prob([][]string{{"1", "0"}, {"0", "1"}, {"0", "-1"}, {"-1", "0"}, {"0", "1"}}, []string{"1", "1", "0", "5", "1"}, []string{"1", "0"})
	// P2: x <= -1, -x <= 0, 0x <= 1, 0x <= 0: infeasible, y=(1,1,0,0).
	p2 := prob([][]string{{"1"}, {"-1"}, {"0"}, {"0"}}, []string{"-1", "0", "1", "0"}, []string{"0"})
	// P3: max x1 s.t. -x1 <= 0, x2 <= 1: unbounded, x=(0,0), d=(1,0).
	p3 := prob([][]string{{"-1", "0"}, {"0", "1"}}, []string{"0", "1"}, []string{"1", "0"})
	opt := func(x, y []string, v string) *lp.Result {
		return &lp.Result{Status: lp.Optimal, X: rats(x...), Y: rats(y...), Value: ratS(v)}
	}
	inf := func(y ...string) *lp.Result { return &lp.Result{Status: lp.Infeasible, Y: rats(y...)} }
	unb := func(x, d []string) *lp.Result { return &lp.Result{Status: lp.Unbounded, X: rats(x...), D: rats(d...)} }
	good := []struct {
		name string
		p    *lp.Problem
		r    *lp.Result
	}{
		{"P1 optimum", p1, opt([]string{"1", "0"}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"P1 optimum, other optimal x", p1, opt([]string{"1", "1"}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"P2 Farkas", p2, inf("1", "1", "0", "0")},
		{"P2 Farkas scaled", p2, inf("2", "2", "0", "0")},
		{"P3 ray", p3, unb([]string{"0", "0"}, []string{"1", "0"})},
		{"P3 ray, tight point", p3, unb([]string{"5", "1"}, []string{"1", "-3"})},
	}
	for _, g := range good {
		if err := lp.Check(g.p, g.r); err != nil {
			t.Errorf("valid %s rejected: %v", g.name, err)
		}
	}
	bad := []struct {
		name string
		p    *lp.Problem
		r    *lp.Result
	}{
		{"optimal: x violates row 1 by eps only", p1, opt([]string{"1", onePlusE}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"optimal: x violates the last row only", p1, opt([]string{"1", onePlusE}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"optimal: y has one negative entry only", p1, opt([]string{"1", "0"}, []string{"1", "1", "0", "0", "-1"}, "1")},
		{"optimal: y last entry -eps only (A^T y, b^T y kept)", p1, opt([]string{"1", "0"}, []string{"1", "0", "0", "0", "-" + e}, "1")},
		{"optimal: A^T y != c only (second column)", p1, opt([]string{"1", "0"}, []string{"1", "0", "1", "0", "0"}, "1")},
		{"optimal: A^T y != c only (first column)", p1, opt([]string{"1", "0"}, []string{"2", "0", "0", "1", "0"}, "1")},
		{"optimal: b^T y != value only", p1, opt([]string{"1", "0"}, []string{"1", "1", "1", "0", "0"}, "1")},
		{"optimal: c^T x != value only", p1, opt([]string{"0", "0"}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"optimal: value != both", p1, opt([]string{"1", "0"}, []string{"1", "0", "0", "0", "0"}, "2")},
		{"optimal: y short", p1, opt([]string{"1", "0"}, []string{"1", "0", "0", "0"}, "1")},
		{"optimal: x long", p1, opt([]string{"1", "0", "0"}, []string{"1", "0", "0", "0", "0"}, "1")},
		{"optimal: no value", p1, &lp.Result{Status: lp.Optimal, X: rats("1", "0"), Y: rats("1", "0", "0", "0", "0")}},
		{"infeasible: y negative only (zero row)", p2, inf("1", "1", "0", "-1")},
		{"infeasible: y negative on the 0x<=1 row (b^T y more negative)", p2, inf("1", "1", "-1", "0")},
		{"infeasible: A^T y != 0 only", p2, inf("1", "2", "0", "0")},
		{"infeasible: b^T y = 0", p2, inf("0", "0", "0", "1")},
		{"infeasible: b^T y > 0", p2, inf("0", "0", "1", "0")},
		{"infeasible: y short", p2, inf("1", "1", "0")},
		{"infeasible: y long", p2, inf("1", "1", "0", "0", "0")},
		{"infeasible: support 3 > rank A + 1 = 2 only (zero row used)", p2, inf("2", "2", "0", "7")},
		{"infeasible claimed for a feasible LP", p1, inf("0", "0", "0", "0", "0")},
		{"unbounded: x violates the last row only", p3, unb([]string{"0", onePlusE}, []string{"1", "0"})},
		{"unbounded: x violates the first row only", p3, unb([]string{"-" + e, "0"}, []string{"1", "0"})},
		{"unbounded: A d <= 0 fails at the last row only", p3, unb([]string{"0", "0"}, []string{"1", e})},
		{"unbounded: A d <= 0 fails at the first row only", p3, unb([]string{"0", "0"}, []string{"-" + e, "0"})},
		{"unbounded: c^T d = 0", p3, unb([]string{"0", "0"}, []string{"0", "-1"})},
		{"unbounded: d short", p3, unb([]string{"0", "0"}, []string{"1"})},
		{"unbounded: x short", p3, unb([]string{"0"}, []string{"1", "0"})},
		{"unknown status", p1, &lp.Result{Status: "maybe"}},
	}
	// P4: 0x <= 0, x <= -1, -x <= 0: the only defect is y[0] < 0 (the first entry)
	p4 := prob([][]string{{"0"}, {"1"}, {"-1"}}, []string{"0", "-1", "0"}, []string{"0"})
	bad = append(bad, struct {
		name string
		p    *lp.Problem
		r    *lp.Result
	}{"infeasible: y[0] negative only", p4, inf("-1", "1", "1")})
	// P5: same rows, an objective: optimal certificate whose only defect is y[0] < 0 (zero row, b = 0)
	p5 := prob([][]string{{"0"}, {"1"}, {"-1"}}, []string{"0", "1", "0"}, []string{"1"})
	bad = append(bad, struct {
		name string
		p    *lp.Problem
		r    *lp.Result
	}{"optimal: y[0] negative only", p5, opt([]string{"1"}, []string{"-1", "1", "0"}, "1")})
	for _, b := range bad {
		if err := lp.Check(b.p, b.r); err == nil {
			t.Errorf("invalid certificate accepted: %s", b.name)
		}
	}
}

// TestLPFarkasSupportBound (was audit finding 3, fixed): the changelog (item 2) makes |supp y| <= rank A + 1 part
// of the infeasibility certificate, and check_certificates.py enforces it. A y of support 4 > rank 1 + 1 that is
// otherwise a valid Farkas vector must be rejected by lp.Check (and by the Python checker when present).
func TestLPFarkasSupportBound(t *testing.T) {
	p := prob([][]string{{"1"}, {"-1"}, {"1"}, {"-1"}}, []string{"-1", "0", "5", "3"}, []string{"0"})
	r := &lp.Result{Status: lp.Infeasible, Y: rats("9", "9", "1", "1")}
	if lpValid(p, r) {
		t.Fatal("support 4 > rank A + 1 = 2 must be invalid")
	}
	inst := map[string]any{"kind": "lp", "n": 1, "m": 4, "A": [][]string{{"1"}, {"-1"}, {"1"}, {"-1"}},
		"b": []string{"-1", "0", "5", "3"}, "c": []string{"0"}}
	if pv := pyVerdict(t, inst, lpOutcomeJSON(r)); pv != "" && pv != "reject" {
		t.Errorf("python checker: %s", pv)
	}
	if err := lp.Check(p, r); err == nil {
		t.Errorf("lp.Check accepts a Farkas y with |supp y| = 4 > rank A + 1 = 2 (CONVENTIONS changelog item 2)")
	}
	r.Y = rats("1", "1", "0", "0")
	if err := lp.Check(p, r); err != nil {
		t.Errorf("support 2 rejected: %v", err)
	}
}

// TestLPCheckDoesNotValidateTheProblem (was audit finding 4, fixed): lp.Check validates p's shape and returns an
// error, never a panic, on a ragged or incomplete problem.
func TestLPCheckDoesNotValidateTheProblem(t *testing.T) {
	r := &lp.Result{Status: lp.Optimal, X: rats("0", "0"), Y: rats("1"), Value: ratS("0")}
	for name, p := range map[string]*lp.Problem{
		"ragged A":     {A: [][]*big.Rat{rats("1")}, B: rats("1"), C: rats("1", "1")},
		"short b":      {A: [][]*big.Rat{rats("1", "0")}, B: nil, C: rats("1", "1")},
		"nil entry":    {A: [][]*big.Rat{{ratS("1"), nil}}, B: rats("1"), C: rats("1", "1")},
		"no variables": {A: [][]*big.Rat{{}}, B: rats("1"), C: nil},
	} {
		func() {
			defer func() {
				if e := recover(); e != nil {
					t.Errorf("%s: lp.Check panics instead of rejecting: %v", name, e)
				}
			}()
			if err := lp.Check(p, r); err == nil {
				t.Errorf("%s: lp.Check accepted a certificate for a malformed problem", name)
			}
		}()
	}
}
