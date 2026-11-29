package audit

import (
	"errors"
	"fmt"
	"math/big"
	"math/rand"
	"sort"
	"testing"
	"time"

	"github.com/Bombatomica64/macchina/lp"
)

// lpCase is a generated LP with the family that produced it.
type lpCase struct {
	family string
	p      *lp.Problem
}

func randInt(rng *rand.Rand, k int64) *big.Rat { return big.NewRat(rng.Int63n(2*k+1)-k, 1) }

func randMat(rng *rand.Rand, m, n int, k int64) [][]*big.Rat {
	a := make([][]*big.Rat, m)
	for i := range a {
		a[i] = make([]*big.Rat, n)
		for j := range a[i] {
			a[i][j] = randInt(rng, k)
		}
	}
	return a
}

func randVec(rng *rand.Rand, n int, k int64) []*big.Rat {
	v := make([]*big.Rat, n)
	for i := range v {
		v[i] = randInt(rng, k)
	}
	return v
}

func mulRow(row []*big.Rat, f *big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(row))
	for i, x := range row {
		out[i] = new(big.Rat).Mul(x, f)
	}
	return out
}

func dotR(u, v []*big.Rat) *big.Rat {
	s := new(big.Rat)
	for i := range u {
		s.Add(s, new(big.Rat).Mul(u[i], v[i]))
	}
	return s
}

// box appends -B <= x_j <= B rows so the LP is bounded.
func box(a [][]*big.Rat, b []*big.Rat, n int, B int64) ([][]*big.Rat, []*big.Rat) {
	for j := 0; j < n; j++ {
		e := make([]*big.Rat, n)
		f := make([]*big.Rat, n)
		for k := range e {
			e[k], f[k] = new(big.Rat), new(big.Rat)
		}
		e[j].SetInt64(1)
		f[j].SetInt64(-1)
		a = append(a, e, f)
		b = append(b, big.NewRat(B, 1), big.NewRat(B, 1))
	}
	return a, b
}

// genLP draws one instance of the named family; tiny keeps n <= 3, m <= 6 (refsolve's exponential range).
func genLP(rng *rand.Rand, family string, tiny bool) *lp.Problem {
	n := 1 + rng.Intn(3)
	if !tiny && heavy() {
		n = 1 + rng.Intn(4)
	}
	m := 1 + rng.Intn(4)
	maxM, maxBoxed := 5, 6
	if !tiny && heavy() {
		maxM, maxBoxed = 9, 12
	}
	var a [][]*big.Rat
	var b, c []*big.Rat
	switch family {
	case "dense":
		a, b, c = randMat(rng, m, n, 5), randVec(rng, m, 5), randVec(rng, n, 5)
	case "degenerate": // many rows tight at one integer point x0
		x0 := randVec(rng, n, 3)
		m = 2 + rng.Intn(maxM-1)
		a = randMat(rng, m, n, 4)
		for i := range a {
			b = append(b, dotR(a[i], x0))
		}
		c = randVec(rng, n, 4)
		if rng.Intn(3) == 0 { // c in the cone of tight rows: degenerate optimum at x0
			c = make([]*big.Rat, n)
			for j := range c {
				c[j] = new(big.Rat)
			}
			for i := range a {
				if rng.Intn(2) == 0 {
					for j := range c {
						c[j].Add(c[j], a[i][j])
					}
				}
			}
		}
	case "rankdef": // dependent columns (x_last = sum of others' columns) and dependent rows
		if n < 2 {
			n = 2
		}
		a = randMat(rng, m, n, 4)
		for i := range a {
			a[i][n-1] = new(big.Rat).Add(a[i][0], a[i][1%(n-1)])
		}
		if len(a) >= 2 && len(a) < maxM {
			r := make([]*big.Rat, n)
			for j := range r {
				r[j] = new(big.Rat).Add(a[0][j], a[1][j])
			}
			a = append(a, r)
		}
		b = randVec(rng, len(a), 5)
		c = randVec(rng, n, 3)
		if rng.Intn(2) == 0 { // c consistent with the column dependency: bounded along the null direction
			c[n-1] = new(big.Rat).Add(c[0], c[1%(n-1)])
		}
	case "redundant": // duplicated and scaled rows
		a, b, c = randMat(rng, m, n, 4), randVec(rng, m, 5), randVec(rng, n, 4)
		for len(a) < maxM && rng.Intn(3) != 0 {
			i := rng.Intn(len(a))
			f := big.NewRat(int64(1+rng.Intn(3)), int64(1+rng.Intn(2)))
			a = append(a, mulRow(a[i], f))
			nb := new(big.Rat).Mul(b[i], f)
			if rng.Intn(2) == 0 {
				nb.Add(nb, big.NewRat(int64(rng.Intn(3)), 1)) // looser copy
			}
			b = append(b, nb)
		}
	case "infeasible": // a strip whose two sides cross, plus random rows
		row := randVec(rng, n, 3)
		if dotR(row, row).Sign() == 0 {
			row[0] = big.NewRat(1, 1)
		}
		lo := randInt(rng, 4)
		a = [][]*big.Rat{row, mulRow(row, big.NewRat(-1, 1))}
		b = []*big.Rat{lo, new(big.Rat).Neg(new(big.Rat).Add(lo, big.NewRat(int64(1+rng.Intn(2)), 1)))}
		for len(a) < maxM && rng.Intn(2) == 0 {
			a = append(a, randVec(rng, n, 4))
			b = append(b, randInt(rng, 5))
		}
		c = randVec(rng, n, 3)
	case "unbounded": // few rows, random objective
		m = rng.Intn(2) + 1
		a, b, c = randMat(rng, m, n, 3), randVec(rng, m, 5), randVec(rng, n, 4)
		if dotR(c, c).Sign() == 0 {
			c[0] = big.NewRat(1, 1)
		}
	case "huge", "tiny": // row and column scalings by 2^200 or 2^-200 of a boxed dense LP
		a, b, c = randMat(rng, m, n, 5), randVec(rng, m, 5), randVec(rng, n, 5)
		if len(a)+2*n <= maxBoxed {
			a, b = box(a, b, n, int64(1+rng.Intn(5)))
		}
		f := pow2(200)
		if family == "tiny" {
			f.Inv(f)
		}
		for i := range a {
			if rng.Intn(2) == 0 {
				a[i], b[i] = mulRow(a[i], f), new(big.Rat).Mul(b[i], f)
			}
		}
		for j := 0; j < n; j++ {
			if rng.Intn(2) == 0 {
				for i := range a {
					a[i][j] = new(big.Rat).Mul(a[i][j], f)
				}
			}
		}
		if rng.Intn(2) == 0 {
			c = mulRow(c, f)
		}
	case "zerorow":
		a, b, c = randMat(rng, m, n, 4), randVec(rng, m, 4), randVec(rng, n, 4)
		z := make([]*big.Rat, n)
		for j := range z {
			z[j] = new(big.Rat)
		}
		a = append(a, z)
		b = append(b, randInt(rng, 2)) // negative b: infeasible
		if rng.Intn(2) == 0 {
			for i := range c {
				c[i] = new(big.Rat)
			}
		}
	default:
		panic(family)
	}
	if !tiny && family != "unbounded" && family != "infeasible" && family != "huge" && family != "tiny" && rng.Intn(2) == 0 && len(a)+2*n <= maxBoxed {
		a, b = box(a, b, n, int64(1+rng.Intn(6)))
	}
	if tiny && len(a) > 6 {
		a, b = a[:6], b[:6]
	}
	return &lp.Problem{Name: family, A: a, B: b, C: c}
}

// genBits draws a 2x4 boxed LP whose entries have exactly about k bits (fixed dimension, growing bit length).
func genBits(rng *rand.Rand, k int) *lp.Problem {
	r := func() *big.Rat {
		x := new(big.Int).Rand(rng, new(big.Int).Lsh(big.NewInt(1), uint(k)))
		if rng.Intn(2) == 0 {
			x.Neg(x)
		}
		d := new(big.Int).Rand(rng, new(big.Int).Lsh(big.NewInt(1), uint(k)))
		d.Add(d, big.NewInt(1))
		return new(big.Rat).SetFrac(x, d)
	}
	n, m := 2, 4
	a := make([][]*big.Rat, m)
	b := make([]*big.Rat, m)
	for i := range a {
		a[i] = []*big.Rat{r(), r()}
		b[i] = r()
	}
	a, b = box(a, b, n, 7)
	return &lp.Problem{Name: fmt.Sprintf("bits-%d", k), A: a, B: b, C: []*big.Rat{r(), r()}}
}

func lpInstJSON(p *lp.Problem) map[string]any {
	A := make([][]string, len(p.A))
	for i, row := range p.A {
		A[i] = ratStrs(row)
	}
	return map[string]any{"kind": "lp", "name": p.Name, "n": len(p.C), "m": len(p.A), "A": A, "b": ratStrs(p.B), "c": ratStrs(p.C)}
}

func lpOutJSON(r *lp.Result) map[string]any {
	out := map[string]any{"status": string(r.Status)}
	switch r.Status {
	case lp.Optimal:
		out["x"], out["y"], out["value"] = ratStrs(r.X), ratStrs(r.Y), r.Value.RatString()
	case lp.Infeasible:
		out["y"] = ratStrs(r.Y)
	case lp.Unbounded:
		out["x"], out["d"] = ratStrs(r.X), ratStrs(r.D)
	}
	return out
}

func support(v []*big.Rat) int {
	k := 0
	for _, x := range v {
		if x.Sign() != 0 {
			k++
		}
	}
	return k
}

// strictlyComplementary reports s + y > 0 componentwise for s = b - A x.
func strictlyComplementary(p *lp.Problem, r *lp.Result) bool {
	for i := range p.A {
		s := new(big.Rat).Sub(p.B[i], dotR(p.A[i], r.X))
		if s.Sign() == 0 && r.Y[i].Sign() == 0 {
			return false
		}
	}
	return true
}

// lpTally counts what was actually run, per family.
type lpTally struct {
	cases, simplex, certs, goChecked, pyChecked, refCompared, supportChecked, scChecked int
	knownSupport                                                                        int
	simplexTime, certTime                                                               time.Duration
}

func TestLPDifferential(t *testing.T) {
	families := []string{"dense", "degenerate", "rankdef", "redundant", "infeasible", "unbounded", "huge", "tiny", "zerorow"}
	rng := rand.New(rand.NewSource(20261128))
	per := scale(6, 150)
	tiny := scale(5, 60)
	var cases []lpCase
	for _, f := range families {
		for i := 0; i < per; i++ {
			cases = append(cases, lpCase{f, genLP(rng, f, false)})
		}
		for i := 0; i < tiny; i++ {
			cases = append(cases, lpCase{f + "/tiny", genLP(rng, f, true)})
		}
	}
	bits := []int{8, 32}
	if heavy() {
		bits = append(bits, 128, 512) // the Certificates backend takes about a minute per 512-bit 8x2 LP
	}
	for _, k := range bits {
		for i := 0; i < scale(2, 20); i++ {
			cases = append(cases, lpCase{fmt.Sprintf("bits-%d", k), genBits(rng, k)})
		}
	}
	tally := map[string]*lpTally{}
	var jobs []pyJob
	type refWant struct {
		family string
		status lp.Status
		value  *big.Rat
		idx    int
	}
	refs := map[string]refWant{}
	for idx, cs := range cases {
		tl := tally[cs.family]
		if tl == nil {
			tl = &lpTally{}
			tally[cs.family] = tl
		}
		tl.cases++
		t0 := time.Now()
		rs, err := lp.Solve(cs.p, lp.Options{Backend: lp.Simplex})
		if err != nil {
			t.Errorf("case %d (%s): simplex: %v", idx, cs.family, err)
			continue
		}
		tl.simplex++
		tSimplex := time.Since(t0)
		t0 = time.Now()
		rc, err := lp.Solve(cs.p, lp.Options{Backend: lp.Certificates})
		if err != nil {
			t.Errorf("case %d (%s): certificates: %v", idx, cs.family, err)
			continue
		}
		tl.certs++
		if d := time.Since(t0); d > 2*time.Second {
			t.Logf("SLOW case %d (%s, m=%d n=%d): simplex %v, certificates %v", idx, cs.family, len(cs.p.A), len(cs.p.C), tSimplex, d)
		}
		tl.simplexTime += tSimplex
		tl.certTime += time.Since(t0)
		for _, r := range []*lp.Result{rs, rc} {
			if err := lp.Check(cs.p, r); err != nil {
				t.Errorf("case %d (%s): %s certificate rejected by lp.Check: %v", idx, cs.family, r.Backend, err)
			}
			tl.goChecked++
			jobs = append(jobs, pyJob{"id": fmt.Sprintf("chk-%d-%s", idx, r.Backend), "op": "check", "inst": lpInstJSON(cs.p), "out": lpOutJSON(r)})
		}
		if rs.Status != rc.Status {
			t.Errorf("case %d (%s): status simplex=%s certificates=%s\n%v", idx, cs.family, rs.Status, rc.Status, lpInstJSON(cs.p))
		} else if rs.Status == lp.Optimal && rs.Value.Cmp(rc.Value) != 0 {
			t.Errorf("case %d (%s): optimal values differ: %s vs %s", idx, cs.family, rs.Value.RatString(), rc.Value.RatString())
		}
		if rc.Status == lp.Infeasible {
			tl.supportChecked++
			if s, r := support(rc.Y), rankOf(cs.p.A, len(cs.p.C)); s > r+1 {
				t.Errorf("case %d (%s): certificates Farkas support %d > rank %d + 1", idx, cs.family, s, r)
			}
		}
		if rc.Status == lp.Optimal {
			tl.scChecked++
			if !strictlyComplementary(cs.p, rc) {
				t.Errorf("case %d (%s): certificates optimal pair is not strictly complementary", idx, cs.family)
			}
		}
		if len(cs.p.C) <= 3 && len(cs.p.A) <= 6 && len(cs.p.A) >= 1 && (len(cs.family) > 5 && cs.family[len(cs.family)-5:] == "/tiny") {
			id := fmt.Sprintf("ref-%d", idx)
			A := make([][]string, len(cs.p.A))
			for i, row := range cs.p.A {
				A[i] = ratStrs(row)
			}
			jobs = append(jobs, pyJob{"id": id, "op": "lp_solve", "A": A, "b": ratStrs(cs.p.B), "c": ratStrs(cs.p.C)})
			refs[id] = refWant{cs.family, rs.Status, rs.Value, idx}
		}
	}
	res := runPy(t, jobs)
	if res != nil {
		for _, j := range jobs {
			id := j["id"].(string)
			r := res[id]
			if j["op"] == "check" {
				fam := cases[idxOf(id)].family
				tally[fam].pyChecked++
				if !r.OK && knownSimplexSupport(id, r) {
					tally[fam].knownSupport++ // TestAuditFindingSimplexFarkasSupport
				} else if !r.OK {
					t.Errorf("%s (%s): Python checker rejects: %v %s", id, fam, r.Errors, r.Exception)
				}
				continue
			}
			w := refs[id]
			tally[w.family].refCompared++
			if !r.OK {
				t.Errorf("%s (%s): refsolve failed: %s", id, w.family, r.Exception)
				continue
			}
			if r.Status != string(w.status) {
				t.Errorf("%s (%s): refsolve status %s, Go %s", id, w.family, r.Status, w.status)
			} else if w.status == lp.Optimal && r.Value != w.value.RatString() {
				t.Errorf("%s (%s): refsolve value %s, Go %s", id, w.family, r.Value, w.value.RatString())
			}
		}
	}
	keys := make([]string, 0, len(tally))
	for k := range tally {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		v := tally[k]
		t.Logf("LP %-22s cases=%d simplex=%d certificates=%d goCheck=%d pyCheck=%d refsolve=%d farkasSupport=%d strictCompl=%d simplexSupportFinding=%d time simplex=%v certificates=%v",
			k, v.cases, v.simplex, v.certs, v.goChecked, v.pyChecked, v.refCompared, v.supportChecked, v.scChecked, v.knownSupport, v.simplexTime.Round(time.Millisecond), v.certTime.Round(time.Millisecond))
	}
}

func idxOf(id string) int {
	var i int
	var rest string
	fmt.Sscanf(id, "chk-%d-%s", &i, &rest)
	return i
}

// TestLPUnsupportedInputs: malformed inputs are refused, never coerced.
func TestLPUnsupportedInputs(t *testing.T) {
	for _, s := range []string{`{"kind":"lp","n":1,"m":1,"A":[["1.5"]],"b":["1"],"c":["1"]}`,
		`{"kind":"lp","n":1,"m":1,"A":[["2/4"]],"b":["1"],"c":["1"]}`,
		`{"kind":"lp","n":1,"m":1,"A":[["1"]],"b":["1/-2"],"c":["1"]}`,
		`{"kind":"lp","n":2,"m":1,"A":[["1"]],"b":["1"],"c":["1"]}`,
		`{"kind":"lp","n":0,"m":0,"A":[],"b":[],"c":[]}`} {
		if _, _, err := lp.ParseProblem([]byte(s)); err == nil || !errors.Is(err, lp.ErrUnsupported) {
			t.Errorf("%s: want ErrUnsupported, got %v", s, err)
		}
	}
}

// knownSimplexSupport: the Python checker's only complaint is the Farkas support bound on a Simplex certificate.
func knownSimplexSupport(id string, r pyResult) bool {
	return len(r.Errors) == 1 && r.Errors[0] == "|supp y| > rank A + 1" && len(id) > 14 && id[len(id)-13:] == "simplex-bland"
}
