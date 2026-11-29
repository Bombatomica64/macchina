// Package audit holds the independent audit's differential tests for lp and game: random instances solved by
// every backend and method, compared exactly with each other, with an independent brute force written here,
// and with the Python reference tools of the shared spec (refsolve.py, check_certificates.py) when present.
package audit

import (
	"bufio"
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"

	"github.com/Bombatomica64/macchina/internal/longtest"
)

// heavy reports whether the large sweeps are requested (AUDIT_HEAVY=1, or the long suite: MACCHINA_LONG=1).
func heavy() bool { return os.Getenv("AUDIT_HEAVY") == "1" || longtest.Enabled() }

// scale returns light in a normal run and heavyN under AUDIT_HEAVY=1.
func scale(light, heavyN int) int {
	if heavy() {
		return heavyN
	}
	return light
}

// toolsDir is the spec's Python tools directory (AUDIT_SPEC_TOOLS, default ~/scratch/splp/spec/tools); "" when
// absent, in which case the Python comparisons are skipped.
func toolsDir() string {
	d := os.Getenv("AUDIT_SPEC_TOOLS")
	if d == "" {
		home, _ := os.UserHomeDir()
		d = filepath.Join(home, "scratch", "splp", "spec", "tools")
	}
	if _, err := os.Stat(filepath.Join(d, "refsolve.py")); err != nil {
		return ""
	}
	return d
}

// pyJob is one request to audit/py/driver.py.
type pyJob map[string]any

// pyResult is one reply of the driver.
type pyResult struct {
	ID        string   `json:"id"`
	OK        bool     `json:"ok"`
	Errors    []string `json:"errors"`
	Exception string   `json:"exception"`
	Status    string   `json:"status"`
	Value     string   `json:"value"`
	Support   int      `json:"support"`
	Rank      int      `json:"rank"`
	Values    []string `json:"values"`
	Finite    []bool   `json:"finite"`
	X         []string `json:"x"`
}

// runPy sends a batch of jobs (each with a unique "id") to one Python process and returns the replies by id.
func runPy(t *testing.T, jobs []pyJob) map[string]pyResult {
	t.Helper()
	dir := toolsDir()
	if dir == "" || len(jobs) == 0 {
		return nil
	}
	tmp := t.TempDir()
	in, out := filepath.Join(tmp, "jobs.jsonl"), filepath.Join(tmp, "results.jsonl")
	f, err := os.Create(in)
	if err != nil {
		t.Fatal(err)
	}
	enc := json.NewEncoder(f)
	for _, j := range jobs {
		if err := enc.Encode(j); err != nil {
			t.Fatal(err)
		}
	}
	f.Close()
	_, self, _, _ := runtime.Caller(0)
	driver := filepath.Join(filepath.Dir(self), "py", "driver.py")
	cmd := exec.Command("python3", "-I", driver, dir, in, out)
	if b, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("python driver: %v\n%s", err, b)
	}
	g, err := os.Open(out)
	if err != nil {
		t.Fatal(err)
	}
	defer g.Close()
	res := map[string]pyResult{}
	sc := bufio.NewScanner(g)
	sc.Buffer(make([]byte, 1<<20), 1<<26)
	for sc.Scan() {
		var r pyResult
		if err := json.Unmarshal(sc.Bytes(), &r); err != nil {
			t.Fatal(err)
		}
		res[r.ID] = r
	}
	if len(res) != len(jobs) {
		t.Fatalf("python driver answered %d of %d jobs", len(res), len(jobs))
	}
	return res
}

func rat(n, d int64) *big.Rat { return big.NewRat(n, d) }

func ratStrs(v []*big.Rat) []string {
	out := make([]string, len(v))
	for i, x := range v {
		out[i] = x.RatString()
	}
	return out
}

func pow2(k uint) *big.Rat { return new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), k)) }

// rankOf is the rank of a rational matrix by Gaussian elimination (independent of lp's linear algebra).
func rankOf(m [][]*big.Rat, cols int) int {
	a := make([][]*big.Rat, len(m))
	for i, row := range m {
		a[i] = make([]*big.Rat, cols)
		for j := range row {
			a[i][j] = new(big.Rat).Set(row[j])
		}
	}
	r := 0
	for c := 0; c < cols && r < len(a); c++ {
		p := -1
		for i := r; i < len(a); i++ {
			if a[i][c].Sign() != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			continue
		}
		a[r], a[p] = a[p], a[r]
		for i := r + 1; i < len(a); i++ {
			if a[i][c].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Quo(a[i][c], a[r][c])
			for j := c; j < cols; j++ {
				a[i][j].Sub(a[i][j], new(big.Rat).Mul(f, a[r][j]))
			}
		}
		r++
	}
	return r
}

// solveLinear solves M x = rhs exactly (M square, nonsingular); it panics on a singular matrix.
func solveLinear(M [][]*big.Rat, rhs []*big.Rat) []*big.Rat {
	n := len(M)
	a := make([][]*big.Rat, n)
	for i := range M {
		a[i] = make([]*big.Rat, n+1)
		for j := 0; j < n; j++ {
			a[i][j] = new(big.Rat).Set(M[i][j])
		}
		a[i][n] = new(big.Rat).Set(rhs[i])
	}
	for c := 0; c < n; c++ {
		p := -1
		for i := c; i < n; i++ {
			if a[i][c].Sign() != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			panic(fmt.Sprintf("singular system at column %d", c))
		}
		a[c], a[p] = a[p], a[c]
		for i := 0; i < n; i++ {
			if i == c || a[i][c].Sign() == 0 {
				continue
			}
			f := new(big.Rat).Quo(a[i][c], a[c][c])
			for j := c; j <= n; j++ {
				a[i][j].Sub(a[i][j], new(big.Rat).Mul(f, a[c][j]))
			}
		}
	}
	x := make([]*big.Rat, n)
	for i := range x {
		x[i] = new(big.Rat).Quo(a[i][n], a[i][i])
	}
	return x
}
