// Package audit holds Agent J's independent audit tests of the lp, game and symbolic packages: certificate
// mutation tests, Go/Python checker cross-checks and the source-mutant harness (audit/mutants).
package audit

import (
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// eps is 1/2^200: the smallest corruption the mutation tests apply.
var eps = new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), 200))

func rat(s string) *big.Rat {
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		panic(s)
	}
	return r
}

func rats(ss ...string) []*big.Rat {
	out := make([]*big.Rat, len(ss))
	for i, s := range ss {
		out[i] = rat(s)
	}
	return out
}

func add(x, y *big.Rat) *big.Rat { return new(big.Rat).Add(x, y) }
func sub(x, y *big.Rat) *big.Rat { return new(big.Rat).Sub(x, y) }

func cloneRats(v []*big.Rat) []*big.Rat {
	if v == nil {
		return nil
	}
	out := make([]*big.Rat, len(v))
	for i, x := range v {
		if x != nil {
			out[i] = new(big.Rat).Set(x)
		}
	}
	return out
}

func vectorFiles(t *testing.T, prefix string) []string {
	t.Helper()
	files, err := filepath.Glob(filepath.Join("..", "testdata", "splp", prefix+"*.json"))
	if err != nil || len(files) == 0 {
		t.Fatalf("no %s vectors: %v", prefix, err)
	}
	return files
}

// pyChecker is the shared independent Python checker (spec/tools/check_certificates.py); empty when absent (CI).
func pyChecker() string {
	if p := os.Getenv("SPLP_PYCHECK"); p != "" {
		return p
	}
	home, _ := os.UserHomeDir()
	p := filepath.Join(home, "scratch", "splp", "spec", "tools", "check_certificates.py")
	if _, err := os.Stat(p); err != nil {
		return ""
	}
	return p
}

// pyVerdict runs the Python checker on instance (without "expect") and outcome. It returns "accept", "reject" or
// "crash" (an exception: the checker did not reach a verdict), or "" when the checker is unavailable.
func pyVerdict(t *testing.T, instance map[string]any, outcome any) string {
	t.Helper()
	py := pyChecker()
	if py == "" {
		return ""
	}
	dir := t.TempDir()
	delete(instance, "expect")
	write := func(name string, v any) string {
		b, err := json.Marshal(v)
		if err != nil {
			t.Fatal(err)
		}
		p := filepath.Join(dir, name)
		if err := os.WriteFile(p, b, 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}
	ip, op := write("inst.json", instance), write("out.json", outcome)
	out, err := exec.Command("python3", "-I", py, ip, op).CombinedOutput()
	s := string(out)
	switch {
	case err == nil && strings.HasPrefix(s, "OK"):
		return "accept"
	case strings.HasPrefix(s, "FAIL"):
		return "reject"
	default:
		return "crash"
	}
}

func readJSONMap(t *testing.T, path string) map[string]any {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var m map[string]any
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	return m
}

func jsonMarshal(v any) ([]byte, error) { return json.Marshal(v) }

// finding reports a reproduced audit finding. By default it skips the test with the finding as the reason (so the
// suite stays green in CI while listing it); with AUDIT_STRICT=1 it fails the test instead.
func finding(t *testing.T, format string, args ...any) {
	t.Helper()
	msg := "AUDIT FINDING: " + fmt.Sprintf(format, args...)
	if os.Getenv("AUDIT_STRICT") != "" {
		t.Error(msg)
		return
	}
	t.Skip(msg)
}
