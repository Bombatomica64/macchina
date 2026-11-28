package lp

import (
	"encoding/json"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

type lpExpect struct {
	Status                string   `json:"status"`
	Value                 string   `json:"value"`
	X                     []string `json:"x"`
	Y                     []string `json:"y"`
	D                     []string `json:"d"`
	StrictlyComplementary bool     `json:"strictly_complementary"`
	UniqueX               bool     `json:"unique_x"`
	UniqueY               bool     `json:"unique_y"`
	RankA                 int      `json:"rank_A"`
	Support               int      `json:"support"`
}

// Every shared LP vector (spec/vectors, vendored in testdata/splp): both backends reach the expected status and
// value with certificates that check; the certificates backend meets Theorem 1's extra guarantees (strict
// complementarity, Farkas support <= 1 + rank A); unique optima match exactly; the vector's own expected
// certificate passes our checker.
func TestLPVectors(t *testing.T) {
	files, err := filepath.Glob(filepath.Join("..", "testdata", "splp", "lp-*.json"))
	if err != nil || len(files) == 0 {
		t.Fatalf("no LP vectors: %v", err)
	}
	for _, f := range files {
		data, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		p, raw, err := ParseProblem(data)
		if err != nil {
			t.Fatalf("%s: %v", f, err)
		}
		var exp lpExpect
		if err := json.Unmarshal(raw, &exp); err != nil {
			t.Fatal(err)
		}
		name := strings.TrimSuffix(filepath.Base(f), ".json")
		t.Run(name+"/expected", func(t *testing.T) {
			var r Result
			if err := r.UnmarshalJSON(raw); err != nil {
				t.Fatal(err)
			}
			if err := Check(p, &r); err != nil {
				t.Fatalf("expected certificate rejected: %v", err)
			}
			if got := rank(p.A, p.N()); got != exp.RankA {
				t.Fatalf("rank A = %d, vector says %d", got, exp.RankA)
			}
		})
		for _, opt := range backends {
			t.Run(name+"/"+opt.Backend.String(), func(t *testing.T) {
				r, err := Solve(p, opt)
				if err != nil {
					t.Fatal(err)
				}
				if string(r.Status) != exp.Status {
					t.Fatalf("status %s, want %s", r.Status, exp.Status)
				}
				if err := Check(p, r); err != nil {
					t.Fatalf("certificate rejected: %v", err)
				}
				eq := func(name string, got []*big.Rat, want []string) {
					for i := range want {
						if got[i].Cmp(R(want[i])) != 0 {
							t.Fatalf("%s[%d] = %s, want %s (unique)", name, i, got[i].RatString(), want[i])
						}
					}
				}
				switch r.Status {
				case Optimal:
					if r.Value.Cmp(R(exp.Value)) != 0 {
						t.Fatalf("value %s, want %s", r.Value.RatString(), exp.Value)
					}
					if exp.UniqueX {
						eq("x", r.X, exp.X)
					}
					if exp.UniqueY {
						eq("y", r.Y, exp.Y)
					}
					if opt.Backend == Certificates && exp.StrictlyComplementary {
						for i := range p.A {
							s := new(big.Rat).Sub(p.B[i], arith{}.dot(p.A[i], r.X))
							if s.Sign() == 0 && r.Y[i].Sign() == 0 {
								t.Fatalf("row %d not strictly complementary", i)
							}
						}
					}
				case Infeasible:
					supp := 0
					for _, y := range r.Y {
						if y.Sign() != 0 {
							supp++
						}
					}
					if opt.Backend == Certificates && supp > exp.RankA+1 {
						t.Fatalf("Farkas support %d > rank A + 1 = %d", supp, exp.RankA+1)
					}
				}
			})
		}
	}
}
