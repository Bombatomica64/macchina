package game

import (
	"encoding/json"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina/lp"
)

// vectorFiles lists the shared fixtures vendored from spec/vectors (Agent A) with the given prefix.
func vectorFiles(t *testing.T, prefix string) []string {
	files, err := filepath.Glob(filepath.Join("..", "testdata", "splp", prefix+"*.json"))
	if err != nil || len(files) == 0 {
		t.Fatalf("no %s vectors: %v", prefix, err)
	}
	return files
}

type gameExpect struct {
	Values map[string]string `json:"values"`
}

// Every game vector: our values equal the expected ones, our certificate checks, and the vector's own expected
// certificate passes our checker (both directions of the shared contract). Both methods for discounted and mean
// payoff.
func TestGameVectors(t *testing.T) {
	for _, f := range vectorFiles(t, "game-") {
		data, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		a, obj, expRaw, err := ParseGame(data)
		if err != nil {
			t.Fatalf("%s: %v", f, err)
		}
		var exp gameExpect
		if err := json.Unmarshal(expRaw, &exp); err != nil {
			t.Fatal(err)
		}
		name := strings.TrimSuffix(filepath.Base(f), ".json")
		t.Run(name+"/expected-certificate", func(t *testing.T) {
			s, err := ParseSolution(a, obj, expRaw)
			if err != nil {
				t.Fatal(err)
			}
			if err := Check(a, s); err != nil {
				t.Fatalf("the vector's expected certificate fails our checker: %v", err)
			}
		})
		methods := []Method{StrategyIteration}
		if obj.Kind == Discounted || obj.Kind == MeanPayoff && a.NumVertices() <= 5 {
			methods = append(methods, Halving)
		}
		for _, m := range methods {
			t.Run(name+"/"+m.String(), func(t *testing.T) {
				s, err := Solve(a, obj, Options{Method: m})
				if err != nil {
					t.Fatal(err)
				}
				for v := 0; v < a.NumVertices(); v++ {
					want, err := lp.ParseRat(exp.Values[itoa(a.Vertex(v).ID)])
					if err != nil {
						t.Fatal(err)
					}
					if s.Values[v].Cmp(want) != 0 {
						t.Errorf("vertex %d: value %s, want %s", a.Vertex(v).ID, s.Values[v].RatString(), want.RatString())
					}
				}
				out, err := SolutionJSON(a, s)
				if err != nil {
					t.Fatal(err)
				}
				back, err := ParseSolution(a, obj, out)
				if err != nil {
					t.Fatal(err)
				}
				if err := Check(a, back); err != nil {
					t.Fatalf("round-tripped certificate fails: %v\n%s", err, out)
				}
			})
		}
	}
}

func itoa(n int) string { return big.NewInt(int64(n)).String() }
