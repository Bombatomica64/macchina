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
			if err := Check(a, obj, Probabilistic, s); err != nil {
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
				if err := Check(a, obj, Probabilistic, back); err != nil {
					t.Fatalf("round-tripped certificate fails: %v\n%s", err, out)
				}
			})
		}
	}
}

func itoa(n int) string { return big.NewInt(int64(n)).String() }

type tropExpect struct {
	Status       string                    `json:"status"`
	X            []string                  `json:"x"`
	Certificates map[string]map[string]int `json:"certificates"`
	GameValues   []string                  `json:"agg_game_values"`
}

// Every tropical vector: same finite support and status, the AGG game values match, our result and the vector's
// expected result both pass CheckTropical.
func TestTropicalVectors(t *testing.T) {
	for _, f := range vectorFiles(t, "trop-") {
		data, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		p, raw, err := ParseTropical(data)
		if err != nil {
			t.Fatalf("%s: %v", f, err)
		}
		var exp tropExpect
		if err := json.Unmarshal(raw, &exp); err != nil {
			t.Fatal(err)
		}
		t.Run(strings.TrimSuffix(filepath.Base(f), ".json"), func(t *testing.T) {
			r, err := SolveTropical(p, Options{})
			if err != nil {
				t.Fatal(err)
			}
			if got := map[bool]string{true: "feasible", false: "infeasible"}[r.Feasible]; got != exp.Status {
				t.Fatalf("status %s, want %s", got, exp.Status)
			}
			for i, s := range exp.X {
				if (s == "-inf") != (r.X[i] == nil) {
					t.Fatalf("coordinate %d: finite=%v, want %v", i, r.X[i] != nil, s != "-inf")
				}
			}
			for k, s := range exp.GameValues {
				if r.GameValues[k].Cmp(lp.R(s)) != 0 {
					t.Fatalf("game value %d = %s, want %s", k, r.GameValues[k].RatString(), s)
				}
			}
			want := &TropicalResult{Feasible: exp.Status == "feasible", Certificates: map[int]map[int]int{}}
			for _, s := range exp.X {
				x, err := parseTropEntry(s)
				if err != nil {
					t.Fatal(err)
				}
				want.X = append(want.X, x)
			}
			for i, c := range exp.Certificates {
				m := map[int]int{}
				for k, row := range c {
					m[atoi(t, k)] = row
				}
				want.Certificates[atoi(t, i)] = m
			}
			if err := CheckTropical(p, want); err != nil {
				t.Fatalf("expected result fails our checker: %v", err)
			}
		})
	}
}

func atoi(t *testing.T, s string) int {
	n, ok := new(big.Int).SetString(s, 10)
	if !ok {
		t.Fatalf("bad integer %q", s)
	}
	return int(n.Int64())
}
