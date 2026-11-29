package kvasir

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// The arena builder's equivalence corpus on the random systems: each arena (its vertices, edges, obligations, every
// state's JSON and the dynamic types of its interfaces, every state's path, every state's events) and Settle's
// answers on it (verdict, solution and certificate, policy, counterexample with its states and recorded trace), for
// each fairness, with and without safety, written to $ARENA_DUMP/arena.jsonl. scripts/arena-equivalence.sh runs it on two commits and compares the
// files byte for byte.
func TestArenaEquivalenceDump(t *testing.T) {
	dir := os.Getenv("ARENA_DUMP")
	if dir == "" {
		t.Skip("ARENA_DUMP unset: run by scripts/arena-equivalence.sh")
	}
	f, err := os.Create(filepath.Join(dir, "arena.jsonl"))
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	enc := json.NewEncoder(f)
	policy := func(p map[PolicyKey]string) []string {
		var out []string
		for k, v := range p {
			out = append(out, fmt.Sprintf("%s/%s/%s=%s", k.Consumer, k.Point, k.Obs, v))
		}
		slices.Sort(out)
		return out
	}
	for seed := range uint64(300) {
		for _, max := range []int{3000, 20_000} {
			for _, live := range []bool{false, true} {
				line := map[string]any{"seed": seed, "max": max, "live": live}
				a, err := BuildArena(Game[rworld]{Sys: rsystem(seed), MaxStates: max}, live)
				line["err"] = fmt.Sprint(err)
				if a != nil {
					line["arena"] = a.Arena
					h := sha256.New()
					var paths [][]int
					for i := range a.Arena.States {
						s := a.State(i)
						js, _ := json.Marshal(s)
						h.Write(js)
						h.Write([]byte(dynamicTypes(s)))
						root, steps := a.Path(i)
						paths = append(paths, append([]int{root}, steps...))
					}
					line["states"], line["paths"], line["events"] = hex.EncodeToString(h.Sum(nil)), paths, a.Events
					if a.Arena.States <= 300 {
						var all []SysState[rworld]
						for i := range a.Arena.States {
							all = append(all, a.State(i))
						}
						line["state json"] = all
					}
				}
				if max == 3000 && err == nil {
					for _, fair := range []Fairness{Adversarial, BusFair, StrongFair} {
						if (fair == BusFair) != live {
							continue // Settle builds the bus-fair arena with the faults counted, the others without
						}
						for _, safe := range []bool{false, true} {
							ans, err := Settle(Game[rworld]{Sys: rsystem(seed), MaxStates: max},
								SettleQuestion{Fair: fair, Safe: safe})
							k := fmt.Sprintf("settle %v safe=%v", fair, safe)
							line[k+" err"] = fmt.Sprint(err)
							if ans == nil {
								continue
							}
							line[k] = map[string]any{"wins": ans.Wins, "sol": ans.Sol, "policy": policy(ans.Policy),
								"randomized": fmt.Sprint(ans.Randomized), "source": ans.PolicySource,
								"tried": ans.PoliciesTried, "counter": ans.Counter, "against": policy(ans.CounterAgainst),
								"vertices": ans.Vertices, "edges": ans.Edges}
							if !ans.Wins {
								c, err := ans.Arena.Counter(Policy{}, SettleQuestion{Fair: fair, Safe: safe})
								line[k+" counter"], line[k+" counter err"] = c, fmt.Sprint(err)
							}
						}
					}
				}
				if err := enc.Encode(line); err != nil {
					t.Fatal(err)
				}
			}
		}
	}
}

// dynamicTypes are the Go types of s's interface values (its queued events' data, its runs and their events' data),
// which its JSON doesn't show: its bytes would, but they write a type as an id numbered in the order the process first
// encoded it (fingerprint.go), so they can't be compared across two binaries.
func dynamicTypes[W any](s SysState[W]) string {
	var b strings.Builder
	for _, name := range slices.Sorted(maps.Keys(s.Queues)) {
		for _, q := range s.Queues[name] {
			fmt.Fprintf(&b, "%s:%T;", name, q.Msg.Data)
		}
	}
	for _, name := range slices.Sorted(maps.Keys(s.Running)) {
		r := s.Running[name]
		fmt.Fprintf(&b, "%s:%T:%T;", name, r.Run, r.Msg.Msg.Data)
	}
	return b.String()
}
