package macchina_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"strconv"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// The explorer's equivalence corpus: random machines explored with random options, every report written whole
// (states, edges, depth, completeness, walk steps, every violation with its trace, the diagram) to
// $EXPLORE_DUMP/macchina.jsonl. scripts/explore-equivalence.sh runs it on two commits and compares the files: a change to
// how the explorer stores what it found must leave every byte the same.

// rstate is a random machine's state: its place in the graph, and a counter the key leaves out when coarse, so a
// trace's states are the representatives the explorer kept, not any state with the same key.
type rstate struct {
	N    int `json:"n"`
	Junk int `json:"junk"`
}

type rmachine struct {
	next    [][]int // per place, per event name: the place after it
	outs    [][][]macchina.Output[any]
	enabled [][]string
	term    []bool
	quiet   []bool
	bad     int
}

var rnames = []string{"a", "b", "c", "ok", "err"}

func genMachine(r *rand.Rand) rmachine {
	n := 2 + r.IntN(9)
	m := rmachine{bad: r.IntN(2 * n)}
	for i := range n {
		var row []int
		var orow [][]macchina.Output[any]
		for range rnames {
			row = append(row, r.IntN(n))
			var o []macchina.Output[any]
			for range r.IntN(3) {
				switch r.IntN(4) {
				case 0:
					o = append(o, macchina.Command[any]("Fetch", i))
				case 1:
					o = append(o, macchina.Command[any]("Hold", nil))
				case 2:
					o = append(o, macchina.Fact[any]("Done", i))
				default:
					o = append(o, macchina.Decision[any]("Pick", r.IntN(2)))
				}
			}
			orow = append(orow, o)
		}
		m.next, m.outs = append(m.next, row), append(m.outs, orow)
		var en []string
		for _, e := range rnames {
			if r.IntN(2) == 0 {
				en = append(en, e)
			}
		}
		m.enabled = append(m.enabled, en)
		m.term = append(m.term, r.IntN(5) == 0)
		m.quiet = append(m.quiet, r.IntN(4) == 0)
		if m.term[i] && r.IntN(2) == 0 { // most terminal places self-loop
			for k := range row {
				m.next[i][k], m.outs[i][k] = i, nil
			}
		}
	}
	return m
}

func (m rmachine) spec(r *rand.Rand) macchina.Spec[rstate, string, macchina.Output[any]] {
	idx := map[string]int{}
	for i, e := range rnames {
		idx[e] = i
	}
	sp := macchina.Spec[rstate, string, macchina.Output[any]]{
		Machine: macchina.StepFunc[rstate, string, macchina.Output[any]](func(s rstate, e string) (rstate, []macchina.Output[any]) {
			k := idx[e]
			return rstate{N: m.next[s.N][k], Junk: (s.Junk + 1 + k) % 3}, m.outs[s.N][k]
		}),
		Initial:   []rstate{{N: 0}},
		Events:    func(s rstate) []string { return m.enabled[s.N] },
		Terminal:  func(s rstate) bool { return m.term[s.N] },
		Quiescent: func(s rstate) bool { return m.quiet[s.N] },
		Invariants: []macchina.Invariant[rstate]{{Name: "not bad", Check: func(s rstate) error {
			if s.N == m.bad {
				return errors.New("bad")
			}
			return nil
		}}, {Name: "junk", Check: func(s rstate) error {
			if s.Junk == 2 && s.N%2 == 1 {
				return errors.New("odd junk")
			}
			return nil
		}}},
		Answers: map[string][]string{"Fetch": {"ok", "err"}, "Hold": {"c"}},
		Phase:   func(s rstate) string { return fmt.Sprint(s.N % 3) },
	}
	if r.IntN(2) == 0 {
		sp.Initial = append(sp.Initial, rstate{N: r.IntN(len(m.next)), Junk: 1}, rstate{N: 0})
	}
	if r.IntN(2) == 0 { // a coarse key: the counter left out
		sp.Key = func(s rstate) string { return fmt.Sprint(s.N) }
	}
	return sp
}

func TestEquivalenceDump(t *testing.T) {
	dir := os.Getenv("EXPLORE_DUMP")
	if dir == "" {
		t.Skip("EXPLORE_DUMP unset: run by scripts/explore-equivalence.sh")
	}
	f, err := os.Create(filepath.Join(dir, "macchina.jsonl"))
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	enc := json.NewEncoder(f)
	seed0 := auditSeed0()
	for i := range uint64(3000) {
		seed := seed0 + i
		r := rand.New(rand.NewPCG(seed, 99))
		m := genMachine(r)
		sp := m.spec(r)
		opt := macchina.Options{
			MaxStates:       []int{400, 400, 3000, 3, 7, -1}[r.IntN(6)],
			MaxDepth:        []int{0, 0, 2, 5}[r.IntN(4)],
			Budget:          []int{0, 0, 1, 3, 6}[r.IntN(5)],
			Walks:           []int{0, 3, 20}[r.IntN(3)],
			WalkLength:      []int{0, 5, 30}[r.IntN(3)],
			Seed:            seed,
			SkipLiveness:    r.IntN(4) == 0,
			AllowUnanswered: r.IntN(3) == 0,
			AllViolations:   r.IntN(2) == 0,
			MaxViolations:   []int{0, 0, 3}[r.IntN(3)],
		}
		rep := macchina.Explore(sp, opt)
		if err := enc.Encode(map[string]any{"seed": seed, "report": rep, "err": fmt.Sprint(rep.Err())}); err != nil {
			t.Fatal(err)
		}
	}
	// the package's examples, each report whole
	all := macchina.Options{Walks: 50, Seed: 1, AllViolations: true}
	for i, rep := range []any{
		macchina.Explore(trafficSpec(true), all), macchina.Explore(trafficSpec(false), all),
		macchina.Explore(queueSpec(true), all), macchina.Explore(queueSpec(false), all),
		macchina.Explore(retrySpec(true), macchina.Options{Budget: 12, Walks: 50, Seed: 1, AllViolations: true}),
		macchina.Explore(retrySpec(false), macchina.Options{Budget: 12, Walks: 50, Seed: 1, AllViolations: true}),
		macchina.Explore(fairSpec(true, false), all), macchina.Explore(fairSpec(false, true), all),
		macchina.Explore(fairSpec(false, false), all),
	} {
		if err := enc.Encode(map[string]any{"example": i, "report": rep}); err != nil {
			t.Fatal(err)
		}
	}
}

// auditSeed0 (audit of PR #42) is the first seed of the corpus: $EXPLORE_SEED0, default 0.
func auditSeed0() uint64 {
	n, _ := strconv.ParseUint(os.Getenv("EXPLORE_SEED0"), 10, 64)
	return n
}
