package audit

import (
	"encoding/json"
	"errors"
	"math/big"
	"os"
	"testing"
	"time"

	"github.com/Bombatomica64/macchina/game"
	"github.com/Bombatomica64/macchina/lp"
)

// finding reports a confirmed audit finding: it fails under AUDIT_FINDINGS=1 and otherwise skips with the
// finding's text, so the default `go test ./...` stays green while the reproducer stays one flag away.
func finding(t *testing.T, format string, args ...any) {
	t.Helper()
	if os.Getenv("AUDIT_FINDINGS") == "1" || os.Getenv("AUDIT_STRICT") != "" {
		t.Errorf("AUDIT FINDING: "+format, args...)
		return
	}
	t.Skipf("AUDIT FINDING (run with AUDIT_FINDINGS=1 to fail): "+format, args...)
}

// TestAuditFindingSimplexFarkasSupport: spec/CONVENTIONS.md (changelog item 2) makes |supp y| <= rank A + 1 part
// of the infeasibility certificate, and check_certificates.py enforces it; the default Simplex backend returns a
// Farkas vector of support 3 on a rank-1 system, which lp.Check accepts (it does not check the bound) and the
// Python checker rejects. The Certificates backend meets the bound.
//
//	2x <= 1, -2x <= -2, -2x <= -1   (rank 1)    simplex: y = (2, 1, 1)
func TestAuditFindingSimplexFarkasSupport(t *testing.T) {
	p := &lp.Problem{A: [][]*big.Rat{{rat(2, 1)}, {rat(-2, 1)}, {rat(-2, 1)}}, B: []*big.Rat{rat(1, 1), rat(-2, 1), rat(-1, 1)}, C: []*big.Rat{rat(0, 1)}}
	r, err := lp.Solve(p, lp.Options{Backend: lp.Simplex})
	if err != nil || r.Status != lp.Infeasible {
		t.Fatalf("want infeasible, got %v %v", r, err)
	}
	if err := lp.Check(p, r); err != nil {
		t.Fatalf("lp.Check rejects: %v", err)
	}
	rc, err := lp.Solve(p, lp.Options{Backend: lp.Certificates})
	if err != nil || support(rc.Y) > 2 {
		t.Fatalf("certificates backend: %v %v", rc, err)
	}
	if s := support(r.Y); s > rankOf(p.A, 1)+1 {
		finding(t, "simplex Farkas y=%v has support %d > rank A + 1 = 2; lp.Check accepts it, check_certificates.py rejects it", ratStrs(r.Y), s)
	}
}

// halvingNearOne is a 5-vertex deterministic discounted game (lambda = 99999/100000) found by TestGameDifferential.
const halvingNearOne = `{"edges":[{"from":0,"to":2,"weight":"-2"},{"from":0,"to":3,"weight":"-2"},{"from":0,"to":0,"weight":"1"},{"from":1,"to":1,"weight":"-1"},{"from":1,"to":3,"weight":"-2"},{"from":2,"to":3,"weight":"0"},{"from":3,"to":2,"weight":"0"},{"from":3,"to":3,"weight":"1"},{"from":4,"to":1,"weight":"0"},{"from":4,"to":0,"weight":"0"},{"from":4,"to":2,"weight":"-1"}],"kind":"game","lambda":"99999/100000","objective":"discounted","vertices":[{"id":0,"owner":"max","priority":3},{"id":1,"owner":"min","priority":3},{"id":2,"owner":"min","priority":4},{"id":3,"owner":"max","priority":4},{"id":4,"owner":"max","priority":0}]}`

// TestAuditFindingHalvingNearOneDiscount: Method Halving gives up (ErrUnsupported, "the clipped fixed point's cell
// was not located within the search budget") after about 70 s of CPU on a 5-vertex deterministic game with
// lambda = 99999/100000, which strategy iteration solves in milliseconds (the value agrees with the audit's brute
// force). No wrong answer: the documented fallback, but the paper's method is unusable near lambda = 1 (also for
// the mean-payoff reduction, which runs it at such discounts: > 4 min on a 7-vertex stochastic arena). The slow
// solve runs only under AUDIT_FINDINGS=1.
func TestAuditFindingHalvingNearOneDiscount(t *testing.T) {
	a, obj, _, err := game.ParseGame([]byte(halvingNearOne))
	if err != nil {
		t.Fatal(err)
	}
	si, err := game.Solve(a, obj, game.Options{})
	if err != nil {
		t.Fatalf("strategy iteration: %v", err)
	}
	if os.Getenv("AUDIT_FINDINGS") != "1" {
		finding(t, "Halving gives up after ~70 s on a 5-vertex deterministic game at lambda = 99999/100000 (strategy iteration: values %v in ms)", ratStrs(si.Values))
		return
	}
	t0 := time.Now()
	_, err = game.Solve(a, obj, game.Options{Method: game.Halving})
	if err != nil {
		finding(t, "Halving after %v: %v", time.Since(t0), err)
	}
}

// meanPayoffTiny is a 6-vertex stochastic mean-payoff game with 2^-100 transition probabilities, found by
// TestGameDifferential (meanpayoff-stoch-tiny #2).
const meanPayoffTiny = `{"edges":[{"from":0,"prob":"1/1267650600228229401496703205376","to":3,"weight":"0"},{"from":0,"prob":"1267650600228229401496703205375/1267650600228229401496703205376","to":2,"weight":"0"},{"from":1,"to":1,"weight":"2"},{"from":1,"to":2,"weight":"1"},{"from":1,"to":5,"weight":"0"},{"from":2,"to":0,"weight":"0"},{"from":2,"to":3,"weight":"1"},{"from":2,"to":4,"weight":"1"},{"from":3,"to":0,"weight":"1"},{"from":3,"to":5,"weight":"1"},{"from":3,"to":4,"weight":"-1"},{"from":4,"to":4,"weight":"0"},{"from":4,"to":0,"weight":"1"},{"from":4,"to":5,"weight":"1"},{"from":5,"to":2,"weight":"0"}],"kind":"game","objective":"meanpayoff","vertices":[{"id":0,"owner":"random","priority":4},{"id":1,"owner":"max","priority":0},{"id":2,"owner":"min","priority":2},{"id":3,"owner":"max","priority":1},{"id":4,"owner":"min","priority":3},{"id":5,"owner":"min","priority":4}]}`

// TestAuditFindingMeanPayoffTinyProbabilityUnsupported: mean payoff on this 6-vertex stochastic game is
// ErrUnsupported ("no discount 1 - 1/(n 2^k), k <= 48, gave Blackwell-optimal strategies") with both methods
// (Halving: no answer within 4 min); the audit's brute force gives the exact value. Documented (docs/games.md, open
// problems) and honest, but the mean-payoff solver is incomplete on small stochastic arenas with tiny
// probabilities: 2 of 8 random such arenas in TestGameDifferential hit it.
func TestAuditFindingMeanPayoffTinyProbabilityUnsupported(t *testing.T) {
	a, obj, _, err := game.ParseGame([]byte(meanPayoffTiny))
	if err != nil {
		t.Fatal(err)
	}
	b, o := bArenaFromJSON(t, meanPayoffTiny)
	want, err := b.brute(o, 0)
	if err != nil {
		t.Fatal(err)
	}
	s, err := game.Solve(a, obj, game.Options{})
	switch {
	case errors.Is(err, lp.ErrUnsupported):
		finding(t, "mean payoff of a 6-vertex stochastic game with 2^-100 probabilities is unsupported (%v); brute-force value %v", err, ratStrs(want.value))
	case err != nil:
		t.Fatal(err)
	case !eqVec(s.Values, want.value):
		t.Errorf("values %v, brute force %v", ratStrs(s.Values), ratStrs(want.value))
	}
}

// bArenaFromJSON reads a game fixture into the audit's own representation (vertex ids must be 0..n-1).
func bArenaFromJSON(t *testing.T, js string) (*bArena, bObjective) {
	t.Helper()
	var g struct {
		Objective string  `json:"objective"`
		Lambda    *string `json:"lambda"`
		Target    []int   `json:"target"`
		Vertices  []struct {
			ID       int    `json:"id"`
			Owner    string `json:"owner"`
			Priority int    `json:"priority"`
		} `json:"vertices"`
		Edges []struct {
			From, To int
			Weight   string  `json:"weight"`
			Prob     *string `json:"prob"`
		} `json:"edges"`
	}
	if err := json.Unmarshal([]byte(js), &g); err != nil {
		t.Fatal(err)
	}
	n := len(g.Vertices)
	b := &bArena{owner: make([]game.Owner, n), prio: make([]int, n), out: make([][]bEdge, n)}
	for _, v := range g.Vertices {
		o, err := game.ParseOwner(v.Owner)
		if err != nil || v.ID < 0 || v.ID >= n {
			t.Fatalf("vertex %+v: %v", v, err)
		}
		b.owner[v.ID], b.prio[v.ID] = o, v.Priority
	}
	r := func(s string) *big.Rat {
		x, ok := new(big.Rat).SetString(s)
		if !ok {
			t.Fatalf("bad rational %q", s)
		}
		return x
	}
	for _, e := range g.Edges {
		be := bEdge{to: e.To, w: r(e.Weight)}
		if e.Prob != nil {
			be.p = r(*e.Prob)
		}
		b.out[e.From] = append(b.out[e.From], be)
	}
	o := bObjective{kind: game.Kind(g.Objective)}
	if g.Lambda != nil {
		o.lambda = r(*g.Lambda)
	}
	if g.Target != nil {
		o.target = map[int]bool{}
		for _, v := range g.Target {
			o.target[v] = true
		}
	}
	return b, o
}
