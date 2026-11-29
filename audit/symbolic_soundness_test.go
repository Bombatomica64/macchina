// Package audit holds Agent J's independent soundness tests for the lp, game and symbolic packages. Nothing here is
// used by the packages; every test calls their exported API only.
package audit

import (
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/rand/v2"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/symbolic"
)

// ---------------------------------------------------------------------------------------------------------------
// An explicit-state explorer written for this audit (independent of macchina.Explore and of symbolic's own
// exploration): BFS over Spec(params) with the derived reducer, up to a cap.

type ssGraph struct {
	states []symbolic.State
	succ   [][]int
	index  map[string]int
	// complete: every reachable state was expanded (no cap hit, no panic)
	complete bool
	panicked any
}

func ssKey(s symbolic.State) string { b, _ := json.Marshal(s); return string(b) }

func ssExplore(t *testing.T, m *symbolic.Model, params map[string]int64, maxStates int) *ssGraph {
	t.Helper()
	spec, err := m.Spec(params)
	if err != nil {
		return nil // parameters outside Assume (or an Init overflow): no instance
	}
	step := m.Machine()
	g := &ssGraph{index: map[string]int{}, complete: true}
	add := func(s symbolic.State) int {
		k := ssKey(s)
		if i, ok := g.index[k]; ok {
			return i
		}
		g.index[k] = len(g.states)
		g.states = append(g.states, s)
		g.succ = append(g.succ, nil)
		return len(g.states) - 1
	}
	for _, s := range spec.Initial {
		add(s)
	}
	func() {
		defer func() {
			if r := recover(); r != nil {
				g.panicked, g.complete = r, false
			}
		}()
		for i := 0; i < len(g.states); i++ {
			if len(g.states) > maxStates {
				g.complete = false
				return
			}
			for _, e := range spec.Events(g.states[i]) {
				s2, _ := step(g.states[i], e)
				j := add(s2)
				g.succ[i] = append(g.succ[i], j)
			}
		}
	}()
	return g
}

// cycleOutside reports whether the (complete) graph has a cycle among states outside target.
func (g *ssGraph) cycleOutside(target []string) bool {
	out := func(i int) bool { return !slices.Contains(target, g.states[i].Loc) }
	color := make([]int, len(g.states))
	var dfs func(int) bool
	dfs = func(u int) bool {
		color[u] = 1
		for _, v := range g.succ[u] {
			if !out(v) {
				continue
			}
			if color[v] == 1 || color[v] == 0 && dfs(v) {
				return true
			}
		}
		color[u] = 2
		return false
	}
	for i := range g.states {
		if out(i) && color[i] == 0 && dfs(i) {
			return true
		}
	}
	return false
}

// stuckOutside: a state outside the target with no successor.
func (g *ssGraph) stuckOutside(target []string) int {
	for i, s := range g.states {
		if !slices.Contains(target, s.Loc) && len(g.succ[i]) == 0 {
			return i
		}
	}
	return -1
}

// longestOutside: the largest n such that some path from an initial state has its first n states outside target
// (so n events are taken before the target is met); -1 if unbounded (a cycle outside the target is reachable).
func (g *ssGraph) longestOutside(target []string, initial int) int {
	out := func(i int) bool { return !slices.Contains(target, g.states[i].Loc) }
	memo := map[int]int{}
	onStack := map[int]bool{}
	var f func(int) int // number of events taken from u while staying outside before (and including) the next step
	f = func(u int) int {
		if !out(u) {
			return 0
		}
		if v, ok := memo[u]; ok {
			return v
		}
		if onStack[u] {
			return math.MaxInt32
		}
		onStack[u] = true
		best := 0
		for _, v := range g.succ[u] {
			best = max(best, 1+f(v))
		}
		onStack[u] = false
		memo[u] = min(best, math.MaxInt32)
		return memo[u]
	}
	best := 0
	for i := 0; i < initial; i++ {
		best = max(best, f(i))
	}
	if best >= math.MaxInt32 {
		return -1
	}
	return best
}

func ssVerdict(t *testing.T, rep *symbolic.Report, claim string) symbolic.Verdict {
	t.Helper()
	v, ok := rep.Verdict(claim)
	if !ok {
		t.Fatalf("no verdict %q in %v", claim, rep)
	}
	return v
}

// ssReplay replays a counterexample through the model's reducer, independently of symbolic's replay, and returns
// the states.
func ssReplay(t *testing.T, m *symbolic.Model, cx *symbolic.Counterexample) []symbolic.State {
	t.Helper()
	init, err := m.Instance(cx.Params)
	if err != nil {
		t.Fatalf("counterexample on parameters outside the model: %v", err)
	}
	if !slices.ContainsFunc(init, func(s symbolic.State) bool { return ssKey(s) == ssKey(cx.Trace.Initial) }) {
		t.Fatalf("counterexample starts at %v, not an initial state of %v", cx.Trace.Initial, cx.Params)
	}
	step := m.Machine()
	s := cx.Trace.Initial
	states := []symbolic.State{s}
	spec, _ := m.Spec(cx.Params)
	for i, st := range cx.Trace.Steps {
		if !slices.Contains(spec.Events(s), st.Event) {
			t.Fatalf("step %d: event %q not enabled in %v", i, st.Event, s)
		}
		s, _ = step(s, st.Event)
		if ssKey(s) != ssKey(st.State) {
			t.Fatalf("step %d: reducer gives %v, trace says %v", i, s, st.State)
		}
		states = append(states, s)
	}
	return states
}

var (
	jV  = symbolic.V
	jK  = symbolic.K
	jLe = symbolic.Le
	jGe = symbolic.Ge
	jLt = symbolic.Lt
	jEq = symbolic.Eq
)

// ---------------------------------------------------------------------------------------------------------------
// 1. A given invariant that is not inductive is never Proven; a false property is Disproven with a replayable trace.

func counterModel() *symbolic.Model {
	return &symbolic.Model{
		Name: "counter", Params: []string{"N"}, Vars: []string{"x"},
		Assume:    []symbolic.Constraint{jGe(jV("N"), jK(0))},
		Locations: []string{"run", "done"},
		Init:      []symbolic.Init{{Loc: "run", Set: map[string]symbolic.Expr{"x": jK(0)}}},
		Transitions: []symbolic.Transition{
			{Event: "inc", From: "run", To: "run", Guard: []symbolic.Constraint{jLe(jV("x"), jV("N"))}, Update: map[string]symbolic.Expr{"x": jV("x").Plus(1)}},
			{Event: "stop", From: "run", To: "done", Guard: []symbolic.Constraint{jGe(jV("x"), jV("N").Plus(1))}},
		},
		Terminal: []string{"done"},
		Properties: []symbolic.Property{
			{Name: "x<=N", Must: []symbolic.Constraint{jLe(jV("x"), jV("N"))}},           // false: x reaches N+1
			{Name: "x<=N+1", Must: []symbolic.Constraint{jLe(jV("x"), jV("N").Plus(1))}}, // true
		},
	}
}

func TestSymNonInductiveGivenInvariantIsNotProven(t *testing.T) {
	m := counterModel()
	inv := &symbolic.Invariant{All: []symbolic.Constraint{jLe(jV("x"), jV("N"))}} // true at init, not inductive
	rep, err := symbolic.Check(m, symbolic.Options{Invariant: inv})
	if err != nil {
		t.Fatal(err)
	}
	for _, v := range rep.Verdicts {
		if v.Status == symbolic.Proven {
			t.Errorf("AUDIT: %s Proven from a non-inductive invariant: %v", v.Claim, v)
		}
	}
	v := ssVerdict(t, rep, symbolic.ClaimProperty("x<=N"))
	if v.Status != symbolic.Disproven || v.Counterexample == nil {
		t.Fatalf("x<=N should be Disproven, got %v", v)
	}
	states := ssReplay(t, m, v.Counterexample)
	if m.Holds(m.Properties[0], states[len(states)-1]) == nil {
		t.Errorf("the replayed counterexample does not break x<=N")
	}
	// synthesized: the true one is Proven, the false one Disproven
	rep, err = symbolic.Check(m, symbolic.Options{})
	if err != nil {
		t.Fatal(err)
	}
	if ssVerdict(t, rep, symbolic.ClaimProperty("x<=N")).Status != symbolic.Disproven {
		t.Errorf("x<=N not Disproven: %v", rep)
	}
	if ssVerdict(t, rep, symbolic.ClaimProperty("x<=N+1")).Status != symbolic.Proven {
		t.Errorf("x<=N+1 not Proven: %v", rep)
	}
	if err := symbolic.CheckCertificate(m, rep.Certificate); err != nil {
		t.Errorf("certificate rejected: %v", err)
	}
}

// ---------------------------------------------------------------------------------------------------------------
// 2. Integer reasoning: Chvátal–Gomory rounding is applied only where it is sound. A property true over Z but
// false over Q is Proven (with a rounded obligation); one false over Z is never Proven, even when the rational
// relaxation is close.

func TestSymIntegerRoundingSoundAndUsed(t *testing.T) {
	// x steps by 1 while 2x <= 2N-1 (over Z: x <= N-1), so x <= N over Z; over Q, x could reach N + 1/2.
	m := &symbolic.Model{
		Name: "half", Params: []string{"N"}, Vars: []string{"x"},
		Assume:    []symbolic.Constraint{jGe(jV("N"), jK(0))},
		Locations: []string{"run"},
		Init:      []symbolic.Init{{Loc: "run", Set: map[string]symbolic.Expr{"x": jK(0)}}},
		Transitions: []symbolic.Transition{
			{Event: "inc", From: "run", To: "run", Guard: []symbolic.Constraint{jLe(jV("x").Times(2), jV("N").Times(2).Plus(-1))}, Update: map[string]symbolic.Expr{"x": jV("x").Plus(1)}},
		},
		Properties: []symbolic.Property{
			{Name: "x<=N", Must: []symbolic.Constraint{jLe(jV("x"), jV("N"))}},
			{Name: "x<=N-1 (false at N=0)", Must: []symbolic.Constraint{jLe(jV("x"), jV("N").Plus(-1))}},
			{Name: "2x<=2N-1 (false: x=N reachable)", Must: []symbolic.Constraint{jLe(jV("x").Times(2), jV("N").Times(2).Plus(-1))}},
		},
	}
	rep, err := symbolic.Check(m, symbolic.Options{Candidates: symbolic.Invariant{All: []symbolic.Constraint{jLe(jV("x"), jV("N"))}}})
	if err != nil {
		t.Fatal(err)
	}
	if v := ssVerdict(t, rep, symbolic.ClaimProperty("x<=N")); v.Status != symbolic.Proven {
		t.Errorf("x<=N (true over Z) not Proven: %v", v)
	}
	for _, name := range []string{"x<=N-1 (false at N=0)", "2x<=2N-1 (false: x=N reachable)"} {
		if v := ssVerdict(t, rep, symbolic.ClaimProperty(name)); v.Status == symbolic.Proven {
			t.Errorf("AUDIT: false property %s Proven", name)
		}
	}
	rounded := 0
	if rep.Certificate != nil {
		for _, mu := range rep.Certificate.Obligations {
			if mu.Rounded {
				rounded++
			}
		}
	}
	if rounded == 0 {
		t.Errorf("expected a rounded (Chvátal–Gomory) obligation in the certificate")
	}
	ssExhaustiveProven(t, m, rep, 6)
}

// A hand-made certificate that rounds a goal with a non-integral coefficient must be rejected (rounding is only
// sound for integral goals), and so must rounding a vacuous obligation.
func TestSymRoundingNonIntegralGoalRejected(t *testing.T) {
	// The DSL has integer coefficients only, so a non-integral goal cannot be written; forge instead a rounded
	// obligation for a goal the rounded combination does not reach, and check it is rejected.
	m := &symbolic.Model{
		Name: "round", Vars: []string{"x"}, Locations: []string{"l"},
		Init:        []symbolic.Init{{Loc: "l", Set: map[string]symbolic.Expr{"x": jK(0)}}},
		Transitions: []symbolic.Transition{{Event: "e", From: "l", To: "l"}},
		Properties:  []symbolic.Property{{Name: "x<=-1 (false)", Must: []symbolic.Constraint{jLe(jV("x"), jK(-1))}}},
	}
	// invariant 2x <= 1 (true: x = 0). Rows of the invariant at l: [2x <= 1]. A rounded combination y = 1/2 gives
	// x <= floor(1/2) = 0, not <= -1: must be rejected.
	cert := &symbolic.Certificate{
		Model:      m.Hash(),
		Invariant:  symbolic.Invariant{All: []symbolic.Constraint{jLe(jV("x").Times(2), jK(1))}},
		Properties: []string{"x<=-1 (false)"},
		Obligations: map[string]symbolic.Multipliers{
			"init/0/0":               {Y: []string{"2", "0"}}, // x = 0 as x<=0, -x<=0: 2*(x<=0) gives 2x <= 0 <= 1
			"step/0/0":               {Y: []string{"1"}},
			"prop/x<=-1 (false)/l/0": {Y: []string{"1/2"}, Rounded: true},
		},
	}
	if err := symbolic.CheckCertificate(m, cert); err == nil {
		t.Errorf("AUDIT: a false property was certified by rounding")
	}
	cert.Obligations["prop/x<=-1 (false)/l/0"] = symbolic.Multipliers{Y: []string{"1/2"}, Rounded: true, Vacuous: true}
	if err := symbolic.CheckCertificate(m, cert); err == nil {
		t.Errorf("AUDIT: a vacuous+rounded forgery was accepted")
	}
}

// ---------------------------------------------------------------------------------------------------------------
// 3. Parameters: a property that holds only for some parameter values is never Proven without the assumption.

func TestSymParameterOnlyTruthNotProven(t *testing.T) {
	// "x <= N" with x stuck at 0 holds exactly for N >= 0, and there is no Assume: the violation needs N < 0,
	// which the default instance search (0..6) never tries.
	m := &symbolic.Model{
		Name: "param", Params: []string{"N"}, Vars: []string{"x"}, Locations: []string{"l"},
		Init:        []symbolic.Init{{Loc: "l", Set: map[string]symbolic.Expr{"x": jK(0)}}},
		Transitions: []symbolic.Transition{{Event: "e", From: "l", To: "l"}},
		Properties:  []symbolic.Property{{Name: "x<=N", Must: []symbolic.Constraint{jLe(jV("x"), jV("N"))}}},
	}
	rep, err := symbolic.Check(m, symbolic.Options{})
	if err != nil {
		t.Fatal(err)
	}
	v := ssVerdict(t, rep, symbolic.ClaimProperty("x<=N"))
	if v.Status == symbolic.Proven {
		t.Fatalf("AUDIT: x<=N Proven without N >= 0")
	}
	// documented incompleteness: the counterexample needs a negative parameter, outside the default search
	t.Logf("x<=N without Assume: %s (%s)", v.Status, v.Reason)
	rep, err = symbolic.Check(m, symbolic.Options{Instances: []map[string]int64{{"N": -1}}})
	if err != nil {
		t.Fatal(err)
	}
	if v := ssVerdict(t, rep, symbolic.ClaimProperty("x<=N")); v.Status != symbolic.Disproven {
		t.Errorf("with the instance N=-1 given, x<=N should be Disproven: %v", v)
	} else {
		ssReplay(t, m, v.Counterexample)
	}
}

// Assume that no parameter satisfies: every claim is vacuously Proven, a False property included, with no
// warning in the report. Sound by the letter (Proven = for every parameter value satisfying Assume) but a trap.
func TestSymUnsatisfiableAssumeProvesFalse(t *testing.T) {
	m := &symbolic.Model{
		Name: "vacuous", Params: []string{"N"}, Vars: []string{"x"},
		Assume:      []symbolic.Constraint{jGe(jV("N"), jK(1)), jLe(jV("N"), jK(0))},
		Locations:   []string{"l", "never"},
		Init:        []symbolic.Init{{Loc: "l", Set: map[string]symbolic.Expr{"x": jK(0)}}},
		Transitions: []symbolic.Transition{{Event: "e", From: "l", To: "l", Update: map[string]symbolic.Expr{"x": jV("x").Plus(1)}}},
		Properties:  []symbolic.Property{{Name: "false", Must: []symbolic.Constraint{symbolic.False()}}},
	}
	rep, err := symbolic.Check(m, symbolic.Options{})
	if err != nil {
		t.Fatal(err)
	}
	trep, err := symbolic.Terminates(m, []string{"never"}, symbolic.Options{})
	if err != nil {
		t.Fatal(err)
	}
	v := ssVerdict(t, rep, symbolic.ClaimProperty("false"))
	tv := ssVerdict(t, trep, symbolic.ClaimTerminates)
	t.Logf("unsatisfiable Assume: property False is %s (%q); x++ for ever 'terminates': %s (%q)", v.Status, v.Reason, tv.Status, tv.Reason)
	if v.Status == symbolic.Proven || tv.Status == symbolic.Proven {
		t.Errorf("REGRESSION (fixed finding) (low): with an unsatisfiable Assume every claim is Proven (False, non-termination) and the " +
			"report does not say the parameter space is empty; Validate does not check Assume is satisfiable")
	}
}

// ---------------------------------------------------------------------------------------------------------------
// 4. int64: the reducer never wraps. Its affine evaluation (with a fast path) agrees with exact arithmetic or
// panics with ErrOverflow.

func TestSymReducerNeverWrapsFuzz(t *testing.T) {
	rng := rand.New(rand.NewPCG(7, 11))
	pick := func() int64 {
		switch rng.IntN(6) {
		case 0:
			return rng.Int64N(1<<31) - 1<<30
		case 1:
			return 1<<31 - 1 - rng.Int64N(3)
		case 2:
			return -(1<<31 - 1 - rng.Int64N(3))
		case 3:
			return math.MaxInt64 - rng.Int64N(4)
		case 4:
			return math.MinInt64 + rng.Int64N(4)
		}
		return rng.Int64() >> uint(rng.IntN(63))
	}
	wrongs, overflows, agree := 0, 0, 0
	for it := 0; it < 4000; it++ {
		a, b, k := pick(), pick(), pick()
		x, y := pick(), pick()
		// guard a*x + b*y + k <= 0; update z := a*x + b*y + k
		e := jV("x").Times(a).Add(jV("y").Times(b)).Plus(k)
		m := &symbolic.Model{
			Name: "wrap", Vars: []string{"x", "y", "z"}, Locations: []string{"l", "yes"},
			Init: []symbolic.Init{{Loc: "l", Set: map[string]symbolic.Expr{"x": jK(0), "y": jK(0), "z": jK(0)}}},
			Transitions: []symbolic.Transition{
				{Event: "g", From: "l", To: "yes", Guard: []symbolic.Constraint{{E: e}}},
				{Event: "u", From: "l", To: "l", Update: map[string]symbolic.Expr{"z": e}},
			},
		}
		exact := new(big.Int).Mul(big.NewInt(a), big.NewInt(x))
		exact.Add(exact, new(big.Int).Mul(big.NewInt(b), big.NewInt(y)))
		exact.Add(exact, big.NewInt(k))
		step := m.Machine()
		s := symbolic.State{Loc: "l", Z: []int64{x, y, 0}}
		for _, ev := range []symbolic.Event{"g", "u"} {
			var got symbolic.State
			var p any
			func() {
				defer func() { p = recover() }()
				got, _ = step(s, ev)
			}()
			if p != nil {
				if err, ok := p.(error); !ok || !errors.Is(err, symbolic.ErrOverflow) {
					t.Fatalf("unexpected panic %v", p)
				}
				overflows++
				// a panic is fine only if some partial sum leaves int64; a final value inside int64 with a panic is
				// a spurious panic, not unsoundness
				continue
			}
			switch ev {
			case "g":
				if (got.Loc == "yes") != (exact.Sign() <= 0) {
					wrongs++
					t.Errorf("guard %d*%d + %d*%d + %d <= 0: reducer says %v, exact %s", a, x, b, y, k, got.Loc == "yes", exact)
				}
			case "u":
				if !exact.IsInt64() || got.Z[2] != exact.Int64() {
					wrongs++
					t.Errorf("update %d*%d + %d*%d + %d: reducer %d, exact %s", a, x, b, y, k, got.Z[2], exact)
				}
			}
			agree++
		}
	}
	t.Logf("int64 fuzz: %d agree, %d ErrOverflow panics, %d wrong", agree, overflows, wrongs)
}

// Proven termination over Z, while the int64 reducer panics for large parameters: the documented caveat
// ("an execution that would leave int64 ends in that panic"), which the Proven status line does not repeat.
func TestSymProvenTerminationButReducerOverflows(t *testing.T) {
	m := &symbolic.Model{
		Name: "doubling", Params: []string{"N"}, Vars: []string{"c", "x"},
		Assume:    []symbolic.Constraint{jGe(jV("N"), jK(0))},
		Locations: []string{"run", "done"},
		Init:      []symbolic.Init{{Loc: "run", Set: map[string]symbolic.Expr{"c": jV("N"), "x": jK(1)}}},
		Transitions: []symbolic.Transition{
			{Event: "dbl", From: "run", To: "run", Guard: []symbolic.Constraint{jGe(jV("c"), jK(1))}, Update: map[string]symbolic.Expr{"c": jV("c").Plus(-1), "x": jV("x").Times(2)}},
			{Event: "end", From: "run", To: "done", Guard: []symbolic.Constraint{jLe(jV("c"), jK(0))}},
		},
		Terminal:   []string{"done"},
		Properties: []symbolic.Property{{Name: "x>=1", Must: []symbolic.Constraint{jGe(jV("x"), jK(1))}}},
	}
	trep, err := symbolic.Terminates(m, nil, symbolic.Options{})
	if err != nil {
		t.Fatal(err)
	}
	rep, err := symbolic.Check(m, symbolic.Options{})
	if err != nil {
		t.Fatal(err)
	}
	g := ssExplore(t, m, map[string]int64{"N": 70}, 1000)
	t.Logf("termination: %s; x>=1: %s; N=70 exploration panicked: %v",
		ssVerdict(t, trep, symbolic.ClaimTerminates).Status, ssVerdict(t, rep, symbolic.ClaimProperty("x>=1")).Status, g.panicked)
	if g.panicked == nil {
		t.Fatalf("expected an ErrOverflow panic at N=70 (x = 2^63)")
	}
	if err, ok := g.panicked.(error); !ok || !errors.Is(err, symbolic.ErrOverflow) {
		t.Fatalf("panic is not ErrOverflow: %v", g.panicked)
	}
	for _, s := range g.states {
		if s.Z[2] < 1 {
			t.Errorf("AUDIT: wrapped state %v", s)
		}
	}
}

// ---------------------------------------------------------------------------------------------------------------
// 5. Termination and bounds: off-by-one, stuck states, Q vs Z.

func countdown() *symbolic.Model {
	// c from N down to 0 by "dec" (N events), then "fin" to done: N+1 events to the target.
	return &symbolic.Model{
		Name: "countdown", Params: []string{"N"}, Vars: []string{"c"},
		Assume:    []symbolic.Constraint{jGe(jV("N"), jK(0))},
		Locations: []string{"run", "done"},
		Init:      []symbolic.Init{{Loc: "run", Set: map[string]symbolic.Expr{"c": jV("N")}}},
		Transitions: []symbolic.Transition{
			{Event: "dec", From: "run", To: "run", Guard: []symbolic.Constraint{jGe(jV("c"), jK(1))}, Update: map[string]symbolic.Expr{"c": jV("c").Plus(-1)}},
			{Event: "fin", From: "run", To: "done", Guard: []symbolic.Constraint{jEq(jV("c"), jK(0))}},
		},
		Terminal: []string{"done"},
	}
}

func TestSymWithinOffByOne(t *testing.T) {
	m := countdown()
	for _, tc := range []struct {
		bound symbolic.Expr
		want  bool // true over every N >= 0
	}{{jV("N"), false}, {jV("N").Plus(1), true}, {jV("N").Plus(2), true}, {jV("N").Times(2), false}, {jK(0), false}} {
		rep, err := symbolic.Within(m, nil, tc.bound, symbolic.Options{})
		if err != nil {
			t.Fatal(err)
		}
		v := ssVerdict(t, rep, symbolic.ClaimWithin(tc.bound))
		if v.Status == symbolic.Proven && !tc.want {
			t.Errorf("AUDIT: Within(%v) Proven, false at N=0 or N=1", tc.bound)
		}
		if v.Status == symbolic.Disproven {
			if tc.want {
				t.Errorf("AUDIT: Within(%v) Disproven but true", tc.bound)
			}
			states := ssReplay(t, m, v.Counterexample)
			for _, s := range states {
				if s.Loc == "done" {
					t.Errorf("Within counterexample meets the target")
				}
			}
		}
		if v.Status == symbolic.Proven {
			if err := symbolic.CheckCertificate(m, rep.Certificate); err != nil {
				t.Errorf("certificate rejected: %v", err)
			}
			// exhaustive: longest prefix outside the target <= bound
			for n := int64(0); n <= 8; n++ {
				g := ssExplore(t, m, map[string]int64{"N": n}, 10000)
				spec, _ := m.Spec(map[string]int64{"N": n})
				l := g.longestOutside([]string{"done"}, len(spec.Initial))
				b, _ := new(big.Int).SetString(strings.TrimSpace(fmt.Sprint(evalParams(tc.bound, map[string]int64{"N": n}))), 10)
				if l < 0 || int64(l) > b.Int64() {
					t.Errorf("AUDIT: Within(%v) Proven but N=%d takes %d events", tc.bound, n, l)
				}
			}
		}
		t.Logf("Within(%v): %s", tc.bound, v.Status)
	}
}

func evalParams(e symbolic.Expr, p map[string]int64) *big.Int {
	r := new(big.Int).Set(e.Const())
	for _, n := range e.Names() {
		r.Add(r, new(big.Int).Mul(e.Coef(n), big.NewInt(p[n])))
	}
	return r
}

func TestSymStuckStateBlocksTerminationAndWithin(t *testing.T) {
	// run -> done needs c = 0 exactly, but dec goes by 2 from N: odd N gets stuck at c = 1 (over Z), and over Q a
	// ranking exists (c decreases by 2). No ranking function can hide the stuck state.
	m := countdown()
	m.Transitions[0].Guard = []symbolic.Constraint{jGe(jV("c"), jK(2))}
	m.Transitions[0].Update = map[string]symbolic.Expr{"c": jV("c").Plus(-2)}
	trep, err := symbolic.Terminates(m, nil, symbolic.Options{})
	if err != nil {
		t.Fatal(err)
	}
	for _, claim := range []string{symbolic.ClaimTerminates, symbolic.ClaimFairTerminates, symbolic.ClaimTargetReachable} {
		v := ssVerdict(t, trep, claim)
		if v.Status == symbolic.Proven {
			t.Errorf("AUDIT: %s Proven with a stuck state at odd N", claim)
		}
		if v.Status == symbolic.Disproven {
			states := ssReplay(t, m, v.Counterexample)
			if last := states[len(states)-1]; last.Loc == "done" {
				t.Errorf("stuck counterexample ends in the target")
			}
		}
	}
	wrep, err := symbolic.Within(m, nil, jV("N").Plus(10), symbolic.Options{})
	if err != nil {
		t.Fatal(err)
	}
	if v := ssVerdict(t, wrep, symbolic.ClaimWithin(jV("N").Plus(10))); v.Status == symbolic.Proven {
		t.Errorf("AUDIT: Within Proven with a stuck state")
	}
}

// Termination that holds over Z only because of parity: c steps by 2 from 2N to 0; over Q, "fin" needs c = 0 and
// c - 2 >= 0 bounds the loop: Proven, and verified exhaustively.
func TestSymTerminationExhaustive(t *testing.T) {
	m := countdown()
	m.Init[0].Set["c"] = jV("N").Times(2)
	m.Transitions[0].Guard = []symbolic.Constraint{jGe(jV("c"), jK(2))}
	m.Transitions[0].Update = map[string]symbolic.Expr{"c": jV("c").Plus(-2)}
	trep, err := symbolic.Terminates(m, nil, symbolic.Options{})
	if err != nil {
		t.Fatal(err)
	}
	ssExhaustiveProven(t, m, trep, 8)
	t.Logf("even countdown: %s (%s)", ssVerdict(t, trep, symbolic.ClaimTerminates).Status, ssVerdict(t, trep, symbolic.ClaimTerminates).Reason)
}

// ssExhaustiveProven checks every Proven verdict of rep against exhaustive exploration for N (or every parameter)
// in 0..maxParam: properties hold in every reachable state; termination: no cycle and no stuck state outside the
// target (on complete explorations).
func ssExhaustiveProven(t *testing.T, m *symbolic.Model, rep *symbolic.Report, maxParam int64) {
	t.Helper()
	var params []map[string]int64
	var rec func(i int, cur map[string]int64)
	rec = func(i int, cur map[string]int64) {
		if i == len(m.Params) {
			c := map[string]int64{}
			for k, v := range cur {
				c[k] = v
			}
			params = append(params, c)
			return
		}
		for v := int64(-2); v <= maxParam; v++ {
			cur[m.Params[i]] = v
			rec(i+1, cur)
		}
	}
	rec(0, map[string]int64{})
	target := m.DefaultTarget()
	if rep.Certificate != nil && rep.Certificate.Termination != nil {
		target = rep.Certificate.Termination.Target
	}
	for _, p := range params {
		g := ssExplore(t, m, p, 20000)
		if g == nil {
			continue
		}
		for _, v := range rep.Verdicts {
			if v.Status != symbolic.Proven {
				continue
			}
			switch {
			case v.Claim == symbolic.ClaimDeterministic:
				if g.panicked != nil {
					if err, ok := g.panicked.(error); !ok || !errors.Is(err, symbolic.ErrOverflow) {
						t.Errorf("AUDIT UNSOUND: deterministic Proven but the reducer panicked at %v: %v", p, g.panicked)
					}
				}
			case strings.HasPrefix(v.Claim, "property: "):
				name := strings.TrimPrefix(v.Claim, "property: ")
				pi := slices.IndexFunc(m.Properties, func(q symbolic.Property) bool { return q.Name == name })
				for _, s := range g.states {
					if err := m.Holds(m.Properties[pi], s); err != nil {
						t.Errorf("AUDIT UNSOUND: %s Proven but %v at %v: %v", v.Claim, p, s, err)
						return
					}
				}
			case v.Claim == symbolic.ClaimTerminates || v.Claim == symbolic.ClaimFairTerminates || v.Claim == symbolic.ClaimTargetReachable:
				if !g.complete {
					continue
				}
				if g.cycleOutside(target) && v.Claim == symbolic.ClaimTerminates {
					t.Errorf("AUDIT UNSOUND: %s Proven but %v has a cycle outside %v", v.Claim, p, target)
				}
				if i := g.stuckOutside(target); i >= 0 {
					t.Errorf("AUDIT UNSOUND: %s Proven but %v is stuck at %v", v.Claim, p, g.states[i])
				}
			}
		}
	}
}

// ---------------------------------------------------------------------------------------------------------------
// 6. Random models: every Proven claim is checked by exhaustive exploration on several instances, every
// Disproven counterexample replays.

func randModel(rng *rand.Rand, id int) *symbolic.Model {
	locs := []string{"a", "b", "c", "end"}
	vars := []string{"x", "y"}
	term := func() symbolic.Expr {
		switch rng.IntN(5) {
		case 0:
			return jK(int64(rng.IntN(5) - 2))
		case 1:
			return jV("N").Plus(int64(rng.IntN(3) - 1))
		case 2:
			return jV(vars[rng.IntN(2)]).Plus(int64(rng.IntN(5) - 2))
		case 3:
			return jV(vars[rng.IntN(2)]).Times(int64(rng.IntN(3) + 1)).Sub(jV("N"))
		}
		return jV("x").Add(jV("y")).Plus(int64(rng.IntN(3) - 1))
	}
	cons := func() symbolic.Constraint {
		switch rng.IntN(4) {
		case 0:
			return jEq(jV(vars[rng.IntN(2)]), term())
		case 1:
			return jLt(jV(vars[rng.IntN(2)]), term())
		}
		return jLe(term(), term())
	}
	m := &symbolic.Model{
		Name: fmt.Sprintf("rand-%d", id), Params: []string{"N"}, Vars: vars,
		Assume:    []symbolic.Constraint{jGe(jV("N"), jK(0)), jLe(jV("N"), jK(int64(3+rng.IntN(4))))}, // finite instances
		Locations: locs,
		Init:      []symbolic.Init{{Loc: "a", Set: map[string]symbolic.Expr{"x": jK(0), "y": jV("N")}}},
		Terminal:  []string{"end"},
	}
	evs := []string{"p", "q", "r"}
	nt := 3 + rng.IntN(5)
	for i := 0; i < nt; i++ {
		from := locs[rng.IntN(3)]
		tr := symbolic.Transition{Event: fmt.Sprintf("%s%d", evs[rng.IntN(3)], i), From: from, To: locs[rng.IntN(4)], Update: map[string]symbolic.Expr{}}
		for g := rng.IntN(3); g > 0; g-- {
			tr.Guard = append(tr.Guard, cons())
		}
		// keep variables bounded so instances are finite: clamp via guards 0 <= v <= N+2 after the update
		for _, v := range vars {
			if rng.IntN(2) == 0 {
				e := term()
				tr.Update[v] = e
				tr.Guard = append(tr.Guard, jGe(e, jK(-2)), jLe(e, jV("N").Plus(2)))
			}
		}
		m.Transitions = append(m.Transitions, tr)
	}
	for i := 0; i < 3; i++ {
		p := symbolic.Property{Name: fmt.Sprintf("p%d", i), Must: []symbolic.Constraint{cons()}}
		if rng.IntN(2) == 0 {
			p.At = []string{locs[rng.IntN(4)]}
		}
		m.Properties = append(m.Properties, p)
	}
	return m
}

func TestSymRandomModelsSoundness(t *testing.T) {
	n := 20
	if os.Getenv("AUDIT_HEAVY") != "" {
		n = 300
	}
	rng := rand.New(rand.NewPCG(2026, 11))
	stats := map[string]int{}
	for id := 0; id < n; id++ {
		m := randModel(rng, id)
		if m.Validate() != nil {
			stats["invalid"]++
			continue
		}
		for _, run := range []func() (*symbolic.Report, error){
			func() (*symbolic.Report, error) { return symbolic.Check(m, symbolic.Options{MaxStates: 3000}) },
			func() (*symbolic.Report, error) {
				return symbolic.Terminates(m, nil, symbolic.Options{MaxStates: 3000})
			},
			func() (*symbolic.Report, error) {
				return symbolic.Within(m, nil, jV("N").Times(4).Plus(4), symbolic.Options{MaxStates: 3000})
			},
		} {
			var rep *symbolic.Report
			var err error
			var p any
			func() {
				defer func() { p = recover() }()
				rep, err = run()
			}()
			if p != nil {
				stats["panic"]++
				t.Errorf("AUDIT: %s: the checker panicked: %v", m.Name, p)
				continue
			}
			if err != nil {
				stats["error"]++
				t.Logf("%s: error %v", m.Name, err)
				continue
			}
			for _, v := range rep.Verdicts {
				claim := v.Claim
				if strings.HasPrefix(claim, "property: ") {
					claim = "property"
				} else if strings.HasPrefix(claim, "every execution reaches the target within") {
					claim = "within"
				}
				stats[claim+"="+v.Status.String()]++
				if v.Status == symbolic.Disproven && v.Counterexample != nil {
					ssReplay(t, m, v.Counterexample)
				}
			}
			if rep.Certificate != nil {
				if err := symbolic.CheckCertificate(m, rep.Certificate); err != nil {
					t.Errorf("%s: certificate rejected: %v", m.Name, err)
				}
			}
			ssExhaustiveProven(t, m, rep, 6)
			// Within: the bound, exhaustively
			for _, v := range rep.Verdicts {
				if v.Status != symbolic.Proven || !strings.HasPrefix(v.Claim, "every execution reaches the target within") {
					continue
				}
				for nn := int64(0); nn <= 6; nn++ {
					g := ssExplore(t, m, map[string]int64{"N": nn}, 20000)
					if g == nil || !g.complete {
						continue
					}
					spec, _ := m.Spec(map[string]int64{"N": nn})
					l := g.longestOutside(m.DefaultTarget(), len(spec.Initial))
					if l < 0 || int64(l) > 4*nn+4 {
						t.Errorf("AUDIT UNSOUND: %s Within(4N+4) Proven, N=%d takes %d", m.Name, nn, l)
					}
				}
			}
		}
	}
	t.Logf("random models: %v", stats)
}

// ---------------------------------------------------------------------------------------------------------------
// 7. Robustness: a reducer that overflows (ErrOverflow) on a searched instance must leave the claim Unknown, as
// exploreSafely does for macchina.Explore; it must not crash the checker.

func overflowingGuardModel() *symbolic.Model {
	return &symbolic.Model{
		Name: "guard overflow", Params: []string{"N"}, Vars: []string{"x"},
		Assume:    []symbolic.Constraint{jGe(jV("N"), jK(0))},
		Locations: []string{"loop", "done"},
		// x = N·2^60 fits int64 for N <= 7; the guard 8x <= 0 leaves int64 for N >= 1
		Init: []symbolic.Init{{Loc: "loop", Set: map[string]symbolic.Expr{"x": jV("N").Times(1 << 60)}}},
		Transitions: []symbolic.Transition{
			{Event: "spin", From: "loop", To: "loop"}, // an infinite run: termination is false
			{Event: "chk", From: "loop", To: "done", Guard: []symbolic.Constraint{jLe(jV("x").Times(8), jK(0))}},
		},
		Terminal:   []string{"done"},
		Properties: []symbolic.Property{{Name: "x>=0", Must: []symbolic.Constraint{jGe(jV("x"), jK(0))}}},
	}
}

func TestSymOverflowDuringRefutationDoesNotCrash(t *testing.T) {
	m := overflowingGuardModel()
	var found []string
	for name, run := range map[string]func() (*symbolic.Report, error){
		"Check":      func() (*symbolic.Report, error) { return symbolic.Check(m, symbolic.Options{}) },
		"Terminates": func() (*symbolic.Report, error) { return symbolic.Terminates(m, nil, symbolic.Options{}) },
		"Within":     func() (*symbolic.Report, error) { return symbolic.Within(m, nil, jV("N"), symbolic.Options{}) },
	} {
		var rep *symbolic.Report
		var err error
		var p any
		func() {
			defer func() { p = recover() }()
			rep, err = run()
		}()
		if p != nil {
			found = append(found, fmt.Sprintf("%s panics: %v", name, p))
			continue
		}
		if err != nil {
			t.Logf("%s: error %v", name, err)
			continue
		}
		for _, v := range rep.Verdicts {
			t.Logf("%s: %s %s", name, v.Claim, v.Status)
		}
	}
	if len(found) > 0 {
		t.Errorf("REGRESSION (fixed finding) (low, robustness): %v on a model whose reducer overflows in a guard on a searched "+
			"instance (verify.go refuteSettle calls the compiled machine's events() outside a recover)", found)
	}
}

// ---------------------------------------------------------------------------------------------------------------
// 8. Fairness: "every fair execution reaches the target" is Disproven only by a lasso that is fair by the model's
// Answers (checked here independently), and a storm while a command is pending never disproves it.

func fairnessModel(answerInLoop bool) *symbolic.Model {
	m := &symbolic.Model{
		Name: "fetch", Vars: []string{"n"}, Locations: []string{"idle", "wait", "done"},
		Init: []symbolic.Init{{Loc: "idle", Set: map[string]symbolic.Expr{"n": jK(0)}}},
		Transitions: []symbolic.Transition{
			{Event: "req", From: "idle", To: "wait", Outputs: []symbolic.Output{{Kind: macchina.KindCommand, Name: "Fetch"}}},
			{Event: "tick", From: "wait", To: "wait"}, // a storm while Fetch is pending
			{Event: "ok", From: "wait", To: "done"},
		},
		Terminal: []string{"done"},
		Answers:  map[string][]string{"Fetch": {"ok", "err"}},
	}
	if answerInLoop { // err answers Fetch and goes back to idle, which asks again: a fair cycle
		m.Transitions = append(m.Transitions, symbolic.Transition{Event: "err", From: "wait", To: "idle"})
	}
	return m
}

func fairByAnswers(m *symbolic.Model, cx *symbolic.Counterexample) bool {
	loop := cx.Trace.Steps[cx.Trace.LoopFrom:]
	for cmd, evs := range m.Answers {
		requested, answered := false, false
		for _, st := range loop {
			answered = answered || slices.Contains(evs, string(st.Event))
			for _, o := range st.Outputs {
				requested = requested || string(o.Kind) == "command" && o.Name == cmd
			}
		}
		pending := 0 // pending at the loop's start
		for _, st := range cx.Trace.Steps[:cx.Trace.LoopFrom] {
			if slices.Contains(evs, string(st.Event)) && pending > 0 {
				pending--
			}
			for _, o := range st.Outputs {
				if string(o.Kind) == "command" && o.Name == cmd {
					pending++
				}
			}
		}
		if !answered && (requested || pending > 0) {
			return false
		}
	}
	return true
}

func TestSymFairTerminationOnlyByFairLassos(t *testing.T) {
	for _, fairLoop := range []bool{false, true} {
		m := fairnessModel(fairLoop)
		rep, err := symbolic.Terminates(m, nil, symbolic.Options{})
		if err != nil {
			t.Fatal(err)
		}
		all := ssVerdict(t, rep, symbolic.ClaimTerminates)
		fair := ssVerdict(t, rep, symbolic.ClaimFairTerminates)
		settle := ssVerdict(t, rep, symbolic.ClaimTargetReachable)
		t.Logf("fair loop %v: all=%s fair=%s settle=%s", fairLoop, all.Status, fair.Status, settle.Status)
		if all.Status != symbolic.Disproven {
			t.Errorf("the tick storm should disprove termination")
		}
		if fair.Status == symbolic.Disproven {
			states := ssReplay(t, m, fair.Counterexample)
			if fair.Counterexample.Trace.LoopFrom < 0 || ssKey(states[fair.Counterexample.Trace.LoopFrom]) != ssKey(states[len(states)-1]) {
				t.Errorf("fair counterexample is not a lasso")
			}
			if !fairByAnswers(m, fair.Counterexample) {
				t.Errorf("AUDIT: fair termination Disproven by an unfair lasso: %+v", fair.Counterexample.Trace)
			}
		}
		if !fairLoop && fair.Status == symbolic.Disproven {
			t.Errorf("AUDIT: only unfair storms exist, yet fair termination is Disproven")
		}
		if settle.Status == symbolic.Disproven {
			t.Errorf("AUDIT: the target is reachable from every state, yet AG EF is Disproven")
		}
	}
}

// randTermModel: counters that mostly go down, so that termination and bounds are often provable; random
// increments and missing exits make some models non-terminating or stuck. Every instance is finite.
func randTermModel(rng *rand.Rand, id int) *symbolic.Model {
	locs := []string{"a", "b", "end"}
	m := &symbolic.Model{
		Name: fmt.Sprintf("term-%d", id), Params: []string{"N"}, Vars: []string{"x", "y"},
		Assume:    []symbolic.Constraint{jGe(jV("N"), jK(0)), jLe(jV("N"), jK(6))},
		Locations: locs,
		Init:      []symbolic.Init{{Loc: "a", Set: map[string]symbolic.Expr{"x": jV("N"), "y": jV("N")}}},
		Terminal:  []string{"end"},
	}
	add := func(tr symbolic.Transition) {
		tr.Event = fmt.Sprintf("%s%d", tr.Event, len(m.Transitions))
		m.Transitions = append(m.Transitions, tr)
	}
	for _, l := range locs[:2] {
		if rng.IntN(10) < 8 {
			add(symbolic.Transition{Event: "quit", From: l, To: "end", Guard: []symbolic.Constraint{jLe(jV("x"), jK(int64(rng.IntN(2))))}})
			add(symbolic.Transition{Event: "quit", From: l, To: "end", Guard: []symbolic.Constraint{jGe(jV("x"), jK(1))}})
		}
	}
	for i := 3 + rng.IntN(4); i > 0; i-- {
		from, to := locs[rng.IntN(2)], locs[rng.IntN(2)]
		switch rng.IntN(5) {
		case 0, 1: // x down, y reset or kept
			up := map[string]symbolic.Expr{"x": jV("x").Plus(-1)}
			if rng.IntN(2) == 0 {
				up["y"] = jV("N")
			}
			add(symbolic.Transition{Event: "dx", From: from, To: to, Guard: []symbolic.Constraint{jGe(jV("x"), jK(1))}, Update: up})
		case 2:
			add(symbolic.Transition{Event: "dy", From: from, To: to, Guard: []symbolic.Constraint{jGe(jV("y"), jK(1))}, Update: map[string]symbolic.Expr{"y": jV("y").Plus(-1)}})
		case 3: // bounded increase: may create a cycle
			add(symbolic.Transition{Event: "iy", From: from, To: to, Guard: []symbolic.Constraint{jLe(jV("y"), jV("N").Plus(-1))}, Update: map[string]symbolic.Expr{"y": jV("y").Plus(1)}})
		case 4: // move without change: a cycle unless from != to and the way back decreases
			add(symbolic.Transition{Event: "mv", From: from, To: to, Guard: []symbolic.Constraint{jGe(jV("x").Add(jV("y")), jK(int64(rng.IntN(3))))}})
		}
	}
	return m
}

func TestSymRandomTerminationSoundness(t *testing.T) {
	n := 40
	if os.Getenv("AUDIT_HEAVY") != "" {
		n = 400
	}
	rng := rand.New(rand.NewPCG(5, 2026))
	stats := map[string]int{}
	for id := 0; id < n; id++ {
		m := randTermModel(rng, id)
		bound := jV("N").Times(int64(1 + rng.IntN(3))).Plus(int64(rng.IntN(3)))
		trep, err := symbolic.Terminates(m, nil, symbolic.Options{})
		if err != nil {
			t.Fatalf("%s: %v", m.Name, err)
		}
		wrep, err := symbolic.Within(m, nil, bound, symbolic.Options{})
		if err != nil {
			t.Fatalf("%s: %v", m.Name, err)
		}
		for _, rep := range []*symbolic.Report{trep, wrep} {
			if rep.Certificate != nil {
				if err := symbolic.CheckCertificate(m, rep.Certificate); err != nil {
					t.Errorf("%s: certificate rejected: %v", m.Name, err)
				}
			}
			for _, v := range rep.Verdicts {
				c := v.Claim
				if strings.HasPrefix(c, "every execution reaches the target within") {
					c = "within"
				}
				stats[c+"="+v.Status.String()]++
				if v.Status == symbolic.Disproven {
					ssReplay(t, m, v.Counterexample)
				}
			}
		}
		for nn := int64(0); nn <= 6; nn++ {
			g := ssExplore(t, m, map[string]int64{"N": nn}, 20000)
			if !g.complete {
				t.Fatalf("%s N=%d incomplete", m.Name, nn)
			}
			target := m.DefaultTarget()
			cyc, stuck := g.cycleOutside(target), g.stuckOutside(target) >= 0
			// AG EF: every state can reach the target
			can := make([]bool, len(g.states))
			for i, s := range g.states {
				can[i] = slices.Contains(target, s.Loc)
			}
			for ch := true; ch; {
				ch = false
				for i := range g.states {
					if !can[i] && slices.ContainsFunc(g.succ[i], func(j int) bool { return can[j] }) {
						can[i], ch = true, true
					}
				}
			}
			settles := !slices.Contains(can, false)
			spec, _ := m.Spec(map[string]int64{"N": nn})
			longest := g.longestOutside(target, len(spec.Initial))
			b := evalParams(bound, map[string]int64{"N": nn}).Int64()
			for _, v := range trep.Verdicts {
				truth := map[string]bool{symbolic.ClaimTerminates: !cyc && !stuck, symbolic.ClaimFairTerminates: !stuck || !cyc && !stuck, symbolic.ClaimTargetReachable: settles}[v.Claim]
				if v.Claim == symbolic.ClaimFairTerminates {
					truth = !stuck && !cyc // no Answers in these models: every lasso is fair
				}
				if v.Status == symbolic.Proven && !truth {
					t.Errorf("AUDIT UNSOUND: %s: %s Proven, false at N=%d", m.Name, v.Claim, nn)
				}
				if v.Status == symbolic.Disproven && v.Counterexample.Params["N"] == nn && truth {
					t.Errorf("AUDIT: %s: %s Disproven at N=%d, where it holds", m.Name, v.Claim, nn)
				}
			}
			if v := wrep.Verdicts[0]; v.Status == symbolic.Disproven && v.Counterexample.Params["N"] == nn && !stuck && longest >= 0 && int64(longest) <= b {
				t.Errorf("AUDIT: %s: %s Disproven at N=%d, where it holds (longest %d)", m.Name, v.Claim, nn, longest)
			}
			if v := wrep.Verdicts[0]; v.Status == symbolic.Proven && (stuck || longest < 0 || int64(longest) > b) {
				t.Errorf("AUDIT UNSOUND: %s: %s Proven, N=%d takes %d (stuck %v)", m.Name, v.Claim, nn, longest, stuck)
			}
		}
	}
	t.Logf("random terminating models: %v", stats)
}

// ---------------------------------------------------------------------------------------------------------------
// 9. Untrusted certificate input: decoding a certificate (the checker's input) must fail with an error, never panic.

func TestSymCertificateDecodingNeverPanics(t *testing.T) {
	var found []string
	for _, js := range []string{
		`{"model":"x","invariant":{"all":[{"e":{"c":{"x":null},"k":0}}]},"obligations":{}}`,
		`{"model":"x","invariant":{"all":[{"e":{"c":{"x":1}}}]},"obligations":{}}`,
		`{"model":"x","invariant":{},"obligations":{"init/0/0":{"y":null}}}`,
	} {
		var c symbolic.Certificate
		var p any
		func() {
			defer func() { p = recover() }()
			if err := json.Unmarshal([]byte(js), &c); err == nil {
				m := counterModel()
				c.Model = m.Hash()
				_ = symbolic.CheckCertificate(m, &c)
			}
		}()
		if p != nil {
			found = append(found, fmt.Sprintf("%s: %v", js, p))
		}
	}
	if len(found) > 0 {
		t.Errorf("REGRESSION (fixed finding) (low, robustness): decoding/checking an untrusted certificate panics: %v "+
			"(Expr.UnmarshalJSON calls Sign on a nil *big.Int coefficient)", found)
	}
}
