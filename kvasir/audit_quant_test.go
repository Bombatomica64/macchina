package kvasir

// Audit (splp/audit-games): the quantitative layer: the acyclic solver on cyclic input, the probabilities' parsing,
// and QuantOptions.Among's claim.

import (
	"errors"
	"math/big"
	"strings"
	"testing"
)

func qa(owners []Owner, edges map[int][]QEdge) *QArena {
	q := &QArena{Owner: owners, Out: make([][]QEdge, len(owners)), Target: make([]bool, len(owners)), Init: []int{0}}
	for v, out := range edges {
		for _, e := range out {
			if e.Weight == nil {
				e.Weight = new(big.Rat)
			}
			q.Out[v] = append(q.Out[v], e)
		}
	}
	return q
}

// CONFIRMED (sound): the acyclic solver refuses every cyclic shape it can't decide, with ErrCyclic: a cycle of two
// players, a cycle through a non-absorbing target, a self-loop with an exit, two disjoint cycles for the mean payoff;
// and on a System whose arena has a wait loop.
func TestAuditAcyclicSolverRefusesCycles(t *testing.T) {
	half := big.NewRat(1, 2)
	cases := []struct {
		name   string
		q      *QArena
		target []int
	}{
		{"max-min cycle", qa([]Owner{Max, Min, Min}, map[int][]QEdge{0: {{To: 1}, {To: 2}}, 1: {{To: 0}}, 2: {{To: 2}}}), []int{2}},
		{"cycle through a target", qa([]Owner{Max, Min}, map[int][]QEdge{0: {{To: 1}}, 1: {{To: 0}}}), []int{1}},
		{"self-loop with an exit", qa([]Owner{Random, Min}, map[int][]QEdge{0: {{To: 0, Prob: half}, {To: 1, Prob: half}}, 1: {{To: 1}}}), []int{1}},
	}
	for _, c := range cases {
		if _, err := (AcyclicSolver{}).StochasticReach(c.q.Conv(), c.target); !errors.Is(err, ErrCyclic) {
			t.Errorf("%s: %v", c.name, err)
		}
	}
	two := qa([]Owner{Max, Min, Min, Min, Min}, map[int][]QEdge{
		0: {{To: 1}, {To: 3}}, 1: {{To: 2}}, 2: {{To: 1}}, 3: {{To: 4}}, 4: {{To: 3}}})
	if _, err := (AcyclicSolver{}).MeanPayoff(two.Conv()); !errors.Is(err, ErrCyclic) {
		t.Errorf("two disjoint cycles: %v", err)
	}
	a, err := BuildArena(Game[hw]{Sys: hidden()}, false)
	if err != nil {
		t.Fatal(err)
	}
	_, err = SuccessProbability(a, func(w hw) bool { return w.Done }, QuantOptions{Solver: AcyclicSolver{}})
	if !errors.Is(err, ErrCyclic) {
		t.Fatalf("a wait loop: %v", err)
	}
}

// FIXED (was CONFIRMED, nit): Game.Probabilities were parsed with big.Rat.SetString, which reads a leading 0 as
// octal ("010/32" was 8/32) and accepts signs, underscores, 0x and exponents. They are now n or n/d in decimal digits,
// a leading zero decimal as written; and a distribution declared for a choice point is refused, not ignored.
func TestAuditProbabilityLeadingZeroIsOctal(t *testing.T) {
	_, _, err := parseProbabilities(map[string]map[string]string{"push": {"ok": "1/2", "transient": "010/32", "rejected": "1/4"}})
	if err == nil || !strings.Contains(err.Error(), "sum to 17/16") {
		t.Fatalf("010/32 is 10/32: %v", err)
	}
	probs, _, err := parseProbabilities(map[string]map[string]string{"push": {"ok": "1/2", "transient": "08/032", "rejected": "1/4"}})
	if err != nil || probs["push"]["transient"].Cmp(big.NewRat(1, 4)) != 0 {
		t.Fatalf("08/032 is 1/4: %v %v", err, probs)
	}
	for _, bad := range []map[string]string{{"ok": "0.5", "x": "1/2"}, {"ok": "1/2"}, {"ok": "3/2", "x": "-1/2"}, {"ok": "1", "x": "0"},
		{"ok": "1/0"}, {"ok": "+1/2", "x": "1/2"}, {"ok": "0x1/2", "x": "1/2"}, {"ok": "1_0/20", "x": "1/2"}, {"ok": "1e0"},
		{"ok": " 1/2", "x": "1/2"}, {"ok": "1/", "x": "1/1"}, {"ok": "/2", "x": "1/2"}, {"ok": "1/2/1", "x": "1/2"}} {
		if _, _, err := parseProbabilities(map[string]map[string]string{"push": bad}); err == nil {
			t.Errorf("accepted %v", bad)
		}
	}
}

// FIXED (was CONFIRMED, nit): a distribution declared for a choice point ("choose:<point>") was silently ignored (the
// choice stayed the controller's, the probabilities still listed as assumptions). It is refused.
func TestAuditDistributionOnAChoicePointIgnored(t *testing.T) {
	g := Game[iw]{Sys: chooser(1), Probabilities: map[string]map[string]string{"choose:p": {"good": "1/2", "bad": "1/2"}}}
	if _, err := BuildArena(g, false); err == nil || !strings.Contains(err.Error(), `a distribution for the choice point "p"`) {
		t.Fatalf("accepted: %v", err)
	}
}

// amongArena: Init r0 (chance, 1/2 each) to v0 or a gadget. v0 (key K1) chooses p → v1 or q → v2. v1 and v2 share the
// key K2 (same observation): at v1, x is worth 3/4 and y 1/2; at v2, x breaks the invariant (X) and y is worth 1/4.
// The gadget: chance to w1 or w2 (key K3), where c and d are each right once, so the solver's strategy is not a
// policy and the policies are enumerated. T is success, Z a consistent rest without success, X bad.
func amongArena() *GameArena[hw] {
	const (
		r0 = iota
		v0
		v1
		v2
		ra
		rb
		rc
		g
		w1
		w2
		T
		Z
		X
		n
	)
	a := &GameArena[hw]{}
	a.V = make([]GameVertex, n)
	a.Out = make([][]GameEdge, n)
	a.States = make([]SysState[hw], n)
	a.Events = make([][]SysEvent, n)
	a.Pending = make([]uint64, n)
	p := func(x, y int64) *big.Rat { return big.NewRat(x, y) }
	set := func(v int, o Owner, k VertexKind, key string, alts []string, out ...GameEdge) {
		a.V[v] = GameVertex{Kind: k, Owner: o, State: v, Alts: alts, Key: PolicyKey{Consumer: "w", Point: key, Obs: "null"}}
		a.Out[v] = out
		a.Events[v] = []SysEvent{{Kind: "deliver"}}
	}
	set(r0, Random, ChanceVertex, "", nil, GameEdge{To: v0, Prob: p(1, 2)}, GameEdge{To: g, Prob: p(1, 2)})
	set(v0, Max, ChoiceVertex, "K1", []string{"p", "q"}, GameEdge{To: v1}, GameEdge{To: v2})
	set(v1, Max, ChoiceVertex, "K2", []string{"x", "y"}, GameEdge{To: ra}, GameEdge{To: rb})
	set(v2, Max, ChoiceVertex, "K2", []string{"x", "y"}, GameEdge{To: X}, GameEdge{To: rc})
	set(ra, Random, ChanceVertex, "", nil, GameEdge{To: T, Prob: p(3, 4)}, GameEdge{To: Z, Prob: p(1, 4)})
	set(rb, Random, ChanceVertex, "", nil, GameEdge{To: T, Prob: p(1, 2)}, GameEdge{To: Z, Prob: p(1, 2)})
	set(rc, Random, ChanceVertex, "", nil, GameEdge{To: T, Prob: p(1, 4)}, GameEdge{To: Z, Prob: p(3, 4)})
	set(g, Random, ChanceVertex, "", nil, GameEdge{To: w1, Prob: p(1, 2)}, GameEdge{To: w2, Prob: p(1, 2)})
	set(w1, Max, ChoiceVertex, "K3", []string{"c", "d"}, GameEdge{To: T}, GameEdge{To: Z})
	set(w2, Max, ChoiceVertex, "K3", []string{"c", "d"}, GameEdge{To: Z}, GameEdge{To: T})
	for _, s := range []int{T, Z, X} {
		a.V[s] = GameVertex{Kind: StateVertex, Owner: Min, State: s, Settled: true, Bad: s == X}
		a.Out[s] = []GameEdge{{To: s, Event: -1}}
		a.Events[s] = nil
	}
	a.States[T].World.Done = true
	a.Init = []int{r0}
	return a
}

// CONFIRMED (overstated guarantee): QuantOptions.Among says the quantity is "optimised among the policies that keep
// the qualitative guarantee" and, on an arena without cycles, "that is exactly those policies". The enumeration,
// though, keeps per key only the alternatives every vertex of the key still offers, including vertices the policy never
// reaches: x is dropped from K2 because it is unsafe at v2, which the best policy (p, x, c) never visits. On this
// acyclic arena the answer reports 1/2 as the best policy's guarantee; (p, x, c) keeps the guarantee (CheckPolicy) and
// guarantees 5/8.
func TestAuditAmongEnumerationMissesTheBestSafePolicy(t *testing.T) {
	a := amongArena()
	among, err := SolveSettlement(&a.Arena, Adversarial, true)
	if err != nil || !among.Wins(&a.Arena) {
		t.Fatalf("among: %v", err)
	}
	success := func(w hw) bool { return w.Done }
	ans, err := SuccessProbability(a, success, QuantOptions{Solver: AcyclicSolver{}, Among: among})
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("answer: strategy value %s, policy %v (%s) value %v", ans.Value.RatString(), ans.Policy, ans.PolicySource, ans.PolicyValue)
	best := Policy{}
	for k, alt := range map[string]string{"K1": "p", "K2": "x", "K3": "c"} {
		best[PolicyKey{Consumer: "w", Point: k, Obs: "null"}] = alt
	}
	if err := a.CheckPolicy(best, SettleQuestion{Fair: Adversarial, Safe: true}); err != nil {
		t.Fatalf("(p, x, c) breaks the guarantee: %v", err)
	}
	u, err := a.Under(best)
	if err != nil {
		t.Fatal(err)
	}
	pv, err := SuccessProbability(u, success, QuantOptions{Solver: AcyclicSolver{}})
	if err != nil {
		t.Fatal(err)
	}
	if pv.Value.Cmp(big.NewRat(5, 8)) != 0 {
		t.Fatalf("(p, x, c) guarantees %s", pv.Value.RatString())
	}
	if ans.PolicyValue == nil || ans.PolicyValue.Cmp(pv.Value) >= 0 {
		t.Fatalf("fixed? reported %v, (p, x, c) %s", ans.PolicyValue, pv.Value.RatString())
	}
	t.Logf("BUG: reported best safe policy guarantees %s; the safe policy (p, x, c) guarantees %s", ans.PolicyValue.RatString(), pv.Value.RatString())
}

// loopArena: v0 (key K) chooses stay (to u, which returns to v0) or go (to Z, a consistent rest). Success (T) is out
// of reach: every value is 0, so every strategy is optimal, including "always stay", which never comes to rest.
func loopArena() *GameArena[hw] {
	const (
		v0 = iota
		u
		Z
		n
	)
	a := &GameArena[hw]{}
	a.V = make([]GameVertex, n)
	a.Out = make([][]GameEdge, n)
	a.States = make([]SysState[hw], n)
	a.Events = make([][]SysEvent, n)
	a.Pending = make([]uint64, n)
	a.V[v0] = GameVertex{Kind: ChoiceVertex, Owner: Max, State: v0, Alts: []string{"stay", "go"}, Key: PolicyKey{Consumer: "w", Point: "K", Obs: "null"}}
	a.Out[v0] = []GameEdge{{To: u}, {To: Z}}
	a.V[u] = GameVertex{Kind: StateVertex, Owner: Min, State: u}
	a.Out[u] = []GameEdge{{To: v0}}
	a.V[Z] = GameVertex{Kind: StateVertex, Owner: Min, State: Z, Settled: true}
	a.Out[Z] = []GameEdge{{To: Z, Event: -1}}
	for v := range n {
		a.Events[v] = []SysEvent{{Kind: "deliver"}}
	}
	a.Events[Z] = nil
	a.Init = []int{v0}
	return a
}

// CONFIRMED (docs overstate): docs/games-kvasir.md section 5 says that with cycles "the resulting policy is checked
// with CheckPolicy"; quantAnswer never calls it (only QuantOptions.Among's comment asks the caller to). With a cycle,
// a certified optimal strategy that stays in Among's winning region can still lose the settlement game, and is
// returned as the policy ("strategy") with no warning. Here the certified answer (CheckReach passes) is "always stay",
// which never comes to rest, though Among (Adversarial) is won by "go".
func TestAuditAmongWithCyclesReturnsALosingPolicyUnchecked(t *testing.T) {
	a := loopArena()
	among, _ := SolveSettlement(&a.Arena, Adversarial, false)
	if !among.Wins(&a.Arena) {
		t.Fatal("the settlement is lost")
	}
	ans, err := SuccessProbability(a, func(w hw) bool { return w.Done }, QuantOptions{Solver: brute{}, Among: among})
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("answer: value %s, policy %v (%s)", ans.Value.RatString(), ans.Policy, ans.PolicySource)
	err = a.CheckPolicy(ans.Policy, SettleQuestion{Fair: Adversarial})
	if err == nil {
		t.Fatal("fixed? the returned policy keeps the guarantee")
	}
	t.Logf("BUG: the returned policy loses the settlement game Among was won by: %v", err)
}

// CONFIRMED (docs overstate, minor): RetryOverhead is documented as "the worst-case long-run cost per step", cost the
// price "of each of the System's steps". The mean is over the arena's edges instead: the edge into a choice or chance
// vertex, the restart from rest into the hub and the hub's edge are steps of weight 0. With a cost of 1 on every
// System step the answer should be 1 per step (−1, negated); it is less.
func TestAuditRetryOverheadIsPerArenaEdge(t *testing.T) {
	a := mustArena(t, chooser(1))
	one := func(SysState[iw], SysEvent, SysState[iw]) int64 { return 1 }
	ans, err := RetryOverhead(a, one, QuantOptions{Solver: AcyclicSolver{}})
	if err != nil {
		t.Fatal(err)
	}
	if ans.Value.Cmp(big.NewRat(-1, 1)) == 0 {
		t.Fatal("fixed? cost 1 per step gives 1 per step")
	}
	t.Logf("cost 1 on every System step: RetryOverhead says %s per step", new(big.Rat).Neg(ans.Value).RatString())
}
