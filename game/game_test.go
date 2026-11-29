package game

import (
	"errors"
	"math/big"
	"math/rand/v2"
	"testing"

	"github.com/Bombatomica64/macchina/lp"
)

// The paper's two-state example (Section 6.3): discount 1/2, Max at A and Min at B choose between staying and
// moving. v = (3/2, 1/2), Max stays, Min moves.
func paperTwoState() *Arena {
	a := New()
	A := a.AddVertex(Max, "A")
	B := a.AddVertex(Min, "B")
	a.AddEdge(A, A, lp.R("3/4"), "stay")
	a.AddEdge(A, B, lp.R("0"), "move")
	a.AddEdge(B, B, lp.R("1"), "stay")
	a.AddEdge(B, A, lp.R("-1/4"), "move")
	return a
}

func TestPaperTwoStateBothMethods(t *testing.T) {
	a := paperTwoState()
	for _, m := range []Method{StrategyIteration, Halving} {
		s, err := Solve(a, Objective{Kind: Discounted, Lambda: lp.R("1/2")}, Options{Method: m})
		if err != nil {
			t.Fatal(err)
		}
		if s.Values[0].Cmp(lp.R("3/2")) != 0 || s.Values[1].Cmp(lp.R("1/2")) != 0 {
			t.Fatalf("%s: values %v", m, s.Values)
		}
		if a.Edge(s.MaxStrategy[0]).Label != "stay" || a.Edge(s.MinStrategy[1]).Label != "move" {
			t.Fatalf("%s: strategies %v %v", m, s.MaxStrategy, s.MinStrategy)
		}
		if m == Halving && (s.Stats.Iterations == 0 || s.Stats.LPs == 0) {
			t.Fatalf("halving did not iterate: %+v", s.Stats)
		}
		t.Logf("%s: %+v", m, s.Stats)
	}
}

// Planted defects: a perturbed value, a suboptimal strategy, a forged bias each make Check fail.
func TestCheckRejectsTampering(t *testing.T) {
	rng := rand.New(rand.NewPCG(11, 12))
	rejected := map[string]int{}
	for trial := 0; trial < 30; trial++ {
		n := 3 + rng.IntN(3)
		a := randomArena(rng, n, 3, trial%2 == 0)
		for _, obj := range []Objective{
			{Kind: Discounted, Lambda: big.NewRat(3, 4)},
			{Kind: StochasticReach, Target: []int{0}},
			{Kind: MeanPayoff},
			{Kind: Parity},
		} {
			if !a.Deterministic() && (obj.Kind == Parity || obj.Kind == MeanPayoff && trial%4 != 0) {
				continue
			}
			s, err := Solve(a, obj, Options{})
			if err != nil {
				t.Fatal(err)
			}
			// a perturbed value
			bad := *s
			bad.Values = append([]*big.Rat(nil), s.Values...)
			v := rng.IntN(n)
			if obj.Kind == Parity {
				bad.Values[v] = new(big.Rat).Sub(big.NewRat(1, 1), s.Values[v])
			} else {
				bad.Values[v] = new(big.Rat).Add(s.Values[v], big.NewRat(1, 7))
			}
			if Check(a, obj, Probabilistic, &bad) == nil {
				t.Fatalf("trial %d %s: perturbed value accepted", trial, obj.Kind)
			}
			rejected[string(obj.Kind)+"/value"]++
			// every alternative strategy at one vertex: if it changes the oracle value it must be rejected
			for u := 0; u < n; u++ {
				o := a.Owner(u)
				if o == Random {
					continue
				}
				for _, e := range a.Out(u) {
					alt := *s
					alt.MaxStrategy = append(Strategy(nil), s.MaxStrategy...)
					alt.MinStrategy = append(Strategy(nil), s.MinStrategy...)
					if o == Max {
						if e == s.MaxStrategy[u] {
							continue
						}
						alt.MaxStrategy[u] = e
					} else {
						if e == s.MinStrategy[u] {
							continue
						}
						alt.MinStrategy[u] = e
					}
					if Check(a, obj, Probabilistic, &alt) != nil {
						rejected[string(obj.Kind)+"/strategy"]++
						continue
					}
					// accepted: then the altered strategy must really be optimal (oracle on the fixed strategy)
					fixedOptimal(t, a, obj, alt, s.Values)
				}
			}
		}
	}
	t.Logf("rejected tamperings: %v", rejected)
	for _, k := range []string{"discounted/strategy", "stochastic_reach/strategy", "meanpayoff/strategy", "parity/strategy"} {
		if rejected[k] == 0 {
			t.Errorf("no %s tampering was ever rejected: the checker may ignore strategies", k)
		}
	}
}

// fixedOptimal asserts that, with alt's strategies, Max guarantees at least and Min at most the values (by the
// oracle restricted to the fixed strategy).
func fixedOptimal(t *testing.T, a *Arena, obj Objective, alt Solution, vals []*big.Rat) {
	t.Helper()
	for _, tt := range oracleStrategies(a, Min) {
		p := payoff(a, obj, alt.MaxStrategy, tt)
		for v := range vals {
			if p[v].Cmp(vals[v]) < 0 {
				t.Fatalf("%s: checker accepted a Max strategy that guarantees %s < %s at %d", obj.Kind, p[v].RatString(), vals[v].RatString(), v)
			}
		}
	}
	for _, s := range oracleStrategies(a, Max) {
		p := payoff(a, obj, s, alt.MinStrategy)
		for v := range vals {
			if p[v].Cmp(vals[v]) > 0 {
				t.Fatalf("%s: checker accepted a Min strategy that concedes %s > %s at %d", obj.Kind, p[v].RatString(), vals[v].RatString(), v)
			}
		}
	}
}

func TestValidation(t *testing.T) {
	a := New()
	r := a.AddVertex(Random, "r")
	x := a.AddVertex(Max, "x")
	a.AddRandomEdge(r, x, nil, lp.R("1/2"), "")
	a.AddRandomEdge(r, r, nil, lp.R("1/3"), "")
	a.AddEdge(x, x, nil, "")
	if err := a.Validate(); !errors.Is(err, ErrInvalid) || !errors.Is(err, lp.ErrUnsupported) {
		t.Fatalf("probabilities summing to 5/6 accepted: %v", err)
	}
	b := New()
	b.AddVertex(Min, "dead")
	if err := b.Validate(); err == nil {
		t.Fatal("vertex without edges accepted")
	}
	if _, err := Solve(paperTwoState(), Objective{Kind: Discounted, Lambda: lp.R("1")}, Options{}); !errors.Is(err, lp.ErrUnsupported) {
		t.Fatalf("lambda = 1 accepted: %v", err)
	}
	for _, bad := range []string{
		`{"kind":"game","objective":"meanpayoff","vertices":[{"id":0,"owner":"max"}],"edges":[{"from":0,"to":0,"weight":"0.5"}]}`,
		`{"kind":"game","objective":"meanpayoff","vertices":[{"id":0,"owner":"boss"}],"edges":[{"from":0,"to":0,"weight":"1"}]}`,
		`{"kind":"game","objective":"meanpayoff","vertices":[{"id":0,"owner":"max"}],"edges":[]}`,
		`{"kind":"game","objective":"meanpayoff","vertices":[{"id":0,"owner":"max","weight":"1"}],"edges":[{"from":0,"to":0,"weight":"1"}]}`,
	} {
		if _, _, _, err := ParseGame([]byte(bad)); !errors.Is(err, lp.ErrUnsupported) {
			t.Errorf("%s: want ErrUnsupported, got %v", bad, err)
		}
	}
}

// A retry loop exported from an explored state graph: the environment may fail a request; the controller decides
// whether to retry or give up. Max (controller) can reach "done" surely only if failures are finitely many — so
// surely it cannot (the environment fails for ever), but with a fair coin for failures it reaches done with
// probability 1, and mean payoff counts the cost of attempts.
func TestFromGraph(t *testing.T) {
	const (
		idle = iota
		waiting
		failed
		done
		gaveUp
	)
	g := Graph{States: 5, Labels: []string{"idle", "waiting", "failed", "done", "gave-up"}, Transitions: []Transition{
		{idle, waiting, "send", lp.R("-1")},
		{waiting, done, "ok", nil},
		{waiting, failed, "error", nil},
		{failed, waiting, "retry", lp.R("-1")},
		{failed, gaveUp, "give-up", nil},
		{done, done, "tick", nil},
		{gaveUp, gaveUp, "tick", nil},
	}}
	controllable := map[string]bool{"retry": true, "give-up": true, "send": true}
	envSure := Classification{Owner: func(e string) Owner {
		if controllable[e] {
			return Max
		}
		return Min
	}}
	x, err := FromGraph(g, envSure)
	if err != nil {
		t.Fatal(err)
	}
	if x.Arena.NumVertices() != 5 || x.Arena.Owner(x.StateVertex[waiting]) != Min || x.Arena.Owner(x.StateVertex[failed]) != Max {
		t.Fatalf("unexpected arena shape")
	}
	reach := Objective{Kind: Reachability, Target: x.Vertices([]int{done})}
	s, err := Solve(x.Arena, reach, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if s.Wins(x.StateVertex[idle]) {
		t.Fatal("an environment that fails for ever should defeat sure reachability")
	}
	coin := Classification{Owner: func(e string) Owner {
		switch {
		case controllable[e]:
			return Max
		case e == "ok" || e == "error":
			return Random
		}
		return Min
	}, Prob: func(Transition) *big.Rat { return big.NewRat(1, 2) }}
	x2, err := FromGraph(g, coin)
	if err != nil {
		t.Fatal(err)
	}
	s2, err := Solve(x2.Arena, Objective{Kind: Reachability, Target: x2.Vertices([]int{done})}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if s2.Values[x2.StateVertex[idle]].Cmp(big.NewRat(1, 1)) != 0 {
		t.Fatalf("with a fair coin, retrying reaches done with probability 1, got %s", s2.Values[x2.StateVertex[idle]].RatString())
	}
	if lbl := x2.Arena.Edge(s2.MaxStrategy[x2.StateVertex[failed]]).Label; lbl != "retry" {
		t.Fatalf("the controller should retry, chose %q", lbl)
	}
	// a mixed state: the environment schedules, the controller acts through an auxiliary vertex
	g.Transitions = append(g.Transitions, Transition{waiting, gaveUp, "cancel", nil})
	controllable["cancel"] = true
	x3, err := FromGraph(g, envSure)
	if err != nil {
		t.Fatal(err)
	}
	if x3.Arena.NumVertices() != 6 || x3.Arena.Owner(x3.StateVertex[waiting]) != Min {
		t.Fatalf("mixed state should be a Min vertex with one auxiliary Max vertex")
	}
	for e := 0; e < x3.Arena.NumEdges(); e++ {
		if ti := x3.EdgeTransition[e]; ti >= 0 && g.Transitions[ti].Event != x3.Arena.Edge(e).Label {
			t.Fatalf("edge %d maps to transition %d with a different event", e, ti)
		}
	}
	g.Transitions = g.Transitions[:1]
	if _, err := FromGraph(g, envSure); !errors.Is(err, lp.ErrUnsupported) {
		t.Fatalf("deadlocked states accepted without SelfLoopDeadlocks: %v", err)
	}
	envSure.SelfLoopDeadlocks = true
	if _, err := FromGraph(g, envSure); err != nil {
		t.Fatal(err)
	}
}

// The certificates LP backend works under the game solvers too (MDP and bias LPs through the paper's pipeline).
func TestCertificatesBackendUnderGames(t *testing.T) {
	a := paperTwoState()
	s, err := Solve(a, Objective{Kind: Discounted, Lambda: lp.R("1/2")}, Options{Method: Halving, LP: lp.Options{Backend: lp.Certificates}})
	if err != nil {
		t.Fatal(err)
	}
	if s.Values[0].Cmp(lp.R("3/2")) != 0 {
		t.Fatalf("value %s", s.Values[0].RatString())
	}
	t.Logf("LP stats through the certificates backend: %+v", s.Stats.LP)
}
