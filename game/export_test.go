package game

import (
	"errors"
	"math/big"
	"testing"

	"github.com/Bombatomica64/macchina/lp"
)

// Per-transition classification: events share one name across classes, and a state holds a controller choice and
// two independent chance groups (two members answering commands with assumed distributions). Each class becomes
// its own auxiliary vertex; the environment schedules which one acts.
func TestFromGraphPerTransition(t *testing.T) {
	const (
		s0 = iota // writer may choose (retry/abort); members p and q each answer with a distribution
		okP
		failP
		okQ
		failQ
		retried
		aborted
	)
	g := Graph{States: 7, Transitions: []Transition{
		{s0, retried, "answer", nil}, // 0: the writer's choice
		{s0, aborted, "answer", nil}, // 1: the writer's choice
		{s0, okP, "answer", nil},     // 2: member p, 3/4
		{s0, failP, "answer", nil},   // 3: member p, 1/4
		{s0, okQ, "answer", nil},     // 4: member q, 1/2
		{s0, failQ, "answer", nil},   // 5: member q, 1/2
		{okP, okP, "tick", nil},      // terminal states
		{failP, failP, "tick", nil},  //
		{okQ, okQ, "tick", nil},      //
		{failQ, failQ, "tick", nil},  //
		{retried, retried, "tick", nil},
		{aborted, aborted, "tick", nil},
	}}
	cls := map[int]Class{
		0: {Owner: Max, Group: "writer"}, 1: {Owner: Max, Group: "writer"},
		2: {Owner: Random, Group: "p", Prob: lp.R("3/4")}, 3: {Owner: Random, Group: "p", Prob: lp.R("1/4")},
		4: {Owner: Random, Group: "q", Prob: lp.R("1/2")}, 5: {Owner: Random, Group: "q", Prob: lp.R("1/2")},
	}
	c := Classification{Transition: func(i int, _ Transition) Class {
		if cl, ok := cls[i]; ok {
			return cl
		}
		return Class{Owner: Min}
	}}
	x, err := FromGraph(g, c)
	if err != nil {
		t.Fatal(err)
	}
	a := x.Arena
	v := x.StateVertex[s0]
	if a.Owner(v) != Min || len(a.Out(v)) != 3 || a.NumVertices() != 7+3 {
		t.Fatalf("s0: owner %s, %d moves, %d vertices; want a Min vertex yielding to three auxiliary vertices", a.Owner(v), len(a.Out(v)), a.NumVertices())
	}
	owners := map[string]Owner{}
	for _, e := range a.Out(v) {
		aux := a.Edge(e).To
		owners[a.Edge(e).Label] = a.Owner(aux)
		for _, f := range a.Out(aux) {
			if ti := x.EdgeTransition[f]; ti < 0 || g.Transitions[ti].From != s0 {
				t.Fatalf("auxiliary edge %d does not map back to a transition of s0", f)
			}
		}
	}
	if owners["yield:max:writer"] != Max || owners["yield:random:p"] != Random || owners["yield:random:q"] != Random {
		t.Fatalf("auxiliary vertices: %v", owners)
	}
	// the environment picks the worst group for reaching {okP, okQ, retried}: q's coin, 1/2
	sol, err := Solve(a, Objective{Kind: Reachability, Target: x.Vertices([]int{okP, okQ, retried})}, Options{})
	if err != nil {
		t.Fatal(err)
	}
	if got := sol.Values[v]; got.Cmp(big.NewRat(1, 2)) != 0 {
		t.Fatalf("value %s, want 1/2", got.RatString())
	}
	// probabilities are checked per group
	cls[5] = Class{Owner: Random, Group: "q", Prob: lp.R("1/3")}
	if _, err := FromGraph(g, c); !errors.Is(err, ErrInvalid) {
		t.Fatalf("group q summing to 5/6 accepted: %v", err)
	}
	cls[5] = Class{Owner: Random, Group: "q"}
	if _, err := FromGraph(g, c); !errors.Is(err, lp.ErrUnsupported) {
		t.Fatalf("a random transition without probability accepted: %v", err)
	}
	// one class only: the state is a vertex of that owner (two groups of Max at a state are two classes)
	cls[5] = Class{Owner: Random, Group: "q", Prob: lp.R("1/2")}
	cls[0], cls[1] = Class{Owner: Random, Group: "p", Prob: lp.R("0")}, Class{Owner: Random, Group: "p", Prob: lp.R("0")}
	if _, err := FromGraph(g, c); !errors.Is(err, ErrInvalid) {
		t.Fatalf("zero probabilities accepted: %v", err)
	}
	if _, err := FromGraph(g, Classification{}); !errors.Is(err, lp.ErrUnsupported) {
		t.Fatalf("a classification without Owner or Transition accepted: %v", err)
	}
	// Min transitions ignore groups: all of a pure-Min state's transitions stay on its vertex
	only := Graph{States: 2, Transitions: []Transition{{0, 1, "a", nil}, {0, 0, "b", nil}, {1, 1, "c", nil}}}
	y, err := FromGraph(only, Classification{Transition: func(i int, _ Transition) Class {
		return Class{Owner: Min, Group: []string{"x", "y", "z"}[i]}
	}})
	if err != nil || y.Arena.NumVertices() != 2 {
		t.Fatalf("pure Min states: %v, %d vertices", err, y.Arena.NumVertices())
	}
}
