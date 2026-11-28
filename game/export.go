package game

import (
	"fmt"
	"math/big"
	"slices"

	"github.com/Bombatomica64/macchina/lp"
)

// Export from an explored state graph (the shape kvasir and macchina.Explore produce: states, and transitions
// labelled by the event that causes them) to an Arena, with a per-event owner classification.
//
// The classification is the modelling decision that matters: a deterministic reducer does not expose controller
// choices. An event is Max's only when the model declares it a controllable decision (a policy the system may
// pick); host facts, deliveries, crashes and failures are Min's (the environment); events with a known exact
// distribution may be Random. When every event enabled in a state has the same class the state becomes a vertex of
// that owner. When classes mix, the environment schedules: the state becomes a Min vertex whose environment events
// lead directly to their targets, and which may instead yield to the controller (an auxiliary Max vertex choosing
// among the controllable events) or to chance (an auxiliary Random vertex). This is the conservative reading for
// verification: the controller never pre-empts the environment.

// Transition is an edge of an explored state graph.
type Transition struct {
	From, To int
	Event    string
	// Weight is the reward of the transition (nil: 0).
	Weight *big.Rat
}

// Graph is an explored state graph: states 0..States-1 and their transitions.
type Graph struct {
	States      int
	Labels      []string // optional, one per state
	Transitions []Transition
}

// Classification assigns events to players.
type Classification struct {
	// Owner classifies an event (required).
	Owner func(event string) Owner
	// Prob gives the exact probability of a Random transition (required when Owner returns Random). The
	// probabilities of the Random transitions out of a state must sum to exactly 1.
	Prob func(t Transition) *big.Rat
	// Priority gives a state's parity priority (optional; auxiliary vertices get 0, the lowest).
	Priority func(state int) int
	// SelfLoopDeadlocks gives a state without transitions a Min self-loop of weight 0 (a terminal state that
	// stays put); otherwise such a state is an error.
	SelfLoopDeadlocks bool
}

// Exported is an arena built from a Graph.
type Exported struct {
	Arena *Arena
	// StateVertex maps each state to its vertex; auxiliary vertices map to no state.
	StateVertex []int
	// EdgeTransition maps each edge to its transition index, or -1 for an auxiliary edge.
	EdgeTransition []int
}

// Vertices maps states to their vertices (for targets and safe sets).
func (x *Exported) Vertices(states []int) []int {
	out := make([]int, len(states))
	for i, s := range states {
		out[i] = x.StateVertex[s]
	}
	return out
}

// FromGraph builds the arena of g under the classification c.
func FromGraph(g Graph, c Classification) (*Exported, error) {
	if c.Owner == nil {
		return nil, lp.Unsupported("FromGraph: the classification needs an Owner function")
	}
	by := make([][]int, g.States)
	for i, t := range g.Transitions {
		if t.From < 0 || t.From >= g.States || t.To < 0 || t.To >= g.States {
			return nil, lp.Unsupported("transition %d (%s) %d->%d leaves the %d states", i, t.Event, t.From, t.To, g.States)
		}
		by[t.From] = append(by[t.From], i)
	}
	a := New()
	x := &Exported{Arena: a, StateVertex: make([]int, g.States)}
	label := func(s int) string {
		if s < len(g.Labels) {
			return g.Labels[s]
		}
		return fmt.Sprint(s)
	}
	classes := make([][3][]int, g.States)
	for s := 0; s < g.States; s++ {
		for _, i := range by[s] {
			o := c.Owner(g.Transitions[i].Event)
			if o > Random {
				return nil, lp.Unsupported("event %q: owner %d", g.Transitions[i].Event, o)
			}
			classes[s][o] = append(classes[s][o], i)
		}
		present := 0
		owner := Min
		for o := Max; o <= Random; o++ {
			if len(classes[s][o]) > 0 {
				present++
				owner = o
			}
		}
		if present > 1 {
			owner = Min
		}
		x.StateVertex[s] = a.AddVertex(owner, label(s))
		if c.Priority != nil {
			a.SetPriority(x.StateVertex[s], c.Priority(s))
		}
	}
	addTransition := func(from int, i int, random bool) error {
		t := g.Transitions[i]
		if random {
			if c.Prob == nil {
				return lp.Unsupported("event %q is random but the classification has no Prob", t.Event)
			}
			p := c.Prob(t)
			if p == nil {
				return lp.Unsupported("event %q from state %d has no probability", t.Event, t.From)
			}
			a.AddRandomEdge(from, x.StateVertex[t.To], t.Weight, p, t.Event)
		} else {
			a.AddEdge(from, x.StateVertex[t.To], t.Weight, t.Event)
		}
		x.EdgeTransition = append(x.EdgeTransition, i)
		return nil
	}
	for s := 0; s < g.States; s++ {
		v := x.StateVertex[s]
		cl := classes[s]
		if len(by[s]) == 0 {
			if !c.SelfLoopDeadlocks {
				return nil, lp.Unsupported("state %d (%s) has no transition (give terminal states their self-loop, "+
					"or set SelfLoopDeadlocks)", s, label(s))
			}
			a.AddEdge(v, v, nil, "deadlock")
			x.EdgeTransition = append(x.EdgeTransition, -1)
			continue
		}
		mixed := slices.ContainsFunc([]Owner{Max, Min, Random}, func(o Owner) bool {
			return len(cl[o]) > 0 && len(cl[o]) < len(by[s])
		})
		if !mixed {
			for _, i := range by[s] {
				if err := addTransition(v, i, a.Owner(v) == Random); err != nil {
					return nil, err
				}
			}
			continue
		}
		for _, i := range cl[Min] {
			if err := addTransition(v, i, false); err != nil {
				return nil, err
			}
		}
		for _, o := range []Owner{Max, Random} {
			if len(cl[o]) == 0 {
				continue
			}
			aux := a.AddVertex(o, label(s)+"/"+o.String())
			a.AddEdge(v, aux, nil, "yield:"+o.String())
			x.EdgeTransition = append(x.EdgeTransition, -1)
			for _, i := range cl[o] {
				if err := addTransition(aux, i, o == Random); err != nil {
					return nil, err
				}
			}
		}
	}
	if err := a.Validate(); err != nil {
		return nil, err
	}
	return x, nil
}
