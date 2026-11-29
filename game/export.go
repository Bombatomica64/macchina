package game

import (
	"fmt"
	"math/big"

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

// Classification assigns transitions to players: per event name (Owner, Prob), or per transition (Transition),
// which also says which auxiliary vertex a transition joins.
type Classification struct {
	// Owner classifies an event (required unless Transition is set).
	Owner func(event string) Owner
	// Prob gives the exact probability of a Random transition (required when Owner returns Random). The
	// probabilities of the Random transitions out of a state (of one group) must sum to exactly 1.
	Prob func(t Transition) *big.Rat
	// Transition classifies one transition, given its index in Graph.Transitions; when set it replaces Owner and
	// Prob. Use it when events share names across classes (kvasir's step "answer:writer" may be a choice, a command
	// with an assumed distribution or the environment's) or when a state holds several independent groups.
	Transition func(i int, t Transition) Class
	// Priority gives a state's parity priority (optional; auxiliary vertices get 0, the lowest).
	Priority func(state int) int
	// SelfLoopDeadlocks gives a state without transitions a Min self-loop of weight 0 (a terminal state that
	// stays put); otherwise such a state is an error.
	SelfLoopDeadlocks bool
}

// Class is the classification of one transition.
type Class struct {
	Owner Owner
	// Group names the decision (Max) or the chance draw (Random) the transition belongs to: the transitions of a
	// state with the same owner and group form one auxiliary vertex. Ignored for Min (the environment chooses
	// among all its transitions anyway). The zero value puts all of a state's Max (Random) transitions together.
	Group string
	// Prob is the exact probability of a Random transition; those of one group must sum to exactly 1.
	Prob *big.Rat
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
//
// The transitions of a state fall into classes: one per (owner, group), all Min transitions forming one class.
// A state with a single class becomes a vertex of that owner whose edges are the transitions. A state with several
// becomes a Min vertex (the environment schedules): its Min transitions are edges, and each Max or Random class
// is an auxiliary vertex of that owner, reached by an edge of weight 0 ("yield:<owner>[:<group>]") and holding the
// class's transitions.
func FromGraph(g Graph, c Classification) (*Exported, error) {
	if c.Owner == nil && c.Transition == nil {
		return nil, lp.Unsupported("FromGraph: the classification needs an Owner or a Transition function")
	}
	by := make([][]int, g.States)
	for i, t := range g.Transitions {
		if t.From < 0 || t.From >= g.States || t.To < 0 || t.To >= g.States {
			return nil, lp.Unsupported("transition %d (%s) %d->%d leaves the %d states", i, t.Event, t.From, t.To, g.States)
		}
		by[t.From] = append(by[t.From], i)
	}
	classOf := func(i int) (Class, error) {
		t := g.Transitions[i]
		var cl Class
		if c.Transition != nil {
			cl = c.Transition(i, t)
		} else {
			cl = Class{Owner: c.Owner(t.Event)}
			if cl.Owner == Random {
				if c.Prob == nil {
					return cl, lp.Unsupported("event %q is random but the classification has no Prob", t.Event)
				}
				cl.Prob = c.Prob(t)
			}
		}
		switch {
		case cl.Owner > Random:
			return cl, lp.Unsupported("transition %d (%q): owner %d", i, t.Event, cl.Owner)
		case cl.Owner == Random && cl.Prob == nil:
			return cl, lp.Unsupported("transition %d (%q) from state %d is random without a probability", i, t.Event, t.From)
		case cl.Owner == Min:
			cl.Group = ""
		}
		return cl, nil
	}
	a := New()
	x := &Exported{Arena: a, StateVertex: make([]int, g.States)}
	label := func(s int) string {
		if s < len(g.Labels) {
			return g.Labels[s]
		}
		return fmt.Sprint(s)
	}
	type key struct {
		owner Owner
		group string
	}
	type class struct {
		key
		trans []int
	}
	classes := make([][]class, g.States) // per state, in order of first appearance
	probs := make([]*big.Rat, len(g.Transitions))
	for s := 0; s < g.States; s++ {
		pos := map[key]int{}
		for _, i := range by[s] {
			cl, err := classOf(i)
			if err != nil {
				return nil, err
			}
			probs[i] = cl.Prob
			k := key{cl.Owner, cl.Group}
			if _, ok := pos[k]; !ok {
				pos[k] = len(classes[s])
				classes[s] = append(classes[s], class{key: k})
			}
			classes[s][pos[k]].trans = append(classes[s][pos[k]].trans, i)
		}
		owner := Min
		if len(classes[s]) == 1 {
			owner = classes[s][0].owner
		}
		x.StateVertex[s] = a.AddVertex(owner, label(s))
		if c.Priority != nil {
			a.SetPriority(x.StateVertex[s], c.Priority(s))
		}
	}
	addTransition := func(from int, i int) {
		t := g.Transitions[i]
		if a.Owner(from) == Random {
			a.AddRandomEdge(from, x.StateVertex[t.To], t.Weight, probs[i], t.Event)
		} else {
			a.AddEdge(from, x.StateVertex[t.To], t.Weight, t.Event)
		}
		x.EdgeTransition = append(x.EdgeTransition, i)
	}
	for s := 0; s < g.States; s++ {
		v := x.StateVertex[s]
		if len(by[s]) == 0 {
			if !c.SelfLoopDeadlocks {
				return nil, lp.Unsupported("state %d (%s) has no transition (give terminal states their self-loop, "+
					"or set SelfLoopDeadlocks)", s, label(s))
			}
			a.AddEdge(v, v, nil, "deadlock")
			x.EdgeTransition = append(x.EdgeTransition, -1)
			continue
		}
		if len(classes[s]) == 1 {
			for _, i := range by[s] {
				addTransition(v, i)
			}
			continue
		}
		for _, cl := range classes[s] {
			if cl.owner == Min {
				for _, i := range cl.trans {
					addTransition(v, i)
				}
				continue
			}
			name := cl.owner.String()
			if cl.group != "" {
				name += ":" + cl.group
			}
			aux := a.AddVertex(cl.owner, label(s)+"/"+name)
			a.AddEdge(v, aux, nil, "yield:"+name)
			x.EdgeTransition = append(x.EdgeTransition, -1)
			for _, i := range cl.trans {
				addTransition(aux, i)
			}
		}
	}
	if err := a.Validate(); err != nil {
		return nil, err
	}
	return x, nil
}
