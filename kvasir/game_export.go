package kvasir

import (
	"fmt"

	"github.com/Bombatomica64/macchina/game"
)

// Export is the System's state graph as package game's arena, built by game.FromGraph: one state per System state,
// one transition per System step. A step's name ("answer:writer") is the same whether it answers a choice point, a
// command with an assumed distribution or the environment's command, so the steps are classified one by one
// (game.Classification.Transition), not by name: an alternative of a choice point is the controller's (Max), in the
// group of the member answering it; an outcome with an assumed probability is chance's (Random), in the group of the
// member answering it, with its probability; every other step is the environment's (Min). A state where two members
// answer at once holds two groups (two choices, two independent chance draws, or one of each), each its own auxiliary
// vertex, scheduled by the environment as in the kvasir arena.
//
// The arena is the kvasir arena up to the auxiliary vertices: a state whose steps all go through one choice or chance
// vertex becomes that vertex (FromGraph gives a state with one class that class's owner), and a state with no step
// gets the environment's self-loop. So the values of the states agree (SuccessProbability's, the adversarial
// settlement's Büchi), and Exported.StateVertex maps a System state (an index into States) to its vertex.
func (a *GameArena[W]) Export() (*game.Exported, error) {
	if a.stops {
		return nil, errStageArena
	}
	g := game.Graph{States: len(a.states)}
	var classes []game.Class
	add := func(from, to int, e SysEvent, c game.Class) {
		g.Transitions = append(g.Transitions, game.Transition{From: from, To: to, Event: e.EventName()})
		classes = append(classes, c)
	}
	for st := range a.states {
		v := a.vertex[st]
		for _, e := range a.Out[v] {
			switch e.Event {
			case -1: // at rest, the outside done: FromGraph's self-loop (SelfLoopDeadlocks)
			case -2: // a choice or a chance vertex: its edges are the steps
				u := e.To
				x := a.V[u]
				for _, f := range a.Out[u] {
					c := game.Class{Owner: game.Max, Group: "choice:" + x.Member}
					if x.Owner == Random {
						c = game.Class{Owner: game.Random, Group: "chance:" + x.Member, Prob: f.Prob}
					}
					add(st, a.V[f.To].State, a.Events[st][f.Event], c)
				}
			default:
				add(st, a.V[e.To].State, a.Events[st][e.Event], game.Class{Owner: game.Min})
			}
		}
	}
	x, err := game.FromGraph(g, game.Classification{
		Transition:        func(i int, _ game.Transition) game.Class { return classes[i] },
		SelfLoopDeadlocks: true,
	})
	if err != nil {
		return nil, fmt.Errorf("kvasir: %s: package game's FromGraph: %w", a.sys.Name, err)
	}
	return x, nil
}
