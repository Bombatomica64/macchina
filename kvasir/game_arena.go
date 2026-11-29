package kvasir

import (
	"cmp"
	"fmt"
	"math/big"
	"slices"
	"sort"
	"strings"
)

// The explored state graph of a System as a game arena (games-kvasir.md).
//
// A state of the System is a vertex of the environment (Min): the bus picks which event comes next (a delivery, a
// run's step, a crash, the outside's event). A step that answers a choice point goes through a vertex of the
// controller (Max), one edge per alternative. A step that answers a command whose outcomes have an assumed
// distribution (Game.Probabilities) goes through a vertex of chance (Random), one edge per outcome with its
// probability. Everything else is the environment's, and nothing is ever moved from the environment to the
// controller: a choice's outcomes must be exactly its alternatives, and a failure is never one.
//
// The arena is explicit: every state of the System is a vertex, kept with its queues packed (each run of the same
// event once, packed.go) and told apart exactly by its bytes (a hash of them, every hit compared byte for byte, no
// fingerprints), so it is for worlds of a game's size (a few hundred thousand states), not CheckWhole's.

// Owner is who picks the edge out of a vertex: the controller (Max), the environment (Min) or chance (Random), as
// the shared conventions name them.
type Owner uint8

const (
	// Max is the controller: the choice points.
	Max Owner = iota
	// Min is the environment: the bus, the outcomes, crashes, the outside.
	Min
	// Random is chance: an outcome with an assumed probability.
	Random
)

func (o Owner) String() string { return [...]string{"max", "min", "random"}[o] }

// VertexKind is what a vertex stands for.
type VertexKind uint8

const (
	// StateVertex is a state of the System.
	StateVertex VertexKind = iota
	// ChoiceVertex is a choice point being answered in a state.
	ChoiceVertex
	// ChanceVertex is a command with an assumed distribution being answered in a state.
	ChanceVertex
)

// GameVertex is a vertex of an Arena.
type GameVertex struct {
	Kind  VertexKind
	Owner Owner
	// State is the System's state (GameArena.State's index) the vertex is, or is in.
	State int
	// Settled: a StateVertex with nothing queued nor running.
	Settled bool
	// Bad: a StateVertex that breaks an invariant, or a Settled condition while settled.
	Bad bool
	// Member answers the choice or the chance; Key is the choice's policy key, Alts its alternatives.
	Member string
	Key    PolicyKey
	Alts   []string
}

// GameEdge is an edge of an Arena.
type GameEdge struct {
	To int
	// Event is the index of the System's step in its state's events (GameArena.Events); -1 for the self-loop of a
	// state with no step (at rest, the outside done), -2 for the step into a choice or chance vertex (its edges carry
	// the step itself).
	Event int
	// Prob is a chance edge's assumed probability (nil elsewhere).
	Prob *big.Rat
	// Answers are the fairness obligations the step answers (bit i: Arena.Obligations[i]).
	Answers uint64
}

// Arena is a game arena with the fairness obligations of the bus.
type Arena struct {
	V    []GameVertex
	Out  [][]GameEdge
	Init []int // the initial states' vertices
	// Obligations are the bus's fairness requests: "queue:<q>" (an event in q is delivered), "run:<m>" (m's run
	// takes its next step); Pending[v] (bit i) says obligation i is open at v.
	Obligations []string
	Pending     []uint64
	// States and Transitions count the System's states and steps, as CheckWhole counts them.
	States, Transitions int
}

// Game is a System with what makes it a game: the controller's choice points are in its reducers (Choose); this adds
// the assumptions.
type Game[W any] struct {
	Sys *System[W]
	// Probabilities are assumed outcome distributions: for a command (by name, "publish:<type>" for a publish), each
	// fact's probability, an exact rational ("1/10"). Wherever that command is answered, its outcomes must be exactly
	// those facts, each once, the probabilities positive and summing to 1: the arena is not built otherwise. They are
	// assumptions the user states, reported with every quantitative answer, never inferred. A command not listed is
	// the environment's (adversarial).
	Probabilities map[string]map[string]string
	// Assumption says where the probabilities come from, for the reports.
	Assumption string
	// MaxStates bounds the arena's states (default 200,000).
	MaxStates int
}

// GameArena is an Arena with the System's states and steps it was built from.
type GameArena[W any] struct {
	Arena
	sys *System[W]
	// states are the System's states, packed (State unpacks one): a state whose queues pile up the same event (the
	// bus drops no duplicate) takes its distinct events, not its queue
	states []packedState[W]
	Events [][]SysEvent
	// parent and via: how each state was first reached (parent -1 for an initial state, via its index in Initial)
	parent []int
	via    []int
	// vertex is each state's StateVertex
	vertex []int
	// Live: built with the faults counted (System.Check's liveness exploration)
	Live bool
	// Assumptions are the probabilities used, as text, for the reports.
	Assumptions []string
	// stops: a stage's arena with its stop copy (game_stages.go), for the settlement questions only.
	stops bool
}

// errStageArena refuses a question a stage's arena with its stop copy doesn't answer.
var errStageArena = fmt.Errorf("kvasir: a stage's arena with its stop copy (SettleStage) answers the settlement question only: the quantitative questions and Export are not compositional (games-kvasir.md, section 10)")

// BuildArena explores g's System into an arena. live counts the faults (at most Faults, as System.Check's liveness
// exploration does, for the bus's fairness); otherwise the faults are bounded only where the System says
// (BoundFaults), as in CheckWhole.
func BuildArena[W any](g Game[W], live bool) (*GameArena[W], error) {
	sys := *g.Sys
	sys.live = live
	probs, assumptions, err := parseProbabilities(g.Probabilities)
	if err != nil {
		return nil, err
	}
	for cmdName := range probs {
		if point, ok := strings.CutPrefix(cmdName, ChoosePrefix); ok {
			return nil, fmt.Errorf("kvasir: %s: a distribution for the choice point %q: a choice is the controller's, never chance (leave it out of Probabilities, or model the decision as a command whose outcomes are the environment's)", sys.Name, point)
		}
	}
	if g.Assumption != "" && len(assumptions) > 0 {
		assumptions = append([]string{"source: " + g.Assumption}, assumptions...)
	}
	maxStates := cmp.Or(g.MaxStates, 200_000)
	a := &GameArena[W]{sys: &sys, Live: live, Assumptions: assumptions}
	seen := newStateIndex[W]()
	var qb queueBytes
	add := func(s SysState[W], parent, via int) (int, error) {
		i, ok := seen.lookup(s, a.states)
		if ok {
			return i, nil
		}
		if len(a.states) >= maxStates {
			return 0, fmt.Errorf("kvasir: %s: the arena passed MaxStates (%d): too large for an explicit game", sys.Name, maxStates)
		}
		i = len(a.states)
		seen.insert(i)
		a.states = append(a.states, pack(s, &qb))
		a.parent, a.via = append(a.parent, parent), append(a.via, via)
		return i, nil
	}
	// the initial states, each once: System.Initial may repeat a world (CheckWhole and System.Check explore it once)
	var initial []int
	for r, w := range sys.Initial {
		i, err := add(SysState[W]{World: w}, -1, r)
		if err != nil {
			return nil, err
		}
		if !slices.Contains(initial, i) {
			initial = append(initial, i)
		}
	}
	succ := [][]int{}
	for i := 0; i < len(a.states); i++ {
		s := a.State(i)
		evs, env, err := safeEvents(&sys, s)
		if err != nil {
			return nil, fmt.Errorf("kvasir: %s: a state the model can't step from: %v", sys.Name, err)
		}
		a.Events = append(a.Events, evs)
		row := make([]int, len(evs))
		for k, e := range evs {
			s2, err := safeMove(&sys, s, e, env)
			if err != nil {
				return nil, fmt.Errorf("kvasir: %s: a step the model can't take: %s: %v", sys.Name, e.EventName(), err)
			}
			s2.sent = nil
			if row[k], err = add(s2, i, k); err != nil {
				return nil, err
			}
		}
		succ = append(succ, row)
		a.Transitions += len(evs)
	}
	a.Arena.States = len(a.states)
	if err := a.vertices(probs, succ); err != nil {
		return nil, err
	}
	for _, i := range initial {
		a.Init = append(a.Init, a.vertex[i])
	}
	return a, nil
}

// parseProbabilities reads the assumed distributions, each checked: positive exact rationals summing to 1.
func parseProbabilities(p map[string]map[string]string) (map[string]map[string]*big.Rat, []string, error) {
	out := map[string]map[string]*big.Rat{}
	var text []string
	for _, cmdName := range slices.Sorted(mapKeys(p)) {
		sum := new(big.Rat)
		out[cmdName] = map[string]*big.Rat{}
		for _, fact := range slices.Sorted(mapKeys(p[cmdName])) {
			r, ok := parseRat(p[cmdName][fact])
			if !ok {
				return nil, nil, fmt.Errorf("kvasir: unsupported: probability of %s → %s is %q, not an exact rational written n or n/d in decimal digits", cmdName, fact, p[cmdName][fact])
			}
			if r.Sign() <= 0 {
				return nil, nil, fmt.Errorf("kvasir: unsupported: probability of %s → %s is %s, not positive (leave an impossible outcome out of the model)", cmdName, fact, r.RatString())
			}
			out[cmdName][fact] = r
			sum.Add(sum, r)
			text = append(text, fmt.Sprintf("P(%s → %s) = %s (assumed)", cmdName, fact, r.RatString()))
		}
		if sum.Cmp(big.NewRat(1, 1)) != 0 {
			return nil, nil, fmt.Errorf("kvasir: unsupported: the probabilities of %s sum to %s, not 1", cmdName, sum.RatString())
		}
	}
	return out, text, nil
}

// parseRat reads n or n/d, each a run of decimal digits (leading zeros are decimal, as written: big.Rat.SetString
// would read 010 as octal and accept signs, underscores, 0x and exponents), d not zero.
func parseRat(s string) (*big.Rat, bool) {
	num, den, frac := strings.Cut(s, "/")
	digits := func(t string) bool {
		return t != "" && !strings.ContainsFunc(t, func(r rune) bool { return r < '0' || r > '9' })
	}
	if !digits(num) || frac && !digits(den) {
		return nil, false
	}
	n, _ := new(big.Int).SetString(num, 10)
	d := big.NewInt(1)
	if frac {
		d.SetString(den, 10)
	}
	if d.Sign() == 0 {
		return nil, false
	}
	return new(big.Rat).SetFrac(n, d), true
}

func mapKeys[K comparable, V any](m map[K]V) func(func(K) bool) {
	return func(yield func(K) bool) {
		for k := range m {
			if !yield(k) {
				return
			}
		}
	}
}

// head is the command a running member answers next in s.
func (a *GameArena[W]) head(s SysState[W], member string) Out {
	mb := a.sys.member(member)
	return mb.queue(s.Running[member].Run)[0]
}

// vertices lays the arena out over the explored states: a vertex per state, a choice or chance vertex per member
// answering a choice point or an assumed distribution in it.
func (a *GameArena[W]) vertices(probs map[string]map[string]*big.Rat, succ [][]int) error {
	sys := a.sys
	// obligations: a queue per queue name, a run per member
	ob := map[string]int{}
	for _, mb := range sys.Members {
		for _, o := range []string{"queue:" + mb.qname(), "run:" + mb.name} {
			if _, ok := ob[o]; !ok {
				ob[o] = len(a.Obligations)
				a.Obligations = append(a.Obligations, o)
			}
		}
	}
	if len(a.Obligations) > 64 {
		return fmt.Errorf("kvasir: %s: %d fairness obligations, at most 64", sys.Name, len(a.Obligations))
	}
	pending := func(s SysState[W]) uint64 {
		var p uint64
		for q, evs := range s.Queues {
			if len(evs) > 0 {
				p |= 1 << ob["queue:"+q]
			}
		}
		for m := range s.Running {
			p |= 1 << ob["run:"+m]
		}
		return p
	}
	answers := func(e SysEvent) uint64 {
		switch e.Kind {
		case "deliver":
			return 1 << ob["queue:"+sys.member(e.Member).qname()]
		case "answer":
			return 1 << ob["run:"+e.Member]
		case "crash":
			var all uint64
			for _, mb := range sys.Members {
				all |= 1 << ob["run:"+mb.name]
			}
			return all
		}
		return 0
	}
	a.vertex = make([]int, len(a.states))
	for i := range a.states {
		s := a.State(i)
		a.vertex[i] = len(a.V)
		v := GameVertex{Kind: StateVertex, Owner: Min, State: i, Settled: s.Settled()}
		for _, inv := range sys.Invariants {
			if inv.Check(s.World) != nil {
				v.Bad = true
			}
		}
		if v.Settled {
			for _, inv := range sys.Settled {
				if inv.Check(s.World) != nil {
					v.Bad = true
				}
			}
		}
		a.V = append(a.V, v)
		a.Out = append(a.Out, nil)
		a.Pending = append(a.Pending, pending(s))
	}
	for i := range a.states {
		s := a.State(i)
		sv := a.vertex[i]
		evs := a.Events[i]
		if len(evs) == 0 {
			a.Out[sv] = []GameEdge{{To: sv, Event: -1}}
			continue
		}
		// the answer steps of each member, grouped: a choice or a chance
		group := map[string]int{}
		for k, e := range evs {
			to := a.vertex[succ[i][k]]
			if e.Kind != "answer" {
				a.Out[sv] = append(a.Out[sv], GameEdge{To: to, Event: k, Answers: answers(e)})
				continue
			}
			cmd := a.head(s, e.Member)
			point, arg, isChoice := ChoicePoint(cmd)
			dist := probs[cmd.Name]
			if !isChoice && dist == nil {
				a.Out[sv] = append(a.Out[sv], GameEdge{To: to, Event: k, Answers: answers(e)})
				continue
			}
			gv, ok := group[e.Member]
			if !ok {
				gv = len(a.V)
				group[e.Member] = gv
				v := GameVertex{Kind: ChanceVertex, Owner: Random, State: i, Member: e.Member}
				if isChoice {
					if why := validChoice(point, arg); why != "" {
						return fmt.Errorf("kvasir: %s: %s: %s", sys.Name, e.Member, why)
					}
					v = GameVertex{Kind: ChoiceVertex, Owner: Max, State: i, Member: e.Member, Alts: arg.Alts,
						Key: policyKey(sys.member(e.Member).qname(), point, arg)}
				}
				a.V = append(a.V, v)
				a.Out = append(a.Out, nil)
				a.Pending = append(a.Pending, a.Pending[sv])
				a.Out[sv] = append(a.Out[sv], GameEdge{To: gv, Event: -2, Answers: answers(e)})
			}
			edge := GameEdge{To: to, Event: k, Answers: answers(e)}
			fact := strings.TrimPrefix(e.Name, cmd.Name+":")
			if isChoice {
				if e.Index >= len(arg.Alts) || arg.Alts[e.Index] != fact {
					return fmt.Errorf("kvasir: %s: %s's choice point %q answered %q, not its alternative %d of %q: a choice's outcomes are exactly its alternatives (ChoiceOutcomes)",
						sys.Name, e.Member, point, fact, e.Index, arg.Alts)
				}
				// the fact the choice really answers (its data too: System.Fault may read it), as move takes it
				answered := sys.member(e.Member).effect(s.World, s.Running[e.Member].Run, cmd)[e.Index].Fact
				if sys.fault(answered) {
					return fmt.Errorf("kvasir: %s: %s's choice point %q answers alternative %q with a fact System.Fault calls a failure: the environment's, not a choice", sys.Name, e.Member, point, fact)
				}
				if answered.Data != nil {
					return fmt.Errorf("kvasir: %s: %s's choice point %q answers alternative %q with data %v: a host answers a choice with the alternative alone (Policy.Answer, ChoiceOutcomes)", sys.Name, e.Member, point, fact, answered.Data)
				}
				if a.Live && a.states[succ[i][k]].s.Faults != s.Faults {
					return fmt.Errorf("kvasir: %s: a choice counted as a fault", sys.Name)
				}
				if before, after := worldKey(s.World), worldKey(a.states[succ[i][k]].s.World); before != after {
					return fmt.Errorf("kvasir: %s: %s's choice point %q changes the world on %q: a choice only answers (ChoiceOutcomes)", sys.Name, e.Member, point, fact)
				}
			} else {
				p, ok := dist[fact]
				if !ok {
					return fmt.Errorf("kvasir: %s: %s's command %s came out %q, which its assumed distribution doesn't name (it names %q)",
						sys.Name, e.Member, cmd.Name, fact, slices.Sorted(mapKeys(dist)))
				}
				edge.Prob = p
			}
			a.Out[gv] = append(a.Out[gv], edge)
		}
		for _, gv := range group {
			v := a.V[gv]
			if v.Kind == ChoiceVertex {
				if len(a.Out[gv]) != len(v.Alts) {
					return fmt.Errorf("kvasir: %s: %s's choice point %s: %d of its %d alternatives explored", sys.Name, v.Member, v.Key.Point, len(a.Out[gv]), len(v.Alts))
				}
				continue
			}
			cmd := a.head(s, v.Member)
			seen := map[string]bool{}
			sum := new(big.Rat)
			for _, e := range a.Out[gv] {
				fact := strings.TrimPrefix(a.Events[i][e.Event].Name, cmd.Name+":")
				if seen[fact] {
					return fmt.Errorf("kvasir: %s: %s's command %s has two outcomes %q in one state: a distribution by fact can't tell them apart", sys.Name, v.Member, cmd.Name, fact)
				}
				seen[fact] = true
				sum.Add(sum, e.Prob)
			}
			if sum.Cmp(big.NewRat(1, 1)) != 0 {
				var missing []string
				for f := range probs[cmd.Name] {
					if !seen[f] {
						missing = append(missing, f)
					}
				}
				sort.Strings(missing)
				return fmt.Errorf("kvasir: %s: %s's command %s: in this state its outcomes %q are not all of its assumed distribution's (missing %q; a fault bound, Faults with BoundFaults or the liveness exploration, takes failures away): the probabilities would not sum to 1",
					sys.Name, v.Member, cmd.Name, slices.Sorted(mapKeys(seen)), missing)
			}
		}
	}
	return nil
}

// worldKey is a world's bytes.
func worldKey[W any](w W) string {
	box := new(W)
	*box = w
	return string(appendOf(nil, box))
}

// State is the System's state i.
func (a *GameArena[W]) State(i int) SysState[W] { return a.states[i].unpack() }

// world is state i's world (State(i).World, without unpacking its queues).
func (a *GameArena[W]) world(i int) W { return a.states[i].s.World }

// Path is the System's steps that first reached state i, from its initial world.
func (a *GameArena[W]) Path(i int) (root int, steps []int) {
	for ; a.parent[i] >= 0; i = a.parent[i] {
		steps = append(steps, a.via[i])
	}
	slices.Reverse(steps)
	return a.via[i], steps
}
