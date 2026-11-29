package kvasir

import (
	"bytes"
	"cmp"
	"fmt"
	"slices"
	"strings"
	"time"
)

// Settlement games over stages (games-kvasir.md, section 10): a pipeline too large for one arena is solved stage by
// stage, each stage's game against the exact interface CheckStage computes for the stage before it, and the stages'
// policies composed into one for the whole.
//
// A stage's game is its System's arena (BuildArena; the stage before's steps are its Env's events with Input, the
// environment's), with one more freedom for the environment: the stage before may stop sending at any moment, for
// ever. Each state with an input step gets a step (Event stopEvent) into its copy in a second part of the arena where
// no input step is left (a state there with no other step loops on itself, at rest or not). This is what CheckStage's
// "comes to rest" already assumes ("without the stage before's events": once they stop, the stage comes to rest on
// its own), and it is needed: an interface's state stands for every state of the stage before with that history of
// labels, so a label the interface still offers may never come (the stage before is at rest for ever, or loops on
// its own); a stage that waits for it would be won against the interface and lost in the whole (the regression test
// TestStagesTheStageBeforeMayStop).
//
// The theorem (proof sketch in games-kvasir.md): let the stages be ordered so that a stage's inputs come only from
// stages before it, and let them satisfy CheckStage's conditions (each stage ignores the events the others publish
// and it never does, checked here in a second pass; each stage's part of the world changes only by its own members,
// its outside and its labels, and its steps read only that part; one crash for all). Let πk be a memoryless
// observation-based policy (pure or randomized) for stage k's members, the stages' consumers disjoint, that wins
// stage k's game, the stage before allowed to stop. Then π = ∪πk wins the whole System's settlement game, if the
// fairness is StrongFair, or if it is Adversarial or BusFair and no stage's arena has a cycle through a step of its
// own outside (its Env without Input) or a crash. Safety (Safe) composes as CheckStage's conditions do: a whole
// condition broken in a state the whole reaches must be broken by some stage in a state it reaches, which is the
// contract a stage cut already has to meet (GUIDE.md: validated once by planting mistakes).
//
// When a stage loses, or wins only with perfect information, or a condition fails, the answer is Unknown, never a
// loss: a stage's interface stands for the stage before under every policy, and the stage before may stop anywhere,
// so a stage's loss can be one the whole never sees.

// stopEvent is the Event of the step from a state into its copy where the stage before has stopped.
const stopEvent = -3

// StageAnswer is the settlement game of a stage against its interface, the stage before allowed to stop.
type StageAnswer[W any] struct {
	*SettleAnswer[W]
	// BaseVertices are the stage's arena's vertices before the stop copy (Vertices counts both).
	BaseVertices int
	// Inputs: the stage has input steps (else there is no stop copy).
	Inputs bool
	// OutsideCycle names a step of the stage's own outside (or a crash) on a cycle of its arena, "" when there is
	// none. With one, the theorem holds under StrongFair only.
	OutsideCycle string
}

// SettleStage answers q on a stage's System: its arena with the stop copy, solved and certified, a policy (by
// Settle's search) or the environment's play.
func SettleStage[W any](g Game[W], q SettleQuestion) (*StageAnswer[W], error) {
	t0 := time.Now()
	a, err := BuildArena(g, q.Fair == BusFair)
	if err != nil {
		return nil, err
	}
	input := a.inputSteps()
	sa := &StageAnswer[W]{BaseVertices: len(a.V), OutsideCycle: a.outsideCycle(input)}
	stopped := a.stopping(input)
	sa.Inputs = stopped.stops
	ans, err := settleOn(stopped, q, g.Sys.Name, time.Since(t0))
	if err != nil {
		return nil, err
	}
	sa.SettleAnswer = ans
	return sa, nil
}

// inputSteps says, by state and by step, which steps are the stage before's (Env's events with Input).
func (a *GameArena[W]) inputSteps() [][]bool {
	in := make([][]bool, len(a.states))
	for i := range a.states {
		in[i] = make([]bool, len(a.Events[i]))
		var env []EnvEvent[W]
		for k, e := range a.Events[i] {
			if e.Kind != "env" {
				continue
			}
			if env == nil {
				env = a.sys.envOf(a.State(i))
			}
			in[i][k] = env[e.Index].Input
		}
	}
	return in
}

// outsideCycle names a step of the outside's (an Env event without Input, or a crash) that lies on a cycle of the
// arena, or "".
func (a *GameArena[W]) outsideCycle(input [][]bool) string {
	n := len(a.V)
	comp := make([]int, n)
	for _, c := range components(n, func(int) bool { return true }, func(v int) []GameEdge { return a.Out[v] }) {
		for _, v := range c {
			comp[v] = c[0]
		}
	}
	for v, x := range a.V {
		if x.Kind != StateVertex {
			continue
		}
		for _, e := range a.Out[v] {
			if e.Event < 0 || comp[e.To] != comp[v] {
				continue
			}
			ev := a.Events[x.State][e.Event]
			if ev.Kind == "crash" || ev.Kind == "env" && !input[x.State][e.Event] {
				return ev.EventName()
			}
		}
	}
	return ""
}

// stopping is the arena with the stop copy: every state vertex with an input step gets a step (stopEvent, answering
// no obligation) into its copy, whose steps are the original's but the inputs, into copies too (a copy with no step
// left loops on itself). Only the copies reachable are built. The arena itself when nothing is an input.
func (a *GameArena[W]) stopping(input [][]bool) *GameArena[W] {
	isInput := func(v int, e GameEdge) bool {
		return e.Event >= 0 && a.V[v].Kind == StateVertex && input[a.V[v].State][e.Event]
	}
	r := *a
	r.V, r.Out, r.Pending = slices.Clone(a.V), slices.Clone(a.Out), slices.Clone(a.Pending)
	twin := map[int]int{}
	var queue []int
	twinOf := func(v int) int {
		if c, ok := twin[v]; ok {
			return c
		}
		c := len(r.V)
		twin[v] = c
		r.V, r.Out, r.Pending = append(r.V, a.V[v]), append(r.Out, nil), append(r.Pending, a.Pending[v])
		queue = append(queue, v)
		return c
	}
	for v := range a.V {
		if a.V[v].Kind != StateVertex || !slices.ContainsFunc(a.Out[v], func(e GameEdge) bool { return isInput(v, e) }) {
			continue
		}
		r.Out[v] = append(slices.Clone(a.Out[v]), GameEdge{To: twinOf(v), Event: stopEvent})
	}
	if len(queue) == 0 || planted == plantedNoStop {
		return a
	}
	for h := 0; h < len(queue); h++ {
		v := queue[h]
		var out []GameEdge
		for _, e := range a.Out[v] {
			if isInput(v, e) {
				continue
			}
			e.To = twinOf(e.To)
			out = append(out, e)
		}
		if len(out) == 0 {
			out = []GameEdge{{To: twin[v], Event: -1}}
		}
		r.Out[twin[v]] = out
	}
	r.stops = true
	return &r
}

// answering is sys with its choice points answered by a policy: each choice's outcomes only the policy's alternative
// (p), or its support (rp); a key neither has keeps every alternative.
func (sys *System[W]) answering(p Policy, rp RandomPolicy) *System[W] {
	s := *sys
	s.Members = slices.Clone(sys.Members)
	for i := range s.Members {
		mb := &s.Members[i]
		effect, qname := mb.effect, mb.qname()
		mb.effect = func(w W, run any, o Out) []Outcome[W] {
			outs := effect(w, run, o)
			point, arg, ok := ChoicePoint(o)
			if !ok {
				return outs
			}
			key := policyKey(qname, point, arg)
			var keep []string
			if alt, ok := p[key]; ok {
				keep = []string{alt}
			} else if sup, ok := rp[key]; ok {
				keep = sup
			} else {
				return outs
			}
			var kept []Outcome[W]
			for _, out := range outs {
				if slices.Contains(keep, out.Fact.Name) {
					kept = append(kept, out)
				}
			}
			return kept
		}
	}
	return &s
}

// PipelineStage is a stage of a pipeline: Build makes it from the interfaces of the stages before it (ups[j] are
// stage j's, one per audience, as CheckStageTo returns them), its System's Env offering their steps as Input events
// (compose.go; example_test.go's TestStagesFindWhatTheWholeFinds).
type PipelineStage[W any] struct {
	Name  string
	Build func(ups [][]*Interface[W]) Stage[W]
}

// Pipeline is a System cut into stages, as a game.
type Pipeline[W any] struct {
	Stages []PipelineStage[W]
	// Whole are CheckStage's options, for the stages' interfaces and the ignoring pass.
	Whole Whole
	// Probabilities, Assumption and MaxStates are each stage's Game's.
	Probabilities map[string]map[string]string
	Assumption    string
	MaxStates     int
	// UnderPolicy: a stage after another plays against the interface of the stage before under that stage's policy
	// (CheckStage of it, its choice points answered by the policy), not under every policy. Exact for the composed
	// policy, and a stage then answers for fewer label sequences; without a policy for a stage, its every-policy
	// interface is used.
	UnderPolicy bool
}

// Verdict is a pipeline's answer: Won, or Unknown (never a loss: a stage's loss can be one the whole never sees).
type Verdict uint8

const (
	// Unknown: the stages don't decide the whole (PipelineAnswer.Why says why).
	Unknown Verdict = iota
	// Won: the composed policy wins the whole System's settlement game (the theorem).
	Won
)

func (v Verdict) String() string { return [...]string{"unknown", "won"}[v] }

// StageResult is what the pipeline found of a stage.
type StageResult[W any] struct {
	Name string
	// Game is the stage's settlement game against its interface.
	Game *StageAnswer[W]
	// Report is CheckStage's exploration of the stage (under its policy with UnderPolicy), Ignoring the second pass
	// with every other stage's events it must ignore.
	Report, Ignoring WholeReport
	Interfaces       []*Interface[W]
	// Explore is CheckStage's time, IgnorePass the second pass's.
	Explore, IgnorePass time.Duration
}

// PipelineAnswer is a pipeline's settlement answer.
type PipelineAnswer[W any] struct {
	Verdict Verdict
	// Why are, for Unknown, each stage or condition that leaves the whole undecided.
	Why []string
	// Policy is the composed policy (Won, every stage's policy pure), Randomized the composed randomized one (Won,
	// some stage's policy randomized: StrongFair).
	Policy     Policy
	Randomized RandomPolicy
	Stages     []*StageResult[W]
	Elapsed    time.Duration
}

// SettlePipeline answers q on a pipeline, stage by stage (the theorem above): each stage built from the interfaces
// before it, its game solved against its interface (SettleStage), its interface explored (CheckStageKept, under its
// policy with UnderPolicy); then every stage checked to ignore the events the others publish and it never does
// (Explored.CheckIgnores). Won with the composed policy when every stage has a policy and every condition holds;
// Unknown otherwise.
func SettlePipeline[W any](p Pipeline[W], q SettleQuestion) (*PipelineAnswer[W], error) {
	start := time.Now()
	ans := &PipelineAnswer[W]{}
	why := func(f string, args ...any) { ans.Why = append(ans.Why, fmt.Sprintf(f, args...)) }
	var ups [][]*Interface[W]
	var stages []Stage[W]
	var explored []*Explored[W]
	owner := map[string]string{}
	for k, ps := range p.Stages {
		st := ps.Build(slices.Clone(ups))
		name := cmp.Or(ps.Name, st.Sys.Name, fmt.Sprint(k))
		res := &StageResult[W]{Name: name}
		ans.Stages = append(ans.Stages, res)
		for _, mb := range st.Sys.Members {
			for _, id := range []string{mb.name, mb.qname()} {
				if o, ok := owner[id]; ok && o != name {
					why("%s and %s share the consumer or queue %q: a queue split across stages is no stage's (its deliveries serve both)", o, name, id)
				}
				owner[id] = name
			}
		}
		sa, err := SettleStage(Game[W]{Sys: st.Sys, Probabilities: p.Probabilities, Assumption: p.Assumption,
			MaxStates: p.MaxStates}, q)
		if err != nil {
			return nil, fmt.Errorf("kvasir: stage %s: %w", name, err)
		}
		res.Game = sa
		switch {
		case !sa.Wins:
			why("stage %s: the controller loses against its interface, the stage before allowed to stop", name)
		case sa.Policy == nil && sa.Randomized == nil:
			why("stage %s: won only with perfect information (%s): no policy to compose", name, sa.PolicySource)
		}
		if q.Fair != StrongFair && sa.OutsideCycle != "" && planted != plantedOutsideCycles {
			why("stage %s: its outside's step %s is on a cycle: under %s the stages may each come to rest again and again, never at once", name, sa.OutsideCycle, q.Fair)
		}
		if p.UnderPolicy && (sa.Policy != nil || sa.Randomized != nil) {
			st.Sys = st.Sys.answering(sa.Policy, sa.Randomized)
		}
		t := time.Now()
		// its error is the report's violations joined (some policy may break a condition: the game decides that) and
		// its incompleteness, read from rep below
		rep, ifaces, ex, _ := CheckStageKept(p.Whole, st)
		res.Explore, res.Report, res.Interfaces = time.Since(t), rep, ifaces
		if !rep.Complete || ex == nil {
			// no interface to build the stages after it from: the pipeline stops here, Unknown
			why("stage %s: its exploration is not complete (%s)", name, rep.Stopped)
			ans.Elapsed = time.Since(start)
			return ans, nil
		}
		ups, stages, explored = append(ups, ifaces), append(stages, st), append(explored, ex)
	}
	// The second pass: each stage ignores every event another stage produces that its own model doesn't deliver. Its
	// model delivers only its own steps' events and its inputs, the events of the stages before shown to it; so an
	// event another stage produces is exempt only when it is one of this stage's inputs and only one stage produces it,
	// a stage before this one. Whether this stage produces the same event itself says nothing: a later stage's copy (or
	// an earlier stage's that isn't shown to it) lands in its queues in the whole and in no stage's model.
	produced := make([]map[string]Msg, len(stages))
	inputs := make([]map[string]bool, len(stages))
	producers := map[string][]int{}
	for k := range stages {
		produced[k], inputs[k] = map[string]Msg{}, map[string]bool{}
		if len(ups[k]) == 0 {
			continue
		}
		for _, m := range ups[k][0].Produced {
			key := string(appendState(nil, m))
			produced[k][key] = m
			producers[key] = append(producers[key], k)
		}
		for _, m := range ups[k][0].Inputs {
			inputs[k][string(appendState(nil, m))] = true
		}
	}
	for j, st := range stages {
		ignores := slices.Clone(st.Ignores)
		have := map[string]bool{}
		for _, m := range ignores {
			have[string(appendState(nil, m))] = true
		}
		for k := range stages {
			if k == j {
				continue
			}
			for key, m := range produced[k] {
				others := slices.DeleteFunc(slices.Clone(producers[key]), func(i int) bool { return i == j })
				exempt := k < j && inputs[j][key] && len(others) == 1
				if planted == plantedOwnEventsExempt { // the rule as it was: whatever the stage publishes itself
					_, own := produced[j][key]
					exempt = own || inputs[j][key]
				}
				if !exempt && !have[key] {
					have[key] = true
					ignores = append(ignores, m)
				}
			}
		}
		slices.SortFunc(ignores, func(a, b Msg) int { return bytes.Compare(appendState(nil, a), appendState(nil, b)) })
		res := ans.Stages[j]
		t := time.Now()
		rep, _ := explored[j].CheckIgnores(p.Whole, ignores) // its error: rep's violations, read below
		res.IgnorePass, res.Ignoring = time.Since(t), rep
		if !rep.Complete {
			why("stage %s: its ignoring pass is not complete (%s)", res.Name, rep.Stopped)
		}
		for _, b := range rep.Broken {
			if strings.HasPrefix(b, "ignores ") && planted != plantedNoIgnoring {
				why("stage %s: %s fails: another stage's event changes it (feedback, or an event it never hears from the stage before)", res.Name, b)
			}
		}
	}
	if len(ans.Why) == 0 {
		ans.Verdict = Won
		ans.Policy = Policy{}
		for _, r := range ans.Stages {
			for k, alt := range r.Game.Policy {
				ans.Policy[k] = alt
			}
		}
		for _, r := range ans.Stages {
			if r.Game.Randomized == nil {
				continue
			}
			ans.Randomized = RandomPolicy{}
			for k, alt := range ans.Policy {
				ans.Randomized[k] = []string{alt}
			}
			for _, r := range ans.Stages {
				for k, sup := range r.Game.Randomized {
					ans.Randomized[k] = sup
				}
			}
			ans.Policy = nil
			break
		}
	}
	ans.Elapsed = time.Since(start)
	return ans, nil
}
