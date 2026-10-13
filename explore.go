package macchina

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"math/rand/v2"
	"slices"
	"strings"
)

// Invariant is a named predicate that must hold in every reachable state.
type Invariant[S any] struct {
	Name  string
	Check func(S) error
}

// Spec describes a machine to explore.
type Spec[S, E, O any] struct {
	Machine Machine[S, E, O]
	Initial []S
	// Events returns the events enabled in a state: host facts that can
	// arrive and environment inputs, possibly parametric over small finite
	// domains (see Cross). The explorer tries every one of them.
	Events func(S) []E
	// Terminal reports a finished state. Terminal states must self-loop:
	// every event leaves them unchanged and emits nothing.
	Terminal func(S) bool
	// Quiescent reports a resting state: nothing is in flight and it is
	// acceptable for nothing to happen next (an idle worker, a red light).
	Quiescent  func(S) bool
	Invariants []Invariant[S]
	// Answers declares fairness: for each command name, the names of the
	// events that answer it. The explorer counts requested commands as
	// pending until an answering event arrives (each answering event clears
	// one request of every command it is listed for) and assumes the host
	// eventually delivers one. Commands not listed are fire-and-forget.
	Answers map[string][]string
	// Phase maps a state to its diagram phase; nil disables the diagram.
	Phase func(S) string
	// Key identifies a state for deduplication; default: its JSON encoding.
	Key func(S) string
	// EventName names an event; default: the package-level EventName.
	EventName func(E) string
	// Classify classifies an output; default: the Classified interface.
	Classify func(O) (Kind, string)
}

// Options bound the exploration.
type Options struct {
	// MaxStates caps the exhaustive search (default 100000). A negative
	// value skips it, leaving only random walks.
	MaxStates int
	// MaxDepth stops expanding states after this many events (0: no limit).
	MaxDepth int
	// Budget, when positive, checks termination: every state reached after
	// Budget events must be terminal, and no cycle may avoid terminal states.
	Budget int
	// Walks is the number of seeded random walks, each WalkLength events
	// long at most (default 1000). Walks check invariants, deadlocks,
	// unanswered commands, terminal self-loops and the budget.
	Walks      int
	WalkLength int
	Seed       uint64
	// SkipLiveness disables the livelock check.
	SkipLiveness bool
	// AllowUnanswered disables the check that every pending command has an
	// answering event enabled.
	AllowUnanswered bool
}

// Names of the built-in checks. Invariant violations use "invariant:<name>".
const (
	CheckDeadlock   = "deadlock"
	CheckLivelock   = "livelock"
	CheckUnanswered = "unanswered"
	CheckBudget     = "budget"
	CheckTerminal   = "terminal"
)

// TraceStep is one event delivered in a trace, its outputs and the state after.
type TraceStep[S, E, O any] struct {
	Event   E   `json:"event"`
	Outputs []O `json:"outputs"`
	State   S   `json:"state"`
}

// Trace is a counterexample: an initial state and the steps from it. When
// LoopFrom is not -1, the steps from index LoopFrom on form a cycle that
// returns to the state before steps[LoopFrom] and can repeat forever.
type Trace[S, E, O any] struct {
	Initial  S                    `json:"initial"`
	Steps    []TraceStep[S, E, O] `json:"steps"`
	LoopFrom int                  `json:"loop_from"`
}

func (t Trace[S, E, O]) String() string {
	var b strings.Builder
	fmt.Fprintf(&b, "  initial  %s\n", jsonText(t.Initial))
	for i, s := range t.Steps {
		if i == t.LoopFrom {
			b.WriteString("  -- loop starts here --\n")
		}
		fmt.Fprintf(&b, "  %3d. %s\n       outputs %s\n       state   %s\n", i+1, jsonText(s.Event), jsonText(s.Outputs), jsonText(s.State))
	}
	if t.LoopFrom >= 0 {
		b.WriteString("  -- back to the start of the loop --\n")
	}
	return b.String()
}

func jsonText(v any) string {
	if b, err := json.Marshal(v); err == nil {
		return string(b)
	}
	return fmt.Sprintf("%+v", v)
}

// Violation is a failed check with its shortest known counterexample.
type Violation[S, E, O any] struct {
	Check   string         `json:"check"`
	Message string         `json:"message"`
	Trace   Trace[S, E, O] `json:"trace"`
}

func (v Violation[S, E, O]) String() string {
	return fmt.Sprintf("%s: %s (%d events)\n%s", v.Check, v.Message, len(v.Trace.Steps), v.Trace)
}

// Report is the outcome of Explore. Only the first (shortest) violation of
// each check is kept.
type Report[S, E, O any] struct {
	States     int                  `json:"states"`
	Edges      int                  `json:"edges"`
	Depth      int                  `json:"depth"`
	Complete   bool                 `json:"complete"`
	WalkSteps  int                  `json:"walk_steps"`
	Violations []Violation[S, E, O] `json:"violations"`
	Diagram    *Diagram             `json:"diagram,omitempty"`
}

// Err returns nil when no check failed, otherwise every violation as text.
func (r *Report[S, E, O]) Err() error {
	var errs []error
	for _, v := range r.Violations {
		errs = append(errs, errors.New(v.String()))
	}
	return errors.Join(errs...)
}

// Violation returns the violation of the named check, if any.
func (r *Report[S, E, O]) Violation(check string) (Violation[S, E, O], bool) {
	for _, v := range r.Violations {
		if v.Check == check {
			return v, true
		}
	}
	return Violation[S, E, O]{}, false
}

type edge[E, O any] struct {
	to  int
	ev  E
	out []O
}

type node[S, E, O any] struct {
	s                  S
	pend               map[string]int
	parent, depth      int
	via                edge[E, O]
	edges              []edge[E, O]
	expanded, terminal bool
	goal               bool // terminal or quiescent
}

type explorer[S, E, O any] struct {
	spec     Spec[S, E, O]
	opt      Options
	nodes    []*node[S, E, O]
	index    map[string]int
	answerOf map[string][]string
	rep      *Report[S, E, O]
	diag     *DiagramBuilder
}

// Explore runs the exhaustive search (breadth-first, so counterexamples are
// shortest), then the liveness and budget checks on the explored graph, then
// the random walks.
func Explore[S, E, O any](spec Spec[S, E, O], opt Options) *Report[S, E, O] {
	if opt.MaxStates == 0 {
		opt.MaxStates = 100000
	}
	if opt.WalkLength == 0 {
		opt.WalkLength = 1000
	}
	if spec.Key == nil {
		spec.Key = func(s S) string { return string(mustJSON(s)) }
	}
	if spec.EventName == nil {
		spec.EventName = EventName[E]
	}
	x := &explorer[S, E, O]{spec: spec, opt: opt, index: map[string]int{}, answerOf: map[string][]string{}, rep: &Report[S, E, O]{}}
	for c, evs := range spec.Answers {
		for _, e := range evs {
			x.answerOf[e] = append(x.answerOf[e], c)
		}
	}
	if spec.Phase != nil {
		x.diag = &DiagramBuilder{}
		for _, s := range spec.Initial {
			x.diag.Initial(spec.Phase(s))
		}
	}
	if opt.MaxStates > 0 {
		x.search()
		if !opt.SkipLiveness {
			x.livelock()
		}
		if opt.Budget > 0 {
			x.budget()
		}
	}
	x.walks()
	if x.diag != nil {
		d := x.diag.Diagram()
		x.rep.Diagram = &d
	}
	return x.rep
}

func (x *explorer[S, E, O]) violate(check, msg string, mk func() Trace[S, E, O]) {
	if _, dup := x.rep.Violation(check); !dup {
		x.rep.Violations = append(x.rep.Violations, Violation[S, E, O]{check, msg, mk()})
	}
}

func (x *explorer[S, E, O]) classify(o O) (Kind, string) {
	if x.spec.Classify != nil {
		return x.spec.Classify(o)
	}
	if c, ok := any(o).(Classified); ok {
		return c.OutputKind(), c.OutputName()
	}
	return 0, ""
}

// nextPending applies an event and its outputs to the pending command counts.
func (x *explorer[S, E, O]) nextPending(p map[string]int, e E, out []O) map[string]int {
	q := maps.Clone(p)
	if q == nil {
		q = map[string]int{}
	}
	for _, c := range x.answerOf[x.spec.EventName(e)] {
		if q[c]--; q[c] <= 0 {
			delete(q, c)
		}
	}
	for _, o := range out {
		if k, n := x.classify(o); k == KindCommand {
			if _, tracked := x.spec.Answers[n]; tracked {
				q[n]++
			}
		}
	}
	return q
}

func pendingKey(p map[string]int) string {
	var b strings.Builder
	for _, k := range slices.Sorted(maps.Keys(p)) {
		fmt.Fprintf(&b, "%s=%d;", k, p[k])
	}
	return b.String()
}

func (x *explorer[S, E, O]) terminal(s S) bool { return x.spec.Terminal != nil && x.spec.Terminal(s) }

func (x *explorer[S, E, O]) goal(s S) bool {
	return x.terminal(s) || x.spec.Quiescent != nil && x.spec.Quiescent(s)
}

func (x *explorer[S, E, O]) observe(s S, e E, s2 S) {
	if x.diag != nil {
		x.diag.Observe(x.spec.Phase(s), x.spec.EventName(e), x.spec.Phase(s2))
		if x.terminal(s2) {
			x.diag.Terminal(x.spec.Phase(s2))
		}
	}
}

func (x *explorer[S, E, O]) checkState(s S, mk func() Trace[S, E, O]) {
	for _, inv := range x.spec.Invariants {
		if err := inv.Check(s); err != nil {
			x.violate("invariant:"+inv.Name, err.Error(), mk)
		}
	}
}

// checkEnabled checks a state about to be expanded with its enabled events.
func (x *explorer[S, E, O]) checkEnabled(s S, pend map[string]int, evs []E, mk func() Trace[S, E, O]) {
	if len(evs) == 0 && !x.goal(s) {
		x.violate(CheckDeadlock, "no event is enabled in a state that is neither terminal nor quiescent", mk)
	}
	if x.opt.AllowUnanswered || x.terminal(s) {
		return
	}
	enabled := map[string]bool{}
	for _, e := range evs {
		enabled[x.spec.EventName(e)] = true
	}
	for _, c := range slices.Sorted(maps.Keys(pend)) {
		if !slices.ContainsFunc(x.spec.Answers[c], func(n string) bool { return enabled[n] }) {
			x.violate(CheckUnanswered, fmt.Sprintf("command %q is pending but none of its answers %v is enabled", c, x.spec.Answers[c]), mk)
		}
	}
}

func (x *explorer[S, E, O]) checkAbsorbing(s S, e E, s2 S, out []O, mk func() Trace[S, E, O]) {
	if len(out) > 0 || x.spec.Key(s) != x.spec.Key(s2) {
		x.violate(CheckTerminal, fmt.Sprintf("terminal state does not self-loop on event %q", x.spec.EventName(e)), mk)
	}
}

func (x *explorer[S, E, O]) add(s S, pend map[string]int, parent int, via edge[E, O], depth int) int {
	key := x.spec.Key(s) + "\x00" + pendingKey(pend)
	if i, ok := x.index[key]; ok {
		return i
	}
	i := len(x.nodes)
	x.nodes = append(x.nodes, &node[S, E, O]{s: s, pend: pend, parent: parent, via: via, depth: depth, terminal: x.terminal(s), goal: x.goal(s)})
	x.index[key] = i
	x.rep.Depth = max(x.rep.Depth, depth)
	x.checkState(s, func() Trace[S, E, O] { return x.trace(x.chain(i), -1) })
	return i
}

func (x *explorer[S, E, O]) search() {
	for _, s := range x.spec.Initial {
		x.add(s, map[string]int{}, -1, edge[E, O]{}, 0)
	}
	x.rep.Complete = true
	for i := 0; i < len(x.nodes); i++ {
		n := x.nodes[i]
		if x.opt.MaxDepth > 0 && n.depth >= x.opt.MaxDepth || len(x.nodes) >= x.opt.MaxStates {
			x.rep.Complete = false
			continue
		}
		n.expanded = true
		evs := x.spec.Events(n.s)
		here := func() Trace[S, E, O] { return x.trace(x.chain(i), -1) }
		x.checkEnabled(n.s, n.pend, evs, here)
		for _, e := range evs {
			s2, out := x.spec.Machine.Step(n.s, e)
			ed := edge[E, O]{ev: e, out: out}
			ed.to = x.add(s2, x.nextPending(n.pend, e, out), i, ed, n.depth+1)
			n.edges = append(n.edges, ed)
			x.rep.Edges++
			x.observe(n.s, e, s2)
			if n.terminal {
				x.checkAbsorbing(n.s, e, s2, out, func() Trace[S, E, O] { return x.trace(append(x.chain(i), step[E, O]{i, ed}), -1) })
			}
		}
	}
	x.rep.States = len(x.nodes)
}

type step[E, O any] struct {
	from int
	edge[E, O]
}

// chain returns the breadth-first (shortest) path from an initial state to i.
func (x *explorer[S, E, O]) chain(i int) []step[E, O] {
	var path []step[E, O]
	for ; x.nodes[i].parent >= 0; i = x.nodes[i].parent {
		n := x.nodes[i]
		path = append(path, step[E, O]{n.parent, edge[E, O]{i, n.via.ev, n.via.out}})
	}
	slices.Reverse(path)
	if len(path) == 0 {
		return []step[E, O]{{from: i, edge: edge[E, O]{to: -1}}}
	}
	return path
}

// trace renders a path. A path may start with a sentinel step (to == -1)
// that only names the initial node.
func (x *explorer[S, E, O]) trace(path []step[E, O], loopFrom int) Trace[S, E, O] {
	t := Trace[S, E, O]{Initial: x.nodes[path[0].from].s, Steps: []TraceStep[S, E, O]{}, LoopFrom: loopFrom}
	for _, st := range path {
		if st.to >= 0 {
			t.Steps = append(t.Steps, TraceStep[S, E, O]{st.ev, st.out, x.nodes[st.to].s})
		}
	}
	return t
}

func (x *explorer[S, E, O]) succ(i int) []int {
	out := make([]int, len(x.nodes[i].edges))
	for k, e := range x.nodes[i].edges {
		out[k] = e.to
	}
	return out
}

func (x *explorer[S, E, O]) cyclic(comp []int) bool {
	return len(comp) > 1 || slices.Contains(x.succ(comp[0]), comp[0])
}

// within finds a shortest path of at least one step from `from` to a node
// satisfying target, using only nodes in member.
func (x *explorer[S, E, O]) within(from int, member map[int]bool, target func(int) bool) []step[E, O] {
	prev := map[int]step[E, O]{}
	queue := []int{from}
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		for _, e := range x.nodes[v].edges {
			if _, seen := prev[e.to]; seen || !member[e.to] {
				continue
			}
			prev[e.to] = step[E, O]{v, e}
			if target(e.to) {
				var path []step[E, O]
				for w := e.to; ; {
					st := prev[w]
					path = append(path, st)
					if w = st.from; w == from {
						break
					}
				}
				slices.Reverse(path)
				return path
			}
			queue = append(queue, e.to)
		}
	}
	return nil
}

// livelock looks for a fair cycle that avoids terminal and quiescent states.
// A cycle is fair when no command stays pending in all of its states, i.e.
// the host answers every command it requests. In a strongly connected
// component such a cycle exists exactly when no command is pending in every
// state of the component.
func (x *explorer[S, E, O]) livelock() {
	comps := sccs(len(x.nodes), x.succ, func(i int) bool { return x.nodes[i].expanded && !x.nodes[i].goal })
	best, entry := []int(nil), -1
	for _, comp := range comps {
		if !x.cyclic(comp) {
			continue
		}
		stuck := maps.Clone(x.nodes[comp[0]].pend)
		for _, v := range comp {
			maps.DeleteFunc(stuck, func(c string, _ int) bool { return x.nodes[v].pend[c] == 0 })
		}
		if len(stuck) > 0 {
			continue
		}
		e := slices.MinFunc(comp, func(a, b int) int { return x.nodes[a].depth - x.nodes[b].depth })
		if entry < 0 || x.nodes[e].depth < x.nodes[entry].depth {
			best, entry = comp, e
		}
	}
	if entry < 0 {
		return
	}
	member := map[int]bool{}
	for _, v := range best {
		member[v] = true
	}
	var cycle []step[E, O]
	cur, need := entry, maps.Clone(x.nodes[entry].pend)
	for len(need) > 0 {
		seg := x.within(cur, member, func(j int) bool {
			for c := range need {
				if x.nodes[j].pend[c] == 0 {
					return true
				}
			}
			return false
		})
		cycle, cur = append(cycle, seg...), seg[len(seg)-1].to
		maps.DeleteFunc(need, func(c string, _ int) bool { return x.nodes[cur].pend[c] == 0 })
	}
	if cur != entry || len(cycle) == 0 {
		cycle = append(cycle, x.within(cur, member, func(j int) bool { return j == entry })...)
	}
	prefix := x.chain(entry)
	loopFrom := len(prefix)
	if prefix[0].to < 0 {
		loopFrom = 0
	}
	x.violate(CheckLivelock, "the machine can cycle forever without reaching a terminal or quiescent state, even though every requested command is answered",
		func() Trace[S, E, O] { return x.trace(append(prefix, cycle...), loopFrom) })
}

// budget checks that no path of Budget events or more ends in a non-terminal state.
func (x *explorer[S, E, O]) budget() {
	msgCycle := fmt.Sprintf("a cycle of non-terminal states makes the number of events unbounded (budget %d)", x.opt.Budget)
	comps := sccs(len(x.nodes), x.succ, func(i int) bool { return !x.nodes[i].terminal })
	for _, comp := range comps {
		if x.cyclic(comp) {
			e := slices.MinFunc(comp, func(a, b int) int { return x.nodes[a].depth - x.nodes[b].depth })
			member := map[int]bool{}
			for _, v := range comp {
				member[v] = true
			}
			prefix := x.chain(e)
			loopFrom := len(prefix)
			if prefix[0].to < 0 {
				loopFrom = 0
			}
			cycle := x.within(e, member, func(j int) bool { return j == e })
			x.violate(CheckBudget, msgCycle, func() Trace[S, E, O] { return x.trace(append(prefix, cycle...), loopFrom) })
			return
		}
	}
	// Acyclic: longest paths in topological order (Tarjan emits sinks first).
	longest := make([]int, len(x.nodes))
	via := make([]step[E, O], len(x.nodes))
	for i := range via {
		via[i].from = -1
	}
	for k := len(comps) - 1; k >= 0; k-- {
		v := comps[k][0]
		for _, e := range x.nodes[v].edges {
			if !x.nodes[e.to].terminal && longest[v]+1 > longest[e.to] {
				longest[e.to], via[e.to] = longest[v]+1, step[E, O]{v, e}
			}
		}
	}
	worst := -1
	for i, n := range x.nodes {
		if !n.terminal && longest[i] >= x.opt.Budget && (worst < 0 || longest[i] < longest[worst]) {
			worst = i
		}
	}
	if worst < 0 {
		return
	}
	var path []step[E, O]
	for v := worst; via[v].from >= 0; v = via[v].from {
		path = append(path, via[v])
	}
	slices.Reverse(path)
	x.violate(CheckBudget, fmt.Sprintf("%d events delivered without reaching a terminal state (budget %d)", len(path), x.opt.Budget),
		func() Trace[S, E, O] { return x.trace(path, -1) })
}

func (x *explorer[S, E, O]) walks() {
	if x.opt.Walks <= 0 || len(x.spec.Initial) == 0 {
		return
	}
	r := rand.New(rand.NewPCG(x.opt.Seed, x.opt.Seed^0x9e3779b97f4a7c15))
	for range x.opt.Walks {
		s := x.spec.Initial[r.IntN(len(x.spec.Initial))]
		pend := map[string]int{}
		t := Trace[S, E, O]{Initial: s, LoopFrom: -1}
		mk := func() Trace[S, E, O] { c := t; c.Steps = slices.Clone(t.Steps); return c }
		x.checkState(s, mk)
		for range x.opt.WalkLength {
			evs := x.spec.Events(s)
			x.checkEnabled(s, pend, evs, mk)
			if len(evs) == 0 {
				break
			}
			e := evs[r.IntN(len(evs))]
			s2, out := x.spec.Machine.Step(s, e)
			pend = x.nextPending(pend, e, out)
			t.Steps = append(t.Steps, TraceStep[S, E, O]{e, out, s2})
			x.rep.WalkSteps++
			x.observe(s, e, s2)
			if x.terminal(s) {
				x.checkAbsorbing(s, e, s2, out, mk)
				break
			}
			x.checkState(s2, mk)
			if x.opt.Budget > 0 && len(t.Steps) >= x.opt.Budget && !x.terminal(s2) {
				x.violate(CheckBudget, fmt.Sprintf("%d events delivered without reaching a terminal state (budget %d)", len(t.Steps), x.opt.Budget), mk)
				break
			}
			s = s2
		}
	}
}

// sccs returns the strongly connected components of the subgraph induced by
// in, sinks first (Tarjan's algorithm, iterative).
func sccs(n int, succ func(int) []int, in func(int) bool) [][]int {
	index, low := make([]int, n), make([]int, n)
	for i := range index {
		index[i] = -1
	}
	onStack := make([]bool, n)
	var stack []int
	var out [][]int
	counter := 0
	type frame struct {
		v, next int
		succ    []int
	}
	visit := func(v int) frame {
		index[v], low[v] = counter, counter
		counter++
		stack, onStack[v] = append(stack, v), true
		return frame{v: v, succ: succ(v)}
	}
	for root := range n {
		if !in(root) || index[root] >= 0 {
			continue
		}
		calls := []frame{visit(root)}
		for len(calls) > 0 {
			f := &calls[len(calls)-1]
			if f.next < len(f.succ) {
				w := f.succ[f.next]
				f.next++
				if !in(w) {
					continue
				}
				if index[w] < 0 {
					calls = append(calls, visit(w))
				} else if onStack[w] {
					low[f.v] = min(low[f.v], index[w])
				}
				continue
			}
			v := f.v
			calls = calls[:len(calls)-1]
			if len(calls) > 0 {
				p := calls[len(calls)-1].v
				low[p] = min(low[p], low[v])
			}
			if low[v] == index[v] {
				var comp []int
				for {
					w := stack[len(stack)-1]
					stack, onStack[w] = stack[:len(stack)-1], false
					comp = append(comp, w)
					if w == v {
						break
					}
				}
				out = append(out, comp)
			}
		}
	}
	return out
}
