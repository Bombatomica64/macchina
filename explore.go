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
	// AllViolations reports every distinct (check, state) violation, each
	// with its shortest known trace, instead of only the first of each check.
	// Use it to compare the full set against an allow-list (Report.Unexpected).
	AllViolations bool
	// MaxViolations caps the violations kept with AllViolations (default
	// 1000); Report.Truncated tells when the cap was hit.
	MaxViolations int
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
// State is the Spec.Key of the offending state: the state that breaks an
// invariant, deadlocks, leaves a command unanswered, exceeds the budget or
// fails to self-loop, or the state where a livelock or budget cycle starts.
type Violation[S, E, O any] struct {
	Check   string         `json:"check"`
	Message string         `json:"message"`
	State   string         `json:"state"`
	Trace   Trace[S, E, O] `json:"trace"`
}

// ViolationKey identifies a violation across runs: its check and the key of
// its offending state.
type ViolationKey struct {
	Check string `json:"check"`
	State string `json:"state"`
}

// Key returns v's identity for allow-lists.
func (v Violation[S, E, O]) Key() ViolationKey { return ViolationKey{v.Check, v.State} }

func (v Violation[S, E, O]) String() string {
	return fmt.Sprintf("%s: %s (%d events)\n%s", v.Check, v.Message, len(v.Trace.Steps), v.Trace)
}

// Report is the outcome of Explore. By default only the first (shortest)
// violation of each check is kept; with Options.AllViolations, one per
// distinct (check, state), in the order found.
type Report[S, E, O any] struct {
	States     int                  `json:"states"`
	Edges      int                  `json:"edges"`
	Depth      int                  `json:"depth"`
	Complete   bool                 `json:"complete"`
	WalkSteps  int                  `json:"walk_steps"`
	Violations []Violation[S, E, O] `json:"violations"`
	// Truncated is set when AllViolations hit MaxViolations.
	Truncated bool     `json:"truncated,omitempty"`
	Diagram   *Diagram `json:"diagram,omitempty"`
}

// Err returns nil when no check failed, otherwise every violation as text.
func (r *Report[S, E, O]) Err() error {
	var errs []error
	for _, v := range r.Violations {
		errs = append(errs, errors.New(v.String()))
	}
	return errors.Join(errs...)
}

// Violation returns the violation of the named check with the shortest
// trace, if any.
func (r *Report[S, E, O]) Violation(check string) (Violation[S, E, O], bool) {
	best, ok := Violation[S, E, O]{}, false
	for _, v := range r.Violations {
		if v.Check == check && (!ok || len(v.Trace.Steps) < len(best.Trace.Steps)) {
			best, ok = v, true
		}
	}
	return best, ok
}

// Unexpected returns the violations whose key is not in allowed. Run Explore
// with AllViolations and fail on any result: a known violation stays
// accepted, and a new one of the same check is still caught.
func (r *Report[S, E, O]) Unexpected(allowed []ViolationKey) []Violation[S, E, O] {
	var out []Violation[S, E, O]
	for _, v := range r.Violations {
		if !slices.Contains(allowed, v.Key()) {
			out = append(out, v)
		}
	}
	return out
}

// edge is a step found from a state: the node it leads to and its event. Its
// outputs are not kept: a trace steps again to show them. tree marks the step
// that first reached its target (the target's parent and via).
type edge[E any] struct {
	to   int
	ev   E
	tree bool
}

// node is what the explorer keeps of a state. The state itself is kept only
// until it is expanded: the key identifies it from then on, and a trace
// rebuilds it by stepping again from its initial state along the events that
// first reached it (rebuild). A state's size is the model's (a queue that
// grows with the depth makes it grow too), so keeping every state seen, with
// its outputs and a copy of the step that reached it, cost several times what
// the key costs.
type node[S, E any] struct {
	key    string // Spec.Key, "\x00", pendingKey: the identity, shared with the index
	keyLen int    // the length of the Spec.Key part
	s      S      // the state, while held
	held   bool
	// pend is shared by every node with the same counts (explorer.pends):
	// never changed in place
	pend               map[string]int
	parent             int // -1 for an initial state
	root               int // the index in Spec.Initial of the state this one was first reached from
	depth              int
	via                E // the event from parent
	edges              []edge[E]
	expanded, terminal bool
	goal               bool // terminal or quiescent
}

func (n *node[S, E]) stateKey() string { return n.key[:n.keyLen] }

type explorer[S, E, O any] struct {
	spec     Spec[S, E, O]
	opt      Options
	nodes    []*node[S, E]
	index    map[string]int
	pends    map[string]map[string]int
	answerOf map[string][]string
	rep      *Report[S, E, O]
	diag     *DiagramBuilder
	seen     map[ViolationKey]bool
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
	if opt.MaxViolations == 0 {
		opt.MaxViolations = 1000
	}
	if spec.Key == nil {
		spec.Key = func(s S) string { return string(mustJSON(s)) }
	}
	if spec.EventName == nil {
		spec.EventName = EventName[E]
	}
	x := &explorer[S, E, O]{spec: spec, opt: opt, index: map[string]int{}, pends: map[string]map[string]int{}, answerOf: map[string][]string{}, rep: &Report[S, E, O]{}, seen: map[ViolationKey]bool{}}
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

// violate records a violation of check in the state whose Spec.Key stateKey
// gives, unless it is already known: by check alone, or by (check, state) with
// AllViolations. Callers find violations in order of trace length, so the
// first kept is shortest.
func (x *explorer[S, E, O]) violate(check, msg string, stateKey func() string, mk func() Trace[S, E, O]) {
	key := ViolationKey{check, stateKey()}
	if x.opt.AllViolations {
		if x.seen[key] {
			return
		}
		if len(x.rep.Violations) >= x.opt.MaxViolations {
			x.rep.Truncated = true
			return
		}
	} else if x.seen[ViolationKey{Check: check}] {
		return
	}
	x.seen[key], x.seen[ViolationKey{Check: check}] = true, true
	x.rep.Violations = append(x.rep.Violations, Violation[S, E, O]{check, msg, key.State, mk()})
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

func (x *explorer[S, E, O]) checkState(s S, key func() string, mk func() Trace[S, E, O]) {
	for _, inv := range x.spec.Invariants {
		if err := inv.Check(s); err != nil {
			x.violate("invariant:"+inv.Name, err.Error(), key, mk)
		}
	}
}

// checkEnabled checks a state about to be expanded with its enabled events.
func (x *explorer[S, E, O]) checkEnabled(s S, key func() string, pend map[string]int, evs []E, mk func() Trace[S, E, O]) {
	if len(evs) == 0 && !x.goal(s) {
		x.violate(CheckDeadlock, "no event is enabled in a state that is neither terminal nor quiescent", key, mk)
	}
	if x.opt.AllowUnanswered || x.terminal(s) {
		return
	}
	enabled := map[string]bool{}
	for _, e := range evs {
		enabled[x.spec.EventName(e)] = true
	}
	var msgs []string
	for _, c := range slices.Sorted(maps.Keys(pend)) {
		if !slices.ContainsFunc(x.spec.Answers[c], func(n string) bool { return enabled[n] }) {
			msgs = append(msgs, fmt.Sprintf("command %q is pending but none of its answers %v is enabled", c, x.spec.Answers[c]))
		}
	}
	if len(msgs) > 0 {
		x.violate(CheckUnanswered, strings.Join(msgs, "; "), key, mk)
	}
}

// checkAbsorbing checks a step from a terminal state, the one whose Spec.Key is
// key.
func (x *explorer[S, E, O]) checkAbsorbing(key string, e E, s2 S, out []O, mk func() Trace[S, E, O]) {
	if len(out) > 0 || key != x.spec.Key(s2) {
		x.violate(CheckTerminal, fmt.Sprintf("terminal state does not self-loop on event %q", x.spec.EventName(e)),
			func() string { return key }, mk)
	}
}

// add records s, reached from parent by via (parent -1: the initial state
// Spec.Initial[root]), unless a state with its key and pending commands is
// known; it returns its node and whether it is new.
func (x *explorer[S, E, O]) add(s S, pend map[string]int, parent int, via E, depth, root int) (int, bool) {
	k, pk := x.spec.Key(s), pendingKey(pend)
	key := k + "\x00" + pk
	if i, ok := x.index[key]; ok {
		return i, false
	}
	if p, ok := x.pends[pk]; ok {
		pend = p
	} else {
		x.pends[pk] = pend
	}
	i := len(x.nodes)
	n := &node[S, E]{key: key, keyLen: len(k), s: s, held: true, pend: pend, parent: parent, root: root, depth: depth,
		via: via, terminal: x.terminal(s), goal: x.goal(s)}
	x.nodes = append(x.nodes, n)
	x.index[key] = i
	x.rep.Depth = max(x.rep.Depth, depth)
	x.checkState(s, n.stateKey, func() Trace[S, E, O] { return x.trace(x.chain(i), -1) })
	return i, true
}

func (x *explorer[S, E, O]) search() {
	var none E
	for r, s := range x.spec.Initial {
		x.add(s, map[string]int{}, -1, none, 0, r)
	}
	x.rep.Complete = true
	for i := 0; i < len(x.nodes); i++ {
		n := x.nodes[i]
		if x.opt.MaxDepth > 0 && n.depth >= x.opt.MaxDepth || len(x.nodes) >= x.opt.MaxStates {
			x.rep.Complete = false
			continue
		}
		n.expanded = true
		s := n.s
		evs := x.spec.Events(s)
		here := func() Trace[S, E, O] { return x.trace(x.chain(i), -1) }
		x.checkEnabled(s, n.stateKey, n.pend, evs, here)
		n.edges = make([]edge[E], 0, len(evs))
		for _, e := range evs {
			s2, out := x.spec.Machine.Step(s, e)
			to, isNew := x.add(s2, x.nextPending(n.pend, e, out), i, e, n.depth+1, n.root)
			ed := edge[E]{to: to, ev: e, tree: isNew}
			n.edges = append(n.edges, ed)
			x.rep.Edges++
			x.observe(s, e, s2)
			if n.terminal {
				x.checkAbsorbing(n.stateKey(), e, s2, out, func() Trace[S, E, O] { return x.trace(append(x.chain(i), step[E]{i, ed}), -1) })
			}
		}
		n.drop()
	}
	for _, n := range x.nodes { // the states left unexpanded
		n.drop()
	}
	x.rep.States = len(x.nodes)
}

// drop lets the state go: rebuild steps to it again if a trace needs it.
func (n *node[S, E]) drop() {
	var none S
	n.s, n.held = none, false
}

type step[E any] struct {
	from int
	edge[E]
}

// chain returns the breadth-first (shortest) path from an initial state to i.
func (x *explorer[S, E, O]) chain(i int) []step[E] {
	var path []step[E]
	for ; x.nodes[i].parent >= 0; i = x.nodes[i].parent {
		n := x.nodes[i]
		path = append(path, step[E]{n.parent, edge[E]{to: i, ev: n.via, tree: true}})
	}
	slices.Reverse(path)
	if len(path) == 0 {
		return []step[E]{{from: i, edge: edge[E]{to: -1}}}
	}
	return path
}

// rebuild returns node i's state: the state it was first reached as, stepped
// to again from its initial state along the events that first reached it
// (Step is deterministic), and checked against the node's key.
func (x *explorer[S, E, O]) rebuild(i int) S {
	if n := x.nodes[i]; n.held {
		return n.s
	}
	var line []int // i and its ancestors, i first
	for j := i; j >= 0; j = x.nodes[j].parent {
		line = append(line, j)
	}
	s, pend := x.spec.Initial[x.nodes[line[len(line)-1]].root], map[string]int{}
	for k := len(line) - 2; k >= 0; k-- {
		ev := x.nodes[line[k]].via
		var out []O
		s, out = x.spec.Machine.Step(s, ev)
		pend = x.nextPending(pend, ev, out)
	}
	x.same(i, s, pend)
	return s
}

// same panics unless s, with the pending commands pend, is node i's state: a
// state stepped to again must be the one the exploration found.
func (x *explorer[S, E, O]) same(i int, s S, pend map[string]int) {
	if x.spec.Key(s)+"\x00"+pendingKey(pend) != x.nodes[i].key {
		panic(fmt.Sprintf("macchina: stepping again to a state of the exploration gave another state (Step must be deterministic): %s", x.nodes[i].stateKey()))
	}
}

// trace renders a path. A path may start with a sentinel step (to == -1)
// that only names the initial node. Each step's outputs are Step's again, from
// the state the explorer stepped from; the state after it is its target's
// node's state (rebuild), as the exploration first reached it.
func (x *explorer[S, E, O]) trace(path []step[E], loopFrom int) Trace[S, E, O] {
	cur := path[0].from
	s := x.rebuild(cur)
	t := Trace[S, E, O]{Initial: s, Steps: []TraceStep[S, E, O]{}, LoopFrom: loopFrom}
	for _, st := range path {
		if st.to < 0 {
			continue
		}
		if st.from != cur {
			cur, s = st.from, x.rebuild(st.from)
		}
		s2, out := x.spec.Machine.Step(s, st.ev)
		x.same(st.to, s2, x.nextPending(x.nodes[cur].pend, st.ev, out))
		if !st.tree { // another state with the same key: the node's own
			s2 = x.rebuild(st.to)
		}
		t.Steps = append(t.Steps, TraceStep[S, E, O]{st.ev, out, s2})
		cur, s = st.to, s2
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
func (x *explorer[S, E, O]) within(from int, member map[int]bool, target func(int) bool) []step[E] {
	prev := map[int]step[E]{}
	queue := []int{from}
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		for _, e := range x.nodes[v].edges {
			if _, seen := prev[e.to]; seen || !member[e.to] {
				continue
			}
			prev[e.to] = step[E]{v, e}
			if target(e.to) {
				var path []step[E]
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

// livelock looks for fair cycles that avoid terminal and quiescent states,
// one per strongly connected component, shallowest first.
func (x *explorer[S, E, O]) livelock() {
	comps := sccs(len(x.nodes), x.succ, func(i int) bool { return x.nodes[i].expanded && !x.nodes[i].goal })
	for _, c := range x.byDepth(comps) {
		if x.fair(c.comp) {
			x.violate(CheckLivelock, "the machine can cycle forever without reaching a terminal or quiescent state, even though every requested command is answered",
				x.nodes[c.entry].stateKey, func() Trace[S, E, O] { return x.loopTrace(c.entry, x.fairCycle(c.entry, c.comp)) })
		}
	}
}

// fair reports whether a strongly connected component contains a fair
// cycle: one along which no command stays pending forever unanswered, i.e.
// the host answers every command it is asked for. A command is answered on a
// cycle when some state of it does not have it pending, or when one of its
// events answers it (a delivery that requests the same command again, a
// message re-publishing itself, is answered: the cycle is fair and reported).
// Such a cycle exists exactly when every command pending in all states of the
// component is answered by an edge inside it (a tour of the component through
// those edges is one).
func (x *explorer[S, E, O]) fair(comp []int) bool {
	stuck := maps.Clone(x.nodes[comp[0]].pend)
	for _, v := range comp {
		maps.DeleteFunc(stuck, func(c string, _ int) bool { return x.nodes[v].pend[c] == 0 })
	}
	member := members(comp)
	for _, v := range comp {
		for _, e := range x.nodes[v].edges {
			if member[e.to] {
				maps.DeleteFunc(stuck, func(c string, _ int) bool {
					return slices.Contains(x.answerOf[x.spec.EventName(e.ev)], c)
				})
			}
		}
	}
	return len(stuck) == 0
}

// fairCycle builds a cycle from entry within comp that, for every command
// pending at entry, visits a state where it is not pending or takes an edge
// that answers it.
func (x *explorer[S, E, O]) fairCycle(entry int, comp []int) []step[E] {
	member := members(comp)
	met := func(e edge[E], c string) bool {
		return x.nodes[e.to].pend[c] == 0 || slices.Contains(x.answerOf[x.spec.EventName(e.ev)], c)
	}
	// seek is a shortest path from `from` whose last edge satisfies target,
	// within the component (the edge may lead back to a state already seen).
	seek := func(from int, target func(edge[E]) bool) []step[E] {
		prev := map[int]step[E]{}
		queue := []int{from}
		for len(queue) > 0 {
			v := queue[0]
			queue = queue[1:]
			for _, e := range x.nodes[v].edges {
				if !member[e.to] {
					continue
				}
				if target(e) {
					path := []step[E]{{v, e}}
					for w := v; w != from; w = prev[w].from {
						path = append(path, prev[w])
					}
					slices.Reverse(path)
					return path
				}
				if _, seen := prev[e.to]; seen || e.to == from {
					continue
				}
				prev[e.to] = step[E]{v, e}
				queue = append(queue, e.to)
			}
		}
		return nil
	}
	var cycle []step[E]
	cur, need := entry, maps.Clone(x.nodes[entry].pend)
	for len(need) > 0 {
		seg := seek(cur, func(e edge[E]) bool {
			for c := range need {
				if met(e, c) {
					return true
				}
			}
			return false
		})
		cycle, cur = append(cycle, seg...), seg[len(seg)-1].to
		last := seg[len(seg)-1].edge
		maps.DeleteFunc(need, func(c string, _ int) bool { return met(last, c) })
	}
	if cur != entry || len(cycle) == 0 {
		cycle = append(cycle, seek(cur, func(e edge[E]) bool { return e.to == entry })...)
	}
	return cycle
}

type entered struct {
	comp  []int
	entry int // the component's shallowest state
}

// byDepth returns the cyclic components ordered by the depth of their
// shallowest state, so the first reported has the shortest prefix.
func (x *explorer[S, E, O]) byDepth(comps [][]int) []entered {
	var out []entered
	for _, comp := range comps {
		if x.cyclic(comp) {
			out = append(out, entered{comp, slices.MinFunc(comp, func(a, b int) int { return x.nodes[a].depth - x.nodes[b].depth })})
		}
	}
	slices.SortStableFunc(out, func(a, b entered) int { return x.nodes[a.entry].depth - x.nodes[b.entry].depth })
	return out
}

func members(comp []int) map[int]bool {
	m := map[int]bool{}
	for _, v := range comp {
		m[v] = true
	}
	return m
}

// loopTrace renders the shortest path to entry followed by a cycle back to it.
func (x *explorer[S, E, O]) loopTrace(entry int, cycle []step[E]) Trace[S, E, O] {
	prefix := x.chain(entry)
	loopFrom := len(prefix)
	if prefix[0].to < 0 {
		loopFrom = 0
	}
	return x.trace(append(prefix, cycle...), loopFrom)
}

// budget checks that no path of Budget events or more ends in a non-terminal
// state: first for cycles of non-terminal states, then, when there are none,
// for paths longer than the budget.
func (x *explorer[S, E, O]) budget() {
	comps := sccs(len(x.nodes), x.succ, func(i int) bool { return !x.nodes[i].terminal })
	if cyclic := x.byDepth(comps); len(cyclic) > 0 {
		for _, c := range cyclic {
			x.violate(CheckBudget, fmt.Sprintf("a cycle of non-terminal states makes the number of events unbounded (budget %d)", x.opt.Budget),
				x.nodes[c.entry].stateKey, func() Trace[S, E, O] {
					return x.loopTrace(c.entry, x.within(c.entry, members(c.comp), func(j int) bool { return j == c.entry }))
				})
		}
		return
	}
	// Acyclic: longest paths in topological order (Tarjan emits sinks first).
	longest := make([]int, len(x.nodes))
	via := make([]step[E], len(x.nodes))
	for i := range via {
		via[i].from = -1
	}
	for k := len(comps) - 1; k >= 0; k-- {
		v := comps[k][0]
		for _, e := range x.nodes[v].edges {
			if !x.nodes[e.to].terminal && longest[v]+1 > longest[e.to] {
				longest[e.to], via[e.to] = longest[v]+1, step[E]{v, e}
			}
		}
	}
	// Every longer path crosses a state exactly Budget events deep.
	for i, n := range x.nodes {
		if n.terminal || longest[i] != x.opt.Budget {
			continue
		}
		x.violate(CheckBudget, fmt.Sprintf("%d events delivered without reaching a terminal state (budget %d)", x.opt.Budget, x.opt.Budget),
			n.stateKey, func() Trace[S, E, O] {
				var path []step[E]
				for v := i; via[v].from >= 0; v = via[v].from {
					path = append(path, via[v])
				}
				slices.Reverse(path)
				return x.trace(path, -1)
			})
	}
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
		key := func() string { return x.spec.Key(s) }
		x.checkState(s, key, mk)
		for range x.opt.WalkLength {
			evs := x.spec.Events(s)
			x.checkEnabled(s, key, pend, evs, mk)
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
				x.checkAbsorbing(x.spec.Key(s), e, s2, out, mk)
				break
			}
			key2 := func() string { return x.spec.Key(s2) }
			x.checkState(s2, key2, mk)
			if x.opt.Budget > 0 && len(t.Steps) >= x.opt.Budget && !x.terminal(s2) {
				x.violate(CheckBudget, fmt.Sprintf("%d events delivered without reaching a terminal state (budget %d)", len(t.Steps), x.opt.Budget), key2, mk)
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
