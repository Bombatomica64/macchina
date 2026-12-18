package kvasir

import (
	"cmp"
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"math"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

// The second checker: an explorer written apart from CheckWhole and CheckStage, from their documentation, to confirm
// them on worlds small enough for it (the reference system #499). It shares with them only the models (the members' reducers,
// loads and effects, Env, Carried, the conditions, a stage's Shows, Signals, Obs, Weight) and none of their machinery:
//   - it keeps every state whole, keyed by its JSON (as System.Check does): no fingerprints, so no collisions;
//   - with Naive.Raw it keeps each queue in the order its events came, delivers every one of them, duplicates too, and
//     then checks that the reduction CheckWhole makes is sound: the states whose queues hold the same events in another
//     order (a class) must have the same steps, into the same classes, with the same labels (a bisimulation); the
//     counts it reports are of classes, which is what CheckWhole counts;
//   - its own bus (deliveries, answers, failures, MaxDeliver and dead, waits, interruptions, crashes, shared queues)
//     and its own reading of a stage's labels, ends and ignored events;
//   - breadth-first, one goroutine; "comes to rest" as a fixpoint forward, not a search backward;
//   - a stage's interface as its own subset construction, compared with CheckStage's by walking both automata at once
//     (the same language: the same labels and ends after every word), CheckStage's then checked minimal by filling the
//     table of its distinguishable pairs (not Moore's refinement, which built it), and its weights summed again.

// Naive is the second checker's options.
type Naive struct {
	// MaxStates stops it (the report says incomplete): raw states with Raw, classes without. Default 500,000.
	MaxStates int
	// Raw keeps the queues in their order and checks the multiset reduction (see above). Without it the classes are
	// explored directly, each from the first of its states found.
	Raw bool
	// MaxMinimal is the largest interface whose minimality is checked (its pairs of states). Default 4,000.
	MaxMinimal int
}

// NaiveReport is what the second checker found.
type NaiveReport struct {
	// States, Edges and Settled count classes (states up to the order of their queues), as WholeReport does.
	States, Edges, Settled int
	// RawStates are the states explored with their queues in order (Raw), else 0.
	RawStates int
	Complete  bool
	// Broken are the conditions broken, known bugs too, sorted; Stuck the states from which rest can't be reached.
	Broken []string
	Stuck  int
}

// nrun is a run in progress.
type nrun struct {
	Pending bool   `json:"pending,omitempty"`
	Msg     queued `json:"msg"`
	Run     any    `json:"run"`
}

// nstate is a state: the world, each queue in the order its events came, the runs.
type nstate[W any] struct {
	World   W                   `json:"world"`
	Queues  map[string][]queued `json:"queues,omitempty"`
	Running map[string]nrun     `json:"running,omitempty"`
	Crashes int                 `json:"crashes,omitempty"`
	Faults  int                 `json:"faults,omitempty"`
}

func (s nstate[W]) copy() nstate[W] {
	q := map[string][]queued{}
	for k, v := range s.Queues {
		q[k] = slices.Clone(v)
	}
	s.Queues, s.Running = q, maps.Clone(s.Running)
	if s.Running == nil {
		s.Running = map[string]nrun{}
	}
	return s
}

func (s nstate[W]) atRest() bool { return len(s.Queues) == 0 && len(s.Running) == 0 }

func jsonKey(v any) string {
	b, err := json.Marshal(v)
	if err != nil {
		panic(fmt.Sprintf("kvasir: naive: a state JSON can't encode: %v", err))
	}
	return string(b)
}

// classKey is s up to the order of its queues.
func (s nstate[W]) classKey() string {
	c := s
	c.Queues = map[string][]queued{}
	for k, q := range s.Queues {
		keys := make([]string, len(q))
		for i := range q {
			keys[i] = jsonKey(q[i])
		}
		idx := make([]int, len(q))
		for i := range idx {
			idx[i] = i
		}
		slices.SortStableFunc(idx, func(a, b int) int { return strings.Compare(keys[a], keys[b]) })
		sorted := make([]queued, len(q))
		for i, j := range idx {
			sorted[i] = q[j]
		}
		c.Queues[k] = sorted
	}
	return jsonKey(c)
}

// sysState is s as a stage's Weight reads it.
func (s nstate[W]) sysState() SysState[W] {
	out := SysState[W]{World: s.World, Crashes: s.Crashes, Faults: s.Faults}
	if len(s.Queues) > 0 {
		out.Queues = maps.Clone(s.Queues)
	}
	if len(s.Running) > 0 {
		out.Running = map[string]*running{}
		for k, r := range s.Running {
			out.Running[k] = &running{Msg: r.Msg, Run: r.Run}
		}
	}
	return out
}

// naive is one exploration.
type naive[W any] struct {
	retryKeep               [2]string
	crashOnly, spentRetries bool
	sys                     *System[W]
	st                      *Stage[W] // nil: a whole system
}

// a nmove is a step the state allows: what kind, whose, which.
type nmove struct {
	kind   string // env, deliver, answer, crash
	member string
	index  int
	name   string // the event's type, the fact's name
}

// a nstep is a move taken: the state after it, what it published (each with the world before it was carried).
type nstep[W any] struct {
	move  nmove
	next  nstate[W]
	sent  []sent[W]
	env   *EnvEvent[W]
	edge  string // the key the explorer's edges are counted by: a delivery by its event, not its place in the queue
	err   error
	input bool
}

func (nv *naive[W]) member(name string) *Member[W] {
	for i := range nv.sys.Members {
		if nv.sys.Members[i].name == name {
			return &nv.sys.Members[i]
		}
	}
	panic("kvasir: naive: no member " + name)
}

func (nv *naive[W]) queueOf(mb *Member[W]) string {
	if mb.shares != "" {
		return mb.shares
	}
	return mb.name
}

// ownDead says m is what one of this system's own queues gave up, not another stage's.
func (nv *naive[W]) ownDead(m Msg) bool {
	if d, ok := m.Data.(map[string]any); ok && m.Type == DeadType {
		for _, mb := range nv.sys.Members {
			if d["consumer"] == nv.queueOf(&mb) {
				return true
			}
		}
	}
	return false
}

// carry puts m on the bus: recorded as sent, carried into the world, queued for each member of its own queue that
// takes it.
func (nv *naive[W]) carry(s *nstate[W], m Msg, out *[]sent[W]) {
	*out = append(*out, sent[W]{before: s.World, msg: m})
	if nv.sys.Carried != nil {
		s.World = nv.sys.Carried(s.World, m)
	}
	var from string // a dead event's consumer
	if d, ok := m.Data.(map[string]any); ok && m.Type == DeadType {
		from, _ = d["consumer"].(string)
	}
	for _, mb := range nv.sys.Members {
		if mb.shares != "" || !slices.Contains(mb.takes, m.Type) && (from == "" || !slices.Contains(mb.takes, "dead."+from)) {
			continue
		}
		s.Queues[mb.name] = append(s.Queues[mb.name], queued{Msg: m})
	}
}

// over ends name's run: its host's end, then its event acked, back in its queue, or dead.
func (nv *naive[W]) over(s *nstate[W], name string, how Ended, out *[]sent[W]) {
	r := s.Running[name]
	delete(s.Running, name)
	mb := nv.member(name)
	if mb.end != nil {
		s.World = mb.end(s.World, r.Run, how)
	}
	if !how.Failed {
		return
	}
	qn := nv.queueOf(mb)
	ev := r.Msg
	if how.Waited && !how.Crashed {
		s.Queues[qn] = append(s.Queues[qn], ev)
		return
	}
	ev.Fails++
	maxDeliver := nv.sys.MaxDeliver
	if maxDeliver == 0 {
		maxDeliver = 2
	}
	if ev.Fails < maxDeliver {
		s.Queues[qn] = append(s.Queues[qn], ev)
		return
	}
	if ev.Msg.Type == DeadType {
		return
	}
	nv.carry(s, Msg{Type: DeadType, ID: "dead:" + qn + ":" + ev.Msg.ID,
		Data: map[string]any{"consumer": qn, "event": ev.Msg}}, out)
}

// ran records name's run as it is now, ending it if it has ended; interrupted, its last answer was an interruption.
func (nv *naive[W]) ran(s *nstate[W], name string, run any, interrupted bool, out *[]sent[W]) {
	r := s.Running[name]
	r.Run = run
	s.Running[name] = r
	ended, failed, waited := nv.member(name).ended(run)
	if !ended {
		return
	}
	nv.over(s, name, Ended{Failed: failed, Waited: waited || (failed && interrupted)}, out)
}

func (nv *naive[W]) crashAll(s *nstate[W], out *[]sent[W]) {
	names := slices.Sorted(maps.Keys(s.Running))
	for _, n := range names {
		nv.over(s, n, Ended{Failed: true, Crashed: true}, out)
	}
}

// fault says a fact is the outside failing: an error, or one the system's Fault names.
func (nv *naive[W]) fault(f In) bool {
	return f.Name == Error || nv.sys.Fault != nil && nv.sys.Fault(f)
}

// faultsLeft says the outside may still fail in s.
func (nv *naive[W]) faultsLeft(s nstate[W]) bool {
	if nv.sys.Reliable {
		return false
	}
	if !nv.sys.BoundFaults {
		return true
	}
	limit := nv.sys.Faults
	if limit == 0 {
		limit = 1
	}
	return s.Faults < limit
}

// moves lists what may happen in s; noOutside leaves out the outside and the crash (an ignored event's runs).
func (nv *naive[W]) moves(s nstate[W], noOutside bool) []nmove {
	var ms []nmove
	if nv.sys.Env != nil && !noOutside {
		for i, ev := range nv.sys.Env(s.World) {
			ms = append(ms, nmove{kind: "env", index: i, name: ev.Msg.Type})
		}
	}
	for _, mb := range nv.sys.Members {
		r, busy := s.Running[mb.name]
		if !busy {
			for i, q := range s.Queues[nv.queueOf(&mb)] {
				ms = append(ms, nmove{kind: "deliver", member: mb.name, index: i, name: q.Msg.Type})
			}
			continue
		}
		cmd := mb.queue(r.Run)[0]
		if t, ok := PublishType(cmd); ok {
			ms = append(ms, nmove{kind: "answer", member: mb.name, index: 0, name: Published + ":" + t})
			if nv.faultsLeft(s) {
				ms = append(ms, nmove{kind: "answer", member: mb.name, index: 1, name: Error + ":" + t})
			}
			continue
		}
		outs := mb.effect(s.World, r.Run, cmd)
		if len(outs) == 0 {
			panic(fmt.Sprintf("kvasir: %s: %s's command %s has no outcome in its Effect", nv.sys.Name, mb.name, cmd.Name))
		}
		someOK := false
		for _, o := range outs {
			if !nv.fault(o.Fact) {
				someOK = true
			}
		}
		for i, o := range outs {
			// an error (or a fact Fault names) is the outside failing, unless every outcome is one (the code's own)
			if nv.fault(o.Fact) && someOK && !nv.faultsLeft(s) {
				continue
			}
			ms = append(ms, nmove{kind: "answer", member: mb.name, index: i, name: cmd.Name + ":" + o.Fact.Name})
		}
	}
	crashes := nv.sys.Crashes
	if crashes == 0 {
		crashes = 1
	}
	if !noOutside && s.Crashes < crashes && (len(s.Running) > 0 || nv.sys.IdleCrash) {
		ms = append(ms, nmove{kind: "crash"})
	}
	return ms
}

// take takes m in s.
func (nv *naive[W]) take(s nstate[W], m nmove) (st nstep[W]) {
	defer func() {
		if r := recover(); r != nil {
			st.err = fmt.Errorf("panic: %v", r)
		}
	}()
	n := s.copy()
	st.move = m
	out := &st.sent
	switch m.kind {
	case "env":
		ev := nv.sys.Env(s.World)[m.index]
		st.env, st.input = &ev, ev.Input
		n.World = ev.World // its world, then the crash it carries (EnvEvent)
		if ev.Crash {
			nv.crashAll(&n, out)
		}
		if ev.Msg.Type != "" {
			nv.carry(&n, ev.Msg, out)
		}
		for _, more := range ev.More {
			nv.carry(&n, more, out)
		}
		st.edge = fmt.Sprintf("env %d", m.index)
	case "deliver":
		mb := nv.member(m.member)
		qn := nv.queueOf(mb)
		q := n.Queues[qn]
		ev := q[m.index]
		n.Queues[qn] = append(slices.Clone(q[:m.index]), q[m.index+1:]...)
		n.Running[m.member] = nrun{Msg: ev}
		nv.ran(&n, m.member, mb.start(n.World, ev.Msg), false, out)
		if nv.erase(s) && !slices.Contains(nv.retryKeep[:], qn) {
			ev.Fails = 0
		}
		st.edge = "deliver " + m.member + " " + jsonKey(ev)
	case "answer":
		mb := nv.member(m.member)
		r := n.Running[m.member]
		cmd := mb.queue(r.Run)[0]
		var fact In
		forced := false // every outcome a failure: the code's own, not the outside's, so not counted
		if t, ok := PublishType(cmd); ok {
			if m.index == 0 {
				arg, _ := cmd.Payload.(PublishArg)
				nv.carry(&n, Msg{Type: t, ID: arg.ID, Data: arg.Data}, out)
				fact = Fact(Published, nil)
			} else {
				fact = Fact(Error, "publish failed")
			}
		} else {
			outs := mb.effect(n.World, r.Run, cmd)
			o := outs[m.index]
			n.World, fact = o.World, o.Fact
			forced = true
			for _, o := range outs {
				if !nv.fault(o.Fact) {
					forced = false
				}
			}
		}
		interrupted := fact.Name == Error && fact.Data == Interrupted
		if nv.fault(fact) && nv.sys.BoundFaults && !interrupted && !forced {
			n.Faults++
		}
		run, _ := mb.step(r.Run, fact)
		nv.ran(&n, m.member, run, interrupted, out)
		if nv.spentRetries && n.Faults > s.Faults && nv.erase(n) && !slices.Contains(nv.retryKeep[:], nv.queueOf(mb)) {
			if active, ok := n.Running[m.member]; ok {
				active.Pending = true
				n.Running[m.member] = active
			}
		}
		st.edge = fmt.Sprintf("answer %s %d", m.member, m.index)
	case "crash":
		n.Crashes++
		nv.crashAll(&n, out)
		st.edge = "crash"
	}
	for k, q := range n.Queues {
		if len(q) == 0 {
			delete(n.Queues, k)
		}
	}
	st.next = n
	return st
}

// labels are what a step shows each audience of the stage, by its label's JSON ("" an internal step).
func (nv *naive[W]) labels(before nstate[W], st nstep[W]) []string {
	var base Label
	var tick *Msg
	if st.move.kind == "crash" || st.env != nil && st.env.Crash {
		base.Crash = true
	}
	if st.env != nil && st.env.Msg.Type != "" && nv.st.Shared != nil && nv.st.Shared(st.env.Msg) {
		base.Env, tick = st.env.Msg.Type, &st.env.Msg
	}
	var keys []string
	for _, a := range nv.audiences() {
		l := base
		for _, p := range st.sent {
			if tick != nil && p.msg.Type == tick.Type && p.msg.ID == tick.ID {
				continue // the clock's event is the label's Env
			}
			if a.Shows == nil || a.Own && st.input && !nv.ownDead(p.msg) {
				continue
			}
			if m, ok := a.Shows(p.before, p.msg); ok {
				l.Msgs = append(l.Msgs, m)
			}
		}
		if a.Signals != nil {
			l.Msgs = append(l.Msgs, a.Signals(before.World, st.next.World)...)
		}
		if l.Crash || l.Env != "" || len(l.Msgs) > 0 {
			keys = append(keys, jsonKey(l))
		} else {
			keys = append(keys, "")
		}
	}
	return keys
}

func (nv *naive[W]) audiences() []Audience[W] {
	if nv.st == nil {
		return nil
	}
	if len(nv.st.To) > 0 {
		return nv.st.To
	}
	return []Audience[W]{{Shows: nv.st.Shows, Signals: nv.st.Signals}}
}

// ignored checks m, another stage's event, against w as Stage.Ignores says.
func (nv *naive[W]) ignored(w W, m Msg) error {
	s := nstate[W]{World: w, Queues: map[string][]queued{}, Running: map[string]nrun{}}
	var out []sent[W]
	nv.carry(&s, m, &out)
	if jsonKey(s.World) != jsonKey(w) {
		return errors.New("it changes the world as it is carried")
	}
	for _, mb := range nv.sys.Members { // each pod of each queue that takes it, on its own
		for _, ev := range s.Queues[nv.queueOf(&mb)] {
			n := nstate[W]{World: w, Queues: map[string][]queued{}, Running: map[string]nrun{mb.name: {Msg: ev}}}
			nv.ran(&n, mb.name, mb.start(w, ev.Msg), false, &out)
			switch {
			case len(out) > 1:
				return fmt.Errorf("a run of it published %s", out[1].msg.Type)
			case len(n.Running) > 0:
				return fmt.Errorf("%s's run of it goes on", mb.name)
			case len(n.Queues) > 0:
				return fmt.Errorf("%s's run of it doesn't end well: the event comes back", mb.name)
			case jsonKey(n.World) != jsonKey(w):
				return fmt.Errorf("%s's run of it changes the world", mb.name)
			}
		}
	}
	return nil
}

// nclass is a class of states: the first of them found, and its steps.
type nclass[W any] struct {
	s     nstate[W]
	to    []int      // the step's class
	labs  [][]string // by step, the label for each audience
	input []bool     // by step, what the stage's own rest may not use: an input, a failure spent
	sig   string     // its steps as a set: (step, class, labels), for the bisimulation
}

// a ndfa is the second checker's interface: subsets of classes, by the labels' JSON.
type ndfa struct {
	sets        [][]int
	nodeWeights []float64
	next        []map[string]int // by state, the label's JSON → the state
	obs         []map[string]bool
	weight      []float64
	raw         int // its states, sinks too
}

// naiveResult is an exploration's report and, for a stage, its interfaces and what it published.
type naiveResult struct {
	rep       NaiveReport
	dfas      []ndfa
	labels    map[string]bool
	published map[string]bool
	obs       map[string]bool
	whole     float64
	errs      error // the reduction not sound
}

func (nv *naive[W]) erase(s nstate[W]) bool {
	if !nv.spentRetries || s.Faults < cmp.Or(nv.sys.Faults, 1) {
		return nv.crashOnly
	}
	if nv.sys.Crashes < 0 {
		return nv.st.MoreCrashes(s.World) == 0
	}
	return s.Crashes >= cmp.Or(nv.sys.Crashes, 1)
}

// Keep actual failure counts in the BFS, even when comparing classes
// without them. Raw checks every representative's labelled successors.
func (nv *naive[W]) key(s nstate[W]) string {
	if nv.erase(s) {
		s = s.copy()
		for name, q := range s.Queues {
			if slices.Contains(nv.retryKeep[:], name) {
				continue
			}
			for i := range q {
				q[i].Fails = 0
			}
		}
		for name, r := range s.Running {
			if !r.Pending && !slices.Contains(nv.retryKeep[:], nv.queueOf(nv.member(name))) {
				r.Msg.Fails = 0
			}
			s.Running[name] = r
		}
	}
	return s.classKey()
}

func (nv *naive[W]) explore(o Naive) naiveResult {
	res := naiveResult{labels: map[string]bool{}, published: map[string]bool{}, obs: map[string]bool{}}
	maxStates := cmp.Or(o.MaxStates, 500_000)
	broken := map[string]bool{}
	var h *harm[W]
	if nv.st != nil && nv.st.Harmless != nil {
		h = newHarm(nv.st)
	}
	var classes []*nclass[W]
	classOf := map[string]int{}
	rawOf := map[string]bool{}
	var queue []nstate[W] // breadth-first: raw states with Raw, classes' first states without
	add := func(s nstate[W]) (int, bool) {
		ck := nv.key(s)
		id, ok := classOf[ck]
		if !ok {
			id = len(classes)
			classOf[ck] = id
			classes = append(classes, &nclass[W]{s: s})
		}
		if o.Raw {
			rk := jsonKey(s)
			if !rawOf[rk] {
				rawOf[rk] = true
				queue = append(queue, s)
			}
		} else if !ok {
			queue = append(queue, s)
		}
		return id, !ok
	}
	var inits []int // the initial worlds' classes
	for _, w := range nv.sys.Initial {
		id, _ := add(nstate[W]{World: w})
		inits = append(inits, id)
	}
	complete := true
	var unsound []string
	for len(queue) > 0 {
		if len(classes) > maxStates || o.Raw && len(rawOf) > maxStates {
			complete = false
			break
		}
		s := queue[0]
		queue = queue[1:]
		id := classOf[nv.key(s)]
		c := classes[id]
		first := c.sig == "" && c.to == nil
		var ms []nmove
		func() {
			defer func() {
				if r := recover(); r != nil {
					broken["a state the model can't step from"] = true
					ms = nil
				}
			}()
			ms = nv.moves(s, false)
		}()
		var sig []string
		seen := map[string]bool{}
		for _, m := range ms {
			st := nv.take(s, m)
			if st.err != nil {
				broken["a step the model can't take"] = true
				continue
			}
			to, _ := add(st.next)
			var labs []string
			if nv.st != nil {
				labs = nv.labels(s, st)
				for _, l := range labs {
					if l != "" {
						res.labels[l] = true
					}
				}
				for _, p := range st.sent {
					res.published[jsonKey(p.msg)] = true
				}
			}
			sig = append(sig, fmt.Sprintf("%s %s|%d|%q|%v", m.kind, m.member+" "+m.name, to, labs, st.input))
			if first && !seen[st.edge] {
				seen[st.edge] = true
				c.to, c.labs = append(c.to, to), append(c.labs, labs)
				c.input = append(c.input, st.input || st.next.Faults > s.Faults)
			}
		}
		slices.Sort(sig)
		sig = slices.Compact(sig)
		key := strings.Join(sig, "\n") + "."
		if first {
			c.sig = key
			if c.to == nil {
				c.to = []int{}
			}
		} else if c.sig != key && len(unsound) < 3 {
			unsound = append(unsound, fmt.Sprintf("two states of one class step apart:\n  %s\n  %s\n  steps %q\n  and %q",
				jsonKey(c.s), jsonKey(s), c.sig, key))
		}
	}
	for _, u := range unsound {
		res.errs = errors.Join(res.errs, errors.New("the multiset reduction is not sound: "+u))
	}

	rep := NaiveReport{States: len(classes), Complete: complete}
	if o.Raw {
		rep.RawStates = len(rawOf)
	}
	// the conditions, each class once (a class's states share their world and whether they are at rest)
	weights := make([]float64, len(classes))
	ends := make([]string, len(classes))
	for i, c := range classes {
		rep.Edges += len(c.to)
		w := c.s.World
		for _, inv := range nv.sys.Invariants {
			if inv.Check(w) != nil {
				broken[inv.Name] = true
			}
		}
		if c.s.atRest() {
			rep.Settled++
			for _, inv := range nv.sys.Settled {
				if inv.Check(w) != nil {
					broken["settled: "+inv.Name] = true
				}
			}
		}
		if nv.st == nil {
			continue
		}
		if h != nil && len(nv.st.Ignores) > 0 { // the explorer's own check: this one has none of its own
			if h.check(c.s.sysState()) != nil {
				broken["ignores harmlessly"] = true
			}
		}
		for _, m := range nv.st.Ignores {
			if h == nil && nv.ignored(w, m) != nil {
				broken["ignores "+m.Type+" "+m.ID] = true
			}
		}
		weights[i] = 1
		if nv.st.Weight != nil {
			weights[i] = nv.st.Weight(c.s.sysState())
		} else if nv.st.WorldWeight != nil {
			weights[i] = nv.st.WorldWeight(w)
		}
		res.whole += weights[i]
		if nv.st.Obs != nil && c.s.atRest() && (nv.sys.Env == nil || len(nv.sys.Env(w)) == 0) {
			ends[i] = jsonKey(nv.st.Obs(w))
			res.obs[ends[i]] = true
		}
	}
	// comes to rest: a fixpoint, forward (a stage's inputs aside, and the failures: the whole's one budget)
	if complete {
		rest := make([]bool, len(classes))
		for i, c := range classes {
			rest[i] = c.s.atRest()
		}
		for changed := true; changed; {
			changed = false
			for i, c := range classes {
				if rest[i] {
					continue
				}
				for k, to := range c.to {
					if rest[to] && !(nv.st != nil && c.input[k]) {
						rest[i], changed = true, true
						break
					}
				}
			}
		}
		for _, ok := range rest {
			if !ok {
				rep.Stuck++
			}
		}
		if rep.Stuck > 0 {
			broken["comes to rest"] = true
		}
	}
	rep.Broken = slices.Sorted(maps.Keys(broken))
	res.rep = rep
	if nv.st == nil || nv.st.Obs == nil || !complete {
		return res
	}
	for a := range nv.audiences() {
		res.dfas = append(res.dfas, nv.subsets(classes, inits, a, ends, weights))
	}
	return res
}

// subsets is the a-th audience's interface: the subsets of classes a word of labels may leave the stage in.
func (nv *naive[W]) subsets(classes []*nclass[W], inits []int, a int, ends []string, weights []float64) ndfa {
	closure := func(seeds []int) []int {
		in := map[int]bool{}
		todo := slices.Clone(seeds)
		for len(todo) > 0 {
			v := todo[len(todo)-1]
			todo = todo[:len(todo)-1]
			if in[v] {
				continue
			}
			in[v] = true
			for k, to := range classes[v].to {
				if classes[v].labs[k][a] == "" {
					todo = append(todo, to)
				}
			}
		}
		return slices.Sorted(maps.Keys(in))
	}
	var d ndfa
	index := map[string]int{}
	var sets [][]int
	intern := func(set []int) int {
		k := fmt.Sprint(set)
		if id, ok := index[k]; ok {
			return id
		}
		index[k] = len(sets)
		sets = append(sets, set)
		var wt float64
		for _, v := range set {
			wt += weights[v]
		}
		d.next, d.obs, d.weight = append(d.next, map[string]int{}), append(d.obs, map[string]bool{}), append(d.weight, wt)
		return len(sets) - 1
	}
	intern(closure(inits))
	sinks := map[string]bool{}
	for i := 0; i < len(sets); i++ {
		moves := map[string][]int{}
		for _, v := range sets[i] {
			if ends[v] != "" {
				d.obs[i][ends[v]] = true
				sinks[ends[v]] = true
			}
			for k, to := range classes[v].to {
				if l := classes[v].labs[k][a]; l != "" {
					moves[l] = append(moves[l], to)
				}
			}
		}
		for _, l := range slices.Sorted(maps.Keys(moves)) {
			d.next[i][l] = intern(closure(moves[l]))
		}
	}
	d.sets, d.nodeWeights = sets, weights
	d.raw = len(sets) + len(sinks)
	return d
}

// CheckNaive explores sys with the second checker.
func CheckNaive[W any](o Naive, sys *System[W]) (NaiveReport, error) {
	nv := &naive[W]{sys: sys}
	res := nv.explore(o)
	return res.rep, res.errs
}

// ErrDisagree is wrapped by the errors of ConfirmWhole and ConfirmStageTo when the explorer and the second checker
// disagree.
var ErrDisagree = errors.New("the explorer and the second checker disagree")

var suchStates = regexp.MustCompile(`\((\d+) such states\)`)

// compareReports is where rep (CheckWhole's) and n (the second checker's) disagree.
func compareReports[W any](sys *System[W], rep WholeReport, n NaiveReport) error {
	var errs []string
	if rep.Complete != n.Complete {
		errs = append(errs, fmt.Sprintf("complete: explorer %v, second %v", rep.Complete, n.Complete))
	}
	if !rep.Complete || !n.Complete {
		return joinDisagree(sys.Name, errs)
	}
	if rep.States != n.States {
		errs = append(errs, fmt.Sprintf("states: explorer %d, second %d", rep.States, n.States))
	}
	if rep.Edges != n.Edges {
		errs = append(errs, fmt.Sprintf("edges: explorer %d, second %d", rep.Edges, n.Edges))
	}
	if rep.Settled != n.Settled {
		errs = append(errs, fmt.Sprintf("states at rest: explorer %d, second %d", rep.Settled, n.Settled))
	}
	broken := slices.Clone(rep.Broken)
	stuck := 0
	for _, v := range append(slices.Clone(rep.Violations), rep.Bugs...) {
		if strings.HasPrefix(v, sys.Name+": comes to rest: ") {
			if m := suchStates.FindStringSubmatch(v); m != nil {
				stuck, _ = strconv.Atoi(m[1])
			}
		}
	}
	for name := range sys.Bugs {
		for _, b := range rep.Bugs {
			if strings.HasPrefix(b, sys.Name+": "+name+": ") {
				broken = append(broken, name)
				break
			}
		}
	}
	slices.Sort(broken)
	broken = slices.Compact(broken)
	if !slices.Equal(broken, n.Broken) {
		errs = append(errs, fmt.Sprintf("broken: explorer %q, second %q", broken, n.Broken))
	}
	if stuck != n.Stuck {
		errs = append(errs, fmt.Sprintf("states that can't come to rest: explorer %d, second %d", stuck, n.Stuck))
	}
	return joinDisagree(sys.Name, errs)
}

func joinDisagree(name string, errs []string) error {
	if len(errs) == 0 {
		return nil
	}
	return fmt.Errorf("%w: %s: %s", ErrDisagree, name, strings.Join(errs, "; "))
}

// ConfirmWhole explores sys with CheckWhole and with the second checker, and returns CheckWhole's report and error,
// joined with ErrDisagree's where the two disagree (states, edges, states at rest, conditions broken, states that
// can't come to rest, completeness) or where the multiset reduction isn't sound (Naive.Raw).
func ConfirmWhole[W any](n Naive, o Whole, sys *System[W]) (WholeReport, NaiveReport, error) {
	rep, err := CheckWhole(o, sys)
	if !sys.busPlain() {
		return rep, NaiveReport{}, errors.Join(err, fmt.Errorf("kvasir: %s: the second checker has no Drops, LostAcks, Copies or OnePlace", sys.Name))
	}
	nv := &naive[W]{sys: sys}
	res := nv.explore(n)
	if d := compareReports(sys, rep, res.rep); d != nil {
		err = errors.Join(err, d)
	}
	if res.errs != nil {
		err = errors.Join(err, fmt.Errorf("%w: %s: %w", ErrDisagree, sys.Name, res.errs))
	}
	return rep, res.rep, err
}

// ConfirmStageTo is CheckStageTo, confirmed by the second checker: ConfirmWhole's comparisons, and each audience's
// interface: the same language (labels and ends after every word), minimal, the same weights, the same labels,
// events published and ends at rest.
func ConfirmStageTo[W any](n Naive, o Whole, s Stage[W]) (WholeReport, []*Interface[W], NaiveReport, error) {
	rep, ifaces, nrep, _, err := confirmStage(n, o, s, false)
	return rep, ifaces, nrep, err
}

// ConfirmStageKept is ConfirmStageTo with CheckStageKept's Explored.
func ConfirmStageKept[W any](n Naive, o Whole, s Stage[W]) (WholeReport, []*Interface[W], NaiveReport, *Explored[W],
	error) {
	return confirmStage(n, o, s, true)
}

func confirmStage[W any](n Naive, o Whole, s Stage[W], keep bool) (WholeReport, []*Interface[W], NaiveReport,
	*Explored[W], error) {
	rep, ifaces, kept, err := checkStage(o, s, keep)
	if !s.Sys.busPlain() {
		return rep, ifaces, NaiveReport{}, kept, errors.Join(err, fmt.Errorf("kvasir: %s: the second checker has no Drops, LostAcks, Copies or OnePlace", s.Sys.Name))
	}
	nv := &naive[W]{sys: s.Sys, st: &s, crashOnly: rep.CrashOnly, spentRetries: rep.SpentRetries, retryKeep: rep.retryKeep}
	res := nv.explore(n)
	var errs []string
	if d := compareReports(s.Sys, rep, res.rep); d != nil {
		err = errors.Join(err, d)
	}
	if res.errs != nil {
		err = errors.Join(err, fmt.Errorf("%w: %s: %w", ErrDisagree, s.Sys.Name, res.errs))
	}
	if !rep.Complete || !res.rep.Complete || len(ifaces) == 0 {
		return rep, ifaces, res.rep, kept, err
	}
	in := ifaces[0]
	if math.Abs(in.Whole-res.whole) > 1e-9*max(1, math.Abs(res.whole)) {
		errs = append(errs, fmt.Sprintf("whole: explorer %g, second %g", in.Whole, res.whole))
	}
	set := func(xs []string) []string { return slices.Sorted(slices.Values(xs)) }
	var pub, labs, obs []string
	for _, m := range in.Published {
		pub = append(pub, jsonKey(m))
	}
	for _, l := range in.Labels[1:] {
		labs = append(labs, jsonKey(l))
	}
	for _, w := range in.Obs {
		obs = append(obs, jsonKey(w))
	}
	if !slices.Equal(set(pub), slices.Sorted(maps.Keys(res.published))) {
		errs = append(errs, fmt.Sprintf("published: explorer %d events, second %d", len(pub), len(res.published)))
	}
	if !slices.Equal(set(labs), slices.Sorted(maps.Keys(res.labels))) {
		errs = append(errs, fmt.Sprintf("labels: explorer %q, second %q", set(labs), slices.Sorted(maps.Keys(res.labels))))
	}
	if !slices.Equal(slices.Compact(set(obs)), slices.Sorted(maps.Keys(res.obs))) {
		errs = append(errs, fmt.Sprintf("ends at rest: explorer %d, second %d", len(obs), len(res.obs)))
	}
	for a, d := range res.dfas {
		if a >= len(ifaces) {
			errs = append(errs, fmt.Sprintf("audiences: explorer %d, second %d", len(ifaces), len(res.dfas)))
			break
		}
		if e := sameInterface(d, ifaces[a], cmp.Or(n.MaxMinimal, 4000)); e != nil {
			errs = append(errs, fmt.Sprintf("audience %d: %v", a, e))
		}
	}
	if d := joinDisagree(s.Sys.Name, errs); d != nil {
		err = errors.Join(err, d)
	}
	return rep, ifaces, res.rep, kept, err
}

// ConfirmIgnores is e.CheckIgnores, confirmed by the second checker: the stage explored again by it with ignores in
// place of its Ignores, and ConfirmWhole's comparisons.
func ConfirmIgnores[W any](n Naive, o Whole, e *Explored[W], ignores []Msg) (WholeReport, NaiveReport, error) {
	rep, err := e.CheckIgnores(o, ignores)
	s := e.stage
	s.Ignores = ignores
	nv := &naive[W]{sys: s.Sys, st: &s, crashOnly: rep.CrashOnly, spentRetries: rep.SpentRetries, retryKeep: rep.retryKeep}
	res := nv.explore(n)
	if d := compareReports(s.Sys, rep, res.rep); d != nil {
		err = errors.Join(err, d)
	}
	if res.errs != nil {
		err = errors.Join(err, fmt.Errorf("%w: %s: %w", ErrDisagree, s.Sys.Name, res.errs))
	}
	return rep, res.rep, err
}

// sameInterface walks d and in at once from their starts: after every word, the same labels out and the same ends;
// in's states each reached by one of d's (else in is not minimal, or not deterministic); in minimal by its table of
// distinguishable pairs; the weights from d's subsets or their union.
func sameInterface[W any](d ndfa, in *Interface[W], maxMinimal int) error {
	if in.Quotiented {
		if in.Raw < len(in.Next) || in.Raw > d.raw {
			return fmt.Errorf("quotient size %d outside [%d,%d]", in.Raw, len(in.Next), d.raw)
		}
	} else if d.raw != in.Raw {
		return fmt.Errorf("before minimal: explorer %d states, second %d", in.Raw, d.raw)
	}
	n := len(in.Next)
	// out is in's state q's steps: by label JSON, the state; and its ends
	out := func(q int) (map[string]int, map[string]bool, error) {
		next, ends := map[string]int{}, map[string]bool{}
		for _, e := range in.Next[q] {
			if e.Label < 0 {
				if in.End[e.To] < 0 {
					return nil, nil, fmt.Errorf("state %d: an end into %d, not a sink", q, e.To)
				}
				ends[jsonKey(in.Obs[in.End[e.To]])] = true
				continue
			}
			k := jsonKey(in.Labels[e.Label])
			if to, ok := next[k]; ok && to != e.To {
				return nil, nil, fmt.Errorf("state %d: two steps on one label", q)
			}
			next[k] = e.To
		}
		return next, ends, nil
	}
	pair := map[int]int{0: in.Start}
	weight := make([]float64, n)
	union := make(map[[2]int]bool)
	reached := make([]bool, n)
	todo := []int{0}
	for len(todo) > 0 {
		x := todo[0]
		todo = todo[1:]
		q := pair[x]
		reached[q] = true
		if in.Quotiented {
			for _, v := range d.sets[x] {
				p := [2]int{q, v}
				if !union[p] {
					union[p] = true
					weight[q] += d.nodeWeights[v]
				}
			}
		} else {
			weight[q] += d.weight[x]
		}
		next, ends, err := out(q)
		if err != nil {
			return err
		}
		if !maps.Equal(ends, d.obs[x]) {
			return fmt.Errorf("a word's ends: explorer %d, second %d", len(ends), len(d.obs[x]))
		}
		if !slices.Equal(slices.Sorted(maps.Keys(next)), slices.Sorted(maps.Keys(d.next[x]))) {
			return fmt.Errorf("a word's labels: explorer %q, second %q", slices.Sorted(maps.Keys(next)),
				slices.Sorted(maps.Keys(d.next[x])))
		}
		for l, y := range d.next[x] {
			if p, ok := pair[y]; ok {
				if p != next[l] {
					return fmt.Errorf("one subset of classes is two states of the explorer's interface (%d, %d): not minimal",
						p, next[l])
				}
				continue
			}
			pair[y] = next[l]
			todo = append(todo, y)
		}
	}
	for q := range n {
		if !reached[q] && in.End[q] < 0 {
			return fmt.Errorf("state %d of the explorer's interface is no word's", q)
		}
		if in.End[q] < 0 && math.Abs(weight[q]-in.Weight[q]) > 1e-9*max(1, weight[q]) {
			return fmt.Errorf("state %d's weight: explorer %g, second %g", q, in.Weight[q], weight[q])
		}
	}
	if n > maxMinimal {
		return nil
	}
	// minimal: every two states told apart, by the table of distinguishable pairs
	type sig struct {
		next map[string]int
		ends map[string]bool
	}
	sigs := make([]sig, n)
	for q := range n {
		next, ends, _ := out(q)
		sigs[q] = sig{next, ends}
	}
	apart := make([][]bool, n)
	for p := range n {
		apart[p] = make([]bool, n)
		for q := range p {
			sp, sq := sigs[p], sigs[q]
			apart[p][q] = in.End[p] != in.End[q] && (in.End[p] < 0 || in.End[q] < 0 ||
				jsonKey(in.Obs[in.End[p]]) != jsonKey(in.Obs[in.End[q]])) ||
				!maps.Equal(sp.ends, sq.ends) ||
				!slices.Equal(slices.Sorted(maps.Keys(sp.next)), slices.Sorted(maps.Keys(sq.next)))
		}
	}
	at := func(p, q int) bool {
		if p < q {
			p, q = q, p
		}
		return p != q && apart[p][q]
	}
	for changed := true; changed; {
		changed = false
		for p := range n {
			for q := range p {
				if apart[p][q] {
					continue
				}
				for l, tp := range sigs[p].next {
					if at(tp, sigs[q].next[l]) {
						apart[p][q], changed = true, true
						break
					}
				}
			}
		}
	}
	for p := range n {
		for q := range p {
			if !apart[p][q] {
				return fmt.Errorf("states %d and %d of the explorer's interface can't be told apart: not minimal", q, p)
			}
		}
	}
	return nil
}
