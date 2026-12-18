package kvasir

import (
	"bytes"
	"cmp"
	"fmt"
	"slices"
	"strings"
	"unsafe"
)

// Fused makes the runs of a System's one member atomic (System.Fused): a state with a run in progress is not kept,
// nor crossed with every step the outside can take meanwhile; a step of the exploration is then a whole run, from its
// delivery to its end (Lipton's reduction, 1975, checked as it goes instead of declared).
//
// Why nothing is lost. Let s be a kept state, t one inside a run started (or gone on with) at s, reached by the run's
// own steps a1 … ak, and e a step of the outside taken at t.
//   - e commutes with ak when taking e before ak gives the same state: then t·e is also reached by e first, so it is
//     inside a run started at s·e (or at the state kept earlier on the way), which is kept and expanded itself. By
//     induction on k, every e that commutes back to s needs no step of its own at t.
//     "The same" is the state's bytes and the label e shows.
//   - where it doesn't (e moves what the run has just read), the state t·e is kept: a run in progress, expanded like
//     any other.
//   - a crash never commutes: one step is made for each point of the run it can cut.
//   - a step of the run that shows a label (a publish a later stage sees, a signal) ends the fused step: its state is
//     kept, so no label moves across another one.
//
// So each state of the whole graph is either kept or inside a run of a kept state, reached with the same labels in the
// same order, and each fused step is a path of the whole graph. The invariants and the ignored events are checked on
// every world inside a run too. "Comes to rest": a state inside a run that can't reach rest leads, its run going on, to
// a kept one that can't; and a kept state's own steps to rest are whole runs, each a fused step.
//
// The outside's Last steps (EnvEvent.Last) are taken only where nothing is queued nor running. Which end a stage before
// came to is read by the conditions at rest alone, so carrying it through the member's work only makes copies. A stage
// has no step after its Last one, not even one it would take with the others (a crash, the clock), so in any path to
// rest each can be moved after every other step, to the end, where the system is at rest: the same state, the same
// labels. A state after one, with work left, has the part of the state before it, does the same own steps, and comes to
// rest where that one does: "comes to rest" follows no Input step, and an end takes no other away (asked at each end on
// offer, keepsSteps). The conditions not at rest must not read the stages'
// places.
//
// What is taken from the model: With and Same, the member's part of the world, as Lift's get and set (the run reads
// and writes only that part; the outside's change to the rest doesn't depend on it), and Moves, the outside's events
// that may change that part, whatever it holds: those are checked, step by step, and any other is taken to commute. An
// event that leaves the part as it is at s may still change it inside the run (a write of what the run has meanwhile
// made current goes stale): Same at s says nothing, so Moves is asked of the event alone. An event not in Moves that
// changes the part in a kept state stops the exploration; Audit checks every one inside the runs too.
type Fused[W any] struct {
	// Same says two worlds have the same member's part.
	Same func(a, b W) bool
	// With is dst with the member's part of src.
	With func(dst, src W) W
	// Moves says an event of the outside may change the member's part, in some world, or shows a label that reads it.
	Moves func(e EnvEvent[W]) bool
	// Audit checks, at each state inside a run, that every event of the outside taken to commute does (the diamond with
	// the run's last step closes, with the same label), and With against the outside asked again; slow.
	Audit bool
	// OutsideFirst takes, in a state where every event of the outside (one at least) leaves the member's part as it was
	// and none crashes, nor may the bus's crash come, those events alone: the runs wait. Any path from there takes the
	// member's runs first only to take one of those events after them, which each run commutes with, so taking it
	// first reaches the same states with the same labels; a path that never takes one, a stage before stopping in this
	// place, is its Stop step, taken with them; any other ends where the outside isn't done, so never at rest, and the
	// worlds its runs go through have the parts the same runs go through after the event. So an invariant, an ignored
	// event's check and a run's label must read the member's part alone: one that reads the outside's too may be broken
	// only in a world put off (Audit checks the first run put off, and a label). The outside must not go round (a stage
	// before always stops) and Quiet hold where those events show labels:
	// the explorer stops if it doesn't. "Comes to rest" is then asked of the states whose runs are taken, the steps of
	// the others counting as their own: the stage before always stops, so the whole reaches one of the first. It is less
	// than the stage's own check asks: a run that goes round until an event of the outside lets it out is not reported
	// (the whole does come to rest: at each such state the stage before takes the step it really can, and it stops). Settled
	// must ask nothing where the outside isn't done: such a state at rest may not be reached.
	OutsideFirst bool
	// Quiet says the runs never show a label (checked: a run that does stops the exploration).
	Quiet bool
	// MoreCrashes is how many crashes the outside may still bring from w on (nil: unknown). With it, an event's failed
	// deliveries that can no longer reach MaxDeliver are forgotten: the failures left are the crashes left and, where
	// counted, the faults left, each failing an event once, and the count is read only to send it to dead. A run that
	// fails by itself (a fail fact, with no failure of the outside) stops the exploration.
	MoreCrashes func(w W) int
	// Place and Class let a run be taken once and remembered (memo.go). Place is dst with src's place: the part of the
	// world that says where the stages before are, which nothing reads but the outside's events, MoreCrashes and the
	// conditions at rest. Class numbers what the outside may do from a place, and is given the place alone (Place of the
	// zero world and it): in two worlds with the same Class that differ in their place alone, the outside's events are the
	// same, in order, and lead to worlds that differ in their place alone, and MoreCrashes says the same of both and of
	// where each event leads. The place an event leads to must not depend on what a run wrote. Both nil: nothing
	// remembered.
	Place func(dst, src W) W
	Class func(place W) uint64
	// AuditPlaces takes a run remembered again the first time it is used from each place: what a sample of the uses may
	// miss, for less than Audit.
	AuditPlaces bool
}

// forget sets to zero the failed deliveries of s's events that can no longer send them to dead.
func (sys *System[W]) forget(s *SysState[W]) {
	if sys.Fused == nil || sys.Fused.MoreCrashes == nil || !sys.Reliable && !sys.counts() {
		return
	}
	left := sys.Fused.MoreCrashes(s.World) + max(0, cmp.Or(sys.Crashes, 1)-s.Crashes)
	if !sys.Reliable {
		left += max(0, cmp.Or(sys.Faults, 1)-s.Faults)
	}
	sys.forgetBelow(s, left)
}

func (sys *System[W]) forgetBelow(s *SysState[W], left int) {
	over := func(q queued) bool { return q.Fails > 0 && q.Fails+left < sys.maxDeliver() }
	for name, q := range s.Queues {
		if sys.exactQueue(name) {
			continue
		}
		for i := range q {
			if over(q[i]) {
				c := append([]queued(nil), q...)
				for k := range c {
					if over(c[k]) {
						c[k].Fails = 0
						c[k] = c[k].withBytes()
					}
				}
				s.Queues[name] = c
				break
			}
		}
	}
	for name, r := range s.Running {
		if over(r.Msg) && !sys.exactQueue(sys.member(name).qname()) {
			n := *r
			n.Msg.Fails = 0
			n.Msg = n.Msg.withBytes()
			s.Running[name] = &n
		}
	}
}

// notByItself stops where a run that no failure of the outside ended fails, with MoreCrashes, which doesn't count it.
func (sys *System[W]) notByItself(mb *Member[W], run any) {
	if sys.Fused == nil || sys.Fused.MoreCrashes == nil {
		return
	}
	if ended, failed, waited := mb.ended(run); ended && failed && !waited {
		panic("fused: a run fails by itself: MoreCrashes doesn't count it")
	}
}

// fstep is a step of a fused exploration.
type fstep[W any] struct {
	ev     SysEvent // the last of its steps, for the label: an outside's event, a crash, or the run's
	name   string   // where fuser.named
	t      *workState[W]
	own    []sent[W] // what the run published on the way
	out    []sent[W] // what the last step published
	before *W        // the world before the last step
	labels []uint64  // where told: what edge said of it, before and the publishes not kept (memo.go)
	input  bool
	told   bool
}

// fuser expands states, one after the other: a worker's. The states it makes are its own until the next one, but those
// a caller holds (workState.held).
type fuser[W any] struct {
	sys     *System[W]
	m       *Member[W]
	free    *workStates[W]
	enc     *deltaEncoder[W] // begun at the state expanded
	named   bool             // the steps' names are asked for
	envHits int              // calls saved inside runs with an unchanged world
	own     int              // the run's own steps taken, of every state

	// of the state expanded
	env    []EnvEvent[W]
	s      *SysState[W]
	out    []fstep[W]
	mid    func(*W)        // told each world inside a run
	crash  []int           // the outside's events that crash
	moves  []int           // those that move the member's part (all the others too, auditing)
	moving []bool          // by event, whether Moves says so
	audit  int             // moves[audit:] are the audited ones, which must commute
	only   bool            // the worlds inside the runs alone, no step
	taken  []*workState[W] // the states made
	xs     []*expansion[W] // by depth inside the runs
	xr     expansion[W]    // reaches'
	one    [1]EnvEvent[W]  // outside's
	want   []byte          // reaches'
	nexts  []*[][]byte     // swapped.next's buffers, the first inUse in use
	inUse  int
	still  []int
	last   []int
	stop   []int
	at     []fstep[W]

	runs *runs[W]                           // what is remembered of them, nil: nothing
	edge func(y *fstep[W]) ([]uint64, bool) // a step's labels and whether it is an input, its publishes recorded (a stage's)
	old  []fstep[W]                         // again's
	key  []byte
	said []byte
	// the place of the state expanded (AuditPlaces)
	place []byte
	bare  W
	// the runs made from one remembered
	reused int
}

func newFuser[W any](sys *System[W], free *workStates[W], enc *deltaEncoder[W]) *fuser[W] {
	f := &fuser[W]{sys: sys, free: free, enc: enc}
	if sys.Fused != nil {
		f.m = &sys.Members[0]
	}
	return f
}

// begin makes s the state expanded.
func (f *fuser[W]) begin(s *SysState[W], env []EnvEvent[W], mid func(*W), only bool) {
	f.release()
	f.s, f.env, f.mid, f.only, f.inUse = s, env, mid, only, 0
	clear(f.out)
	clear(f.at)
	f.out, f.crash, f.moves, f.moving = f.out[:0], f.crash[:0], f.moves[:0], f.moving[:0]
	f.still, f.last, f.stop, f.at = f.still[:0], f.last[:0], f.stop[:0], f.at[:0]
}

// release gives back the states made, but those held.
func (f *fuser[W]) release() {
	for i, t := range f.taken {
		if t.held {
			t.held = false
		} else {
			f.free.give(t)
		}
		f.taken[i] = nil
	}
	f.taken = f.taken[:0]
}

// safely is steps, with the outside's events it read, a panic an error.
func (f *fuser[W]) safely(s *SysState[W], mid func(*W)) (steps []fstep[W], env []EnvEvent[W], outside bool, err error) {
	if f.sys.Fused == nil {
		return nil, nil, false, nil
	}
	defer func() {
		if r := recover(); r != nil {
			steps, err = nil, fmt.Errorf("panic: %v", r)
		}
	}()
	env = f.sys.envOf(*s)
	steps, outside = f.steps(s, env, mid)
	return steps, env, outside, nil
}

// fusable says why sys can't be fused ("": it can).
func (sys *System[W]) fusable(harmless bool) string {
	switch {
	case harmless && planted != plantedFusedHarmless:
		return "Harmless asks of whole states, and those inside a fused run are known by their worlds alone"
	case !sys.busPlain():
		return "Fused doesn't know Drops, LostAcks, Copies nor OnePlace"
	case len(sys.Members) != 1 || sys.Members[0].shares != "":
		return "a fused system has one member"
	case sys.Fused.Same == nil || sys.Fused.With == nil || sys.Fused.Moves == nil:
		return "Fused needs Same, With and Moves"
	case (sys.Fused.Place == nil) != (sys.Fused.Class == nil):
		return "Fused's Place and Class come together"
	case sys.retryInvalid != nil:
		return "Fused doesn't merge delivery histories"
	}
	return ""
}

// steps are the steps of the fused exploration in s, env the outside's events there; mid (or nil) is told the
// world of each state inside a run.
//
// It says too whether they are the outside's alone (OutsideFirst).
func (f *fuser[W]) steps(s *SysState[W], env []EnvEvent[W], mid func(*W)) (steps []fstep[W], outside bool) {
	sys := f.sys
	f.begin(s, env, mid, false)
	for i := range env {
		e := &env[i]
		f.at = append(f.at, fstep[W]{})
		f.moving = append(f.moving, false)
		if (e.Last || e.Stop) && (e.Crash || e.Msg.Type != "" || len(e.More) > 0 || !sys.Fused.Same(s.World, e.World)) {
			panic("fused: a stage before that stops does more than that")
		}
		switch {
		case e.Last:
			f.last = append(f.last, i)
			continue
		case e.Stop:
			f.stop = append(f.stop, i)
			continue
		}
		st := f.take(s, SysEvent{Kind: "env", Index: i, Name: e.Msg.Type}, env, nil)
		f.out, f.at[i] = append(f.out, st), st
		if sys.Fused.MoreCrashes != nil {
			after := sys.Fused.MoreCrashes(e.World)
			if e.Crash {
				after++
			}
			if n := sys.Fused.MoreCrashes(s.World); n < after {
				panic(fmt.Sprintf("fused: MoreCrashes says %d, and from the outside's event %s %s on there are %d", n,
					e.Msg.Type, e.Msg.ID, after))
			}
		}
		// a crash has a step of its own at every point: what it does is asked there
		f.moving[i] = e.Crash || sys.Fused.Moves(*e)
		switch {
		case e.Crash:
			f.crash = append(f.crash, i)
		case f.moving[i]:
			f.moves = append(f.moves, i)
		case !sys.Fused.Same(s.World, st.t.s.World):
			panic(fmt.Sprintf("fused: the outside's event %s %s changes the member's part, and Moves doesn't say so",
				e.Msg.Type, e.Msg.ID))
		default:
			f.still = append(f.still, i)
		}
	}
	for _, i := range f.last {
		f.keepsSteps(env, i)
	}
	for _, i := range f.stop {
		f.keepsSteps(env, i)
	}
	also := func(is []int) {
		for _, i := range is {
			f.out = append(f.out, f.take(s, SysEvent{Kind: "env", Index: i, Name: env[i].Msg.Type}, env, nil))
		}
	}
	f.audit = len(f.moves)
	if sys.Fused.outsideFirst(len(f.still) > 0 && len(f.crash)+len(f.moves) == 0 && (len(f.last) == 0 || len(f.stop) > 0), f.mayCrash(s), sys.loud == nil) {
		if planted != plantedFusedNoStop {
			also(f.stop)
		}
		n := len(f.out)
		if sys.Fused.Audit { // the conditions on the worlds the runs put off go through here, before these events
			f.goOn(s, env, nil, "", nil, 0)
			for _, x := range f.out[n:] {
				if f.mid != nil {
					f.mid(&x.t.s.World)
				}
			}
		}
		return f.out[:n:n], true
	}
	if s.Settled() {
		also(f.last)
	}
	if sys.Fused.Audit {
		f.moves = append(f.moves, f.still...)
	}
	if f.mayCrash(s) && (s.Running[f.m.name] != nil || sys.IdleCrash) {
		f.out = append(f.out, f.take(s, SysEvent{Kind: "crash"}, nil, nil))
	}
	with := make([]swapped[W], len(f.moves))
	for j, i := range f.moves {
		with[j].fstep = f.at[i]
	}
	if f.runs != nil && !f.named {
		f.remember(s, with)
		return f.out, false
	}
	f.goOn(s, env, nil, "", with, 0)
	return f.out, false
}

// keepsSteps stops the exploration where env's i-th event, a stage before coming to its end (Last) or stopping (Stop),
// does more to the outside than take away steps of the stages before (Input): a step of the stage's own must still be
// there after it, or the stage may come to rest before it and not after ("comes to rest" follows the stage's own steps);
// and a step there after it must be there before it too, or it was never taken where work is left. Audit asks that each
// such step and the end, in either order, lead to the same world too.
func (f *fuser[W]) keepsSteps(env []EnvEvent[W], i int) {
	if planted == plantedFusedEndTakes {
		return
	}
	end := &env[i]
	if !end.Input {
		panic("fused: a stage before comes to its end with a step that isn't an Input")
	}
	audit := f.sys.Fused.Audit
	after := f.sys.Env(end.World)
	k := 0
	skip := func() {
		for k < len(after) && (after[k].Last || after[k].Stop) {
			k++
		}
	}
	skip()
	for j := range env {
		e := &env[j]
		if e.Last || e.Stop {
			continue
		}
		if k < len(after) && sameEvents(env[j:j+1], after[k:k+1]) && (!audit || f.endsIn(e.World, end, after[k].World)) {
			k++
			skip()
			continue
		}
		if !e.Input {
			panic(fmt.Sprintf("fused: a stage before that stops takes away %s %s, which isn't an Input (or, audited, the two "+
				"don't commute): \"comes to rest\" must be asked after its end too", e.Msg.Type, e.Msg.ID))
		}
	}
	if k < len(after) {
		panic(fmt.Sprintf("fused: after a stage before has stopped there is %s %s, which isn't there before it (or does "+
			"something else)", after[k].Msg.Type, after[k].Msg.ID))
	}
}

// endsIn says an end like end is on offer in w, and leads to want. A Stop may not be on offer in w, the stage before
// having no other step left there: then w must offer what want does, the same ends, for a Stop adds its place alone.
func (f *fuser[W]) endsIn(w W, end *EnvEvent[W], want W) bool {
	b := appendState(nil, want)
	here := f.sys.Env(w)
	stops := false
	for _, e := range here {
		stops = stops || e.Stop
		if e.Last == end.Last && e.Stop == end.Stop && bytes.Equal(appendState(nil, e.World), b) {
			return true
		}
	}
	if !end.Stop || stops {
		return false
	}
	there := f.sys.Env(want)
	if !sameEvents(here, there) {
		return false
	}
	for i := range here {
		if here[i].Last && !bytes.Equal(appendState(nil, here[i].World), appendState(nil, there[i].World)) {
			return false
		}
	}
	return true
}

// worlds tells mid the worlds steps would, without the steps: a state's runs alone, with nothing asked to
// commute (the ignoring pass, where the exploration has asked already). Audited, those of the first runs put off too.
func (f *fuser[W]) worlds(s *SysState[W], env []EnvEvent[W], mid func(*W)) {
	sys := f.sys
	f.begin(s, env, mid, true)
	still, last, stop := 0, false, false
	for i := range env {
		e := &env[i]
		if e.Last || e.Stop {
			last, stop = last || e.Last, stop || e.Stop
			continue
		}
		if e.Crash || sys.Fused.Moves(*e) {
			still = 0
			break
		}
		still++
	}
	first := sys.Fused.outsideFirst(still > 0 && (!last || stop), f.mayCrash(s), sys.loud == nil)
	if first && !sys.Fused.Audit {
		return
	}
	f.goOn(s, env, nil, "", nil, 0)
	if first { // as steps: no state kept has the worlds these end in
		for i := range f.out {
			mid(&f.out[i].t.s.World)
		}
	}
}

// outsideFirst says the outside's steps alone are taken (OutsideFirst), still that all it has, one at least, leave the
// member's part alone and don't crash.
func (fu *Fused[W]) outsideFirst(still, mayCrash, silent bool) bool {
	return fu.OutsideFirst && still && !mayCrash && (fu.Quiet || silent)
}

func (f *fuser[W]) mayCrash(s *SysState[W]) bool { return s.Crashes < cmp.Or(f.sys.Crashes, 1) }

// take is the step e from s; x what expand kept of s, for the run's own.
func (f *fuser[W]) take(s *SysState[W], e SysEvent, env []EnvEvent[W], x *expansion[W]) fstep[W] {
	var out []sent[W]
	t := f.free.take()
	f.taken = append(f.taken, t)
	f.sys.moveTo(t, s, e, env, x, &out)
	t.s.sent = nil
	st := fstep[W]{ev: e, t: t, out: out, before: &s.World}
	if f.named {
		st.name = e.EventName()
	}
	return st
}

// outside is the outside's i-th event from t, a state inside a run; env is the outside's events there, once asked for.
func (f *fuser[W]) outside(t *SysState[W], i int, env *[]EnvEvent[W]) fstep[W] {
	e := &f.one[0]
	moves := f.moving[i]
	if *env == nil && (moves || f.sys.Fused.Audit) {
		*env = f.sys.Env(t.World)
	}
	if !moves {
		*e = f.env[i]
		e.World = f.sys.Fused.With(e.World, t.World)
	} else {
		*e = (*env)[i]
	}
	if f.sys.Fused.Audit {
		again := *env
		if len(again) != len(f.env) || !bytes.Equal(appendState(nil, again[i].World), appendState(nil, e.World)) {
			panic(fmt.Sprintf("fused: the outside's event %s reads the part of the member's world the run wrote", e.Msg.Type))
		}
	}
	st := f.take(t, SysEvent{Kind: "env", Index: 0, Name: e.Msg.Type}, f.one[:], nil)
	st.ev.Index = i
	return st
}

// owns are the run's own next steps from s: the deliveries, or the answers; x is the caller's.
func (f *fuser[W]) owns(s *SysState[W], x *expansion[W]) []SysEvent {
	evs := f.sys.expand(s, nil, x)
	if n := len(evs); n > 0 && evs[n-1].Kind == "crash" {
		evs = evs[:n-1]
	}
	return evs
}

// goOn takes the run's own steps from p, a state kept or inside a run, reached publishing own; with are p's states
// after each of moves.
func (f *fuser[W]) goOn(p *SysState[W], parentEnv []EnvEvent[W], own []sent[W], path string, with []swapped[W], depth int) {
	if depth > 1000 {
		panic("fused: a run of more than 1,000 steps")
	}
	x := f.kept(depth)
	for _, e := range f.owns(p, x) {
		f.goes(p, parentEnv, e, own, path, with, depth, x)
	}
}

// kept is what expand keeps of a state at this depth inside the runs.
func (f *fuser[W]) kept(depth int) *expansion[W] {
	if f.named { // the answers' names too
		return nil
	}
	if depth == len(f.xs) {
		f.xs = append(f.xs, new(expansion[W]))
	}
	return f.xs[depth]
}

// goes takes e, one of the run's own steps from p, and the run on from there (goOn); x is what expand kept of p.
func (f *fuser[W]) goes(p *SysState[W], parentEnv []EnvEvent[W], e SysEvent, own []sent[W], path string, with []swapped[W], depth int, x *expansion[W]) {
	f.own++
	st := f.take(p, e, nil, x)
	if f.named {
		st.name = strings.TrimPrefix(path+" "+e.EventName()+"("+e.Name+")", " ")
	}
	t := &st.t.s
	loud := f.sys.loud != nil && f.sys.loud(&p.World, &t.World, st.out)
	if loud && f.sys.Fused.Quiet {
		panic(fmt.Sprintf("fused: %s shows a label, and the runs are Quiet", e.EventName()))
	}
	if t.Running[f.m.name] == nil || loud {
		st.own = own
		f.out = append(f.out, st)
		return
	}
	sofar := append(own[:len(own):len(own)], st.out...)
	if f.mid != nil {
		f.mid(&t.World)
	}
	if f.only {
		f.goOn(t, nil, nil, "", nil, depth+1)
		return
	}
	cut := func(x fstep[W]) {
		if f.named {
			x.name = st.name + " " + x.name
		}
		x.own = sofar
		f.out = append(f.out, x)
	}
	var env []EnvEvent[W]
	if f.sys.Env != nil {
		// The parent already established that its events match f.env.
		// A delivery or answer leaving its entire world untouched
		// also preserves each event's target world. Audit asks again.
		if !f.sys.Fused.Audit && sameWorld(&p.World, &t.World) {
			env = parentEnv
			f.envHits++
		} else if env = f.sys.Env(t.World); !sameEvents(f.env, env) {
			// what the run wrote lets the outside do something else: the state is kept
			st.own = own
			f.out = append(f.out, st)
			return
		}
	}
	for _, i := range f.crash {
		if planted == plantedFusedCrash && depth > 0 {
			break
		}
		cut(f.outside(t, i, &env))
	}
	if f.mayCrash(t) {
		cut(f.take(t, SysEvent{Kind: "crash"}, nil, nil))
	}
	twith := make([]swapped[W], len(f.moves))
	for j, i := range f.moves {
		x := f.outside(t, i, &env)
		twith[j].fstep = x
		if f.labelOf(&with[j].fstep) == f.labelOf(&x) && f.reaches(&with[j], &x.t.s) {
			continue
		}
		if planted == plantedFusedSame && f.sys.Fused.Same(f.s.World, f.sys.Env(f.s.World)[i].World) {
			continue
		}
		if j >= f.audit {
			panic(fmt.Sprintf("fused: the outside's event %s doesn't commute with %s", x.ev.EventName(), e.EventName()))
		}
		cut(x)
	}
	f.goOn(t, env, sofar, st.name, twith, depth+1)
}

// sameEvents says two worlds' outsides have the same events, in order, their worlds apart.
func sameEvents[W any](a, b []EnvEvent[W]) bool {
	same := func(x, y *Msg) bool {
		if x.Type != y.Type || x.ID != y.ID {
			return false
		}
		p, q := (*[2]unsafe.Pointer)(unsafe.Pointer(&x.Data)), (*[2]unsafe.Pointer)(unsafe.Pointer(&y.Data))
		return *p == *q || bytes.Equal(appendOf(nil, x), appendOf(nil, y))
	}
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		x, y := &a[i], &b[i]
		if x.Crash != y.Crash || x.Input != y.Input || x.Last != y.Last || x.Stop != y.Stop || !same(&x.Msg, &y.Msg) ||
			len(x.More) != len(y.More) {
			return false
		}
		for k := range x.More {
			if !same(&x.More[k], &y.More[k]) {
				return false
			}
		}
	}
	return true
}

// labelOf is what an outside's step shows the stages after.
func (f *fuser[W]) labelOf(x *fstep[W]) string {
	if f.sys.label == nil {
		return ""
	}
	return f.sys.label(x.before, &x.t.s.World, x.out)
}

// swapped is a state p after one of the outside's events, and, once asked for, where the run's own next steps that show
// no label lead from it.
type swapped[W any] struct {
	fstep[W]
	asked bool
	next  *[][]byte
}

// reaches says one of the run's own steps from p, showing no label, leads to t: the event p has and t's run hadn't yet
// commutes with the step.
func (f *fuser[W]) reaches(p *swapped[W], t *SysState[W]) bool {
	if !p.asked {
		p.asked = true
		if f.inUse == len(f.nexts) {
			f.nexts = append(f.nexts, new([][]byte))
		}
		p.next = f.nexts[f.inUse]
		f.inUse++
		next := (*p.next)[:0]
		for _, e := range f.owns(&p.t.s, &f.xr) {
			st := f.take(&p.t.s, e, nil, &f.xr)
			if f.sys.loud == nil || !f.sys.loud(&p.t.s.World, &st.t.s.World, st.out) {
				var b []byte
				if len(next) < cap(next) { // an earlier one's buffer
					b = next[:len(next)+1][len(next)][:0]
				}
				next = append(next, f.enc.append(b, &st.t.s))
			}
		}
		*p.next = next
	}
	f.want = f.enc.append(f.want[:0], t)
	return slices.ContainsFunc(*p.next, func(b []byte) bool { return bytes.Equal(b, f.want) })
}
