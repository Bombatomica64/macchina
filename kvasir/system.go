package kvasir

import (
	"bytes"
	"cmp"
	"errors"
	"fmt"
	"slices"
	"strings"
	"sync/atomic"

	"github.com/Bombatomica64/macchina"
)

// A System is consumers on the machine, the world they share and the bus between them: the layer that proves what
// happens across events (GUIDE.md, layer 2). A consumer's run is its reducer (Consumer) started from the
// state its load reads from the world (Member.Load); each command it asks changes the world in one of the ways its
// Member.Effect allows, as the code's I/O would; a publish puts the event on the bus for every member that takes it.
//
// The bus is JetStream's as the consumers see it: each member runs one event at a time; any event in its queue may
// come next (a NAKed one comes back later, after others); a run that fails NAKs its event, which comes back until its
// MaxDeliver-th failure sends it to dead (the event DeadType, for the members that take it or DeadOf its consumer),
// and a run that waits
// (a wait fact: a lock held by another run) NAKs it without counting; a crash (a pod killed,
// an OOM) cuts every run short and counts as a failure, the world keeping what the cut runs wrote. Ids are not
// deduplicated: a publish of an id already on the bus lands again (JetStream drops it only within two minutes), so
// every duplicate the code could see is explored.
//
// The outside's events (Dagr's ticks, serve.started) come from Env, which must run out (a budget in the world): the
// exploration is exhaustive and must end. Checked: the world's invariants in every state; Settled in every state
// where nothing is queued nor running (the bus has delivered everything it will): what must be true once the cycle
// is at rest, e.g. no file waiting for an event that nobody will publish. And, in a second exploration with failures
// finitely many (Faults) and the bus fair (a non-empty queue is served, by any pod that takes from it; a run takes its
// next step), that the cycle always comes to rest: no loop (a republish, a retry) that goes round for ever
// ("livelock", in Bugs if known). The fairness is per queue, not per event: a loop that keeps redelivering one event
// while another waits in the same queue is fair, so it is reported (conservative: JetStream would deliver the other).
type System[W any] struct {
	Name    string
	Members []Member[W]
	Initial []W
	// Env are the events the outside may publish in a world, each with the world after it (its budget spent).
	Env func(W) []EnvEvent[W]
	// Invariants hold in every state; Settled in every state with nothing queued nor running.
	Invariants []macchina.Invariant[W]
	Settled    []macchina.Invariant[W]
	// Bugs are the invariants and settled conditions known to fail today, by name, with what is wrong, as
	// Consumer.Bugs.
	Bugs map[string]string
	// MaxDeliver is the deliveries of an event before dead (default 2: one retry is enough to tell a retry from none).
	MaxDeliver int
	// Crashes is how many crashes the exploration may put anywhere (default 1; negative, none: a stage after the
	// first, compose.go, crashes only when the stage before it does).
	Crashes int
	// IdleCrash lets a crash come with nothing running too (a stage's, compose.go: the one crash of the whole cycle
	// may come while this stage is idle and cut the runs of a stage after it).
	IdleCrash bool
	// Faults is how many failed commands and publishes the liveness exploration may put anywhere (default 1): the
	// outside fails finitely often (Postgres, NATS and Google come back), so a loop of failures for ever is not a
	// livelock. The safety exploration puts them anywhere, without a limit, unless BoundFaults. A failure the command
	// can't avoid (every outcome its Effect gives is a failure) is the code's, not the outside's: it is not counted,
	// so a loop of such failures (a poison job republished from dead letter) is a livelock.
	Faults int
	// BoundFaults bounds the safety exploration's failures by Faults too: for a system whose members run many
	// commands each, too large to explore with a failure at every one (in the reference system, Hermod's).
	BoundFaults bool
	// Reliable is the outside working (Postgres, NATS, Google answer): no command and no publish fails, except where
	// the code itself makes it fail (a command with errors only). Crashes stay: the pods are ours. For the intents
	// (GUIDE.md, intents), what the system must do when nothing outside it breaks.
	Reliable bool
	// Drops lets the bus drop a member's publish of an event published before (the same Type and ID), telling it that it
	// was published: JetStream's duplicate window, for a publisher that doesn't read the answer's Duplicate. The model
	// has no time, so a drop may come at any moment after the first: what holds so holds with any window; what breaks
	// may need a publish again within the window, which the timings may rule out (its path says which two publishes).
	// The state keeps what was published (its Type and ID), so states that differ only by it are apart. Not for a stage:
	// it doesn't see every event the others published.
	Drops bool
	// Copies are the types whose events' copies the bus tells apart (Msg.Copy): an event published again, its Type and ID
	// the same, is another message, for a consumer that names what it publishes by the message and not by the event's id
	// alone. The number is of the copies kept, so it is the same on every path that published as many: a stream's
	// sequence but for its value. The state keeps what was published of those types, so it costs states where one is
	// published again. A stage must hear every publish of a type it names here, and ignore none.
	Copies []string
	// OnePlace are the members (by name, a queue's owner) whose bus hands out one event at a time until its ack
	// (JetStream's MaxAckPending 1): an event given back (a failure, a wait, a crash) comes again before any other of the
	// queue. Elsewhere the rest of the queue may overtake it. It holds where one broker serves the consumer and no second
	// process of it acks late.
	OnePlace []string
	// LostAcks is how many times, anywhere, the ack of a run that ended well may be lost: all the run did is done, and
	// its event comes back with a delivery more. Without it a run's end and its ack are one step, and no crash falls
	// between them. Each counts as a delivery: with MaxDeliver at most Crashes + LostAcks, they alone kill an event.
	LostAcks int
	// Fault, if set, says which facts besides an error are the outside failing (a download cut short, a store's fault
	// a command reports in its fact): each is a failure as an error is, counted and bounded by Faults where they are,
	// and none where Reliable (unless the command can't come out otherwise). nil: only errors.
	Fault func(In) bool

	upstreamCrashes func(W) int
	retryKeep       [2]string
	retryInvalid    *atomic.Pointer[string] // speculative redelivery counts (checkStage)
	live            bool                    // the liveness exploration: Faults counted, the bus's fairness asked
	// MaxStates bounds the exploration (default 200,000).
	MaxStates int
	// Carried records in the world an event the bus carries (a member's publish, a dead event, the outside's), the
	// moment it is on the bus: what was announced, for the conditions, without a member to hear it (whose runs would
	// interleave with all the others). nil: nothing recorded.
	Carried func(W, Msg) W
	// EveryOrder checks that the order in which one step does several things at once says nothing: the runs a crash cuts
	// (each one's end, and its dead event if it gives up) and the events an outside's step carries are done in every
	// order, and a step that leaves the world different by it, or tells a stage's audiences something else (Shows), is
	// one the model can't take. A composition by stages takes it for granted (compose.go): a stage does its own and then
	// the label's, where the whole does them in its own order. It finds no new state: a step alone pays for it, and only
	// one with two things or more.
	EveryOrder bool
	told       func(before W, m Msg) []byte // what a stage's audiences are told of m (explore)
	// Footprints, if set, declares what each step reads and writes, for Whole.Reduce (por.go). nil: nothing reduced.
	Footprints *Footprints[W]
	// Fused, if set, makes the runs of the system's one member atomic in CheckWhole and CheckStage (fused.go).
	Fused *Fused[W]

	// loud says a step shows a label to a later stage (a stage's, set from its audiences): it ends a fused step.
	loud func(before, after *W, out []sent[W]) bool
	// label is the step's labels, encoded (a stage's).
	label func(before, after *W, out []sent[W]) string
}

// DeadType is the event a member's give-up publishes (the bus's give-up). A member that takes it takes every
// consumer's; one that takes DeadOf(name) only name's.
const DeadType = "dead"

// DeadOf is the type a member takes for the dead events of the consumer name alone (its queue's: a Shares pod's dead
// events are its queue's): "dead.<name>". Its runs are delivered as that type, the event's Type staying DeadType, as
// on a bus whose dead events go out on a subject per consumer with one envelope type. A member that acts only on its
// own dead events, taking DeadType, would have each of the others' delivered too, every one interleaving with its
// runs for nothing.
func DeadOf(name string) string { return DeadType + "." + name }

// DeadFrom is the consumer whose give-up a dead event is (its data's "consumer", as the bus publishes it); "" for
// another event.
func DeadFrom(m Msg) string {
	if m.Type != DeadType {
		return ""
	}
	d, _ := m.Data.(map[string]any)
	c, _ := d["consumer"].(string)
	return c
}

// Taken is the type of takes m is delivered as: DeadOf its consumer for a dead event taken so, else m's type; "" when
// takes has neither.
func Taken(takes []string, m Msg) string {
	if c := DeadFrom(m); c != "" && slices.Contains(takes, DeadOf(c)) {
		return DeadOf(c)
	}
	if slices.Contains(takes, m.Type) {
		return m.Type
	}
	return ""
}

// EnvEvent is an event the outside publishes, and the world after it. For a stage after the first (compose.go), it
// may be a step of the stage before it: its world, a crash (Crash: every run cut short, in that world), then its
// events (Msg, if it has a type, then More); Input marks it.
type EnvEvent[W any] struct {
	Msg   Msg
	World W
	More  []Msg
	Crash bool
	Input bool
	// Last marks the end a stage before comes to: it publishes nothing, changes only that stage's place, and leaves that
	// stage no step; it is an Input, and so is every step it takes away. Fused takes it only at rest (fused.go); the exploration step by step, like any other. Stop marks
	// that stage stopping with its end not chosen yet, where it has another step: a place that leads to its Last steps
	// alone, the same ones. Only Fused knows it: without it, it adds that place and nothing else.
	Last, Stop bool
}

// Msg is an event on the bus: its type, its id and its abstract data (what the member's Load reads of it).
type Msg struct {
	Type string `json:"type"`
	ID   string `json:"id"`
	Data any    `json:"data,omitempty"`
	// Copy is which of the event's copies on the bus this one is, the bus's own number as a stream's sequence is (0: the
	// first, or a type System.Copies doesn't name). A redelivery keeps it.
	Copy int `json:"copy,omitempty"`
}

// Outcome is one way a command may come out: the fact it answers and the world after it. A failed command
// (Error) may have changed the world too: what it wrote before failing.
type Outcome[W any] struct {
	Fact  In
	World W
}

// A Member is a consumer of a System: its reducer, typed away.
type Member[W any] struct {
	name  string
	takes []string
	start func(W, Msg) any
	step  func(run any, in In) (any, []Out)
	queue func(run any) []Out
	ended func(run any) (ended, failed, waited bool)
	// effect lists a command's outcomes
	effect func(W, any, Out) []Outcome[W]
	// end is the world after a run ended (nil: as it is)
	end func(W, any, Ended) W
	// shares is the member whose queue this one takes its events from (Shares); "": its own
	shares string
}

// Shares makes m, named name, a second pod of the member named other: it takes its events from other's queue, one
// event going to one of them, and a failed one back to that queue, its dead event other's. Its runs are its own (and
// what its effects hold, a lock, under name); other must be a member of the same system, taking the same types.
func Shares[W any](m Member[W], name, other string) Member[W] {
	m.name, m.shares = name, other
	return m
}

// qname is the queue m takes its events from.
func (mb *Member[W]) qname() string { return cmp.Or(mb.shares, mb.name) }

// Ended is how a member's run ended, for JoinEnd's end: what its host does then, as the code's deferred calls do (a
// lock released, the run recorded failed), or what a crash leaves (a session lock dies with its connection, nothing
// else runs).
type Ended struct {
	Failed  bool // a fail or wait fact, or an error
	Waited  bool // a wait fact
	Errored bool // an error ended it at once: the host's cleanup runs
	Crashed bool // a crash cut it short
}

// Join makes c a member of a system over worlds W: load is the state its handler reads at the start of a run of m,
// effect the outcomes of each of its commands (publishes aside: the system publishes). A command its effect gives no
// outcome for stops the exploration, naming it.
func Join[S, W any](c *Consumer[S], load func(W, Msg) (S, In), effect func(W, S, Out) []Outcome[W]) Member[W] {
	return Member[W]{
		name:  c.Name,
		takes: c.Takes,
		start: func(w W, m Msg) any {
			s, in := load(w, m)
			r, _ := c.step(Run[S]{S: s}, in)
			return r
		},
		step: func(a any, in In) (any, []Out) {
			r, out := c.step(a.(Run[S]), in)
			return r, out
		},
		queue: func(a any) []Out { return a.(Run[S]).Queue },
		ended: func(a any) (bool, bool, bool) { r := a.(Run[S]); return r.Ended, r.Failed, r.Waited },
		effect: func(w W, a any, o Out) []Outcome[W] {
			return effect(w, a.(Run[S]).S, o)
		},
	}
}

// JoinEnd is Join with end: the world after a run of m ends, as its host leaves it (Ended says how), for a host
// whose deferred calls change the world (Hermod's: its locks released, the run recorded, the wanted mark taken away).
func JoinEnd[S, W any](c *Consumer[S], load func(W, Msg) (S, In), effect func(W, S, Out) []Outcome[W],
	end func(W, S, Ended) W) Member[W] {
	m := Join(c, load, effect)
	m.end = func(w W, a any, e Ended) W {
		r := a.(Run[S])
		e.Errored = e.Errored || r.Errored
		return end(w, r.S, e)
	}
	return m
}

// queued is an event in a member's queue, with its failed deliveries.
type queued struct {
	Msg   Msg `json:"msg"`
	Fails int `json:"fails,omitempty"`
	// Held: given back by a run, it holds its consumer's one place until it is delivered again (System.OnePlace)
	Held bool `json:"held,omitempty"`
	// enc is its bytes (appendQueued), set where it is made (publish, a failure counted: withBytes), so a queue's
	// events are compared without encoding them again on every step (canonical, eventsIn: 8% of an exploration's CPU);
	// "" where it was made elsewhere, encoded when asked. Not encoded itself (unexported), nor in the JSON.
	enc string
}

// withBytes is e with its bytes kept (enc).
func (e queued) withBytes() queued {
	e.enc = ""
	e.enc = string(appendQueued(nil, &e))
	return e
}

// running is a member's run in progress.
type running struct {
	Msg queued `json:"msg"`
	Run any    `json:"run"`
	// interrupted: its last answer was Interrupted, so its end is an interruption (not encoded: it lasts one step)
	interrupted bool
}

// Interrupted is the data of an error a command answers when the run's process is shutting down (a release, a new
// pod: the handler's context cancelled): the run ends, and its event comes back without counting a delivery, as the
// bus host records an interruption (a process that dies without a shutdown, a crash, counts).
const Interrupted = "interrupted"

// SysState is a state of a System's exploration.
type SysState[W any] struct {
	World   W                   `json:"world"`
	Queues  map[string][]queued `json:"queues,omitempty"`
	Running map[string]*running `json:"running,omitempty"`
	Crashes int                 `json:"crashes,omitempty"`
	Faults  int                 `json:"faults,omitempty"` // the failures so far, where they are bounded
	Lost    int                 `json:"lost,omitempty"`   // the acks lost so far (System.LostAcks)
	// Sent is what was published so far, by type and id, in order (System.Drops), once for each copy of Copies' types
	Sent []string `json:"sent,omitempty"`
	// lose: the step under way loses the ack of the run it ends (not encoded: it lasts one step)
	lose bool
	// sent, if set, collects what a step publishes, each with the world before it was carried (compose.go)
	sent *[]sent[W]
}

// sent is an event a step published and the world just before it.
type sent[W any] struct {
	before W
	msg    Msg
}

// SysEvent is a step of the exploration.
type SysEvent struct {
	Kind   string `json:"kind"` // env, deliver, answer, crash
	Member string `json:"member,omitempty"`
	Index  int    `json:"index"` // env: which event; deliver: which queued event; answer: which outcome
	Name   string `json:"name,omitempty"`
}

// EventName names the step for the explorer.
// EventName names the step for the explorer's fairness: deliver:<member>, answer:<member>, crash:, env:<type>.
func (e SysEvent) EventName() string {
	if e.Kind == "env" {
		return "env:" + e.Name
	}
	return e.Kind + ":" + e.Member
}

func (sys *System[W]) member(name string) *Member[W] {
	for i := range sys.Members {
		if sys.Members[i].name == name {
			return &sys.Members[i]
		}
	}
	return nil
}

// workState is a state a step writes (moveTo), used again for another once nobody holds it: its maps, and the world's
// own memory, made once. A step shares the queues and the runs of the state it starts from until it writes them: each
// queue clipped to its length (an append to it makes a new one: publish, finish), a delivery's removal made on a copy
// (moveTo), a run never written but replaced (advance).
type workState[W any] struct {
	s       SysState[W]
	queues  map[string][]queued
	running map[string]*running
	held    bool // a frame's (fuser.release)
}

// from makes t the state s but its world.
func (t *workState[W]) from(s *SysState[W], sent *[]sent[W]) {
	if t.queues == nil {
		t.queues, t.running = make(map[string][]queued, len(s.Queues)), make(map[string]*running, len(s.Running))
	} else {
		clear(t.queues)
		clear(t.running)
	}
	for k, v := range s.Queues {
		t.queues[k] = v[:len(v):len(v)]
	}
	for k, v := range s.Running {
		t.running[k] = v
	}
	t.s.Queues, t.s.Running, t.s.Crashes, t.s.Faults, t.s.sent = t.queues, t.running, s.Crashes, s.Faults, sent
	t.s.Lost, t.s.Sent, t.s.lose = s.Lost, s.Sent, s.lose
}

// expansion is what eventsIn found of a state's running members' commands, for the steps that answer them (moveTo):
// an effect lists every outcome at once, and asking it again for each was as much work as asking it for the events. Its
// buffers are used again from one state to the next.
type expansion[W any] struct {
	local                  *localWorld[W]
	effectHits, answerHits int
	evs                    []SysEvent
	cmds                   []Out          // by member
	outs                   [][]Outcome[W] // by member
}

// publish puts m in the queue of every member that takes it (Taken).
func (sys *System[W]) publish(s *SysState[W], m Msg) {
	if s.sent != nil {
		*s.sent = append(*s.sent, sent[W]{before: s.World, msg: m})
	}
	m.Copy = 0
	if copies := slices.Contains(sys.Copies, m.Type); copies || sys.Drops {
		k := sentKey(m.Type, m.ID)
		i, sent := slices.BinarySearch(s.Sent, k)
		if copies {
			for j := i; j < len(s.Sent) && s.Sent[j] == k; j++ {
				m.Copy++
			}
		}
		if copies || !sent {
			s.Sent = slices.Insert(slices.Clone(s.Sent), i, k)
		}
	}
	if sys.Carried != nil {
		s.World = sys.Carried(s.World, m)
	}
	for _, mb := range sys.Members {
		if mb.shares == "" && Taken(mb.takes, m) != "" {
			s.Queues[mb.name] = append(s.Queues[mb.name], queued{Msg: m}.withBytes())
		}
	}
}

// sentKey is an event in SysState.Sent.
func sentKey(typ, id string) string { return typ + " " + id }

// busOK says the bus's options fit the system; stage: it is one stage of a composition.
func (sys *System[W]) busOK(stage bool) error {
	if sys.Drops && stage {
		return fmt.Errorf("kvasir: %s: Drops is not for a stage, which doesn't see every event published", sys.Name)
	}
	return nil
}

// busPlain says the bus is the plain one: no Drops, LostAcks, Copies, OnePlace.
func (sys *System[W]) busPlain() bool {
	return !sys.Drops && sys.LostAcks == 0 && len(sys.Copies) == 0 && len(sys.OnePlace) == 0
}

func (sys *System[W]) maxDeliver() int { return cmp.Or(sys.MaxDeliver, 2) }

// counts says the exploration bounds the failures by Faults: the liveness one, and the safety one with BoundFaults.
func (sys *System[W]) counts() bool { return sys.live || sys.BoundFaults }

// fault says a fact is the outside failing: an error, or one Fault names.
func (sys *System[W]) fault(f In) bool { return f.Name == Error || sys.Fault != nil && sys.Fault(f) }

// finish ends a member's run: its event is acked, or NAKed back to the queue (a wait not counted), or sent to dead.
func (sys *System[W]) finish(s *SysState[W], name string, e Ended) {
	r := s.Running[name]
	delete(s.Running, name)
	mb := sys.member(name)
	if mb.end != nil {
		s.World = mb.end(s.World, r.Run, e)
	}
	if !e.Failed && !s.lose {
		return
	}
	qn := mb.qname()
	q := r.Msg
	pending := q.Fails < 0
	if pending {
		q.Fails = ^q.Fails
	}
	q.Held = slices.Contains(sys.OnePlace, qn)
	if !e.Failed { // ended well, its ack lost: back with a delivery more
		s.Lost++
	}
	if e.Waited && !e.Crashed {
		if pending {
			q.Fails = 0
		}
		s.Queues[qn] = append(s.Queues[qn], q.withBytes())
		return
	}
	if sys.retryInvalid != nil && sys.Reliable {
		if !e.Crashed {
			sys.retryInvalid.Store(new(string))
		}
		s.Queues[qn] = append(s.Queues[qn], q.withBytes())
		return
	}
	q.Fails++
	q = q.withBytes()
	if q.Fails < sys.maxDeliver() && !(planted == plantedFusedReadsQueue && len(s.Queues[qn]) >= 2) {
		if pending {
			q.Fails = 0
			q = q.withBytes()
		}
		s.Queues[qn] = append(s.Queues[qn], q)
		return
	}
	if q.Msg.Type != DeadType {
		sys.publish(s, Msg{Type: DeadType, ID: "dead:" + qn + ":" + q.Msg.ID,
			Data: map[string]any{"consumer": qn, "event": q.Msg}})
	}
}

func (sys *System[W]) exactQueue(name string) bool {
	return name != "" && slices.Contains(sys.retryKeep[:], name)
}

func (sys *System[W]) spent(s *SysState[W]) bool {
	if s.Faults < cmp.Or(sys.Faults, 1) {
		return false
	}
	if sys.upstreamCrashes != nil {
		return sys.upstreamCrashes(s.World) == 0
	}
	return s.Crashes >= cmp.Or(sys.Crashes, 1)
}

// advance makes r the run of mb, and finishes it when it has ended.
func (sys *System[W]) advance(from, s *SysState[W], mb *Member[W], r *running) {
	s.Running[mb.name] = r
	if ended, failed, waited := mb.ended(r.Run); ended {
		waited = waited || failed && r.interrupted
		// A delayed or forced failure can still count despite the budget.
		// Never rely on a delivery history erased before this transition.
		if failed && !waited && r.Msg.Fails >= 0 && sys.retryInvalid != nil && !sys.Reliable && sys.spent(from) && !sys.exactQueue(mb.qname()) {
			name := mb.qname()
			sys.retryInvalid.Store(&name)
			return
		}
		sys.finish(s, mb.name, Ended{Failed: failed, Waited: waited})
	}
}

func (sys *System[W]) events(s SysState[W]) []SysEvent { return sys.eventsIn(s, sys.envOf(s)) }

// envOf is the outside's events in s (nil without Env).
func (sys *System[W]) envOf(s SysState[W]) []EnvEvent[W] {
	if sys.Env == nil {
		return nil
	}
	return sys.Env(s.World)
}

// eventsIn is events, with env the outside's events in s (envOf): an exploration computes them once a state, for its
// events and each of its outside's steps (a stage's outside, the interface before it, is most of its steps).
func (sys *System[W]) eventsIn(s SysState[W], env []EnvEvent[W]) []SysEvent {
	return sys.expand(&s, env, nil)
}

// expand is eventsIn, keeping in x (nil: not kept) the members' commands and their outcomes for the steps from s; the
// events are x's then, until its next use, the answers without their names (made of two strings for each, for the
// steps' descriptions alone).
func (sys *System[W]) expand(s *SysState[W], env []EnvEvent[W], x *expansion[W]) []SysEvent {
	var evs []SysEvent
	if x == nil {
		evs = make([]SysEvent, 0, len(env)+len(sys.Members)+1)
	} else {
		if x.cmds == nil {
			x.cmds, x.outs = make([]Out, len(sys.Members)), make([][]Outcome[W], len(sys.Members))
		}
		evs = x.evs[:0]
	}
	for i := range env {
		evs = append(evs, SysEvent{Kind: "env", Index: i, Name: env[i].Msg.Type})
	}
	var keys [2][]byte // a queue's events' bytes
	var qb queueBytes
	for k := range sys.Members {
		mb := &sys.Members[k]
		r := s.Running[mb.name]
		if r == nil {
			// a queue is canonical: an event the same as the one before it (a duplicate, its failures too) would only
			// lead to the same state
			q := s.Queues[mb.qname()]
			held := slices.ContainsFunc(q, func(e queued) bool { return e.Held })
			for i := range q {
				if held && !q[i].Held {
					continue
				}
				if planted == plantedQueueFails && len(q) > 1 { // keys[i%2] the event's bytes, keys[1-i%2] the one's before it
					keys[i%2] = appendOf(keys[i%2][:0], &q[i].Msg)
					if i > 0 && bytes.Equal(keys[i%2], keys[1-i%2]) {
						continue
					}
				} else if i > 0 && qb.compare(q, i) == 0 {
					continue
				}
				evs = append(evs, SysEvent{Kind: "deliver", Member: mb.name, Index: i, Name: q[i].Msg.Type})
			}
			continue
		}
		cmd := mb.queue(r.Run)[0]
		if x != nil {
			x.cmds[k] = cmd
		}
		faults := !sys.Reliable && (!sys.counts() || s.Faults < cmp.Or(sys.Faults, 1))
		if t, ok := PublishType(cmd); ok {
			e := SysEvent{Kind: "answer", Member: mb.name}
			if x == nil {
				e.Name = Published + ":" + t
			}
			evs = append(evs, e)
			if faults {
				e = SysEvent{Kind: "answer", Member: mb.name, Index: 1}
				if x == nil {
					e.Name = Error + ":" + t
				}
				evs = append(evs, e)
			}
			if arg, _ := cmd.Payload.(PublishArg); sys.Drops {
				if _, ok := slices.BinarySearch(s.Sent, sentKey(t, arg.ID)); ok {
					evs = append(evs, SysEvent{Kind: "answer", Member: mb.name, Index: 2, Name: "dropped:" + t})
				}
			}
			continue
		}
		var outs []Outcome[W]
		if x != nil && x.local != nil {
			outs = x.outcomes(sys, k, r, cmd)
		} else {
			outs = mb.effect(s.World, r.Run, cmd)
		}
		if len(outs) == 0 {
			panic(fmt.Sprintf("kvasir: %s: %s's command %s has no outcome in its Effect", sys.Name, mb.name, cmd.Name))
		}
		if x != nil {
			x.outs[k] = outs
		}
		// past Faults an outcome is no failure, unless the command can't come out otherwise (forced, not the outside's)
		all := faults || sys.onlyFaults(outs)
		for i := range outs {
			if !all && sys.fault(outs[i].Fact) {
				continue
			}
			e := SysEvent{Kind: "answer", Member: mb.name, Index: i}
			if x == nil {
				e.Name = cmd.Name + ":" + outs[i].Fact.Name
			}
			evs = append(evs, e)
		}
	}
	if s.Lost < sys.LostAcks { // each step that may end a run, its ack lost: kept only where it does (moveIn)
		for _, e := range slices.Clone(evs) {
			if e.Kind == "deliver" || e.Kind == "answer" {
				e.Kind, e.Name = lostAck+e.Kind, e.Name+", its ack lost"
				if sys.move(*s, e).Lost > s.Lost {
					evs = append(evs, e)
				}
			}
		}
	}
	if s.Crashes < cmp.Or(sys.Crashes, 1) && (len(s.Running) > 0 || sys.IdleCrash) {
		evs = append(evs, SysEvent{Kind: "crash"})
	}
	if x != nil {
		x.evs = evs
	}
	return evs
}

// onlyFaults says a command can't come out but failing.
func (sys *System[W]) onlyFaults(outs []Outcome[W]) bool {
	for i := range outs {
		if !sys.fault(outs[i].Fact) {
			return false
		}
	}
	return true
}

// step takes e. In the liveness exploration it also asks for the bus's fairness (Answers): each event put in a
// queue is a request "queue:<owner>" (the member whose queue it is) that a delivery from that queue answers, by the
// owner or a pod that Shares it, each step of a run that goes on a request "run:<member>" that its next answer (or a
// crash) answers; so a loop that leaves a queue unserved, or a run waiting, for ever is not one the bus could take.
func (sys *System[W]) step(s SysState[W], e SysEvent) (SysState[W], []Out) {
	before := s
	s = sys.move(s, e)
	if !sys.live {
		return s, nil
	}
	var out []Out
	for _, mb := range sys.Members {
		n := len(s.Queues[mb.name]) - len(before.Queues[mb.name])
		if e.Kind == "deliver" && sys.member(e.Member).qname() == mb.name {
			n++
		}
		for range max(n, 0) {
			out = append(out, Do("queue:"+mb.name, nil))
		}
		if s.Running[mb.name] != nil && (e.Kind == "deliver" || e.Kind == "answer") && e.Member == mb.name {
			out = append(out, Do("run:"+mb.name, nil))
		}
	}
	return s, out
}

// lostAck begins the kind of a step whose run ends and loses its ack (System.LostAcks).
const lostAck = "lost ack: "

func (sys *System[W]) move(s SysState[W], e SysEvent) SysState[W] { return sys.moveIn(s, e, nil) }

// moveIn is move, with env the outside's events in s (envOf), or nil to compute them.
func (sys *System[W]) moveIn(s SysState[W], e SysEvent, env []EnvEvent[W]) SysState[W] {
	t := new(workState[W])
	sys.moveTo(t, &s, e, env, nil, s.sent)
	return t.s
}

// moveTo makes t the state e leads to from s, which it doesn't write. env are the outside's events in s, or nil to
// compute them; x what expand kept of s, or nil; what the step publishes goes in out, if it is set.
func (sys *System[W]) moveTo(t *workState[W], from *SysState[W], e SysEvent, env []EnvEvent[W], x *expansion[W], out *[]sent[W]) {
	if k, ok := strings.CutPrefix(e.Kind, lostAck); ok {
		e.Kind = k
		l := *from
		l.lose = true
		sys.moveTo(t, &l, e, env, x, out)
		t.s.lose = false
		return
	}
	t.from(from, out)
	s := &t.s
	switch e.Kind {
	case "env":
		if env == nil {
			env = sys.Env(from.World)
		}
		ev := &env[e.Index]
		if ev.Crash && sys.retryInvalid != nil && sys.upstreamCrashes == nil {
			sys.retryInvalid.Store(new(string))
			return
		}
		if raceOn && x != nil && x.local != nil {
			defer checkLocalWorld(&ev.World)()
		}
		// its world first (computed before the crash), then the crash: what the crash leaves (a host's end, a dead
		// event's Carried) is kept
		if sys.EveryOrder {
			sys.orders(from, ev)
		}
		s.World = ev.World
		if ev.Crash {
			sys.crash(s)
		}
		if ev.Msg.Type != "" {
			sys.publish(s, ev.Msg)
		}
		for _, m := range ev.More {
			sys.publish(s, m)
		}
	case "deliver":
		s.World = from.World
		mb := sys.member(e.Member)
		qn := mb.qname()
		old := s.Queues[qn] // shared with the state before: removed from on a copy
		q := old[e.Index]
		if len(old) == 1 {
			delete(s.Queues, qn)
		} else {
			s.Queues[qn] = append(old[:e.Index:e.Index], old[e.Index+1:]...)
		}
		run := mb.start(s.World, q.Msg)
		sys.notByItself(mb, run)
		sys.advance(from, s, mb, &running{Msg: q, Run: run})
	case "answer":
		k := 0
		for sys.Members[k].name != e.Member {
			k++
		}
		mb := &sys.Members[k]
		r := s.Running[e.Member]
		var cmd Out
		if x != nil {
			cmd = x.cmds[k]
		} else {
			cmd = mb.queue(r.Run)[0]
		}
		var fact In
		var outs []Outcome[W]
		if t, ok := PublishType(cmd); ok {
			s.World = from.World
			if e.Index == 0 {
				arg, _ := cmd.Payload.(PublishArg)
				sys.publish(s, Msg{Type: t, ID: arg.ID, Data: arg.Data})
				fact = Fact(Published, nil)
			} else if e.Index == 2 { // dropped as a duplicate, and the publisher told it is published
				fact = Fact(Published, nil)
			} else {
				fact = Fact(Error, "publish failed")
			}
		} else {
			if x != nil {
				outs = x.outs[k]
			} else {
				outs = mb.effect(from.World, r.Run, cmd)
			}
			o := &outs[e.Index]
			if raceOn && x != nil && x.local != nil {
				defer checkLocalWorld(&o.World)()
			}
			s.World, fact = o.World, o.Fact
		}
		interrupted := fact.Name == Error && fact.Data == Interrupted
		// counted, but a failure the command can't avoid: the code's, not the outside's
		if sys.counts() && !interrupted && sys.fault(fact) && (outs == nil || !sys.onlyFaults(outs)) {
			s.Faults++
		}
		var run any
		if outs != nil && x != nil && x.local != nil {
			run = x.answer(mb, k, r, e.Index, fact)
		} else {
			run, _ = mb.step(r.Run, fact)
		}
		if sys.Fused != nil && !interrupted && (!sys.fault(fact) || outs != nil && sys.onlyFaults(outs)) {
			sys.notByItself(mb, run)
		}
		sys.advance(from, s, mb, &running{Msg: r.Msg, Run: run, interrupted: interrupted})
	case "crash":
		if sys.EveryOrder {
			sys.orders(from, &EnvEvent[W]{World: from.World, Crash: true})
		}
		s.World = from.World
		s.Crashes++
		sys.crash(s)
	}
	if sys.upstreamCrashes != nil {
		// Check even internal steps: a model can move its upstream position
		// in an effect, end hook or publication as well as an input.
		before, after := sys.upstreamCrashes(from.World), sys.upstreamCrashes(s.World)
		if after < 0 || before < after || (e.Kind == "env" && env[e.Index].Crash && before == after) || (sys.Reliable && before >= sys.maxDeliver()) {
			sys.retryInvalid.Store(new(string))
			return
		}
	}
	if sys.retryInvalid != nil && !sys.Reliable && sys.spent(s) && !sys.spent(from) {
		// A fault can arrive as a fact, with the run ending several
		// commands later. Retain its exact delivery count until then.
		// Complementing it tags this run in the existing fingerprint.
		if s.Faults > from.Faults {
			if r := s.Running[e.Member]; r != nil && !sys.exactQueue(sys.member(e.Member).qname()) {
				r.Msg.Fails = ^r.Msg.Fails
				r.Msg = r.Msg.withBytes()
			}
		}
		sys.forgetBelow(s, 0)
	} else if sys.Fused != nil {
		sys.forget(s)
	}
	for name, q := range s.Queues {
		if len(q) > 1 {
			s.Queues[name] = canonical(q)
		}
	}
	if len(s.Queues) == 0 {
		s.Queues = nil
	}
	if len(s.Running) == 0 {
		s.Running = nil
	}
}

// canonical is a queue in the order of its events' bytes: any queued event may come next, so two queues with the same
// events in another order are one state (the exploration would otherwise count every order of the same events).
func canonical(q []queued) []queued {
	var qb queueBytes
	sorted := true
	for i := 1; i < len(q) && sorted; i++ {
		sorted = qb.compare(q, i) >= 0
	}
	if sorted {
		return q
	}
	keys := make([]string, len(q))
	idx := make([]int, len(q))
	for i := range q {
		keys[i], idx[i] = queuedKey(&q[i]), i
	}
	if slices.IsSortedFunc(idx, func(a, b int) int { return strings.Compare(keys[a], keys[b]) }) {
		return q
	}
	slices.SortStableFunc(idx, func(a, b int) int { return strings.Compare(keys[a], keys[b]) })
	out := make([]queued, len(q))
	for i, j := range idx {
		out[i] = q[j]
	}
	return out
}

// crash cuts every run short.
func (sys *System[W]) crash(s *SysState[W]) {
	for _, name := range slices.Sorted(func(yield func(string) bool) {
		for n := range s.Running {
			if !yield(n) {
				return
			}
		}
	}) {
		sys.finish(s, name, Ended{Failed: true, Crashed: true})
	}
}

// Settled reports a state where the bus has delivered everything it will: nothing queued, nothing running.
func (s SysState[W]) Settled() bool { return len(s.Queues) == 0 && len(s.Running) == 0 }

// SysReport is what System.Check found.
type SysReport struct {
	States int
	// Bugs are the known bugs (System.Bugs) found again, each with its counterexample.
	Bugs []string
}

// Check explores every interleaving of the system's runs, deliveries, failures and crashes from every initial
// world, and returns every violation that isn't a known bug.
func (sys *System[W]) Check() (SysReport, error) {
	names := map[string]bool{}
	for _, mb := range sys.Members {
		if names[mb.name] {
			return SysReport{}, fmt.Errorf("kvasir: %s: two members named %s", sys.Name, mb.name)
		}
		names[mb.name] = true
	}
	if err := sys.busOK(false); err != nil {
		return SysReport{}, err
	}
	for _, mb := range sys.Members {
		if o := sys.member(mb.shares); mb.shares != "" && (o == nil || o.shares != "" || !slices.Equal(o.takes, mb.takes)) {
			return SysReport{}, fmt.Errorf("kvasir: %s: %s shares %s, no member of its own queue taking its types",
				sys.Name, mb.name, mb.shares)
		}
	}
	var invs []macchina.Invariant[SysState[W]]
	for _, inv := range sys.Invariants {
		invs = append(invs, macchina.Invariant[SysState[W]]{Name: inv.Name, Check: func(s SysState[W]) error {
			return inv.Check(s.World)
		}})
	}
	for _, inv := range sys.Settled {
		invs = append(invs, macchina.Invariant[SysState[W]]{Name: "settled: " + inv.Name, Check: func(s SysState[W]) error {
			if !s.Settled() {
				return nil
			}
			return inv.Check(s.World)
		}})
	}
	initial := make([]SysState[W], len(sys.Initial))
	for i, w := range sys.Initial {
		initial[i] = SysState[W]{World: w}
	}
	key := checkKey[W]
	maxStates := cmp.Or(sys.MaxStates, 200_000)
	rep := macchina.Explore(macchina.Spec[SysState[W], SysEvent, Out]{
		Machine:    macchina.StepFunc[SysState[W], SysEvent, Out](sys.step),
		Initial:    initial,
		Events:     sys.events,
		Quiescent:  SysState[W].Settled,
		Invariants: invs,
		EventName:  SysEvent.EventName,
		Key:        key,
	}, macchina.Options{MaxStates: maxStates, Walks: -1, SkipLiveness: true})
	live := *sys
	live.live = true
	answers := map[string][]string{}
	for _, mb := range sys.Members {
		// a queue's requests are answered by a delivery from it, whichever pod takes it (Shares)
		answers["queue:"+mb.qname()] = append(answers["queue:"+mb.qname()], "deliver:"+mb.name)
		answers["run:"+mb.name] = []string{"answer:" + mb.name, "crash:"}
	}
	lrep := macchina.Explore(macchina.Spec[SysState[W], SysEvent, Out]{
		Machine:   macchina.StepFunc[SysState[W], SysEvent, Out](live.step),
		Initial:   initial,
		Events:    live.events,
		Quiescent: SysState[W].Settled,
		Answers:   answers,
		EventName: SysEvent.EventName,
		Key:       key,
	}, macchina.Options{MaxStates: maxStates, Walks: -1, AllowUnanswered: true})
	rep.Violations = append(rep.Violations, lrep.Violations...)
	var err error
	found := map[string]bool{}
	var bugs []string
	for _, v := range rep.Violations {
		name, _ := strings.CutPrefix(v.Check, "invariant:")
		if why, ok := sys.Bugs[name]; ok {
			found[name] = true
			bugs = append(bugs, fmt.Sprintf("%s: %s: %s\n%s", sys.Name, name, why, v))
			continue
		}
		err = errors.Join(err, errors.New(v.String()))
	}
	for name := range sys.Bugs {
		if !found[name] {
			err = errors.Join(err, fmt.Errorf("the known bug %q no longer shows: remove it from Bugs", name))
		}
	}
	if !rep.Complete || !lrep.Complete {
		err = errors.Join(err, fmt.Errorf("the system was not all explored (%d states, %d for liveness)", rep.States,
			lrep.States))
	}
	if err != nil {
		return SysReport{}, fmt.Errorf("kvasir: %s: %w", sys.Name, err)
	}
	return SysReport{States: rep.States, Bugs: bugs}, nil
}

// Lift makes m, a member over worlds P, a member over worlds W that hold a P (get reads it, set writes it back): a
// component's lifecycle model, part of a larger world (the whole cycle's). in translates an event as the bus carries
// it into the one m's model reads (another model's publish, the whole world's clock), drop removes the outcomes that
// are the outside failing (a download cut, the feed's data bad) where the outside is assumed to work; either may be nil.
func Lift[P, W any](m Member[P], get func(W) P, set func(W, P) W, in func(Msg) Msg,
	drop func(Out, Outcome[P]) bool) Member[W] {
	if in == nil {
		in = func(msg Msg) Msg { return msg }
	}
	l := Member[W]{
		name:  m.name,
		takes: m.takes,
		start: func(w W, msg Msg) any { return m.start(get(w), in(msg)) },
		step:  m.step,
		queue: m.queue,
		ended: m.ended,
		effect: func(w W, run any, o Out) []Outcome[W] {
			outs := m.effect(get(w), run, o)
			lifted := make([]Outcome[W], 0, len(outs))
			for _, out := range outs {
				if drop != nil && drop(o, out) {
					continue
				}
				lifted = append(lifted, Outcome[W]{Fact: out.Fact, World: set(w, out.World)})
			}
			return lifted
		},
	}
	if m.end != nil {
		l.end = func(w W, run any, e Ended) W { return set(w, m.end(get(w), run, e)) }
	}
	return l
}

// Name is the member's consumer.
func (m Member[W]) Name() string { return m.name }

// Takes are the event types the member takes.
func (m Member[W]) Takes() []string { return m.takes }
