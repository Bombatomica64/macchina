package kvasir

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"hash/maphash"
	"math/bits"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
)

// The fused runs taken once (Fused.Place and Class). The places of the stages before and the events that wait beside the
// one delivered multiply the states a run starts from, and change nothing in it. A run is remembered with the states it
// leads to, and where the same one starts again they are made from those, without the member.
//
// The same run: the same bytes of the world without its place, of the event delivered with its failures (or of the run
// in progress), the same counts so far (appendCounts), the same Class. What a run does reads nothing else:
//   - the member, the outside's events and the conditions are functions of the world; of its place only the events,
//     MoreCrashes and the conditions at rest say anything, and Class numbers what the first two say;
//   - the rest of the queue is read by nobody while the run goes on: a step appends to the queue, sets to zero the
//     failures that no longer count (forget) and sorts it. Both are done again on the whole queue at the end of each
//     step remembered; the failures left to come only go down along a run, so what its middle would forget its end does.
//
// So a run remembered leads to the states the run taken again would: its own, the queue's other events added, in the
// place of the state it starts from or of the one the outside's event leads to. Its labels and its publishes are the
// same. The invariants and the ignored events were asked of the worlds inside it where it was taken: elsewhere they
// differ by the place alone.
//
// What is taken from the model (Place, Class) is checked as it goes, and the exploration stops where it isn't so:
//   - Class is given the place alone, so it can't read the member's part. At every use the outside's events in the state
//     the run starts from are those of where it was taken, what each of Moves leads to too, and the crashes to come, from
//     here and from each one (outsideOf). Inside the run it isn't asked again: that the outside does there what it does
//     from the start is asked where the run is taken (sameEvents), and the place each of its steps leads to too (learn);
//   - nothing in a run reads the place. It is taken with its place blank, as Place leaves it in the zero world: a
//     step that reads one without asking whether it is there panics, and what the run shows is asked with the place
//     and without. The conditions and the ignored events are asked of the worlds inside a run both ways (placeUnread),
//     also of one a state kept has had;
//   - the rest, that the run is the same beside the queue's other events, and what a step that asks first whether the
//     place is there does: by taking the run again, from the state itself with its whole queue (again). At once where it
//     was taken, the first time it is used beside one other event, two, and three or more, and then each time its uses
//     are sixteen times as many.
//
// So three things are missed where they are as with the place blank at the places looked at, and something else at another:
// what a step does that reads the place and first asks whether it is blank; what a condition or an ignored event says that
// reads it so; and where an event of the outside leads, if what the run wrote changes it at one place alone. AuditPlaces
// looks at each run from every place it is used from, Audit at every use.
type runs[W any] struct {
	seeds [2]maphash.Seed
	blind *System[W]   // the system with the place blank (blindOf)
	steps atomic.Int64 // kept, at most maxKeptSteps
	parts [256]struct {
		mu   sync.Mutex
		m    map[fingerprint]*keptRun[W]
		from map[fingerprint]struct{} // the runs by place they were used from (AuditPlaces)
		_    [32]byte                 // apart from the next one's lock
	}
}

// maxKeptSteps bounds what is remembered, about 3 KB each: past it a run not remembered is taken from its state.
var maxKeptSteps int64 = 1 << 18

// unchecked leaves both checks out, for a test to see what the comparison with the whole says alone.
var unchecked bool

// keptRun is a run remembered: the steps goOn finds from its start.
type keptRun[W any] struct {
	steps  []keptStep[W]
	own    int    // the run's own steps taken
	from   uint64 // the outside where it was taken (outsideOf)
	uses   atomic.Uint32
	beside atomic.Uint32 // by how many other events waited (3: or more), a bit: it was taken again there
}

// keptStep is an fstep without its place, and without the rest of the queue.
type keptStep[W any] struct {
	ev      SysEvent
	s       SysState[W] // its place blank, its queue and run apart
	queue   []queued
	running *running
	labels  []uint64
	input   bool
}

func newRuns[W any](sys *System[W]) *runs[W] {
	if sys.Fused == nil || sys.Fused.Class == nil {
		return nil
	}
	r := &runs[W]{seeds: [2]maphash.Seed{maphash.MakeSeed(), maphash.MakeSeed()}, blind: blindOf(sys)}
	for i := range r.parts {
		r.parts[i].m, r.parts[i].from = map[fingerprint]*keptRun[W]{}, map[fingerprint]struct{}{}
	}
	return r
}

// blindOf is sys with its member and Carried given each world with its place blank, and the place put back in what they
// return.
func blindOf[W any](sys *System[W]) *System[W] {
	var zero W
	place := sys.Fused.Place
	blank := func(w W) W { return place(w, zero) }
	b := *sys
	m := b.Members[0]
	start, effect, end := m.start, m.effect, m.end
	m.start = func(w W, e Msg) any { return start(blank(w), e) }
	m.effect = func(w W, run any, o Out) []Outcome[W] {
		outs := slices.Clone(effect(blank(w), run, o))
		for i := range outs {
			outs[i].World = place(outs[i].World, w)
		}
		return outs
	}
	if end != nil {
		m.end = func(w W, run any, e Ended) W { return place(end(blank(w), run, e), w) }
	}
	b.Members = []Member[W]{m}
	if carried := b.Carried; carried != nil {
		b.Carried = func(w W, m Msg) W { return place(carried(blank(w), m), w) }
	}
	return &b
}

// placeUnread stops the exploration where a condition reads the place of w, a world inside a run: where the run is
// remembered from another place, it isn't asked there. The same of the ignored events: ignoredAlike.
func placeUnread[W any](sys *System[W], w *W) {
	var zero W
	bare := sys.Fused.Place(*w, zero)
	for i := range sys.Invariants {
		if inv := &sys.Invariants[i]; (inv.Check(*w) == nil) != (inv.Check(bare) == nil) {
			panic("fused: the condition " + inv.Name + " reads the world's place inside a run")
		}
	}
}

// ignoredAlike is placeUnread of the ignored events, said what heard says of w.
func ignoredAlike[W any](sys *System[W], w *W, sc *scratch[W], d *deltaEncoder[W], ignores []Msg, said []error) {
	var zero W
	bare := sys.Fused.Place(*w, zero)
	said = slices.Clone(said)
	sc.wb = d.appendWorld(sc.wb[:0], &bare)
	for i, err := range sys.heard(&bare, sc, ignores) {
		if (err == nil) != (said[i] == nil) {
			panic(fmt.Sprintf("fused: whether %s %s is ignored reads the world's place inside a run", ignores[i].Type, ignores[i].ID))
		}
	}
}

func (r *runs[W]) get(k fingerprint) *keptRun[W] {
	p := &r.parts[k[0]%uint64(len(r.parts))]
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.m[k]
}

func (r *runs[W]) put(k fingerprint, kr *keptRun[W]) {
	if r.steps.Add(int64(len(kr.steps))) > maxKeptSteps {
		r.steps.Add(-int64(len(kr.steps)))
		return
	}
	p := &r.parts[k[0]%uint64(len(r.parts))]
	p.mu.Lock()
	defer p.mu.Unlock()
	p.m[k] = kr
}

// remember is goOn from s, a kept state: each of its runs remembered, or taken and then so. with are s's states after
// each of moves.
func (f *fuser[W]) remember(s *SysState[W], with []swapped[W]) {
	var zero W
	place := f.sys.Fused.Place(zero, s.World)
	key := binary.AppendUvarint(f.key[:0], f.sys.Fused.Class(place))
	if planted == plantedFusedNoClass {
		key = key[:0]
	}
	f.bare = f.sys.Fused.Place(s.World, zero)
	key = f.enc.appendWorld(key, &f.bare)
	if planted != plantedFusedNoCounts {
		key = appendCounts(key, s)
	}
	n := len(key)
	if f.sys.Fused.AuditPlaces {
		f.bare = place
		f.place = f.enc.appendWorld(f.place[:0], &f.bare)
	}
	from := f.outsideOf(s)
	q := s.Queues[f.m.name]
	if r := s.Running[f.m.name]; r != nil {
		f.key = f.enc.appendRunning(append(key, 1), r, r)
		f.remembered(s, with, from, nil, q)
		return
	}
	var qb queueBytes
	for i := range q {
		if i > 0 && qb.compare(q, i) == 0 { // as expand
			continue
		}
		f.key = appendQueued(append(key[:n], 0), &q[i])
		if planted == plantedFusedNoFails {
			e := q[i]
			e.Fails, e.enc = 0, ""
			f.key = appendQueued(append(key[:n], 0), &e)
		}
		key = f.key
		f.remembered(s, with, from, q[i:i+1:i+1], append(q[:i:i], q[i+1:]...))
	}
}

// remembered adds to f.out the steps of one of s's runs, f.key its key: the one that takes first's event, or (nil) the one
// in progress; rest are the other events queued, from what the outside may do from s.
func (f *fuser[W]) remembered(s *SysState[W], with []swapped[W], from uint64, first, rest []queued) {
	k := fingerprint{maphash.Bytes(f.runs.seeds[0], f.key), maphash.Bytes(f.runs.seeds[1], f.key)}
	kr := f.runs.get(k)
	if kr == nil {
		if f.runs.steps.Load() >= maxKeptSteps {
			f.direct(s, with, first)
			return
		}
		kr = f.learn(s, with, first, rest)
		kr.from = from
		f.runs.put(k, kr)
	} else {
		if kr.from != from && !unchecked {
			panic("fused: a run remembered isn't the one taken here: Class takes for one two places from which the outside " +
				"doesn't do the same")
		}
		f.own += kr.own
		f.reused++
	}
	n := len(f.out)
	for i := range kr.steps {
		f.out = append(f.out, f.resume(s, &kr.steps[i], rest))
	}
	if f.due(kr, len(rest)) && !unchecked {
		f.again(s, with, first, f.out[n:])
	}
}

// due says kr, used now beside rest other events, must be taken again (runs). f.key is its key, f.place its place.
func (f *fuser[W]) due(kr *keptRun[W], rest int) bool {
	u := kr.uses.Add(1)
	due := f.sys.Fused.Audit || u > 1 && u&(u-1) == 0 && bits.TrailingZeros32(u)%4 == 1
	if b := uint32(1) << min(rest, 3); kr.beside.Load()&b == 0 {
		due = kr.beside.Or(b)&b == 0 || due
	}
	if f.sys.Fused.AuditPlaces {
		f.key = append(f.key, f.place...)
		k := fingerprint{maphash.Bytes(f.runs.seeds[0], f.key), maphash.Bytes(f.runs.seeds[1], f.key)}
		p := &f.runs.parts[k[0]%uint64(len(f.runs.parts))]
		p.mu.Lock()
		if _, ok := p.from[k]; !ok {
			p.from[k], due = struct{}{}, true
		}
		p.mu.Unlock()
	}
	return due
}

// direct takes the run of first, or the one in progress, from s itself, the state expanded (its outside's events f.env).
func (f *fuser[W]) direct(s *SysState[W], with []swapped[W], first []queued) {
	x := f.kept(0)
	for _, e := range f.owns(s, x) {
		if first == nil || queuedKey(&s.Queues[f.m.name][e.Index]) == queuedKey(&first[0]) {
			f.goes(s, f.env, e, nil, "", with, 0, x)
		}
	}
}

// outsideOf is a hash of what the outside may do from s, the place each event leads to aside: the events, the crashes to
// come from s and from each, and where those of Moves lead.
func (f *fuser[W]) outsideOf(s *SysState[W]) uint64 {
	b, more := f.said[:0], f.sys.Fused.MoreCrashes
	if more != nil {
		b = binary.AppendVarint(b, int64(more(s.World)))
	}
	for i := range f.env {
		e := &f.env[i]
		for _, is := range [...]bool{e.Crash, e.Input, e.Last, e.Stop} {
			b = append(b, '0')
			if is {
				b[len(b)-1] = '1'
			}
		}
		b = appendOf(b, &e.Msg)
		for j := range e.More {
			b = appendOf(append(b, '+'), &e.More[j])
		}
		if more != nil {
			b = binary.AppendVarint(b, int64(more(e.World)))
		}
		if f.moving[i] {
			var zero W
			f.bare = f.sys.Fused.Place(e.World, zero)
			b = f.enc.appendWorld(b, &f.bare)
		}
		b = append(b, ';')
	}
	f.said = b
	return maphash.Bytes(f.runs.seeds[0], b)
}

// learn takes the run alone, no other event queued and its place blank, to keep it.
func (f *fuser[W]) learn(s *SysState[W], with []swapped[W], first, rest []queued) *keptRun[W] {
	sys, m := f.sys, f.m
	defer func() {
		f.sys, f.m = sys, m
		if r := recover(); r != nil {
			if why, ok := r.(string); ok && strings.HasPrefix(why, "fused: ") {
				panic(r)
			}
			panic(fmt.Sprintf("fused: a run taken with its place blank, to remember it: %v", r))
		}
	}()
	f.sys, f.m = f.runs.blind, &f.runs.blind.Members[0]
	out, own := f.out, f.own
	f.out, f.old = f.old[:0], nil // nil: a step that panics leaves one slice, not one twice
	was := with
	with = make([]swapped[W], len(f.moves)) // its own: what the member does next is kept there (reaches), and here it is the blank one
	if len(rest) > 0 {
		alone := *s
		alone.Queues = nil
		if first != nil {
			alone.Queues = map[string][]queued{f.m.name: first}
		}
		s = &alone
	}
	for j, i := range f.moves {
		if len(rest) > 0 {
			with[j].fstep = f.take(s, SysEvent{Kind: "env", Index: i, Name: f.env[i].Msg.Type}, f.env, nil)
		} else {
			with[j].fstep = was[j].fstep
		}
	}
	// the outside's events are the state expanded's: the place is blank for the member alone, the world is the same
	f.goOn(s, f.env, nil, "", with, 0)
	var zero W
	place := func(w W) []byte { return appendState(nil, f.sys.Fused.Place(zero, w)) }
	kr := &keptRun[W]{own: f.own - own, steps: make([]keptStep[W], len(f.out))}
	for i := range f.out {
		y := &f.out[i]
		t := &y.t.s
		if y.ev.Kind == "env" && !bytes.Equal(place(t.World), place(f.env[y.ev.Index].World)) {
			panic(fmt.Sprintf("fused: the outside's event %s leads inside a run to another place than before it: where reads "+
				"what the run wrote", y.ev.EventName()))
		}
		st := keptStep[W]{ev: y.ev, s: *t, queue: t.Queues[f.m.name], running: t.Running[f.m.name]}
		st.s.World, st.s.Queues, st.s.Running = f.sys.Fused.Place(t.World, zero), nil, nil
		if f.edge != nil {
			st.labels, st.input = f.edge(y)
			if labels, input := f.edge(f.blank(y)); input != st.input || !slices.Equal(labels, st.labels) {
				panic(fmt.Sprintf("fused: what a run shows with %s reads the world's place", y.ev.EventName()))
			}
		}
		kr.steps[i] = st
	}
	clear(f.out)
	f.out, f.old = out, f.out[:0]
	return kr
}

// blank is y with the place blank in what its label is told from.
func (f *fuser[W]) blank(y *fstep[W]) *fstep[W] {
	var zero W
	place := f.sys.Fused.Place
	z := *y
	before := place(*y.before, zero)
	z.before, z.t = &before, &workState[W]{s: SysState[W]{World: place(y.t.s.World, zero)}}
	blank := func(of []sent[W]) []sent[W] {
		of = slices.Clone(of)
		for i := range of {
			of[i].before = place(of[i].before, zero)
		}
		return of
	}
	z.own, z.out = blank(y.own), blank(y.out)
	return &z
}

// resume is the step k from s, rest the events queued beside the run's.
func (f *fuser[W]) resume(s *SysState[W], k *keptStep[W], rest []queued) fstep[W] {
	t := f.free.take()
	f.taken = append(f.taken, t)
	if t.queues == nil {
		t.queues, t.running = map[string][]queued{}, map[string]*running{}
	} else {
		clear(t.queues)
		clear(t.running)
	}
	place := &s.World
	if k.ev.Kind == "env" {
		place = &f.env[k.ev.Index].World
	}
	t.s = k.s
	t.s.World, t.s.Queues, t.s.Running = f.sys.Fused.Place(k.s.World, *place), t.queues, t.running
	if k.running != nil {
		t.running[f.m.name] = k.running
	}
	switch {
	case len(rest) == 0 && len(k.queue) > 0:
		t.queues[f.m.name] = k.queue[:len(k.queue):len(k.queue)]
	case len(k.queue) == 0 && len(rest) > 0:
		t.queues[f.m.name] = rest[:len(rest):len(rest)]
	case len(rest) > 0:
		t.queues[f.m.name] = mergeQueues(rest, k.queue)
	}
	if len(rest) > 0 && planted != plantedFusedNoForget {
		f.sys.forget(&t.s)
		t.s.Queues[f.m.name] = canonical(t.s.Queues[f.m.name])
	}
	if len(t.queues) == 0 {
		t.s.Queues = nil
	}
	if len(t.running) == 0 {
		t.s.Running = nil
	}
	return fstep[W]{ev: k.ev, t: t, labels: k.labels, input: k.input, told: true}
}

// mergeQueues are the events of two queues, each in order, in order.
func mergeQueues(a, b []queued) []queued {
	out := make([]queued, 0, len(a)+len(b))
	for len(a) > 0 && len(b) > 0 {
		if queuedKey(&a[0]) <= queuedKey(&b[0]) {
			out, a = append(out, a[0]), a[1:]
		} else {
			out, b = append(out, b[0]), b[1:]
		}
	}
	return append(append(out, a...), b...)
}

// again takes a run remembered again, from s with its whole queue, and stops the exploration where a step isn't the one
// of said.
func (f *fuser[W]) again(s *SysState[W], with []swapped[W], first []queued, said []fstep[W]) {
	out, own := f.out, f.own
	f.out, f.old = f.old[:0], nil // nil: a step that panics leaves one slice, not one twice
	f.direct(s, with, first)
	differ := func(what string) {
		panic(fmt.Sprintf("fused: a run remembered isn't the one taken here: %s: something in it reads the world's place, "+
			"or the other events queued", what))
	}
	if len(f.out) != len(said) {
		differ(fmt.Sprintf("%d steps for %d", len(said), len(f.out)))
	}
	for i := range said {
		a, b := &said[i], &f.out[i]
		if a.ev.Kind != b.ev.Kind || a.ev.Kind == "env" && a.ev.Index != b.ev.Index {
			differ(fmt.Sprintf("the step %v for %v", a.ev, b.ev))
		}
		f.want = f.enc.append(f.want[:0], &a.t.s)
		if string(f.enc.append(nil, &b.t.s)) != string(f.want) {
			differ(fmt.Sprintf("another state after %v", b.ev))
		}
		if f.edge != nil {
			if labels, input := f.edge(b); input != a.input || !slices.Equal(labels, a.labels) {
				differ(fmt.Sprintf("another label of %v", b.ev))
			}
		}
	}
	clear(f.out)
	f.out, f.own, f.old = out, own, f.out[:0]
}
