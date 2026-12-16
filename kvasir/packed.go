package kvasir

import "reflect"

// packedState is a state waiting on CheckWhole's stack, its queues run-length packed: each run of queued events with
// the same bytes (appendOf, what the fingerprint reads) kept once with its length.
//
// Why: a queue is a multiset in canonical order (canonical), so equal events sit side by side, and a system whose
// runs publish again on each redelivery piles up the same events (the bus drops no duplicate). Such queues grow with
// the depth, and the depth-first stack holds a state for each unexpanded sibling along the path: memory quadratic in
// the states (random system 276: 3.4 GB at 60k states, depth 35k). Packed, a waiting state takes its distinct events,
// not its queue.
//
// Exact: the unpacked state has the same bytes as the one packed, run for run, so its fingerprint, its JSON and every
// model function of its content are the same. An event of a run may come back as a copy of the run's first one (the
// same bytes and a reflect.DeepEqual value, not the same Data pointer: data the JSON doesn't show is kept too); the explorer already takes states by their bytes (a state reached again
// with equal bytes is the first one, whatever its pointers), so it is a state it would have taken for this one anyway.
type packedState[W any] struct {
	s      SysState[W] // its Queues nil
	queues map[string][]queuedRun
}

// queuedRun is n queued events with the same bytes, e the first of them.
type queuedRun struct {
	e queued
	n int
}

// pack packs s's queues, qb the caller's (its buffers reused).
func pack[W any](s SysState[W], qb *queueBytes) packedState[W] {
	p := packedState[W]{s: s, queues: packQueues(s.Queues, qb)}
	p.s.Queues = nil
	return p
}

// repeats says a queue holds an event more than once: packing it takes less.
func repeats(queues map[string][]queued, qb *queueBytes) bool {
	for _, q := range queues {
		for i := 1; i < len(q); i++ {
			if qb.compare(q, i) == 0 {
				return true
			}
		}
	}
	return false
}

// packQueues are the queues packed.
func packQueues(queues map[string][]queued, qb *queueBytes) map[string][]queuedRun {
	if queues == nil {
		return nil
	}
	p := make(map[string][]queuedRun, len(queues))
	for name, q := range queues {
		var runs []queuedRun
		if q != nil { // null apart from [], as the JSON writes them
			runs = []queuedRun{}
		}
		for i := range q {
			// one run only when the events are the same value, not only the same bytes: an event's bytes are its JSON's
			// (never coarser), and data the JSON doesn't show (an unexported field with no marshaler) would otherwise come
			// back as the run's first event on a path main's stack of whole states stepped exactly
			// (TestAudit3CheckWholeOpaqueUnexported); DeepEqual runs only where the bytes already agree
			if i > 0 && qb.compare(q, i) == 0 && reflect.DeepEqual(q[i-1], q[i]) {
				runs[len(runs)-1].n++
				continue
			}
			runs = append(runs, queuedRun{e: q[i], n: 1})
		}
		p[name] = runs
	}
	return p
}

// unpack is the state packed: each run's event its length times.
func (p *packedState[W]) unpack() SysState[W] {
	s := p.s
	if p.queues != nil {
		s.Queues = unpackQueues(p.queues)
	}
	return s
}

func unpackQueues(p map[string][]queuedRun) map[string][]queued {
	queues := make(map[string][]queued, len(p))
	for name, runs := range p {
		if runs == nil {
			queues[name] = nil
			continue
		}
		n := 0
		for _, r := range runs {
			n += r.n
		}
		q := make([]queued, 0, n)
		for _, r := range runs {
			for range r.n {
				q = append(q, r.e)
			}
		}
		queues[name] = q
	}
	return queues
}

// wframe is a state waiting on a worker's stack, its queues packed if an event is more than once in one. The state is
// held by pointer, the one its step wrote: only one holder at a time, the stack, the worker expanding it, then the
// next step to write one (workState).
type wframe[W any] struct {
	t      *workState[W]
	queues map[string][]queuedRun
	id     uint32
}

func frameOf[W any](t *workState[W], id uint32, qb *queueBytes) wframe[W] {
	f := wframe[W]{t: t, id: id}
	if repeats(t.s.Queues, qb) {
		f.queues = packQueues(t.s.Queues, qb)
		t.s.Queues = nil
		clear(t.queues)
	}
	return f
}

// state is the frame's state, unpacked.
func (f *wframe[W]) state() *SysState[W] {
	if f.queues != nil {
		f.t.s.Queues = unpackQueues(f.queues)
	}
	return &f.t.s
}

// workStates are a worker's states to write again.
type workStates[W any] []*workState[W]

func (w *workStates[W]) take() *workState[W] {
	n := len(*w)
	if n == 0 {
		return new(workState[W])
	}
	t := (*w)[n-1]
	(*w)[n-1] = nil
	*w = (*w)[:n-1]
	return t
}

func (w *workStates[W]) give(t *workState[W]) {
	if len(*w) < 1024 {
		*w = append(*w, t)
	}
}
