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
	p := packedState[W]{s: s}
	p.s.Queues = nil
	if s.Queues == nil {
		return p
	}
	p.queues = make(map[string][]queuedRun, len(s.Queues))
	for name, q := range s.Queues {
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
		p.queues[name] = runs
	}
	return p
}

// unpack is the state packed: each run's event its length times.
func (p *packedState[W]) unpack() SysState[W] {
	s := p.s
	if p.queues == nil {
		return s
	}
	s.Queues = make(map[string][]queued, len(p.queues))
	for name, runs := range p.queues {
		if runs == nil {
			s.Queues[name] = nil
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
		s.Queues[name] = q
	}
	return s
}
