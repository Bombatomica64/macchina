package kvasir

import (
	"hash/maphash"
	"unsafe"
)

// A worker expands many states that differ only in queues or other members'
// runs. Env reads just W. A command's outcomes read W and that member's
// immutable run (which determines the command). Factor those two queries
// out of the product. The bus, budgets, fault filtering, labels, invariants
// and successor checks still run separately in each concrete state.
//
// The encoded world only selects a slot. Compare the entire retained value,
// including pointers and fields omitted from JSON, as in parts.go. Keeping
// a typed copy alive prevents pointer reuse. Different backing storage or
// padding can only cause a miss. Never retain a pooled workState.
type localWorld[W any] struct {
	world   W
	valid   bool
	env     []EnvEvent[W]
	effects []localEffect[W]
}

type localEffect[W any] struct {
	run     *running
	outs    []Outcome[W]
	answers [4]any
}

type localQueries[W any] struct {
	slots   []localWorld[W]
	seed    maphash.Seed
	envHits int
}

func sameWorld[W any](a, b *W) bool {
	return sameMemory(unsafe.Pointer(a), unsafe.Pointer(b), unsafe.Sizeof(*a))
}

func (q *localQueries[W]) lookup(sys *System[W], s *SysState[W], enc *deltaEncoder[W]) (*localWorld[W], []EnvEvent[W]) {
	if sys.Env == nil && len(s.Running) == 0 {
		return nil, nil
	}
	if q.slots == nil {
		// Target 1 MiB for slot headers, inline worlds and outside events
		// (one slot minimum). In addition each member can retain four
		// outcomes per slot, plus the data reachable through references.
		perSlot := unsafe.Sizeof(localWorld[W]{}) + 16*unsafe.Sizeof(EnvEvent[W]{}) +
			uintptr(len(sys.Members))*unsafe.Sizeof(localEffect[W]{})
		q.slots = make([]localWorld[W], max(1, min(16, (1<<20)/perSlot)))
		q.seed = maphash.MakeSeed()
	}
	slot := &q.slots[maphash.Bytes(q.seed, enc.old[:enc.world])%uint64(len(q.slots))]
	if slot.valid && sameWorld(&slot.world, &s.World) {
		if sys.Env != nil {
			q.envHits++
		}
		return slot, slot.env
	}
	env := sys.envOf(*s)
	if cap(env) > 16 {
		return nil, env
	}
	clear(slot.effects)
	slot.world, slot.valid, slot.env = s.World, true, env
	return slot, env
}

func (x *expansion[W]) outcomes(sys *System[W], k int, r *running, cmd Out) []Outcome[W] {
	w := x.local
	if w.effects == nil {
		w.effects = make([]localEffect[W], len(sys.Members))
	}
	entry := &w.effects[k]
	if entry.run == r {
		x.effectHits++
		return entry.outs
	}
	outs := sys.Members[k].effect(w.world, r.Run, cmd)
	if cap(outs) <= len(entry.answers) {
		*entry = localEffect[W]{run: r, outs: outs}
	}
	return outs
}

// An outcome's fact is fixed by the effect. Ask for the next run only
// when that outcome is actually enabled. A panicking call must
// never supply another state's result. An oversized outcome list bypasses
// the cache and leaves the previous run in the slot.
func (x *expansion[W]) answer(m *Member[W], k int, r *running, i int, fact In) any {
	entry := &x.local.effects[k]
	if entry.run != r {
		run, _ := m.step(r.Run, fact)
		return run
	}
	if run := entry.answers[i]; run != nil {
		x.answerHits++
		return run
	}
	run, _ := m.step(r.Run, fact)
	entry.answers[i] = run
	return run
}

// The source-state mutation check cannot see a fresh slice allocated by
// Env or Effect and then modified in place by Carried or a host's end.
// Under -race also check that the step leaves this result world intact.
func checkLocalWorld[W any](world *W) func() {
	before := appendOf(nil, world)
	return func() {
		if string(before) != string(appendOf(nil, world)) {
			panic("a step writes the world returned by Env or Effect")
		}
	}
}
