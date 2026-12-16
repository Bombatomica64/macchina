package kvasir

import (
	"cmp"
	"fmt"
	"slices"
)

// Partial-order reduction (docs/por.md), opt-in: Whole.Reduce with System.Footprints. In a state where some running
// member's next answers are independent of every step any other member, the outside or the bus can take before them,
// and invisible to every check made on a state, the explorer expands only that member's answers (a persistent set),
// unless one of them leads to a state already seen (the cycle proviso), when it expands every step. Every state at rest
// is still reached, and every other state is reached up to answers that change nothing a check reads: the same
// conditions broken, the same "comes to rest", the same interfaces (their language; not their weights, which count
// states). Its soundness rests on the footprints the model declares: kvasir can't read them off opaque worlds.

// Footprint is the parts of the world a step reads and writes, by names the model chooses (a field, a row): a step
// whose outcome depends only on the parts it reads, and whose world differs from the one before only in the parts it
// writes.
type Footprint struct {
	Reads, Writes []string
}

// Footprints declares, for Whole.Reduce, what each step of a System reads and writes, and what the checks read.
// A wrong declaration makes the reduction unsound (it may miss a violation): it is the model's word, not checked but
// for the crash below.
type Footprints[W any] struct {
	// Members are each member's: its load, its effects' outcomes and its host's end, by its name. A member without one
	// is never reduced, and stops every other's reduction.
	Members map[string]Footprint
	// Env is the outside's (Env and its events' worlds), Carried the bus's record of a publish (System.Carried).
	Env, Carried Footprint
	// Checks are the parts read by the checks made on every state, not only at rest: the invariants, a stage's Shows
	// and Signals (a step that writes none of what Signals reads must signal nothing), the events it ignores
	// (Stage.Ignores, and those of every ignoring pass its Explored is kept for: their members' reads and writes, and
	// Carried's). Settled, Obs and Weight need not be: the states at rest are all
	// reached, and Weight counts states.
	Checks []string
	// EnvCrash says whether an event of the outside may still crash (EnvEvent.Crash), from w on (nil: never). A crash
	// cuts every run short, so no run is reduced while one may come; an outside's crash where EnvCrash says none
	// stops the exploration as a broken condition.
	EnvCrash func(w W) bool
}

// footprint is a Footprint as bitsets over the declared parts.
type footprint struct{ r, w uint64 }

// independent says two footprints commute: neither writes what the other reads or writes.
func (a footprint) independent(b footprint) bool { return a.w&(b.r|b.w) == 0 && b.w&a.r == 0 }

func (a footprint) or(b footprint) footprint { return footprint{a.r | b.r, a.w | b.w} }

// reducer is what the explorer reads of the footprints: for each member, whether its answers may be expanded alone,
// with what they publish carried (loud) or with nothing published (quiet).
type reducer[W any] struct {
	quiet, loud map[string]bool
	envCrash    func(W) bool
}

// newReducer is the reducer of sys's footprints (nil without them: nothing reduced).
func newReducer[W any](sys *System[W]) (*reducer[W], error) {
	fp := sys.Footprints
	if fp == nil {
		return nil, nil
	}
	bit := map[string]uint64{}
	mask := func(parts []string) (uint64, error) {
		var m uint64
		for _, p := range parts {
			b, ok := bit[p]
			if !ok {
				if len(bit) == 64 {
					return 0, fmt.Errorf("kvasir: %s: more than 64 parts in Footprints", sys.Name)
				}
				b = 1 << len(bit)
				bit[p] = b
			}
			m |= b
		}
		return m, nil
	}
	of := func(f Footprint) (footprint, error) {
		r, err := mask(f.Reads)
		if err != nil {
			return footprint{}, err
		}
		w, err := mask(f.Writes)
		return footprint{r, w}, err
	}
	env, err := of(fp.Env)
	if err != nil {
		return nil, err
	}
	carried, err := of(fp.Carried)
	if err != nil {
		return nil, err
	}
	checks, err := mask(fp.Checks)
	if err != nil {
		return nil, err
	}
	if sys.Carried == nil {
		carried = footprint{}
	}
	if sys.Env == nil {
		env = footprint{}
	}
	members := map[string]footprint{}
	for name, f := range fp.Members {
		if members[name], err = of(f); err != nil {
			return nil, err
		}
	}
	rd := &reducer[W]{quiet: map[string]bool{}, loud: map[string]bool{}, envCrash: fp.EnvCrash}
	for _, m := range sys.Members {
		fm, ok := members[m.name]
		if !ok || planted == plantedPORNoFootprints {
			rd.quiet[m.name] = ok || planted == plantedPORNoFootprints
			rd.loud[m.name] = rd.quiet[m.name]
			continue
		}
		// what may come before its answers: any other member's step (which may publish: Carried), the outside's
		// (which publishes too)
		others := []footprint{env.or(carried)}
		known := true
		for _, n := range sys.Members {
			if n.name == m.name {
				continue
			}
			fn, ok := members[n.name]
			known = known && ok
			others = append(others, fn.or(carried))
		}
		indep := func(f footprint) bool {
			return known && f.w&checks == 0 && !slices.ContainsFunc(others, func(o footprint) bool { return !f.independent(o) })
		}
		rd.quiet[m.name] = indep(fm)
		// its answers publishing too: Carried twice in either order, which commutes only when it writes nothing. And
		// nothing that may come before them writes what the checks read: whether a publish is shown (Shows) may depend
		// on the world just before it, so one internal here could be a label after another's step, and the interface
		// would lose that word (TestTheReductionReadsWhatALabelReads)
		rd.loud[m.name] = carried.w == 0 && indep(fm.or(carried)) && (planted == plantedPORLabelUnread ||
			!slices.ContainsFunc(others, func(o footprint) bool { return o.w&checks != 0 }))
	}
	return rd, nil
}

// candidates are the members whose answers may be expanded alone in s, if those answers turn out invisible (the
// explorer checks what they publish and their labels): none where a crash may still come, from the bus or from the
// outside (env, its events in s), or while a failure counted may still come (another member's would change which of
// this one's outcomes are allowed).
func (rd *reducer[W]) candidates(sys *System[W], s SysState[W], env []EnvEvent[W]) ([]string, error) {
	if rd == nil || len(s.Running) == 0 {
		return nil, nil
	}
	if s.Crashes < cmp.Or(sys.Crashes, 1) {
		return nil, nil
	}
	if sys.counts() && !sys.Reliable && s.Faults < cmp.Or(sys.Faults, 1) {
		return nil, nil
	}
	may := rd.envCrash != nil && rd.envCrash(s.World)
	if !may && slices.ContainsFunc(env, func(e EnvEvent[W]) bool { return e.Crash }) {
		return nil, fmt.Errorf("an outside's event crashes where Footprints.EnvCrash says none may")
	}
	if may {
		return nil, nil
	}
	var out []string
	for _, m := range sys.Members {
		if s.Running[m.name] != nil && rd.quiet[m.name] {
			out = append(out, m.name)
		}
	}
	return out, nil
}
