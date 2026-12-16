package kvasir

import (
	"bytes"
	"cmp"
	"fmt"
	"hash/maphash"
	"slices"
	"strings"
	"sync"
)

// The check of the events a stage ignores harmlessly (Stage.Harmless): they change its world, so the stage goes on from
// worlds its exploration never reached, and what holds there must be shown. For a world w of the stage let its images be
// the worlds the ignored events make of it: w, what Carried does with one, and each world a run of one goes through,
// any number of them, in any order, each at any point of its run. Checked:
//   - each image is w changed harmlessly (Harmless), the invariants hold in it and, where w is at rest, the conditions
//     at rest; no run of them publishes, waits, goes round, or may fail often enough to send its event to dead;
//   - a crash that cuts a run of them changes nothing: its member's host does nothing at the end of a run (no JoinEnd). A
//     crash cuts every run in one step, so one of theirs between two of the stage's own, in a world no state has;
//   - the runs an ignored event may be in are the same from every world (they read nothing of it), so a run begun in one
//     world is one of those checked in every other;
//   - in each state, with an image in its world's place, the same steps are possible, each leads to the same queues and
//     runs and publishes the same, and to an image of the world it leads to from w.
//
// So a state of the whole is, at every step, a state of the stage with an image in its world's place and ignored events
// in its queues or under way: every condition of the stage holds in it, and where the stage comes to rest so does it.
// Only the last stage may have Harmless: what another shows the stages after it could tell an image from its world.
type harm[W any] struct {
	sys      *System[W]
	ignores  []Msg
	harmless func(before, after W) bool
	crashes  int // how many may cut a run of theirs
	seeds    [2]maphash.Seed
	enc      *sysEncoder[W]

	mu     sync.Mutex
	images map[fingerprint][]W
	runs   string // the runs an ignored event may be in, their bytes; "" until the first world
	first  bool
}

func newHarm[W any](st *Stage[W]) *harm[W] {
	crashes := max(1, cmp.Or(st.Sys.Crashes, 1), st.IgnoredCrashes) // a stage after the first: those the stages before bring
	if planted == plantedNoCrashIgnored {
		crashes = 0
	}
	return &harm[W]{sys: st.Sys, ignores: st.Ignores, harmless: st.Harmless, crashes: crashes, images: map[fingerprint][]W{}, first: true,
		seeds: [2]maphash.Seed{maphash.MakeSeed(), maphash.MakeSeed()}, enc: newSysEncoder[W]()}
}

func (h *harm[W]) print(w W) fingerprint {
	b := appendOf(nil, &w)
	return fingerprint{maphash.Bytes(h.seeds[0], b), maphash.Bytes(h.seeds[1], b) | 1}
}

// of is w's images, w first.
func (h *harm[W]) of(w W) ([]W, error) {
	fp := h.print(w)
	h.mu.Lock()
	ws, ok := h.images[fp]
	h.mu.Unlock()
	if ok {
		return ws, nil
	}
	ws, runs, err := h.make(w)
	if err != nil {
		return nil, err
	}
	h.mu.Lock()
	defer h.mu.Unlock()
	if h.first {
		h.runs, h.first = runs, false
	} else if h.runs != runs {
		return nil, fmt.Errorf("the runs of an ignored event depend on the world")
	}
	h.images[fp] = ws
	return ws, nil
}

// arun is a run of an ignored event, under way.
type arun struct {
	mb  int // its member
	msg Msg
	run any
	key string
	to  []string // the runs its answers lead to
}

func (h *harm[W]) make(w W) ([]W, string, error) {
	sys := h.sys
	for _, m := range h.ignores {
		if slices.Contains(sys.Copies, m.Type) {
			return nil, "", fmt.Errorf("the copies of %s are numbered here (Copies)", m.Type)
		}
	}
	for i := range sys.Members {
		b := &sys.Members[i]
		if slices.Contains(sys.OnePlace, b.qname()) && slices.ContainsFunc(h.ignores, func(m Msg) bool { return Taken(b.takes, m) != "" }) {
			return nil, "", fmt.Errorf("%s has one place (OnePlace), and an ignored event given back would hold it", b.name)
		}
	}
	ws, seen := []W{w}, map[fingerprint]bool{h.print(w): true}
	var runs []*arun
	byKey := map[string]*arun{}
	failed := false
	add := func(u W, m Msg) error {
		fp := h.print(u)
		if seen[fp] {
			return nil
		}
		if !h.harmless(w, u) {
			return fmt.Errorf("%s %s changes the world", m.Type, m.ID)
		}
		if len(ws) > 4096 {
			return fmt.Errorf("%s %s: more than 4,096 worlds made of one", m.Type, m.ID)
		}
		seen[fp], ws = true, append(ws, u)
		return nil
	}
	// in is a run in the world u, just begun or answered (from, or nil)
	in := func(mb int, m Msg, run any, u W, from *arun) error {
		b := &sys.Members[mb]
		ended, fail, waited := b.ended(run)
		if ended {
			if waited {
				return fmt.Errorf("a run of %s %s waits", m.Type, m.ID)
			}
			failed = failed || fail
			if b.end != nil {
				return add(b.end(u, run, Ended{Failed: fail}), m)
			}
			return nil
		}
		r := &arun{mb: mb, msg: m, run: run}
		r.key = fmt.Sprintf("%s %s %s ", b.name, m.Type, m.ID) + string(appendState(nil, run))
		if from != nil && !slices.Contains(from.to, r.key) {
			from.to = append(from.to, r.key)
		}
		if byKey[r.key] == nil {
			if len(runs) > 4096 {
				return fmt.Errorf("a run of %s %s doesn't end", m.Type, m.ID)
			}
			byKey[r.key], runs = r, append(runs, r)
		}
		if b.end != nil && h.crashes > 0 {
			return fmt.Errorf("a crash may cut a run of %s %s, and %s's host does something then (JoinEnd)", m.Type, m.ID, b.name)
		}
		return nil
	}
	for nw, nr := 0, 0; nw != len(ws) || nr != len(runs); { // until nothing is new: every event and every run in every world
		nw, nr = len(ws), len(runs)
		for i := 0; i < nw; i++ {
			u := ws[i]
			for _, m := range h.ignores {
				if sys.Carried != nil {
					if err := add(sys.Carried(u, m), m); err != nil {
						return nil, "", err
					}
				}
				for k := range sys.Members {
					if Taken(sys.Members[k].takes, m) == "" {
						continue
					}
					if err := in(k, m, sys.Members[k].start(u, m), u, nil); err != nil {
						return nil, "", err
					}
				}
			}
			for _, r := range runs[:nr] {
				b := &sys.Members[r.mb]
				cmd := b.queue(r.run)[0]
				if t, ok := PublishType(cmd); ok {
					return nil, "", fmt.Errorf("a run of %s %s publishes %s", r.msg.Type, r.msg.ID, t)
				}
				outs := b.effect(u, r.run, cmd)
				only := !slices.ContainsFunc(outs, func(o Outcome[W]) bool { return !sys.fault(o.Fact) })
				for _, o := range outs {
					if sys.fault(o.Fact) && sys.Reliable && !only {
						continue
					}
					if err := add(o.World, r.msg); err != nil {
						return nil, "", err
					}
					n, _ := b.step(r.run, o.Fact)
					if err := in(r.mb, r.msg, n, o.World, r); err != nil {
						return nil, "", err
					}
				}
			}
		}
	}
	if len(runs) > 0 {
		if cmp.Or(sys.Crashes, 1) > 0 && !sys.IdleCrash {
			return nil, "", fmt.Errorf("a crash may cut an ignored event's run with nothing of the stage running: IdleCrash is off")
		}
		if failed && !sys.Reliable && !sys.counts() {
			return nil, "", fmt.Errorf("a run of an ignored event may fail any number of times, and go to dead")
		}
		fails := h.crashes
		if failed {
			fails += cmp.Or(sys.Faults, 1)
		}
		if fails >= sys.maxDeliver() {
			return nil, "", fmt.Errorf("an ignored event may fail %d times, crashes included, and go to dead", fails)
		}
	}
	// no run goes round: every answer brings it nearer its end
	state := map[string]int{}
	var visit func(k string) bool
	visit = func(k string) bool {
		switch state[k] {
		case 1:
			return false
		case 2:
			return true
		}
		state[k] = 1
		for _, n := range byKey[k].to {
			if !visit(n) {
				return false
			}
		}
		state[k] = 2
		return true
	}
	keys := make([]string, 0, len(runs))
	for _, r := range runs {
		if !visit(r.key) {
			return nil, "", fmt.Errorf("a run of %s %s may go round", r.msg.Type, r.msg.ID)
		}
		keys = append(keys, r.key)
	}
	slices.Sort(keys)
	return ws, strings.Join(keys, "\n"), nil
}

// check is the whole check of the state s.
func (h *harm[W]) check(s SysState[W]) error {
	sys := h.sys
	ws, err := h.of(s.World)
	if err != nil || len(ws) == 1 {
		return err
	}
	env := sys.envOf(s)
	evs := sys.eventsIn(s, env)
	type next struct {
		rest []byte // the state after the step but for its world, and what it published
		ws   []W
	}
	var keys []string
	rest := func(n SysState[W], out []sent[W]) []byte {
		var zero W
		n.World, n.sent = zero, nil
		b := h.enc.append(nil, &n, &keys)
		for i := range out {
			b = appendOf(b, &out[i].msg)
		}
		return b
	}
	var as []next
	for _, e := range evs {
		var out []sent[W]
		t := s
		t.sent = &out
		n := sys.moveIn(t, e, env)
		nws, err := h.of(n.World)
		if err != nil {
			return err
		}
		as = append(as, next{rest: rest(n, out), ws: nws})
	}
	for _, u := range ws[1:] {
		for _, inv := range sys.Invariants {
			if err := inv.Check(u); err != nil {
				return fmt.Errorf("after an ignored event: %s: %w", inv.Name, err)
			}
		}
		t := s
		t.World = u
		uenv := sys.envOf(t)
		if t.Settled() && len(uenv) == 0 {
			for _, c := range sys.Settled {
				if err := c.Check(u); err != nil {
					return fmt.Errorf("after an ignored event: settled: %s: %w", c.Name, err)
				}
			}
		}
		uevs := sys.eventsIn(t, uenv)
		if !slices.Equal(uevs, evs) {
			return fmt.Errorf("after an ignored event other steps are possible: %v, not %v", uevs, evs)
		}
		for i, e := range evs {
			var out []sent[W]
			t.sent = &out
			n := sys.moveIn(t, e, uenv)
			if !bytes.Equal(rest(n, out), as[i].rest) {
				return fmt.Errorf("after an ignored event the step %s does otherwise", e.EventName())
			}
			fp := h.print(n.World)
			if !slices.ContainsFunc(as[i].ws, func(v W) bool { return h.print(v) == fp }) {
				return fmt.Errorf("after an ignored event the step %s leads to a world no ignored event makes", e.EventName())
			}
		}
	}
	return nil
}
