package kvasir

import (
	"cmp"
	"fmt"
	"hash/maphash"
	"runtime"
	"runtime/metrics"
	"slices"
	"sync"
	"sync/atomic"
	"time"
)

// The ignoring pass of a composition (GUIDE.md, "Stages"): a stage checked again with the events the stages after it
// published, which it must ignore, known only once they ran. Exploring the stage again would give the same graph:
// Ignores only adds a check on each state's world (Stage.Ignores, stage.visit), it changes no step, no state, no
// label. So what the first exploration keeps is the tree it reached its states by (each state's parent and the index
// of the step from it, the nodes it keeps anyway for its counterexamples, about 12 bytes a state), and the pass steps
// along it again from the initial worlds: no fingerprint of a state, no interface, no backward pass. Each state is the
// one the exploration first reached (the models' steps are pure, as the counterexamples' paths already rely on). The
// checks read only the state's world, and many states share one (their queues and runs apart: a hundred states a world in
// a stage of many consumers): the exploration marks the first state of each world it meets (a bit of its node), and the pass makes
// again those states and the ones on their way, no other. With Harmless the check reads the whole state: every one is
// made again.

// Explored is a stage's exploration kept for its ignoring pass (CheckStageKept).
type Explored[W any] struct {
	stage      Stage[W]
	nodes      *wnodes
	sp         *spill      // where the nodes are, spilled (Whole.Dir), and the pass's arrays by node
	rep        WholeReport // without its violations
	violations []violation // its own, not its Ignores'
}

// CheckIgnores is the stage's exploration again with ignores in place of its Ignores, without exploring: what
// CheckStageTo of the stage with them would report (the same states, edges, states at rest, completeness, conditions
// broken, known bugs), but its interfaces and its time and heap, the pass's own.
func (e *Explored[W]) CheckIgnores(o Whole, ignores []Msg) (WholeReport, error) {
	start := time.Now()
	sys := e.stage.Sys
	nodes := e.nodes
	n := e.rep.States
	workers := cmp.Or(o.Workers, runtime.GOMAXPROCS(0))

	// each node's children, by its parent: off[p]..off[p+1] in kids
	off, err := spillArray[uint32](e.sp, n+1)
	if err != nil {
		return WholeReport{}, err
	}
	defer release(e.sp, off)
	var h *harm[W]
	if e.stage.Harmless != nil {
		st := e.stage
		st.Ignores = ignores
		h = newHarm(&st)
	}
	// The states to make again: one of each world and those on its way from an initial one. The others' worlds are among
	// them, and an ignored event's check reads nothing else. With Harmless it reads the whole state: every one.
	// Each worker climbs from the marked states of its own range, up to a state there already: its way is there, or the
	// worker that put it is climbing it.
	need := make([]uint64, n/64+1)
	if h == nil {
		parallelRange(n, workers, func(lo, hi int) {
			for i := uint32(lo); i < uint32(hi); i++ {
				if nodes.at(i).depthS&(wnodeWorld|wnodeInside) == 0 {
					continue
				}
				for v := i; atomic.OrUint64(&need[v/64], 1<<(v%64))>>(v%64)&1 == 0; v = nodes.at(v).parent {
				}
			}
		})
	}
	needed := func(i uint32) bool { return h != nil || need[i/64]>>(i%64)&1 == 1 }
	// by chunks of nodes at once: a parent's count and its next place taken atomically (its children may be in
	// several chunks), then each parent's children sorted, so they are in the order of their ids as one pass makes them
	parallelRange(n, workers, func(lo, hi int) {
		for i := uint32(lo); i < uint32(hi); i++ {
			if p := nodes.at(i).parent; p != i && needed(i) {
				atomic.AddUint32(&off[p+1], 1)
			}
		}
	})
	prefixSums(off, workers)
	kids, err := spillArray[uint32](e.sp, int(off[n]))
	if err != nil {
		return WholeReport{}, err
	}
	defer release(e.sp, kids)
	fill, err := spillArray[uint32](e.sp, n)
	if err != nil {
		return WholeReport{}, err
	}
	copy(fill, off[:n])
	parallelRange(n, workers, func(lo, hi int) {
		for i := uint32(lo); i < uint32(hi); i++ {
			if p := nodes.at(i).parent; p != i && needed(i) {
				kids[atomic.AddUint32(&fill[p], 1)-1] = i
			}
		}
	})
	release(e.sp, fill)
	fill = nil
	parallelRange(n, workers, func(lo, hi int) {
		for p := lo; p < hi; p++ {
			if ks := kids[off[p]:off[p+1]]; len(ks) > 1 {
				slices.Sort(ks)
			}
		}
	})
	// the initial worlds' nodes are the first ones, numbered before the workers start (explore)
	var roots []uint32
	for i := range uint32(min(n, len(sys.Initial))) {
		if nodes.at(i).parent == i {
			roots = append(roots, i)
		}
	}

	var (
		vmu        sync.Mutex
		violations = append([]violation(nil), e.violations...)
		found      = map[string]bool{}
	)
	for _, v := range violations {
		found[v.name] = true
	}
	report := func(name, why string, id uint32) {
		vmu.Lock()
		defer vmu.Unlock()
		if found[name] {
			return
		}
		found[name] = true
		violations = append(violations, violation{name, fmt.Sprintf("%s: %s: %s\n%s", sys.Name, name, why,
			wholePath(sys, nodes, id)), true})
	}
	live := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
	var (
		pmu  sync.Mutex // peak, and the progress
		peak uint64
	)
	heap := func() { // under pmu
		metrics.Read(live)
		peak = max(peak, live[0].Value.Uint64())
	}

	// Each worker walks a subtree depth-first on a stack of its own, and gives the shallowest half of it to the shared
	// stack when another worker waits for one: a step a state is little work, and a state taken from and its children
	// put on a stack under one lock had the workers waiting on it (9 of 16 cores busy on a stage of 450 million states).
	var (
		smu     sync.Mutex
		cond    = sync.NewCond(&smu)
		stack   []wframe[W] // shared
		active  int         // the workers walking a subtree
		waiting atomic.Int32
		done    atomic.Int64
	)
	for _, r := range roots {
		t := new(workState[W])
		t.s.World = sys.Initial[nodes.at(r).root]
		stack = append(stack, wframe[W]{t: t, id: r})
	}
	// the worlds checked: the checks read only the world, and many states share one (their queues, their runs apart)
	// (alike: those inside a run that may be remembered, asked with their place blank too)
	worlds, alike := newSeenTable(0), newSeenTable(0)
	s1, s2 := maphash.MakeSeed(), maphash.MakeSeed()
	remembered := newRuns(sys)
	var wg sync.WaitGroup
	for range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var at uint32  // the state being made again
			defer func() { // a run remembered wrong, or taken with its place blank: a verdict, as the exploration's
				if r := recover(); r != nil {
					report("a state the model can't step from", fmt.Sprintf("panic: %v", r), at)
					smu.Lock()
					active--
					smu.Unlock()
					cond.Broadcast()
				}
			}()
			var local []wframe[W]
			var qb queueBytes
			sc := new(scratch[W])
			var free workStates[W]
			var x expansion[W]
			enc := &deltaEncoder[W]{e: newSysEncoder[W]()}
			fu := newFuser(sys, &free, enc)
			for {
				smu.Lock()
				for len(stack) == 0 && active > 0 {
					waiting.Add(1)
					cond.Wait()
					waiting.Add(-1)
				}
				if len(stack) == 0 {
					smu.Unlock()
					cond.Broadcast()
					return
				}
				local = append(local[:0], stack[len(stack)-1])
				stack[len(stack)-1] = wframe[W]{}
				stack = stack[:len(stack)-1]
				active++
				smu.Unlock()

				for len(local) > 0 {
					f := local[len(local)-1]
					local[len(local)-1] = wframe[W]{}
					local = local[:len(local)-1]
					at = f.id
					fs := f.state()
					marks := nodes.at(f.id).depthS
					checkWorld := func(mw *W, inside bool) {
						sc.wb = enc.appendWorld(sc.wb[:0], mw)
						fp := fingerprint{maphash.Bytes(s1, sc.wb), maphash.Bytes(s2, sc.wb) | 1}
						_, isNew, _ := worlds.lookup(fp, func() uint32 { return 0 })
						both := false
						if inside && sys.Fused.Class != nil {
							_, both, _ = alike.lookup(fp, func() uint32 { return 0 })
						}
						if isNew || both {
							said := sys.heard(mw, sc, ignores)
							for i, err := range said {
								if err != nil {
									report("ignores "+ignores[i].Type+" "+ignores[i].ID, err.Error(), f.id)
								}
							}
							if both {
								ignoredAlike(sys, mw, sc, enc, ignores, said)
							}
						}
					}
					if h != nil {
						if err := h.check(*fs); err != nil {
							report("ignores harmlessly", err.Error(), f.id)
						}
					} else if marks&wnodeWorld != 0 {
						checkWorld(&fs.World, false)
					}
					ks := kids[off[f.id]:off[f.id+1]]
					if sys.Fused != nil && (len(ks) > 0 || marks&wnodeInside != 0) {
						enc.begin(fs)
						// the runs remembered don't say the worlds inside them: where those are asked, each run is taken
						mid := func(mw *W) { checkWorld(mw, true) }
						fu.runs = nil
						if marks&wnodeInside == 0 {
							mid, fu.runs = nil, remembered
						}
						if len(ks) == 0 { // the worlds inside its runs alone
							fu.worlds(fs, sys.envOf(*fs), mid)
						} else {
							steps, _ := fu.steps(fs, sys.envOf(*fs), mid)
							for _, k := range ks {
								t := steps[nodes.at(k).via].t
								t.held = true
								local = append(local, frameOf(t, k, &qb))
							}
						}
						fu.release()
						enc.from = nil
					} else if len(ks) > 0 {
						env := sys.envOf(*fs)
						evs := sys.expand(fs, env, &x)
						for _, k := range ks {
							if planted == plantedReplayLeaves && off[k] == off[k+1] {
								continue
							}
							t := free.take()
							sys.moveTo(t, fs, evs[nodes.at(k).via], env, &x, nil)
							local = append(local, frameOf(t, k, &qb))
						}
					}
					free.give(f.t)
					if d := done.Add(1); d%1_000_000 == 0 {
						pmu.Lock()
						heap()
						if o.Progress != nil {
							o.Progress(WholeReport{States: int(d), Elapsed: time.Since(start), PeakHeap: peak})
						}
						pmu.Unlock()
					}
					if len(local) > 1 && waiting.Load() > 0 {
						h := len(local) / 2
						smu.Lock()
						stack = append(stack, local[:h]...)
						smu.Unlock()
						cond.Broadcast()
						rest := copy(local, local[h:])
						clear(local[rest:])
						local = local[:rest]
					}
				}

				smu.Lock()
				active--
				last := active == 0
				smu.Unlock()
				if last {
					cond.Broadcast()
				}
			}
		}()
	}
	wg.Wait()

	rep := e.rep
	pmu.Lock()
	heap()
	rep.PeakHeap = peak
	pmu.Unlock()
	rep.Elapsed = time.Since(start)
	return verdict(sys, rep, violations)
}

// checkedWorlds are the worlds whose ignored events a stage's exploration checked, by fingerprint (a state's check
// reads only its world, stage.visit), in shards as the explorer's seen states (seenTable) but each with a lock, with its memory bounded: a
// shard full forgets what it had and starts again, and a world forgotten is only checked again, to the same verdict
// (the models' steps are pure). At most checkedMax fingerprints, 16 bytes each, in all.
type checkedWorlds struct {
	shards [checkedShards]checkedShard
}

const (
	checkedMax    = 1 << 22 // 64 MB
	checkedShards = 256
)

type checkedShard struct {
	mu   sync.Mutex
	fps  []fingerprint
	used int
	_    [24]byte // apart from the next shard's lock
}

// add says f is new, adding it.
func (c *checkedWorlds) add(f fingerprint) bool {
	sh := &c.shards[f[0]%checkedShards]
	sh.mu.Lock()
	defer sh.mu.Unlock()
	if 4*(sh.used+1) > 3*len(sh.fps) {
		n := max(2*len(sh.fps), 64)
		if n > checkedMax/checkedShards { // full: forget
			n = len(sh.fps)
			clear(sh.fps)
			sh.used = 0
		} else {
			old := sh.fps
			sh.fps, sh.used = make([]fingerprint, n), 0
			for _, o := range old {
				if o != (fingerprint{}) {
					sh.insert(o)
				}
			}
		}
	}
	return sh.insert(f)
}

func (sh *checkedShard) insert(f fingerprint) bool {
	mask := uint64(len(sh.fps) - 1)
	for i := (f[0] >> 8) & mask; ; i = (i + 1) & mask {
		switch sh.fps[i] {
		case f:
			return false
		case fingerprint{}:
			sh.fps[i] = f
			sh.used++
			return true
		}
	}
}
