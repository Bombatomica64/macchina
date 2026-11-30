package kvasir

import (
	"cmp"
	"fmt"
	"hash/maphash"
	"runtime"
	"runtime/metrics"
	"sync"
	"time"
)

// The ignoring pass of a composition (GUIDE.md, "Stages"): a stage checked again with the events the stages after it
// published, which it must ignore, known only once they ran. Exploring the stage again would give the same graph:
// Ignores only adds a check on each state's world (Stage.Ignores, stage.visit), it changes no step, no state, no
// label. So what the first exploration keeps is the tree it reached its states by (each state's parent and the index
// of the step from it, the nodes it keeps anyway for its counterexamples, about 12 bytes a state), and the pass steps
// along it again from the initial worlds: one step a state, not the exploration's every edge, no fingerprint, no
// interface, no backward pass. Each state is the one the exploration first reached (the models' steps are pure, as
// the counterexamples' paths already rely on), so every state the exploration checked, the pass checks. The checks
// read only the state's world, and many states share one (their queues and runs apart): each world is checked once,
// by its fingerprint (128 bits, as the explorer's states: 20 bytes a world while the pass runs).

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
	var roots []uint32
	for i := range uint32(n) {
		if p := nodes.at(i).parent; p != i {
			off[p+1]++
		} else {
			roots = append(roots, i)
		}
	}
	for i := 1; i <= n; i++ {
		off[i] += off[i-1]
	}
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
	for i := range uint32(n) {
		if p := nodes.at(i).parent; p != i {
			kids[fill[p]] = i
			fill[p]++
		}
	}
	release(e.sp, fill)
	fill = nil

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
	var peak uint64
	heap := func() { // under smu
		metrics.Read(live)
		peak = max(peak, live[0].Value.Uint64())
	}

	var (
		smu    sync.Mutex
		cond   = sync.NewCond(&smu)
		stack  []wframe[W]
		active int
		done   int
	)
	for _, r := range roots {
		stack = append(stack, wframe[W]{s: packedState[W]{s: SysState[W]{World: sys.Initial[nodes.at(r).root]}}, id: r})
	}
	// the worlds checked: the checks read only the world, and many states share one (their queues, their runs apart)
	var worlds [seenShards]seenShard
	s1, s2 := maphash.MakeSeed(), maphash.MakeSeed()
	var wg sync.WaitGroup
	for range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var fresh []wframe[W]
			var qb queueBytes
			sc := new(scratch[W])
			for {
				smu.Lock()
				for len(stack) == 0 && active > 0 {
					cond.Wait()
				}
				if len(stack) == 0 {
					smu.Unlock()
					cond.Broadcast()
					return
				}
				f := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				active++
				smu.Unlock()

				fs := f.s.unpack()
				sc.wb = sc.worldBytes(sc.wb, fs.World)
				fp := fingerprint{maphash.Bytes(s1, sc.wb), maphash.Bytes(s2, sc.wb) | 1}
				if _, isNew := worlds[fp[0]%seenShards].lookup(fp, func() uint32 { return 0 }); isNew {
					for _, m := range ignores {
						if err := sys.ignores(fs.World, sc, m, e.stage.Harmless); err != nil {
							report("ignores "+m.Type+" "+m.ID, err.Error(), f.id)
						}
					}
				}
				fresh = fresh[:0]
				if ks := kids[off[f.id]:off[f.id+1]]; len(ks) > 0 {
					env := sys.envOf(fs)
					evs := sys.eventsIn(fs, env)
					for _, k := range ks {
						if planted == plantedReplayLeaves && off[k] == off[k+1] {
							continue
						}
						fresh = append(fresh, wframe[W]{s: pack(sys.moveIn(fs, evs[nodes.at(k).via], env), &qb), id: k})
					}
				}

				smu.Lock()
				stack = append(stack, fresh...)
				active--
				if done++; done%1_000_000 == 0 {
					heap()
					if o.Progress != nil {
						o.Progress(WholeReport{States: done, Elapsed: time.Since(start), PeakHeap: peak})
					}
				}
				smu.Unlock()
				cond.Broadcast()
			}
		}()
	}
	wg.Wait()

	rep := e.rep
	smu.Lock()
	heap()
	rep.PeakHeap = peak
	smu.Unlock()
	rep.Elapsed = time.Since(start)
	return verdict(sys, rep, violations)
}

// checkedWorlds are the worlds whose ignored events a stage's exploration checked, by fingerprint (a state's check
// reads only its world, stage.visit), in shards as the explorer's seen states (seenShard), with its memory bounded: a
// shard full forgets what it had and starts again, and a world forgotten is only checked again, to the same verdict
// (the models' steps are pure). At most checkedMax fingerprints, 16 bytes each, in all.
type checkedWorlds struct {
	shards [seenShards]checkedShard
}

const checkedMax = 1 << 22 // 64 MB

type checkedShard struct {
	mu   sync.Mutex
	fps  []fingerprint
	used int
	_    [24]byte // apart from the next shard's lock
}

// add says f is new, adding it.
func (c *checkedWorlds) add(f fingerprint) bool {
	sh := &c.shards[f[0]%seenShards]
	sh.mu.Lock()
	defer sh.mu.Unlock()
	if 4*(sh.used+1) > 3*len(sh.fps) {
		n := max(2*len(sh.fps), 64)
		if n > checkedMax/seenShards { // full: forget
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
