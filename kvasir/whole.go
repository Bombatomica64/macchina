package kvasir

import (
	"cmp"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"hash/maphash"
	"maps"
	"runtime"
	"runtime/debug"
	"runtime/metrics"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

// Whole explores a System too large for Check (a whole system of components at once, GUIDE.md): it keeps a fingerprint of
// each state, not the state, and walks depth-first, so memory is about a hundred bytes a state, not the state's few
// kilobytes; Workers expand states at once (the models' loads and effects are pure). Checked: the invariants in every
// state, Settled in every state with nothing queued nor running, and that every state can still come to rest (a state
// with nothing queued nor running is reachable from it): with the bus fair and every outcome of a command taken in
// time (the outside works, eventually), a run of the cycle that never comes to rest is one stuck in a part of the
// graph from which rest can't be reached, which this finds. Known bugs as System.Bugs; a counterexample is rebuilt by
// stepping again from the initial world, so it is the code's own path (with several workers, not always the same one).
//
// A fingerprint is 128 bits of the state's bytes (fingerprint.go; two maphash seeds), of which the table of the states
// seen keeps 107 (seenTable): two states taken for one is a chance of at most n²/2¹⁰⁸, 7.7·10⁻¹⁸ at fifty million
// states, 1.2·10⁻¹⁴ at two billion (GUIDE.md, "Is the explorer right?").
type Whole struct {
	// MaxStates stops the exploration (the report says it is incomplete). Default 50,000,000.
	MaxStates int
	// MaxHeap stops it when the Go heap passes it, in bytes (0: no limit). The table of the states seen is sized to
	// it: its last growth is to fifteen sixteenths of MaxHeap, where it fills (seenTable), so the exploration stops
	// with the memory used, not at a growth that would pass it.
	MaxHeap uint64
	// Workers expand states at once. Default GOMAXPROCS.
	Workers int
	// Progress, if set, is called every million states.
	Progress func(WholeReport)
	// Dir, if set, is a directory where the exploration keeps on disk, in files mapped into memory (spill.go), what it
	// reads only after it or to rebuild a path: the edges, the nodes, a stage's weights, and the arrays of the passes
	// after it. The Go heap then holds little more than the fingerprints (14 to 22 bytes a state, 16 when it ends at MaxHeap, instead of a hundred
	// and more): a world several times larger fits the same memory, the disk taking about 70 bytes a state. On unix
	// only (mmap); elsewhere it is ignored. The files are removed as soon as they are open.
	Dir string

	// subsetMemory is what a stage's subset construction may mark its closures' nodes in (0: subsetMemory): the tests
	// make it small, so that a small stage takes the path of a large one (one closure at a time, on every worker).
	subsetMemory int
	// Reduce expands, in a state where it is sound, only one member's answers (partial-order reduction, por.go and
	// docs/por.md): fewer states and edges, the same conditions broken and interfaces, by the System's Footprints
	// (without them, nothing is reduced). Default off.
	Reduce bool
}

// WholeReport is what CheckWhole found.
type WholeReport struct {
	States, Edges, Settled int
	// Restarts counts discarded stage searches. DiscardedStates counts
	// their discovered nodes separately from the final graph. Elapsed
	// includes the discarded searches.
	Restarts, DiscardedStates int
	// Reduced are the states expanded with one member's answers alone (Whole.Reduce).
	Reduced int
	// CrashOnly means the stage merges delivery counts below the dead-letter threshold.
	CrashOnly bool
	// SpentRetries merges retry histories only after both budgets run out.
	SpentRetries bool
	retryKeep    [2]string
	// RunSteps are the steps inside fused runs (System.Fused), those of a run remembered (Fused.Class) counted at each
	// use as if it were taken.
	RunSteps int
	// Remembered are the fused runs made from one taken before (Fused.Class).
	Remembered int
	// EnvReused, EffectsReused and AnswersReused count calls avoided
	// when expanding states. They vary with traversal order and workers.
	EnvReused, EffectsReused, AnswersReused int

	MaxDepth int
	Complete bool
	Stopped  string // why it stopped early
	Elapsed  time.Duration
	PeakHeap uint64
	// Violations are the invariants, settled conditions and "comes to rest" broken, each with its path; Bugs those
	// of System.Bugs, found again.
	Violations, Bugs []string
	// Broken are the names of the conditions in Violations.
	Broken []string
	// Deepest is, when the exploration stopped early, the path to its deepest state: where a world too large to
	// finish keeps growing (a step that repeats with something new each time).
	Deepest string
}

type fingerprint [2]uint64

// writesBefore is the name of the violation of a model that isn't pure (deltaEncoder.unchanged).
const writesBefore = "a step writes the state it starts from"

// planted is a mistake put in the explorer on purpose, for the second checker's test to see ("": none).
var planted string

const (
	plantedCollisions  = "fingerprints of 12 bits"
	plantedQueueFails  = "a delivery skipped as a duplicate by its event, whatever its failures"
	plantedMinimize    = "the interface refined once"
	plantedNoClosure   = "the interface's subsets without their internal steps"
	plantedOwnBudget   = "a stage comes to rest by a failure another stage may have spent"
	plantedDeadIsInput = "a run's dead event is the input's whose crash killed it"
	// in the ignoring pass (ignoring.go)
	plantedNoCrashIgnored = "no crash cuts an ignored event's run"
	plantedReplayLeaves   = "the ignoring pass's states without the leaves of the exploration's tree"
	plantedReplayWorlds   = "a world taken for seen by the first quarter of its bytes"
	// in the stage games (game_stages.go)
	plantedNoStop          = "the stage before never stops"
	plantedOutsideCycles   = "the outside's cycles allowed under every fairness"
	plantedNoIgnoring      = "the pipeline without its ignoring pass"
	plantedOwnEventsExempt = "the ignoring pass exempting every event a stage publishes itself"
	// in the partial-order reduction (por.go)
	// in the fused runs (fused.go)
	plantedFusedCrash      = "a crash cuts a run at its first point alone"
	plantedFusedSame       = "an event that changes nothing at the run's start taken to commute with it"
	plantedFusedLoud       = "a run's label doesn't end its step"
	plantedFusedHarmless   = "harmless events with the states inside the runs unasked"
	plantedFusedNoStop     = "the outside first where a stage before may stop, without its stopping"
	plantedFusedEndTakes   = "a stage before's end taking away a step of the stage's own"
	plantedFusedNoClass    = "a run remembered for another place's, whatever the outside may do there"
	plantedFusedNoFails    = "a run remembered for the same event with other failures"
	plantedFusedNoCounts   = "a run remembered whatever the crashes and the failures so far"
	plantedFusedReadsQueue = "an event failed goes to dead at once where two others wait"
	plantedFusedNoForget   = "a run remembered that forgets no failure of the other events"
	plantedPORNoFootprints = "the reduction taking any running member's answers alone, its footprint unread"
	plantedPORLabelUnread  = "the reduction taking alone a publish whose label another step may still write"
	plantedPORNoProviso    = "the reduction without its cycle proviso"
)

// wnode is what is kept of a state: how it was first reached (its parent, the index of the step in its parent's
// events, its initial world), its depth, and whether it is at rest. Twelve bytes: the depth shares a word with the
// settled bit, so a path deeper than 65,535 steps is counted as it is (a 16-bit depth wrapped there: the report's
// MaxDepth stopped at 65,536 and the stuck state shown was not the shallowest).
type wnode struct {
	parent uint32 // itself for an initial state
	via    uint16 // < 1<<16: a state with more events halts the exploration
	root   uint16 // < 1<<16: more initial worlds are an error
	depthS uint32 // the depth, wnodeSettled, wnodeWorld and wnodeInside
}

// wnodeSettled is the bit of wnode.depthS that says the state is at rest, wnodeWorld the one that says no state before
// it had its world, in a stage (stage.visit), wnodeInside the one
// that says a world first met inside the fused runs from it is (System.Fused); the depth is the bits below them.
const (
	wnodeSettled = 1 << 31
	wnodeWorld   = 1 << 30
	wnodeInside  = 1 << 29
)

// depth is the node's distance from its initial world, in steps.
func (n *wnode) depth() int { return int(n.depthS &^ (wnodeSettled | wnodeWorld | wnodeInside)) }

// settled says whether the node's state is at rest.
func (n *wnode) settled() bool { return n.depthS&wnodeSettled != 0 }

const chunkBits = 16

// wnodes are the nodes by id, in chunks that never move, so workers add and read them at once.
type wnodes struct {
	chunks []atomic.Pointer[[1 << chunkBits]wnode]
	mu     sync.Mutex
	flat   []wnode // spilled: every node in one mapping (Whole.Dir), in place of the chunks
}

func (n *wnodes) at(id uint32) *wnode {
	if n.flat != nil {
		return &n.flat[id]
	}
	c := n.chunks[id>>chunkBits].Load()
	if c == nil {
		n.mu.Lock()
		if c = n.chunks[id>>chunkBits].Load(); c == nil {
			c = new([1 << chunkBits]wnode)
			n.chunks[id>>chunkBits].Store(c)
		}
		n.mu.Unlock()
	}
	return &c[id&(1<<chunkBits-1)]
}

// successor is a state a worker reached, its fingerprint and the event that reached it (its index among the state's).
type successor[W any] struct {
	t   *workState[W]
	f   fingerprint
	idx int
	// still: an answer that left every queue and run as they were but its own run's state, which it left running: the
	// only kind of step a cycle of answers alone is made of (Whole.Reduce's cycle proviso)
	still bool
}

// touchedSink takes the words seenTable.touch read, so the compiler keeps the reads.
var touchedSink atomic.Uint64

// forcedGC is how many states a world has before the exploration collects the garbage itself, between its two passes. A
// smaller world's fingerprints are a few tens of MB, and a collection walks the whole program's heap: a test binary that
// explores hundreds of small worlds spent most of its collector's time in them.
const forcedGC = 1 << 20

// CheckWhole explores sys with the options o (a function: Go has no generic methods).
func CheckWhole[W any](o Whole, sys *System[W]) (WholeReport, error) {
	rep, _, err := explore(o, sys, nil)
	return rep, err
}

// explore is CheckWhole, and with st a stage's exploration (compose.go): each edge's label kept, the states where the
// stage is at rest with what it leaves, the other stages' events checked ignored, and the interface built.
func explore[W any](o Whole, sys *System[W], st *stage[W]) (WholeReport, []*Interface[W], error) {
	if st != nil && sys.EveryOrder { // the stage's own copy: what its audiences are told is part of the check
		own := *sys
		own.told, sys = st.tellings, &own
	}
	start := time.Now()
	if len(sys.Initial) > 1<<16 {
		return WholeReport{}, nil, fmt.Errorf("kvasir: %d initial worlds: at most %d", len(sys.Initial), 1<<16)
	}
	if err := sys.busOK(st != nil); err != nil {
		return WholeReport{}, nil, err
	}
	if o.Reduce && !sys.busPlain() {
		return WholeReport{}, nil, fmt.Errorf("kvasir: %s: Reduce doesn't know Drops, LostAcks, Copies nor OnePlace", sys.Name)
	}
	if sys.Fused != nil {
		if why := sys.fusable(st != nil && st.Harmless != nil); why != "" || o.Reduce {
			return WholeReport{}, nil, fmt.Errorf("kvasir: %s: %s", sys.Name, cmp.Or(why, "Fused and Reduce together"))
		}
	}
	maxStates := cmp.Or(o.MaxStates, 50_000_000)
	workers := cmp.Or(o.Workers, runtime.GOMAXPROCS(0))
	s1, s2 := maphash.MakeSeed(), maphash.MakeSeed()

	// the most nodes there can be: maxStates, and the few the other workers add before they see the stop
	capacity := (maxStates>>chunkBits + 2) << chunkBits
	sp := newSpill(o.Dir)
	var rd *reducer[W]
	if o.Reduce {
		var err error
		if rd, err = newReducer(sys); err != nil {
			return WholeReport{}, nil, err
		}
	}
	var (
		rep      WholeReport
		nodes    = &wnodes{}
		count    atomic.Uint32 // the nodes so far: the next one's id
		seen     = newSeenTable(o.MaxHeap)
		maxDepth atomic.Int32
		deepest  atomic.Uint32
		stop     atomic.Bool
		stopped  string
		peak     atomic.Uint64
		// per worker, each node it expanded as varints: its id, its successors' count, then each successor's id less
		// its own (zigzag: a new state's id is close to its parent's, so about two bytes an edge); logs while it runs,
		// edges after (spilling, a file each, mapped back)
		logs   = make([]*edgeLog, workers)
		edges  = make([][]byte, workers)
		nedges atomic.Int64
		// the states expanded reduced (Whole.Reduce)
		reduced atomic.Int64
		// a stage's: per worker, its nodes at rest as varints (the node, what it leaves)
		ends = make([][]byte, workers)
	)
	if sp.on() {
		var err error
		if nodes.flat, err = spillArray[wnode](sp, capacity); err != nil {
			return rep, nil, err
		}
		if st != nil && st.Obs != nil {
			if st.weights, err = spillArray[float64](sp, capacity); err != nil {
				sp.releaseAll()
				return rep, nil, err
			}
		}
	} else {
		nodes.chunks = make([]atomic.Pointer[[1 << chunkBits]wnode], capacity>>chunkBits)
	}
	for w := range logs {
		var err error
		if logs[w], err = newEdgeLog(sp); err != nil {
			sp.releaseAll()
			return rep, nil, err
		}
	}
	// the first violation of each condition, with its path
	var (
		vmu        sync.Mutex
		violations []violation
		found      = map[string]bool{}
	)
	record := func(name, why string, id uint32, ignores bool) {
		vmu.Lock()
		defer vmu.Unlock()
		if found[name] {
			return
		}
		found[name] = true
		violations = append(violations, violation{name, fmt.Sprintf("%s: %s: %s\n%s", sys.Name, name, why,
			wholePath(sys, nodes, id)), ignores})
	}
	report := func(name, why string, id uint32) { record(name, why, id, false) }
	reportIgnores := func(name, why string, id uint32) { record(name, why, id, true) }
	check := func(s *SysState[W], id uint32, w int, d *deltaEncoder[W]) {
		// the invariants read only the world: a stage, which knows the worlds it has seen, asks them once a world
		if st == nil || st.visit(s, id, nodes.at(id), &ends[w], reportIgnores, d) {
			for _, inv := range sys.Invariants {
				if err := inv.Check(s.World); err != nil {
					report(inv.Name, err.Error(), id)
				}
			}
		}
		if s.Settled() {
			for _, inv := range sys.Settled {
				if err := inv.Check(s.World); err != nil {
					report("settled: "+inv.Name, err.Error(), id)
				}
			}
		}
	}
	remembered := newRuns(sys)
	// checkMid checks a world inside a fused run, of a state not kept: from is the kept one it started at
	var ownSteps, envHits, effectHits, answerHits atomic.Int64
	checkMid := func(mw *W, from uint32, d *deltaEncoder[W]) {
		if st != nil {
			if !st.visitWorld(mw, from, reportIgnores, d, remembered != nil) {
				return
			}
			nodes.at(from).depthS |= wnodeInside
		}
		if remembered != nil {
			placeUnread(sys, mw)
		}
		for _, inv := range sys.Invariants {
			if err := inv.Check(*mw); err != nil {
				report(inv.Name, "inside a run from the state shown: "+err.Error(), from)
			}
		}
	}
	// heap is the live heap as the last collection found it (what the exploration keeps, not garbage not yet swept)
	live := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
	var hmu sync.Mutex
	heap := func() uint64 {
		hmu.Lock()
		metrics.Read(live)
		h := live[0].Value.Uint64()
		hmu.Unlock()
		for p := peak.Load(); h > p && !peak.CompareAndSwap(p, h); p = peak.Load() {
		}
		return h
	}
	halt := func(why string) {
		vmu.Lock()
		if stopped == "" {
			stopped = why
		}
		vmu.Unlock()
		stop.Store(true)
	}
	stateEnc := newSysEncoder[W]() // appendOf's bytes
	// fingerprintOf is s's fingerprint, d and buf the worker's
	fingerprintOf := func(d *deltaEncoder[W], buf *[]byte, s *SysState[W]) fingerprint {
		*buf = d.append((*buf)[:0], s)
		f := fingerprint{maphash.Bytes(s1, *buf), maphash.Bytes(s2, *buf) | 1}
		if planted == plantedCollisions {
			f = fingerprint{f[0] & 0xfff, 1}
		}
		return f
	}
	// insert records s, of fingerprint f, reached from node from by its idx-th step, unless it was seen
	insert := func(f fingerprint, s *SysState[W], from uint32, idx, d, r, w int, enc *deltaEncoder[W]) (uint32, bool) {
		id, isNew, ok := seen.lookup(f, func() uint32 { return count.Add(1) - 1 })
		if !ok {
			halt(fmt.Sprintf("MaxHeap (%d MB): the fingerprints' table is full", o.MaxHeap>>20))
			return 0, false
		}
		if !isNew {
			return id, false
		}
		if from == ^uint32(0) {
			from = id
		}
		ds := uint32(d)
		if s.Settled() {
			ds |= wnodeSettled
		}
		*nodes.at(id) = wnode{parent: from, via: uint16(idx), root: uint16(r), depthS: ds}
		for m := maxDepth.Load(); int32(d) > m; m = maxDepth.Load() {
			if maxDepth.CompareAndSwap(m, int32(d)) {
				deepest.Store(id)
				break
			}
		}
		check(s, id, w, enc)
		n := int(id) + 1
		if n >= maxStates {
			halt(fmt.Sprintf("MaxStates (%d)", maxStates))
		}
		if n%100_000 == 0 && o.MaxHeap > 0 && heap() > o.MaxHeap {
			halt(fmt.Sprintf("MaxHeap (%d MB)", o.MaxHeap>>20))
		}
		if n%1_000_000 == 0 && o.Progress != nil {
			heap()
			o.Progress(WholeReport{CrashOnly: sys.retryInvalid != nil && sys.Reliable, SpentRetries: sys.retryInvalid != nil && !sys.Reliable, States: n, Elapsed: time.Since(start), PeakHeap: peak.Load(),
				MaxDepth: int(maxDepth.Load())})
		}
		return id, true
	}
	// the frames to expand: each worker has a stack of its own, and gives the older half of it (the larger subtrees) to
	// the shared one when another waits there with nothing to do. One stack for all makes every state take its lock
	// twice: at 32 workers, a third of their time. active counts the workers with frames of their own, which may still
	// give some; waiting those with none.
	var (
		smu     sync.Mutex
		cond    = sync.NewCond(&smu)
		stack   []wframe[W]
		active  int
		waiting atomic.Int32
		shared  atomic.Int32 // len(stack)
	)
	var buf0 []byte
	var qb0 queueBytes
	enc0 := &deltaEncoder[W]{e: stateEnc}
	for r, w := range sys.Initial {
		t := new(workState[W])
		t.s.World = w
		if id, isNew := insert(fingerprintOf(enc0, &buf0, &t.s), &t.s, ^uint32(0), 0, 0, r, 0, enc0); isNew {
			stack = append(stack, frameOf(t, id, &qb0))
		}
	}
	na := 0
	if st != nil {
		na = len(st.audiences())
	}
	var fromMemo atomic.Int64
	var wg sync.WaitGroup
	for w := range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var buf []byte
			var qb queueBytes
			enc := &deltaEncoder[W]{e: stateEnc}
			var free workStates[W]
			var x expansion[W]
			var queries localQueries[W]

			var kn known
			fu := newFuser(sys, &free, enc)
			fu.runs = remembered
			if st != nil {
				fu.edge = func(y *fstep[W]) ([]uint64, bool) {
					if y.told {
						return y.labels, y.input
					}
					st.publishes(y.own, false, &kn)
					return st.edge(y.ev, fu.env, y.out, y.before, &y.t.s.World, nil, &kn)
				}
			}
			defer func() {
				ownSteps.Add(int64(fu.own))
				fromMemo.Add(int64(fu.reused))
				envHits.Add(int64(queries.envHits + fu.envHits))
				effectHits.Add(int64(x.effectHits))
				answerHits.Add(int64(x.answerHits))
			}()
			var out []sent[W] // what a step published, for a stage's labels
			var fresh []wframe[W]
			var succ []uint32
			var labs []uint64 // the labels of each, one an audience (na)
			var inputs []bool
			var rec []byte // a node's record in the edges
			var next []successor[W]
			var touched uint64 // the words touch read: kept, so the reads are made
			defer func() { touchedSink.Add(touched) }()
			var own []wframe[W]
			idle := func() { // its own frames are done
				smu.Lock()
				active--
				last := active == 0
				smu.Unlock()
				if last {
					cond.Broadcast()
				}
			}
			for {
				if stop.Load() && len(own) > 0 {
					idle()
					cond.Broadcast()
					return
				}
				if len(own) == 0 {
					smu.Lock()
					waiting.Add(1)
					for len(stack) == 0 && active > 0 && !stop.Load() {
						cond.Wait()
					}
					waiting.Add(-1)
					if len(stack) == 0 || stop.Load() {
						smu.Unlock()
						cond.Broadcast()
						return
					}
					// a share of what is there, the others' left
					k := max(1, len(stack)/(int(waiting.Load())+1))
					own = append(own, stack[len(stack)-k:]...)
					clear(stack[len(stack)-k:])
					stack = stack[:len(stack)-k]
					shared.Store(int32(len(stack)))
					active++
					smu.Unlock()
				}
				f := own[len(own)-1]
				own[len(own)-1] = wframe[W]{}
				own = own[:len(own)-1]

				fresh = fresh[:0]
				fs := f.state()
				enc.begin(fs)
				var evs []SysEvent
				var env []EnvEvent[W]
				var err error
				var fused []fstep[W]
				var outside bool // only the outside's steps are taken here (Fused.OutsideFirst)
				if sys.Fused != nil {
					fused, env, outside, err = fu.safely(fs, func(mw *W) { checkMid(mw, f.id, enc) })
				} else {
					evs, env, err = expandState(sys, fs, &x, &queries, enc)
				}
				if err != nil {
					report("a state the model can't step from", err.Error(), f.id)
				}
				if len(evs) > 1<<16 {
					halt(fmt.Sprintf("%d events in a state", len(evs)))
				}
				d := nodes.at(f.id).depth() + 1
				r := int(nodes.at(f.id).root)
				succ, labs, inputs = succ[:0], labs[:0], inputs[:0]
				// first every successor and its fingerprint, each one's slot touched (seenTable.touch), then their lookups:
				// the table's reads overlap
				next = next[:0]
				// succeed computes the i-th step's successor, its fingerprint and, in a stage, its labels; it says
				// whether the step published anything
				succeed := func(i int) (published bool) {
					e := evs[i]
					t := free.take()
					out = out[:0]
					if err := takeStep(sys, t, fs, e, env, &x, &out, st != nil || rd != nil); err != nil { // a model that can't take the step: its path, and the step
						free.give(t)
						report("a step the model can't take", fmt.Sprintf("%s: %v", e.EventName(), err), f.id)
						return false
					}
					if sys.retryInvalid != nil && sys.retryInvalid.Load() != nil {
						halt("retry with delivery counts")
						free.give(t)
						return false
					}
					s2 := &t.s
					fp := fingerprintOf(enc, &buf, s2)
					touched ^= seen.touch(fp)
					still := e.Kind == "answer" && s2.Running[e.Member] != nil && len(s2.Running) == len(fs.Running) &&
						queuedCount(s2) == queuedCount(fs)
					next = append(next, successor[W]{t: t, f: fp, idx: i, still: still})
					if st != nil {
						var in bool
						labs, in = st.edge(e, env, out, &fs.World, &s2.World, labs, &kn)
						// a failure is the whole's budget, not the stage's: another stage may have spent it, so the stage
						// must come to rest without it, as without its inputs
						in = in || s2.Faults > fs.Faults && planted != plantedOwnBudget
						inputs = append(inputs, in)
					}
					return len(out) > 0
				}
				// the reduction: one candidate member's answers alone, if none publishes where its footprint says it
				// may not and none shows a label (an invisible step)
				var alone []int
				if rd != nil {
					cands, err := rd.candidates(sys, *fs, env)
					if err != nil {
						report("footprints", err.Error(), f.id)
					}
					for _, m := range cands {
						alone = alone[:0]
						for i, e := range evs {
							if e.Kind == "answer" && e.Member == m {
								alone = append(alone, i)
							}
						}
						ok := len(alone) > 0
						for _, i := range alone {
							if !ok {
								break
							}
							if succeed(i) && !rd.loud[m] {
								ok = false
							}
						}
						for k := range next {
							if !ok || st != nil && (inputs[k] || slices.ContainsFunc(labs[k*na:(k+1)*na], func(l uint64) bool { return l != 0 })) {
								ok = false
							}
						}
						if ok && len(next) == len(alone) {
							break
						}
						for k := range next {
							free.give(next[k].t)
							next[k] = successor[W]{}
						}
						alone, next, labs, inputs = alone[:0], next[:0], labs[:0], inputs[:0]
					}
				}
				if len(alone) == 0 {
					for i := range evs {
						succeed(i)
					}
				}
				for i := range fused {
					y := &fused[i]
					fp := fingerprintOf(enc, &buf, &y.t.s)
					had := len(labs)
					var in bool
					if st != nil {
						ls, of := fu.edge(y)
						in = of
						labs = append(labs, ls...)
						// a failure in the run is the whole's budget, as a step's above
						in = in && !outside || y.t.s.Faults > fs.Faults && planted != plantedOwnBudget
					}
					// the same step again (a crash at two points of a run between which it wrote nothing) is one edge
					if slices.ContainsFunc(next, func(n successor[W]) bool { return n.f == fp }) {
						dup := false
						for k := range next {
							dup = dup || next[k].f == fp && (st == nil || inputs[k] == in && slices.Equal(labs[k*na:(k+1)*na], labs[had:]))
						}
						if dup {
							labs = labs[:had]
							continue
						}
					}
					touched ^= seen.touch(fp)
					next = append(next, successor[W]{t: y.t, f: fp, idx: i})
					if st != nil {
						inputs = append(inputs, in)
					}
				}
				insertAll := func(from int) (old bool) {
					for k := from; k < len(next); k++ {
						x := &next[k]
						id, isNew := insert(x.f, &x.t.s, f.id, x.idx, d, r, w, enc)
						succ = append(succ, id)
						if isNew {
							x.t.held = true
							fresh = append(fresh, frameOf(x.t, id, &qb))
						} else {
							old = old || x.still
							if sys.Fused == nil {
								free.give(x.t)
							}
						}
						*x = successor[W]{}
					}
					return old
				}
				if insertAll(0) && len(alone) > 0 && planted != plantedPORNoProviso {
					// the cycle proviso: a state of the reduced set seen already may close a cycle of reduced states,
					// along which another step would wait for ever; every step then. A cycle of reduced states is
					// one of answers alone, which only add to the queues and end runs, never take from them or start
					// one: each of its steps leaves the queues and the runs as they were (still), so a successor
					// seen already by another step closes no such cycle
					n := len(next)
					for i := range evs {
						if !slices.Contains(alone, i) {
							succeed(i)
						}
					}
					insertAll(n)
				} else if len(alone) > 0 || outside {
					reduced.Add(1)
				}
				rec = binary.AppendUvarint(rec[:0], uint64(f.id))
				rec = binary.AppendUvarint(rec, uint64(len(succ)))
				for k, to := range succ {
					rec = binary.AppendVarint(rec, int64(to)-int64(f.id))
					if st != nil { // whether it is an input, then its label for each audience
						in := uint64(0)
						if inputs[k] {
							in = 1
						}
						rec = binary.AppendUvarint(rec, in)
						for _, id := range labs[k*na : (k+1)*na] {
							rec = binary.AppendUvarint(rec, id)
						}
					}
				}
				// its length last, so the passes may read the records backwards too (eachRecordBack)
				rec = binary.LittleEndian.AppendUint32(rec, uint32(len(rec)))
				if err := logs[w].write(rec); err != nil {
					halt(fmt.Sprintf("spilling the edges: %v", err))
				}
				nedges.Add(int64(len(succ)))

				if !enc.unchanged() {
					report(writesBefore,
						"the loads and the effects must be pure: the world a step returns a copy where it differs", f.id)
				}
				fu.release()
				free.give(f.t)
				own = append(own, fresh...)
				switch {
				case len(own) == 0:
					idle()
				case len(own) > 1 && waiting.Load() > 0 && shared.Load() == 0:
					k := len(own) / 2
					smu.Lock()
					stack = append(stack, own[:k]...)
					shared.Store(int32(len(stack)))
					smu.Unlock()
					n := copy(own, own[k:])
					clear(own[n:])
					own = own[:n]
					cond.Broadcast()
				}
			}
		}()
	}
	wg.Wait()
	if sys.retryInvalid != nil && sys.retryInvalid.Load() != nil {
		for _, l := range logs {
			if l.f != nil {
				l.f.Close()
			}
		}
		sp.releaseAll()
		return WholeReport{States: int(count.Load()), Elapsed: time.Since(start)}, nil, nil
	}

	for w, l := range logs {
		var err error
		if edges[w], err = l.bytes(sp); err != nil {
			halt(err.Error())
		}
	}
	logs = nil
	n := int(count.Load())
	rep.CrashOnly = sys.retryInvalid != nil && sys.Reliable
	rep.retryKeep = sys.retryKeep
	rep.SpentRetries = sys.retryInvalid != nil && !sys.Reliable
	rep.States, rep.MaxDepth, rep.Complete, rep.Stopped = n, int(maxDepth.Load()), !stop.Load(), stopped
	if !rep.Complete {
		rep.Deepest = wholePath(sys, nodes, deepest.Load())
	}
	// the records, read by the passes below (tail.go): with a stage's, whether each edge is an input (an event of the
	// stage before) and its label for each audience
	recs := &records{logs: edges, labelled: st != nil, workers: workers}
	if st != nil {
		recs.audiences = len(st.audiences())
	}
	rep.EnvReused, rep.EffectsReused, rep.AnswersReused = int(envHits.Load()), int(effectHits.Load()), int(answerHits.Load())
	rep.Edges, rep.Reduced, rep.RunSteps = int(nedges.Load()), int(reduced.Load()), int(ownSteps.Load())
	rep.Remembered = int(fromMemo.Load())

	// the fingerprints are done with: the backward pass's arrays take their place, not their place and theirs
	seen = nil
	if n >= forcedGC || sp.on() {
		runtime.GC()
	}
	if sp.on() {
		// and their memory back to the system now, not when the runtime's limit asks: the passes after the exploration
		// read their spilled arrays at random, from the kernel's cache, in the memory the fingerprints held
		debug.FreeOSMemory()
	}

	// a stage's interface, from its labelled edges, before the backward pass takes the memory
	var iface []*Interface[W]
	if st != nil && rep.Complete {
		var err error
		if iface, err = st.build(sp, n, nodes, recs, ends, o.subsetMemory); err != nil {
			sp.releaseAll()
			return rep, nil, err
		}
	}
	ends = nil

	// comes to rest: backwards from every settled state, over the expanded nodes' edges (in a stage, without the
	// stage before's events and without spending a failure: it comes to rest on its own once they stop, whatever the
	// other stages spent, compose.go). Spilled, by passes over the records instead (restByPasses): the predecessors, four
	// bytes an edge read at random, are past the page cache of a world of billions of edges
	if rep.Complete && sp.on() {
		rest := restByPasses(n, nodes, recs)
		settled, stuck, stuckN := restStuck(n, nodes, workers, func(i int) bool { return rest[i/64]&(1<<(i%64)) != 0 })
		rep.Settled = settled
		if stuck >= 0 {
			report("comes to rest", fmt.Sprintf("from this state nothing queued nor running can be reached (%d such states)",
				stuckN), uint32(stuck))
		}
	}
	if rep.Complete && !sp.on() {
		// 64 bits: past four billion edges (two billion states, at five to nine edges each) a 32-bit offset wraps
		cnt, err := spillArray[uint64](sp, n+1)
		if err != nil {
			sp.releaseAll()
			return rep, nil, err
		}
		// the predecessors by node, each log's records at once: a node's predecessors are in every log, so its count
		// and its next place are taken atomically; their order in its range is any, which the search below doesn't see
		recs.eachRecord(func(rec []byte, _ uint32, labs []uint64) {
			recs.decode(rec, labs, func(_, to uint32, input bool, _ []uint64) {
				if !input {
					atomic.AddUint64(&cnt[to+1], 1)
				}
			})
		})
		prefixSums(cnt, workers)
		preds, err := spillArray[uint32](sp, int(cnt[n]))
		if err != nil {
			sp.releaseAll()
			return rep, nil, err
		}
		fill, err := spillArray[uint64](sp, n)
		if err != nil {
			sp.releaseAll()
			return rep, nil, err
		}
		copy(fill, cnt[:n])
		recs.eachRecord(func(rec []byte, _ uint32, labs []uint64) {
			recs.decode(rec, labs, func(from, to uint32, input bool, _ []uint64) {
				if !input {
					preds[atomic.AddUint64(&fill[to], 1)-1] = from
				}
			})
		})
		release(sp, fill)
		for _, e := range edges {
			release(sp, e)
		}
		edges, recs.logs = nil, nil
		rest, err := spillArray[bool](sp, n)
		if err != nil {
			sp.releaseAll()
			return rep, nil, err
		}
		var queue []uint32
		for i := range n {
			if nodes.at(uint32(i)).settled() {
				rest[i] = true
				queue = append(queue, uint32(i))
			}
		}
		for len(queue) > 0 {
			to := queue[len(queue)-1]
			queue = queue[:len(queue)-1]
			for _, from := range preds[cnt[to]:cnt[to+1]] {
				if !rest[from] {
					rest[from] = true
					queue = append(queue, from)
				}
			}
		}
		settled, stuck, stuckN := restStuck(n, nodes, workers, func(i int) bool { return rest[i] })
		rep.Settled = settled
		if stuck >= 0 {
			report("comes to rest", fmt.Sprintf("from this state nothing queued nor running can be reached (%d such states)",
				stuckN), uint32(stuck))
		}
		release(sp, cnt)
		release(sp, preds)
		release(sp, rest)
	}
	heap()
	rep.PeakHeap, rep.Elapsed = peak.Load(), time.Since(start)

	// spilled, what is left mapped is the nodes and a stage's weights, and the edges of an exploration that stopped
	// short: the nodes stay while an Explored keeps them (the ignoring pass replays their paths), the rest goes
	if st != nil {
		release(sp, st.weights)
		if sp.on() {
			st.weights = nil
		}
	}
	for _, e := range edges {
		release(sp, e)
	}
	if st != nil && st.keep {
		kept := &Explored[W]{stage: st.Stage, nodes: nodes, sp: sp, rep: rep}
		for _, v := range violations {
			if !v.ignores {
				kept.violations = append(kept.violations, v)
			}
		}
		st.kept = kept
		if sp.on() {
			runtime.SetFinalizer(kept, func(*Explored[W]) { sp.releaseAll() })
		}
	} else {
		sp.releaseAll()
	}
	rep, err := verdict(sys, rep, violations)
	return rep, iface, err
}

// restByPasses is, as a bitset by node, the nodes from which a settled one can be reached over the edges that are not
// inputs: the settled ones, then, pass after pass over every worker's records until one adds nothing, each node with an
// edge into one already in. A pass reads the records backwards (each ends with its length): a node is expanded after
// the one that first reached it, so the later records hold the deeper nodes, and one pass carries the set up most of
// the tree; the workers' logs go at once, the set's words set atomically (it only grows, so the order doesn't matter).
// Each pass reads the records in order, from the disk's cache or from the disk; the set is in memory, a bit a node.
func restByPasses(n int, nodes *wnodes, recs *records) []uint64 {
	rest := make([]uint64, (n+63)/64)
	// the settled ones, each word of the set by one chunk (chunks of whole words)
	parallelRange(len(rest), recs.workers, func(lo, hi int) {
		for w := lo; w < hi; w++ {
			var word uint64
			for b := range min(64, n-64*w) {
				if nodes.at(uint32(64*w + b)).settled() {
					word |= 1 << b
				}
			}
			rest[w] = word
		}
	})
	in := func(v uint32) bool { return atomic.LoadUint64(&rest[v/64])&(1<<(v%64)) != 0 }
	for {
		var added atomic.Bool
		recs.eachLog(func(e []byte) {
			ls := make([]uint64, recs.audiences)
			for end := len(e); end > 0; {
				size := int(binary.LittleEndian.Uint32(e[end-4:]))
				rec := e[end-4-size : end-4]
				end -= 4 + size
				reached := false
				from, _ := recs.decode(rec, ls, nil)
				if in(from) {
					continue
				}
				recs.decode(rec, ls, func(_, to uint32, input bool, _ []uint64) {
					if !input && !reached && in(to) {
						reached = true
					}
				})
				if reached {
					atomic.OrUint64(&rest[from/64], 1<<(from%64))
					added.Store(true)
				}
			}
		})
		if !added.Load() {
			return rest
		}
	}
}

// restStuck counts, over the n nodes by chunks at once, the settled ones and those that can't come to rest (rest
// false), and finds the shallowest of these, the first by id among the shallowest (-1: none).
func restStuck(n int, nodes *wnodes, workers int, rest func(int) bool) (settled, stuck, stuckN int) {
	var mu sync.Mutex
	stuck = -1
	stuckD := 0
	parallelRange(n, workers, func(lo, hi int) {
		s, k, kN, kD := 0, -1, 0, 0
		for i := lo; i < hi; i++ {
			nd := nodes.at(uint32(i))
			if nd.settled() {
				s++
			}
			if !rest(i) {
				kN++
				if d := nd.depth(); k < 0 || d < kD {
					k, kD = i, d
				}
			}
		}
		mu.Lock()
		defer mu.Unlock()
		settled, stuckN = settled+s, stuckN+kN
		if k >= 0 && (stuck < 0 || kD < stuckD || kD == stuckD && k < stuck) {
			stuck, stuckD = k, kD
		}
	})
	return settled, stuck, stuckN
}

// violation is the first violation of a condition, with its path; ignores: of a stage's Ignores.
type violation struct {
	name, text string
	ignores    bool
}

// verdict is rep with its violations, the known bugs apart, and the error: the violations, the known bugs that no
// longer show, an exploration not complete.
func verdict[W any](sys *System[W], rep WholeReport, violations []violation) (WholeReport, error) {
	var err error
	foundBug := map[string]bool{}
	slices.SortFunc(violations, func(a, b violation) int { return strings.Compare(a.name, b.name) })
	for _, v := range violations {
		if _, ok := sys.Bugs[v.name]; ok {
			foundBug[v.name] = true
			rep.Bugs = append(rep.Bugs, v.text)
			continue
		}
		rep.Violations, rep.Broken = append(rep.Violations, v.text), append(rep.Broken, v.name)
		err = errors.Join(err, errors.New(v.text))
	}
	if rep.Complete {
		for name := range sys.Bugs {
			if !foundBug[name] {
				err = errors.Join(err, fmt.Errorf("the known bug %q no longer shows: remove it from Bugs", name))
			}
		}
	} else {
		err = errors.Join(err, fmt.Errorf("kvasir: %s: not all explored: %s, %d states", sys.Name, rep.Stopped, rep.States))
	}
	return rep, err
}

// queuedCount is how many events s has queued.
func queuedCount[W any](s *SysState[W]) int {
	n := 0
	for _, q := range s.Queues {
		n += len(q)
	}
	return n
}

// takeStep is sys.moveTo, a panic of a model's load or effect an error; out is asked
// what the step publishes if keep.
func takeStep[W any](sys *System[W], t *workState[W], s *SysState[W], e SysEvent, env []EnvEvent[W], x *expansion[W],
	out *[]sent[W], keep bool) (err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic: %v", r)
		}
	}()
	if !keep {
		out = nil
	}
	sys.moveTo(t, s, e, env, x, out)
	t.s.sent = nil
	return nil
}

// expandState is sys.expand, with the outside's events it read (each of the state's steps reuses them), a panic of a
// model's load or effect an error.
func expandState[W any](sys *System[W], s *SysState[W], x *expansion[W], q *localQueries[W], enc *deltaEncoder[W]) (evs []SysEvent, env []EnvEvent[W], err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic: %v", r)
		}
	}()
	x.local, env = q.lookup(sys, s, enc)
	return sys.expand(s, env, x), env, nil
}

// safeMove is sys.moveIn, a panic of a model's load or effect (an index its world doesn't have) an error.
func safeMove[W any](sys *System[W], s SysState[W], e SysEvent, env []EnvEvent[W]) (s2 SysState[W], err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic: %v", r)
		}
	}()
	return sys.moveIn(s, e, env), nil
}

// safeEvents is sys.events, with the outside's events it read (each of the state's steps reuses them), a panic of a
// model's load or effect an error.
func safeEvents[W any](sys *System[W], s SysState[W]) (evs []SysEvent, env []EnvEvent[W], err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic: %v", r)
		}
	}()
	env = sys.envOf(s)
	return sys.eventsIn(s, env), env, nil
}

// wholePath steps again from id's initial world along the steps that first reached it: the counterexample, as the
// steps' names and the state it ends in. Where a run was remembered wrong the path may not be there: it says so.
func wholePath[W any](sys *System[W], nodes *wnodes, id uint32) (says string) {
	defer func() {
		if r := recover(); r != nil {
			says = fmt.Sprintf("  the path can't be taken again: %v", r)
		}
	}()
	var idx []uint16
	for i := id; nodes.at(i).parent != i; i = nodes.at(i).parent {
		idx = append(idx, nodes.at(i).via)
	}
	slices.Reverse(idx)
	s := SysState[W]{World: sys.Initial[nodes.at(id).root]}
	var b strings.Builder
	for n, i := range idx {
		if sys.Fused != nil {
			enc := &deltaEncoder[W]{e: newSysEncoder[W]()}
			enc.begin(&s)
			fu := newFuser(sys, new(workStates[W]), enc)
			fu.named = true
			steps, _ := fu.steps(&s, sys.envOf(s), nil)
			fmt.Fprintf(&b, "  %d. %s\n", n+1, steps[i].name)
			s = steps[i].t.s
			continue
		}
		e := sys.events(s)[i]
		fmt.Fprintf(&b, "  %d. %s", n+1, e.EventName())
		if e.Name != "" && e.Kind != "env" {
			fmt.Fprintf(&b, " (%s)", e.Name)
		}
		b.WriteString("\n")
		s = sys.move(s, e)
	}
	if sys.retryInvalid != nil && (sys.Reliable || sys.spent(&s)) {
		b.WriteString("  Retry histories were merged. Omitted delivery counts may be unknown.\n")
	}
	fmt.Fprintf(&b, "  the state:\n  %s", pathJSON(s))
	return b.String()
}

// pathJSON decodes pending deliveries without changing the replay state.
func pathJSON[W any](s SysState[W]) []byte {
	if len(s.Running) > 0 {
		s.Running = maps.Clone(s.Running)
		for k, v := range s.Running {
			if v.Msg.Fails < 0 {
				copyRun := *v
				copyRun.Msg.Fails = ^v.Msg.Fails
				s.Running[k] = &copyRun
			}
		}
	}
	js, _ := json.MarshalIndent(s, "  ", "  ")
	return js
}
