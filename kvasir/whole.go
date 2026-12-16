package kvasir

import (
	"cmp"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"hash/maphash"
	"math/bits"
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
// seen keeps 103 (seenShards): two states taken for one is a chance of at most n²/2¹⁰⁴, 1.2·10⁻¹⁶ at fifty million
// states, 2·10⁻¹³ at two billion (GUIDE.md, "Is the explorer right?").
type Whole struct {
	// MaxStates stops the exploration (the report says it is incomplete). Default 50,000,000.
	MaxStates int
	// MaxHeap stops it when the Go heap passes it, in bytes (0: no limit). The table of the states seen is sized to
	// it: its last growth is to fifteen sixteenths of MaxHeap, where it fills (seenShards), so the exploration stops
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
	// Reduced are the states expanded with one member's answers alone (Whole.Reduce).
	Reduced  int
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
	// in the stage games (game_stages.go)
	plantedNoStop          = "the stage before never stops"
	plantedOutsideCycles   = "the outside's cycles allowed under every fairness"
	plantedNoIgnoring      = "the pipeline without its ignoring pass"
	plantedOwnEventsExempt = "the ignoring pass exempting every event a stage publishes itself"
	// in the partial-order reduction (por.go)
	plantedPORNoFootprints = "the reduction taking any running member's answers alone, its footprint unread"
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
	depthS uint32 // the depth, and wnodeSettled
}

// wnodeSettled is the bit of wnode.depthS that says the state is at rest; the depth is the bits below it.
const wnodeSettled = 1 << 31

// depth is the node's distance from its initial world, in steps.
func (n *wnode) depth() int { return int(n.depthS &^ wnodeSettled) }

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

// seenShards are the fingerprints seen, by shard, each with its own lock: an open-addressing table of seenSlot (16)
// bytes a slot, the slots side by side in one array of bytes (a lookup reads one cache line, the id with the key).
//
// A slot keeps 103 of the fingerprint's 127 bits: its second word whole (the key, 63 bits that count: it chooses the
// slot too, so a table is rehashed from what it holds), 32 bits of the first (the tag) and, by the shard it is in, 8
// more. Two states taken for one: at most n²/2¹⁰⁴, 2·10⁻¹³ at two billion states (a 16-bit tag, 14 bytes a slot,
// would be 1.3·10⁻⁸: not taken).
//
// It grows by a quarter at four fifths full, each shard from a first size of its own, so the shards don't all grow at
// the same state count (they did: the heap rose by a quarter at once). With a limit (the slots a shard may have, from
// MaxHeap), the last growth is to the limit, and the shard then fills to seven eighths: the table ends in the memory
// given, not a growth short of it. A key is never zero (its last bit is set), so a zero slot is empty.
const seenShards = 256

const seenSlot = 16 // the key (8), the id (4), the tag (4)

type seenShard struct {
	mu    sync.Mutex
	tab   []byte
	used  int
	room  int                    // the slots it may use before it grows
	first int                    // its first size, in slots (0: 1024)
	limit int                    // the most slots it may have (0: no limit)
	view  atomic.Pointer[[]byte] // tab as it is now, for touch: set at each growth
}

// touch reads, without the lock, the slot where f's search starts, so the table's memory a lookup reads is in the
// cache when it does: a worker touches each of a state's successors' slots first, then looks them up, and the reads,
// independent, overlap (a lookup alone waits for its read: the table is gigabytes, read at random). The word read is
// only returned, never used: a growth (view is the table before it, kept until no touch holds it) or a write under the
// lock at the same time only reads something stale. Not under the race detector, where it is a read the detector
// would report (raceOn).
func (sh *seenShard) touch(f fingerprint) uint64 {
	if raceOn {
		return 0
	}
	v := sh.view.Load()
	if v == nil {
		return 0
	}
	t := *v
	return uint64(t[slot(f[1], uint64(len(t)/seenSlot))*seenSlot])
}

// lookup finds f, or adds it with the id next gives, under the shard's lock; not ok: the shard is at its limit and
// full.
func (sh *seenShard) lookup(f fingerprint, next func() uint32) (id uint32, isNew, ok bool) {
	key, tag := f[1], uint32(f[0]>>8)
	sh.mu.Lock()
	defer sh.mu.Unlock()
	if sh.used >= sh.room && !sh.grow() {
		return 0, false, false
	}
	t := sh.tab
	for i := slot(key, uint64(len(t)/seenSlot)) * seenSlot; ; {
		s := t[i : i+seenSlot : i+seenSlot]
		switch k := binary.LittleEndian.Uint64(s); {
		case k == key && binary.LittleEndian.Uint32(s[12:]) == tag:
			return binary.LittleEndian.Uint32(s[8:]), false, true
		case k == 0:
			id := next()
			binary.LittleEndian.PutUint64(s, key)
			binary.LittleEndian.PutUint32(s[8:], id)
			binary.LittleEndian.PutUint32(s[12:], tag)
			sh.used++
			return id, true, true
		}
		if i += seenSlot; i == uint64(len(t)) {
			i = 0
		}
	}
}

// grow makes room for one more, or says there is none (the shard is at its limit, seven eighths full).
func (sh *seenShard) grow() bool {
	old := sh.tab
	was := len(old) / seenSlot
	n := max(was+was/4, cmp.Or(sh.first, 1024))
	sh.room = n / 5 * 4
	if sh.limit > 0 && n >= sh.limit {
		n = max(sh.limit, was)
		sh.room = n / 8 * 7
		if sh.used >= sh.room {
			return false
		}
		if n == was {
			return true
		}
	}
	t := make([]byte, n*seenSlot)
	for o := 0; o < len(old); o += seenSlot {
		s := old[o : o+seenSlot : o+seenSlot]
		k := binary.LittleEndian.Uint64(s)
		if k == 0 {
			continue
		}
		i := slot(k, uint64(n)) * seenSlot
		for binary.LittleEndian.Uint64(t[i:]) != 0 {
			if i += seenSlot; i == uint64(len(t)) {
				i = 0
			}
		}
		copy(t[i:i+seenSlot], s)
	}
	sh.tab = t
	sh.view.Store(&t)
	return true
}

// slot is a key's first slot in a table of n: the key's high bits times n.
func slot(key, n uint64) uint64 {
	hi, _ := bits.Mul64(key, n)
	return hi
}

// wframe is a state on the stack, packed (packed.go: its queues' runs once each, or the stack's memory is quadratic
// in the states where queues grow with the depth).
// successor is a state a worker reached, its fingerprint and the event that reached it (its index among the state's).
type successor[W any] struct {
	s   SysState[W]
	f   fingerprint
	idx int
	// still: an answer that left every queue and run as they were but its own run's state, which it left running: the
	// only kind of step a cycle of answers alone is made of (Whole.Reduce's cycle proviso)
	still bool
}

// touchedSink takes the words seenShard.touch read, so the compiler keeps the reads.
var touchedSink atomic.Uint64

type wframe[W any] struct {
	s  packedState[W]
	id uint32
}

// CheckWhole explores sys with the options o (a function: Go has no generic methods).
func CheckWhole[W any](o Whole, sys *System[W]) (WholeReport, error) {
	rep, _, err := explore(o, sys, nil)
	return rep, err
}

// explore is CheckWhole, and with st a stage's exploration (compose.go): each edge's label kept, the states where the
// stage is at rest with what it leaves, the other stages' events checked ignored, and the interface built.
func explore[W any](o Whole, sys *System[W], st *stage[W]) (WholeReport, []*Interface[W], error) {
	start := time.Now()
	if len(sys.Initial) > 1<<16 {
		return WholeReport{}, nil, fmt.Errorf("kvasir: %d initial worlds: at most %d", len(sys.Initial), 1<<16)
	}
	if err := sys.busOK(st != nil); err != nil {
		return WholeReport{}, nil, err
	}
	if o.Reduce && !sys.busPlain() {
		return WholeReport{}, nil, fmt.Errorf("kvasir: %s: Reduce doesn't know Drops nor LostAcks", sys.Name)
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
		seen     [seenShards]seenShard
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
	for i := range seen {
		// each shard's sizes its own, a quarter apart in all; with MaxHeap, fifteen sixteenths of it are the table's
		seen[i].first = 1024 + i
		if o.MaxHeap > 0 {
			seen[i].limit = max(int(o.MaxHeap/16*15/(seenShards*seenSlot)), 1024)
		}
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
	check := func(s SysState[W], id uint32, w int) {
		if st != nil {
			st.visit(s, id, &ends[w], reportIgnores)
		}
		for _, inv := range sys.Invariants {
			if err := inv.Check(s.World); err != nil {
				report(inv.Name, err.Error(), id)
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
	// add records s, reached from node from by its idx-th step, unless it was seen; buf and box are the worker's (box
	// a state's place on the heap, to read its bytes without boxing it: appendOf)
	stateEnc := newSysEncoder[W]() // appendOf's bytes
	// fingerprintOf is s's fingerprint, buf and box the worker's
	fingerprintOf := func(buf *[]byte, box *SysState[W], keys *[]string, s SysState[W]) fingerprint {
		*box = s
		*buf = stateEnc.append((*buf)[:0], box, keys)
		*box = SysState[W]{}
		f := fingerprint{maphash.Bytes(s1, *buf), maphash.Bytes(s2, *buf) | 1}
		if planted == plantedCollisions {
			f = fingerprint{f[0] & 0xfff, 1}
		}
		return f
	}
	// insert records s, of fingerprint f, reached from node from by its idx-th step, unless it was seen
	insert := func(f fingerprint, s SysState[W], from uint32, idx, d, r, w int) (uint32, bool) {
		id, isNew, ok := seen[f[0]%seenShards].lookup(f, func() uint32 { return count.Add(1) - 1 })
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
		check(s, id, w)
		n := int(id) + 1
		if n >= maxStates {
			halt(fmt.Sprintf("MaxStates (%d)", maxStates))
		}
		if n%100_000 == 0 && o.MaxHeap > 0 && heap() > o.MaxHeap {
			halt(fmt.Sprintf("MaxHeap (%d MB)", o.MaxHeap>>20))
		}
		if n%1_000_000 == 0 && o.Progress != nil {
			heap()
			o.Progress(WholeReport{States: n, Elapsed: time.Since(start), PeakHeap: peak.Load(),
				MaxDepth: int(maxDepth.Load())})
		}
		return id, true
	}
	add := func(buf *[]byte, box *SysState[W], s SysState[W], from uint32, idx, d, r, w int) (uint32, bool) {
		var keys []string
		return insert(fingerprintOf(buf, box, &keys, s), s, from, idx, d, r, w)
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
	box0 := new(SysState[W])
	for r, w := range sys.Initial {
		s := SysState[W]{World: w}
		if id, isNew := add(&buf0, box0, s, ^uint32(0), 0, 0, r, 0); isNew {
			stack = append(stack, wframe[W]{s: pack(s, &qb0), id: id})
		}
	}
	var wg sync.WaitGroup
	for w := range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var buf []byte
			var qb queueBytes
			box := new(SysState[W])
			var out []sent[W] // what a step published, for a stage's labels
			var fresh []wframe[W]
			var succ []uint32
			var labs [][]uint64
			var inputs []bool
			var ids []uint64
			var rec []byte // a node's record in the edges
			var next []successor[W]
			var keys []string  // a state's maps' keys, encoding it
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
				fs := f.s.unpack()
				evs, env, err := safeEvents(sys, fs)
				if err != nil {
					report("a state the model can't step from", err.Error(), f.id)
				}
				if len(evs) > 1<<16 {
					halt(fmt.Sprintf("%d events in a state", len(evs)))
				}
				d := nodes.at(f.id).depth() + 1
				r := int(nodes.at(f.id).root)
				succ, labs, inputs = succ[:0], labs[:0], inputs[:0]
				// first every successor and its fingerprint, each one's slot touched (seenShard.touch), then their lookups:
				// the table's reads overlap
				next = next[:0]
				// succeed computes the i-th step's successor, its fingerprint and, in a stage, its labels; it says
				// whether the step published anything
				succeed := func(i int) (published bool) {
					e := evs[i]
					from := fs
					if st != nil || rd != nil {
						out = out[:0]
						from.sent = &out
					}
					s2, err := safeMove(sys, from, e, env)
					if err != nil { // a model that can't take the step: its path, and the step
						report("a step the model can't take", fmt.Sprintf("%s: %v", e.EventName(), err), f.id)
						return false
					}
					s2.sent = nil
					fp := fingerprintOf(&buf, box, &keys, s2)
					touched ^= seen[fp[0]%seenShards].touch(fp)
					still := e.Kind == "answer" && s2.Running[e.Member] != nil && len(s2.Running) == len(fs.Running) &&
						queuedCount(s2) == queuedCount(fs)
					next = append(next, successor[W]{s: s2, f: fp, idx: i, still: still})
					if st != nil {
						var in bool
						ids, in = st.edge(e, env, out, fs.World, s2.World, ids)
						// a failure is the whole's budget, not the stage's: another stage may have spent it, so the stage
						// must come to rest without it, as without its inputs
						in = in || s2.Faults > fs.Faults && planted != plantedOwnBudget
						labs, inputs = append(labs, slices.Clone(ids)), append(inputs, in)
					}
					return len(out) > 0
				}
				// the reduction: one candidate member's answers alone, if none publishes where its footprint says it
				// may not and none shows a label (an invisible step)
				var alone []int
				if rd != nil {
					cands, err := rd.candidates(sys, fs, env)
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
							if !ok || st != nil && (inputs[k] || slices.ContainsFunc(labs[k], func(l uint64) bool { return l != 0 })) {
								ok = false
							}
						}
						if ok && len(next) == len(alone) {
							break
						}
						alone, next, labs, inputs = alone[:0], next[:0], labs[:0], inputs[:0]
					}
				}
				if len(alone) == 0 {
					for i := range evs {
						succeed(i)
					}
				}
				insertAll := func(from int) (old bool) {
					for k := from; k < len(next); k++ {
						x := &next[k]
						id, isNew := insert(x.f, x.s, f.id, x.idx, d, r, w)
						succ = append(succ, id)
						if isNew {
							fresh = append(fresh, wframe[W]{s: pack(x.s, &qb), id: id})
						} else if x.still {
							old = true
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
				} else if len(alone) > 0 {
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
						for _, id := range labs[k] {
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

	for w, l := range logs {
		var err error
		if edges[w], err = l.bytes(sp); err != nil {
			halt(err.Error())
		}
	}
	logs = nil
	n := int(count.Load())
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
	rep.Edges, rep.Reduced = int(nedges.Load()), int(reduced.Load())

	// the fingerprints are done with: the backward pass's arrays take their place, not their place and theirs
	for i := range seen {
		seen[i].tab = nil
		seen[i].view.Store(nil)
	}
	runtime.GC()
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
		kept := &Explored[W]{stage: st.Stage, nodes: nodes, worlds: st.worlds, sp: sp, rep: rep}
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
func queuedCount[W any](s SysState[W]) int {
	n := 0
	for _, q := range s.Queues {
		n += len(q)
	}
	return n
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
// model's effect (events asks each running member's next outcomes) or of the outside an error.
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
// steps' names and the state it ends in.
func wholePath[W any](sys *System[W], nodes *wnodes, id uint32) string {
	var idx []uint16
	for i := id; nodes.at(i).parent != i; i = nodes.at(i).parent {
		idx = append(idx, nodes.at(i).via)
	}
	slices.Reverse(idx)
	s := SysState[W]{World: sys.Initial[nodes.at(id).root]}
	var b strings.Builder
	for n, i := range idx {
		e := sys.events(s)[i]
		fmt.Fprintf(&b, "  %d. %s", n+1, e.EventName())
		if e.Name != "" && e.Kind != "env" {
			fmt.Fprintf(&b, " (%s)", e.Name)
		}
		b.WriteString("\n")
		s = sys.move(s, e)
	}
	js, _ := json.MarshalIndent(s, "  ", "  ")
	fmt.Fprintf(&b, "  the state:\n  %s", js)
	return b.String()
}
