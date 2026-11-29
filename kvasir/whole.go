package kvasir

import (
	"cmp"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"hash/maphash"
	"runtime"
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
// A fingerprint is 128 bits of the state's bytes (fingerprint.go; two maphash seeds, 127 bits that count): two states
// taken for one is a chance of at most n²/2¹²⁸, 7·10⁻²⁴ at fifty million states (GUIDE.md, "Is the explorer right?").
type Whole struct {
	// MaxStates stops the exploration (the report says it is incomplete). Default 50,000,000.
	MaxStates int
	// MaxHeap stops it when the Go heap passes it, in bytes (0: no limit).
	MaxHeap uint64
	// Workers expand states at once. Default GOMAXPROCS.
	Workers int
	// Progress, if set, is called every million states.
	Progress func(WholeReport)
}

// WholeReport is what CheckWhole found.
type WholeReport struct {
	States, Edges, Settled int
	MaxDepth               int
	Complete               bool
	Stopped                string // why it stopped early
	Elapsed                time.Duration
	PeakHeap               uint64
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
	plantedCollisions = "fingerprints of 12 bits"
	plantedQueueFails = "a delivery skipped as a duplicate by its event, whatever its failures"
	plantedMinimize   = "the interface refined once"
	plantedNoClosure  = "the interface's subsets without their internal steps"
	// in the ignoring pass (ignoring.go)
	plantedReplayLeaves = "the ignoring pass's states without the leaves of the exploration's tree"
	// in the stage games (game_stages.go)
	plantedNoStop          = "the stage before never stops"
	plantedOutsideCycles   = "the outside's cycles allowed under every fairness"
	plantedNoIgnoring      = "the pipeline without its ignoring pass"
	plantedOwnEventsExempt = "the ignoring pass exempting every event a stage publishes itself"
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
}

func (n *wnodes) at(id uint32) *wnode {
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

// seenShards are the fingerprints seen, by shard, each with its own lock: an open-addressing table of 20 bytes a
// slot (a Go map takes about three times that), grown at three quarters full. A fingerprint is never zero (its last
// bit is set), so a zero slot is empty.
const seenShards = 256

type seenShard struct {
	mu   sync.Mutex
	fps  []fingerprint
	ids  []uint32
	used int
	_    [16]byte // apart from the next shard's lock
}

// lookup finds f, or adds it with the id next gives, under the shard's lock.
func (sh *seenShard) lookup(f fingerprint, next func() uint32) (uint32, bool) {
	sh.mu.Lock()
	defer sh.mu.Unlock()
	if 4*(sh.used+1) > 3*len(sh.fps) {
		sh.grow()
	}
	mask := uint64(len(sh.fps) - 1)
	for i := (f[0] >> 8) & mask; ; i = (i + 1) & mask {
		switch sh.fps[i] {
		case f:
			return sh.ids[i], false
		case fingerprint{}:
			id := next()
			sh.fps[i], sh.ids[i] = f, id
			sh.used++
			return id, true
		}
	}
}

func (sh *seenShard) grow() {
	fps, ids := sh.fps, sh.ids
	n := max(2*len(fps), 1024)
	sh.fps, sh.ids = make([]fingerprint, n), make([]uint32, n)
	mask := uint64(n - 1)
	for k, f := range fps {
		if f == (fingerprint{}) {
			continue
		}
		i := (f[0] >> 8) & mask
		for sh.fps[i] != (fingerprint{}) {
			i = (i + 1) & mask
		}
		sh.fps[i], sh.ids[i] = f, ids[k]
	}
}

// wframe is a state on the stack, packed (packed.go: its queues' runs once each, or the stack's memory is quadratic
// in the states where queues grow with the depth).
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
	maxStates := cmp.Or(o.MaxStates, 50_000_000)
	workers := cmp.Or(o.Workers, runtime.GOMAXPROCS(0))
	s1, s2 := maphash.MakeSeed(), maphash.MakeSeed()

	var (
		rep      WholeReport
		nodes    = &wnodes{chunks: make([]atomic.Pointer[[1 << chunkBits]wnode], maxStates>>chunkBits+2)}
		count    atomic.Uint32 // the nodes so far: the next one's id
		seen     [seenShards]seenShard
		maxDepth atomic.Int32
		deepest  atomic.Uint32
		stop     atomic.Bool
		stopped  string
		peak     atomic.Uint64
		// per worker, each node it expanded as varints: its id, its successors' count, then each successor's id less
		// its own (zigzag: a new state's id is close to its parent's, so about two bytes an edge)
		edges  = make([][]byte, workers)
		nedges atomic.Int64
		// a stage's: per worker, its nodes at rest as varints (the node, what it leaves)
		ends = make([][]byte, workers)
	)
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
	add := func(buf *[]byte, box *SysState[W], s SysState[W], from uint32, idx, d, r, w int) (uint32, bool) {
		*box = s
		*buf = appendOf((*buf)[:0], box)
		*box = SysState[W]{}
		f := fingerprint{maphash.Bytes(s1, *buf), maphash.Bytes(s2, *buf) | 1}
		if planted == plantedCollisions {
			f = fingerprint{f[0] & 0xfff, 1}
		}
		id, isNew := seen[f[0]%seenShards].lookup(f, func() uint32 { return count.Add(1) - 1 })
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

	// the stack: frames to expand; a worker waits on it while others still may push
	var (
		smu    sync.Mutex
		cond   = sync.NewCond(&smu)
		stack  []wframe[W]
		active int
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
			for {
				smu.Lock()
				for len(stack) == 0 && active > 0 && !stop.Load() {
					cond.Wait()
				}
				if len(stack) == 0 || stop.Load() {
					smu.Unlock()
					cond.Broadcast()
					return
				}
				f := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				active++
				smu.Unlock()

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
				for i, e := range evs {
					from := fs
					if st != nil {
						out = out[:0]
						from.sent = &out
					}
					s2, err := safeMove(sys, from, e, env)
					if err != nil { // a model that can't take the step: its path, and the step
						report("a step the model can't take", fmt.Sprintf("%s: %v", e.EventName(), err), f.id)
						continue
					}
					s2.sent = nil
					id, isNew := add(&buf, box, s2, f.id, i, d, r, w)
					succ = append(succ, id)
					if st != nil {
						var in bool
						ids, in = st.edge(e, env, out, fs.World, s2.World, ids)
						labs, inputs = append(labs, slices.Clone(ids)), append(inputs, in)
					}
					if isNew {
						fresh = append(fresh, wframe[W]{s: pack(s2, &qb), id: id})
					}
				}
				edges[w] = binary.AppendUvarint(edges[w], uint64(f.id))
				edges[w] = binary.AppendUvarint(edges[w], uint64(len(succ)))
				for k, to := range succ {
					edges[w] = binary.AppendVarint(edges[w], int64(to)-int64(f.id))
					if st != nil { // whether it is an input, then its label for each audience
						in := uint64(0)
						if inputs[k] {
							in = 1
						}
						edges[w] = binary.AppendUvarint(edges[w], in)
						for _, id := range labs[k] {
							edges[w] = binary.AppendUvarint(edges[w], id)
						}
					}
				}
				nedges.Add(int64(len(succ)))

				smu.Lock()
				stack = append(stack, fresh...)
				active--
				smu.Unlock()
				cond.Broadcast()
			}
		}()
	}
	wg.Wait()

	n := int(count.Load())
	rep.States, rep.MaxDepth, rep.Complete, rep.Stopped = n, int(maxDepth.Load()), !stop.Load(), stopped
	if !rep.Complete {
		rep.Deepest = wholePath(sys, nodes, deepest.Load())
	}
	// eachEdge calls f for every edge recorded, with a stage's: whether it is an input (an event of the stage before)
	// and its label for each audience
	audiences := 0
	if st != nil {
		audiences = len(st.audiences())
	}
	eachEdge := func(f func(from, to uint32, input bool, labs []uint64)) {
		labs := make([]uint64, audiences)
		for _, e := range edges {
			for len(e) > 0 {
				from, k := binary.Uvarint(e)
				e = e[k:]
				n, k := binary.Uvarint(e)
				e = e[k:]
				for range n {
					d, k := binary.Varint(e)
					e = e[k:]
					var input bool
					if st != nil {
						in, k := binary.Uvarint(e)
						e = e[k:]
						input = in == 1
						for a := range labs {
							labs[a], k = binary.Uvarint(e)
							e = e[k:]
						}
					}
					f(uint32(from), uint32(int64(from)+d), input, labs)
				}
			}
		}
	}
	rep.Edges = int(nedges.Load())

	// the fingerprints are done with: the backward pass's arrays take their place, not their place and theirs
	for i := range seen {
		seen[i].fps, seen[i].ids = nil, nil
	}
	runtime.GC()

	// a stage's interface, from its labelled edges, before the backward pass takes the memory
	var iface []*Interface[W]
	if st != nil && rep.Complete {
		iface = st.build(n, nodes, eachEdge, ends)
	}
	ends = nil

	// comes to rest: backwards from every settled state, over the expanded nodes' edges (in a stage, without the
	// stage before's events: it comes to rest on its own once they stop, compose.go)
	if rep.Complete {
		// 64 bits: past four billion edges (two billion states, at five to nine edges each) a 32-bit offset wraps
		cnt := make([]uint64, n+1)
		eachEdge(func(_, to uint32, input bool, _ []uint64) {
			if !input {
				cnt[to+1]++
			}
		})
		for i := 1; i <= n; i++ {
			cnt[i] += cnt[i-1]
		}
		preds := make([]uint32, cnt[n])
		fill := slices.Clone(cnt[:n])
		eachEdge(func(from, to uint32, input bool, _ []uint64) {
			if !input {
				preds[fill[to]] = from
				fill[to]++
			}
		})
		edges = nil
		rest := make([]bool, n)
		var queue []uint32
		for i := range n {
			if nodes.at(uint32(i)).settled() {
				rest[i] = true
				queue = append(queue, uint32(i))
				rep.Settled++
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
		stuck, stuckN := -1, 0
		for i, ok := range rest {
			if !ok {
				stuckN++
				if stuck < 0 || nodes.at(uint32(i)).depth() < nodes.at(uint32(stuck)).depth() {
					stuck = i
				}
			}
		}
		if stuck >= 0 {
			report("comes to rest", fmt.Sprintf("from this state nothing queued nor running can be reached (%d such states)",
				stuckN), uint32(stuck))
		}
	}
	heap()
	rep.PeakHeap, rep.Elapsed = peak.Load(), time.Since(start)

	if st != nil && st.keep {
		kept := &Explored[W]{stage: st.Stage, nodes: nodes, rep: rep}
		for _, v := range violations {
			if !v.ignores {
				kept.violations = append(kept.violations, v)
			}
		}
		st.kept = kept
	}
	rep, err := verdict(sys, rep, violations)
	return rep, iface, err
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
