package kvasir

import (
	"bytes"
	"cmp"
	"encoding/binary"
	"fmt"
	"hash/maphash"
	"maps"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"unsafe"
)

// A compositional proof of a System too large to explore at once (GUIDE.md, "Stages"):
// the system cut into stages along its events, each stage explored on its own, the stage after it fed only what it
// showed. A stage is a System of some of the members over the same world type: the first with the outside's events,
// the shared clock among them, and the crash; each later one with its own outside, and, as its outside too, the steps
// of the stage before it that the stages after it can see (its Interface: Env's events with Input).
//
// What a stage shows is a step's label: the crash, if the step is one; the shared clock's event, if it is one (each
// stage does to its own part of the world what that event does); the events it published that a later stage takes or
// hears (Shows). Every other step is internal. The Interface is the language of those labels, over every path the
// stage can take, as a minimal deterministic automaton: so a later stage sees every sequence of labels the stage
// before it can produce, in every interleaving with its own steps, and no other. A state of the automaton where the
// stage before can be at rest, nothing queued, nothing running and its outside done, has an end step (Edge.Label -1)
// into a sink that holds what that stage leaves (Obs): the last stage checks the whole cycle's conditions at rest on
// its own world with every earlier stage's part taken from the sink.
//
// This is the whole system's exploration, without its product, when:
//   - the stages are acyclic: an event a stage publishes reaches a member of an earlier stage, or its Carried, only to
//     do nothing (each stage checks every event another stage published that it never hears from the stage before, in
//     every one of its states: Stage.Ignores; that it publishes the same event itself exempts nothing, as the other
//     stage's copy still reaches it);
//   - a later stage's part of the world changes only by its own members, its own outside, and the events and clock the
//     labels carry;
//   - the crash is one for all: the first stage's crash may come while it is idle (IdleCrash), and a later stage
//     crashes only on that label (Crashes negative).
//
// "Comes to rest" is checked per stage without the stage before's events (Input): once they stop, the stage reaches
// rest on its own; the stage before always stops (its own check), so every state of the whole can reach rest. And
// without spending a failure (Faults, BoundFaults): the budget is the whole's and each stage has a copy of it, so a
// stage that reaches rest only by failing is stuck where another stage failed first.

// Stage is a stage of a compositional proof.
type Stage[W any] struct {
	Sys *System[W]
	// Shared says an event of the outside is the shared clock's, carried to later stages as a label.
	Shared func(Msg) bool
	// Shows says a published event is seen by a later stage, as the label carries it: before is the world just before
	// it was carried. nil: the last stage.
	Shows func(before W, m Msg) (Msg, bool)
	// Signals are the changes a step made to the stage's part of the world that a later stage reads (not an event: a
	// row it reads, in the code), carried with the step's label as events of their own type, which the later stage's
	// Carried applies to its copy. nil: none.
	Signals func(before, after W) []Msg
	// Obs is the stage's part of a world at rest, what the last stage reads of it. nil: the last stage.
	Obs func(W) W
	// Ignores are the events other stages published that this one never hears from the stage before (whether it
	// publishes the same event itself or not): each must change nothing here, in every
	// state (Carried leaves the world as it is, a member that takes it ends its run at once, doing nothing).
	Ignores []Msg
	// Harmless says whether an ignored event's change to the world (before → after) is one the conditions can't tell
	// from none: a change only ever toward what they require (in the reference system, Saga writing its page again on an event
	// it takes only to write it). nil: an ignored event must change nothing.
	//
	// Asked of the world after every step of the event's runs, not of their ends alone: each is a state of the whole. And
	// a crash may cut such a run, with the failures left enough to kill the event: its dead event is one no stage hears,
	// so that is refused (the event must then reach this stage as an input).
	Harmless func(before, after W) bool
	// IgnoredCrashes is how many crashes may cut an ignored event's run (0: one), the whole's: a stage whose crash comes
	// with a label (Crashes negative) doesn't know it. Read with Harmless alone: without it no such run can be cut.
	IgnoredCrashes int
	// Weight is how many states of the stages before a state of this one stands for (nil: one): with the stage
	// before's Interface.Weight of its place in it, the stages so far bound how many states the whole would have,
	// explored at once (StageReport's Whole).
	Weight func(SysState[W]) float64
	// To are the stages after this one, each shown only what it takes (an Interface each, from the one exploration:
	// CheckStageTo), so a stage's events cross only the stages that take them, not every stage between (the stages a
	// graph, not a chain). Empty: one audience, Shows and Signals.
	To []Audience[W]
}

// Audience is what a stage shows one stage after it: as Stage's Shows and Signals. Own: only the events the stage's
// own steps published, not those of its inputs (which the audience has from the stages that published them).
type Audience[W any] struct {
	Shows   func(before W, m Msg) (Msg, bool)
	Signals func(before, after W) []Msg
	Own     bool
}

// Label is what a step of a stage shows the stages after it.
type Label struct {
	Crash bool   `json:"crash,omitempty"`
	Env   string `json:"env,omitempty"` // the shared clock's event, by its type
	Msgs  []Msg  `json:"msgs,omitempty"`
}

// Edge is a step of an Interface: a label's (by its index in Labels), or with Label -1 the stage coming to rest.
type Edge struct {
	Label, To int
}

// Interface is what a stage shows the stages after it: a minimal deterministic automaton over its labels.
type Interface[W any] struct {
	Start  int
	Next   [][]Edge // by state
	End    []int    // by state, the index in Obs of a sink's world at rest, else -1
	Labels []Label  // by index, the first unused (the internal step)
	Obs    []W
	// Published are the events the stage published, each once: Produced and Inputs together.
	Published []Msg
	// Produced are the events the stage's own steps published (its members', their dead events, its own outside's), each
	// once; Inputs those its input steps carried (the stages before's events, published again here). An event may be in
	// both.
	Produced, Inputs []Msg
	// Raw is the automaton's states before it was made minimal.
	Raw int
	// Weight is, by state, the states of the stages so far (each with its Weight) that may stand at it: for every
	// path of labels into it, every state the stage may be in after that path.
	Weight []float64
	// Whole is the sum of the stage's states' Weight: at most the states of the stages so far explored at once (each
	// of those is a state of every stage, agreeing on the labels between them; the sum also counts combinations that
	// agree on an automaton state but not on the path into it, so it may count more).
	Whole float64
}

// CheckStage explores a stage: CheckWhole's checks, and its Interface (when it has Obs).
func CheckStage[W any](o Whole, s Stage[W]) (WholeReport, *Interface[W], error) {
	rep, ifaces, err := CheckStageTo(o, s)
	var iface *Interface[W]
	if len(ifaces) > 0 {
		iface = ifaces[0]
	}
	return rep, iface, err
}

// CheckStageTo explores a stage: CheckWhole's checks, and its Interface for each audience (Stage.To, or the one of
// Shows and Signals).
func CheckStageTo[W any](o Whole, s Stage[W]) (WholeReport, []*Interface[W], error) {
	rep, ifaces, _, err := checkStage(o, s, false)
	return rep, ifaces, err
}

// CheckStageKept is CheckStageTo, and what its exploration found kept for Explored.CheckIgnores: the stage checked
// again with other events to ignore, without exploring it again.
func CheckStageKept[W any](o Whole, s Stage[W]) (WholeReport, []*Interface[W], *Explored[W], error) {
	return checkStage(o, s, true)
}

func checkStage[W any](o Whole, s Stage[W], keep bool) (WholeReport, []*Interface[W], *Explored[W], error) {
	st := &stage[W]{Stage: s, labels: map[string]int{"": 0}, labelList: []Label{{}}, obs: map[string]int{},
		published: map[string]Msg{}, produced: map[string]Msg{}, inputs: map[string]Msg{}, keep: keep, seeds: [2]maphash.Seed{maphash.MakeSeed(), maphash.MakeSeed()}}
	rep, ifaces, err := explore(o, s.Sys, st)
	return rep, ifaces, st.kept, err
}

// audiences are the stage's audiences: To, or one of Shows and Signals.
func (st *stage[W]) audiences() []Audience[W] {
	if len(st.To) > 0 {
		return st.To
	}
	return []Audience[W]{{Shows: st.Shows, Signals: st.Signals}}
}

type stage[W any] struct {
	Stage[W]
	weights   []float64 // by node, when Weight is set
	whole     float64
	mu        sync.Mutex
	labels    map[string]int
	labelList []Label
	obs       map[string]int
	obsList   []W
	published map[string]Msg
	produced  map[string]Msg // the events the stage's own steps published
	inputs    map[string]Msg // the events its input steps carried
	keep      bool           // keep what CheckStageKept returns
	kept      *Explored[W]   // and it, once explored
	checked   checkedWorlds
	scratch   sync.Pool       // of *scratch[W], for the ignored events' checks
	seeds     [2]maphash.Seed // of the worlds' fingerprints in checked
}

// visit checks a new state of the stage: the events it must ignore, and, at rest, what it leaves.
func (st *stage[W]) visit(s SysState[W], id uint32, ends *[]byte, report func(name, why string, id uint32)) {
	wt := 1.0
	if st.Weight != nil {
		wt = st.Weight(s)
	}
	st.mu.Lock()
	st.whole += wt
	if st.Obs != nil {
		for int(id) >= len(st.weights) {
			st.weights = append(st.weights, make([]float64, max(len(st.weights), 1024))...)
		}
		st.weights[id] = wt
	}
	st.mu.Unlock()
	if len(st.Ignores) > 0 {
		// the checks read only the world, and many states share one (their queues and runs apart): each world once
		sc, _ := st.scratch.Get().(*scratch[W])
		if sc == nil {
			sc = new(scratch[W])
		}
		sc.wb = sc.worldBytes(sc.wb, s.World) // the world's bytes, once for every ignored event
		if st.checked.add(fingerprint{maphash.Bytes(st.seeds[0], sc.wb), maphash.Bytes(st.seeds[1], sc.wb) | 1}) {
			for _, m := range st.Ignores {
				if err := st.Sys.ignores(s.World, sc, m, st.Harmless, st.IgnoredCrashes); err != nil {
					report("ignores "+m.Type+" "+m.ID, err.Error(), id)
				}
			}
		}
		st.scratch.Put(sc)
	}
	if st.Obs == nil || !s.Settled() || st.Sys.Env != nil && len(st.Sys.Env(s.World)) > 0 {
		return
	}
	key := string(appendState(nil, st.Obs(s.World)))
	st.mu.Lock()
	o, ok := st.obs[key]
	if !ok {
		o = len(st.obsList)
		st.obs[key] = o
		st.obsList = append(st.obsList, st.Obs(s.World))
	}
	st.mu.Unlock()
	*ends = binary.AppendUvarint(*ends, uint64(id))
	*ends = binary.AppendUvarint(*ends, uint64(o))
}

// died says m is the dead event of a member of sys: its own even where the crash that killed it came with an input (the
// stage before's label), for no other stage publishes it.
func (sys *System[W]) died(m Msg) bool {
	if m.Type != DeadType || planted == plantedDeadIsInput {
		return false
	}
	d, _ := m.Data.(map[string]any)
	consumer, _ := d["consumer"].(string)
	return consumer != "" && slices.ContainsFunc(sys.Members, func(mb Member[W]) bool { return mb.qname() == consumer })
}

// edge is the label of the step e for each audience (env: the state's outside's events; out: what the step
// published), each its index, and whether the step is an input.
func (st *stage[W]) edge(e SysEvent, env []EnvEvent[W], out []sent[W], before, after W, ids []uint64) ([]uint64, bool) {
	var base Label
	var input bool
	var tick *Msg
	switch e.Kind {
	case "crash":
		base.Crash = true
	case "env":
		ev := env[e.Index]
		base.Crash, input = ev.Crash, ev.Input
		if st.Shared != nil && ev.Msg.Type != "" && st.Shared(ev.Msg) {
			base.Env, tick = ev.Msg.Type, &env[e.Index].Msg
		}
	}
	var key []byte
	for k := range out {
		key = appendOf(key[:0], &out[k].msg)
		st.mu.Lock()
		if _, ok := st.published[string(key)]; !ok {
			st.published[string(key)] = out[k].msg
		}
		by := st.produced
		if input && !st.Sys.died(out[k].msg) {
			by = st.inputs
		}
		if _, ok := by[string(key)]; !ok {
			by[string(key)] = out[k].msg
		}
		st.mu.Unlock()
	}
	ids = ids[:0]
	for _, a := range st.audiences() {
		l := base
		for _, p := range out {
			if tick != nil && p.msg.Type == tick.Type && p.msg.ID == tick.ID {
				continue
			}
			if a.Shows == nil || a.Own && input && !st.Sys.died(p.msg) {
				continue
			}
			if m, ok := a.Shows(p.before, p.msg); ok {
				l.Msgs = append(l.Msgs, m)
			}
		}
		if a.Signals != nil {
			l.Msgs = append(l.Msgs, a.Signals(before, after)...)
		}
		if !l.Crash && l.Env == "" && len(l.Msgs) == 0 {
			ids = append(ids, 0)
			continue
		}
		key := string(appendState(nil, l))
		st.mu.Lock()
		id, ok := st.labels[key]
		if !ok {
			id = len(st.labelList)
			st.labels[key] = id
			st.labelList = append(st.labelList, l)
		}
		st.mu.Unlock()
		ids = append(ids, uint64(id))
	}
	return ids, input
}

// build makes the stage's Interface from its n nodes, their labelled edges and its states at rest.
func (st *stage[W]) build(sp *spill, n int, nodes *wnodes, recs *records, ends [][]byte, memory int) ([]*Interface[W], error) {
	var out []*Interface[W]
	for a := range st.audiences() {
		iface, err := st.buildFor(sp, a, n, nodes, recs, ends, memory)
		if err != nil {
			return nil, err
		}
		out = append(out, iface)
	}
	return out, nil
}

// sortedMsgs are the events of a set, in the order of their encodings.
func sortedMsgs(set map[string]Msg) []Msg {
	keys := slices.Sorted(maps.Keys(set))
	out := make([]Msg, len(keys))
	for i, k := range keys {
		out[i] = set[k]
	}
	return out
}

// buildFor makes the Interface the stage shows its a-th audience; its arrays by node and by edge spilled with sp;
// memory is what its closures may mark their nodes in (0: subsetMemory).
func (st *stage[W]) buildFor(sp *spill, a, n int, nodes *wnodes, recs *records, ends [][]byte, memory int) (*Interface[W], error) {
	iface := &Interface[W]{Labels: st.labelList, Obs: st.obsList, Whole: st.whole}
	iface.Published, iface.Produced, iface.Inputs = sortedMsgs(st.published), sortedMsgs(st.produced), sortedMsgs(st.inputs)
	if st.Obs == nil {
		return iface, nil
	}
	weights := st.weights[:n]
	workers := recs.workers
	// Canonical numbering: workers discover labels and observations in any order, so their indices (and a subset
	// construction that took them in map order) would number the automaton differently run to run. The labels (the
	// internal step stays 0) and the observations are put in the order of their encodings, and the construction
	// below takes each state's labels and ends in that order, so the same exploration gives the same Interface.
	labRank := make([]uint32, len(st.labelList))
	{
		order := make([]int, 0, len(st.labelList))
		keys := make([][]byte, len(st.labelList))
		for i := 1; i < len(st.labelList); i++ {
			order = append(order, i)
			keys[i] = appendState(nil, st.labelList[i])
		}
		slices.SortFunc(order, func(a, b int) int { return bytes.Compare(keys[a], keys[b]) })
		iface.Labels = append(make([]Label, 0, len(st.labelList)), st.labelList[0])
		for r, i := range order {
			labRank[i] = uint32(r + 1)
			iface.Labels = append(iface.Labels, st.labelList[i])
		}
	}
	obsRank := make([]int32, len(st.obsList))
	{
		keys := make([]string, len(st.obsList))
		for k, i := range st.obs {
			keys[i] = k
		}
		order := make([]int, len(st.obsList))
		for i := range order {
			order[i] = i
		}
		slices.SortFunc(order, func(a, b int) int { return strings.Compare(keys[a], keys[b]) })
		iface.Obs = make([]W, 0, len(st.obsList))
		for r, i := range order {
			obsRank[i] = int32(r)
			iface.Obs = append(iface.Obs, st.obsList[i])
		}
	}

	// the arrays below, released once the interface is built (spilled: unmapped). The steps by node, forward, in two:
	// the internal ones (ioff, ito), which the closures walk, nearly every step; the labelled ones (loff, lto, llab,
	// the labels by rank), which a subset's moves read. Spilled, the closures read ito at random: kept apart from the
	// labels, it is the one large array they touch (four bytes a step, not eight). Two passes over the records, each
	// worker's log at once (tail.go): one counts each node's steps, one writes them; a node's steps are one record, so
	// the writes to its range are one goroutine's, in the record's order, the arrays the same as one pass after the
	// other would make
	var ioff, loff []uint64
	var ito, lto, llab []uint32
	var stamps [][]uint32
	var end []int32
	defer func() {
		release(sp, ioff)
		release(sp, loff)
		release(sp, ito)
		release(sp, lto)
		release(sp, llab)
		for _, s := range stamps {
			release(sp, s)
		}
		release(sp, end)
	}()
	var err error
	if ioff, err = spillArray[uint64](sp, n+1); err != nil {
		return nil, err
	}
	if loff, err = spillArray[uint64](sp, n+1); err != nil {
		return nil, err
	}
	recs.eachRecord(func(rec []byte, from uint32, labs []uint64) {
		var i, l uint64
		recs.decode(rec, labs, func(_, _ uint32, _ bool, labs []uint64) {
			if labs[a] == 0 {
				i++
			} else {
				l++
			}
		})
		ioff[from+1], loff[from+1] = i, l
	})
	prefixSums(ioff, workers)
	prefixSums(loff, workers)
	if ito, err = spillArray[uint32](sp, int(ioff[n])); err != nil {
		return nil, err
	}
	if lto, err = spillArray[uint32](sp, int(loff[n])); err != nil {
		return nil, err
	}
	if llab, err = spillArray[uint32](sp, int(loff[n])); err != nil {
		return nil, err
	}
	recs.eachRecord(func(rec []byte, from uint32, labs []uint64) {
		i, l := ioff[from], loff[from]
		recs.decode(rec, labs, func(_, t uint32, _ bool, labs []uint64) {
			if labs[a] == 0 {
				ito[i] = t
				i++
			} else {
				lto[l], llab[l] = t, labRank[labs[a]]
				l++
			}
		})
	})
	if end, err = spillArray[int32](sp, n); err != nil {
		return nil, err
	}
	parallelRange(n, workers, func(lo, hi int) {
		for i := lo; i < hi; i++ {
			end[i] = -1
		}
	})
	for _, e := range ends {
		for len(e) > 0 {
			id, k := binary.Uvarint(e)
			e = e[k:]
			o, k := binary.Uvarint(e)
			e = e[k:]
			end[id] = obsRank[o]
		}
	}

	// the subset construction over the internal steps' closures. The states to expand go by batches: each state's
	// moves, their closures, keys and weights at once, then the batch's targets numbered in the batch's order, each
	// state's in its labels' order, as expanding one state after the other numbers them, so the automaton is the same.
	// A closure marks the nodes it reached in an array of its own (stamp, four bytes a node): as many closures at once
	// as such arrays fit in memory (subsetMemory), each on one worker; when one fits (a stage of hundreds of millions
	// of states), one closure at a time on every worker (wideClosure), and a set's moves read by chunks at once
	sw := max(1, min(workers, cmp.Or(memory, subsetMemory)/(4*max(n, 1))))
	var wide *wideClosure
	if sw == 1 && workers > 1 {
		wide = newWideClosure(n, workers, ioff, ito)
	} else {
		stamps = make([][]uint32, sw)
		for k := range stamps {
			if stamps[k], err = spillArray[uint32](sp, n); err != nil {
				return nil, err
			}
		}
	}
	type closer struct {
		stamp      []uint32
		gen        uint32
		set, stack []uint32
	}
	closure := func(c *closer, seeds []uint32) []uint32 {
		if wide != nil {
			return wide.closure(seeds, planted != plantedNoClosure)
		}
		c.gen++
		gen, stamp := c.gen, c.stamp
		set, stack := c.set[:0], c.stack[:0]
		for _, s := range seeds {
			if stamp[s] != gen {
				stamp[s] = gen
				stack = append(stack, s)
			}
		}
		for len(stack) > 0 {
			v := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			set = append(set, v)
			for k := ioff[v]; k < ioff[v+1] && planted != plantedNoClosure; k++ {
				if t := ito[k]; stamp[t] != gen {
					stamp[t] = gen
					stack = append(stack, t)
				}
			}
		}
		c.stack = stack
		c.set = set
		slices.Sort(set)
		return slices.Clone(set)
	}
	seed0, seed1 := maphash.MakeSeed(), maphash.MakeSeed()
	// a subset is known by 128 bits of its nodes' bytes, as a state by its fingerprint
	type subset struct {
		set []uint32
		key [2]uint64
		wt  float64
	}
	subsetOf := func(set []uint32) subset {
		b := unsafe.Slice((*byte)(unsafe.Pointer(unsafe.SliceData(set))), 4*len(set))
		x := subset{set: set, key: [2]uint64{maphash.Bytes(seed0, b), maphash.Bytes(seed1, b)}}
		for _, v := range set {
			x.wt += weights[v]
		}
		return x
	}
	type move struct {
		label uint32
		to    subset
	}
	type expansion struct {
		moves []move
		obs   []int
	}
	expand := func(c *closer, set []uint32) expansion {
		// a set's moves and ends, by chunks of it (at once when the closures are wide), put together in the chunks'
		// order: each label's targets in the set's order, as one pass over it lists them
		w := 1
		if wide != nil {
			w = workers
		}
		_, chunks := chunking(len(set), w)
		cmoves, cobs := make([]map[uint32][]uint32, chunks), make([]map[int]bool, chunks)
		parallelChunks(len(set), w, func(c, lo, hi int) {
			moves := map[uint32][]uint32{}
			obs := map[int]bool{}
			for _, v := range set[lo:hi] {
				if end[v] >= 0 {
					obs[int(end[v])] = true
				}
				for k := loff[v]; k < loff[v+1]; k++ {
					moves[llab[k]] = append(moves[llab[k]], lto[k])
				}
			}
			cmoves[c], cobs[c] = moves, obs
		})
		moves, obs := cmoves[0], cobs[0]
		for k := 1; k < chunks; k++ {
			for l, ts := range cmoves[k] {
				moves[l] = append(moves[l], ts...)
			}
			for o := range cobs[k] {
				obs[o] = true
			}
		}
		var x expansion
		for _, l := range slices.Sorted(maps.Keys(moves)) {
			x.moves = append(x.moves, move{l, subsetOf(closure(c, moves[l]))})
		}
		x.obs = slices.Sorted(maps.Keys(obs))
		return x
	}
	// the initial worlds' nodes are the first ones, numbered before the workers start (explore)
	var roots []uint32
	for i := range min(n, len(st.Sys.Initial)) {
		if nodes.at(uint32(i)).parent == uint32(i) {
			roots = append(roots, uint32(i))
		}
	}
	index := map[[2]uint64]int{}
	var next [][]Edge
	var dend []int
	var dweight []float64
	var sets [][]uint32 // by state, until it is expanded
	intern := func(x subset) int {
		if id, ok := index[x.key]; ok {
			return id
		}
		id := len(next)
		index[x.key] = id
		next = append(next, nil)
		dend = append(dend, -1)
		dweight = append(dweight, x.wt)
		sets = append(sets, x.set)
		return id
	}
	sinks := map[int]int{}
	sink := func(o int) int {
		if id, ok := sinks[o]; ok {
			return id
		}
		id := len(next)
		sinks[o] = id
		next = append(next, nil)
		dend = append(dend, o)
		dweight = append(dweight, 0)
		sets = append(sets, nil)
		return id
	}
	closers := make([]closer, sw)
	for k := range stamps {
		closers[k].stamp = stamps[k]
	}
	intern(subsetOf(closure(&closers[0], roots)))
	batch := 1
	if sw > 1 {
		batch = 4 * sw
	}
	for d := 0; d < len(next); {
		hi := min(len(next), d+batch)
		xs := make([]expansion, hi-d)
		var taken atomic.Int64
		work := func(c *closer) {
			for {
				k := d + int(taken.Add(1)-1)
				if k >= hi {
					return
				}
				if dend[k] < 0 {
					xs[k-d] = expand(c, sets[k])
					sets[k] = nil // done with: the sets already expanded are not kept to the end
				}
			}
		}
		if g := min(sw, hi-d); g == 1 {
			work(&closers[0])
		} else {
			var wg sync.WaitGroup
			for k := range g {
				wg.Add(1)
				go func() {
					defer wg.Done()
					work(&closers[k])
				}()
			}
			wg.Wait()
		}
		for k := d; k < hi; k++ {
			if dend[k] >= 0 {
				continue
			}
			var es []Edge
			for _, m := range xs[k-d].moves {
				es = append(es, Edge{Label: int(m.label), To: intern(m.to)})
			}
			for _, o := range xs[k-d].obs {
				es = append(es, Edge{Label: -1, To: sink(o)})
			}
			next[k] = es
		}
		d = hi
	}
	iface.Raw = len(next)
	var class []int
	iface.Start, iface.Next, iface.End, class = minimize(0, next, dend)
	iface.Weight = make([]float64, len(iface.Next))
	for raw, c := range class {
		iface.Weight[c] += dweight[raw]
	}
	return iface, nil
}

// subsetMemory is the memory the subset construction's closures mark their nodes in, at once: an array of four bytes a
// node each (buildFor).
const subsetMemory = 1 << 30

// minimize is the minimal automaton of a deterministic one (Moore's refinement: states apart while their ends, or
// their steps' labels and targets' classes, differ).
func minimize(start int, next [][]Edge, end []int) (int, [][]Edge, []int, []int) {
	class := make([]int, len(next))
	for i := range class {
		class[i] = end[i] + 1
	}
	// a state's signature: its class, then its steps' labels and their targets' classes, sorted, as varints; computed by
	// chunks of states at once, then numbered in the states' order (the classes the same as one state after the other)
	keys := make([][]byte, len(next))
	workers := runtime.GOMAXPROCS(0)
	for count := -1; ; {
		parallelRange(len(next), workers, func(lo, hi int) {
			var pairs [][2]int
			for i := lo; i < hi; i++ {
				pairs = pairs[:0]
				for _, e := range next[i] {
					pairs = append(pairs, [2]int{e.Label, class[e.To]})
				}
				slices.SortFunc(pairs, func(a, c [2]int) int {
					if a[0] != c[0] {
						return cmp.Compare(a[0], c[0])
					}
					return cmp.Compare(a[1], c[1])
				})
				b := binary.AppendVarint(keys[i][:0], int64(class[i]))
				for _, p := range pairs {
					b = binary.AppendVarint(b, int64(p[0]))
					b = binary.AppendVarint(b, int64(p[1]))
				}
				keys[i] = b
			}
		})
		sigs := map[string]int{}
		nc := make([]int, len(next))
		for i, k := range keys {
			c, ok := sigs[string(k)]
			if !ok {
				c = len(sigs)
				sigs[string(k)] = c
			}
			nc[i] = c
		}
		class = nc
		if len(sigs) == count || planted == plantedMinimize && count >= 0 {
			break
		}
		count = len(sigs)
	}
	n := 0
	for _, c := range class {
		n = max(n, c+1)
	}
	mnext, mend := make([][]Edge, n), make([]int, n)
	done := make([]bool, n)
	for i, es := range next {
		c := class[i]
		if done[c] {
			continue
		}
		done[c] = true
		mend[c] = end[i]
		seen := map[Edge]bool{}
		for _, e := range es {
			me := Edge{Label: e.Label, To: class[e.To]}
			if !seen[me] {
				seen[me] = true
				mnext[c] = append(mnext[c], me)
			}
		}
		slices.SortFunc(mnext[c], func(a, b Edge) int {
			if a.Label != b.Label {
				return a.Label - b.Label
			}
			return a.To - b.To
		})
	}
	return class[start], mnext, mend, class
}

// ignores says m, another stage's event, changes nothing in w: Carried leaves w as it is, and every member that takes
// it, each pod of a queue that is shared (Shares), ends its run at once and well, publishing nothing and leaving w as
// it is. Each of these is a step of the whole on its own, so each is compared with w on its own: a change that a later
// step undoes is seen in between by every other member and every condition. With harmless, a member's run of it may go on
// (its commands, every answer each may get) as long as it publishes nothing and every way it ends leaves w as it is or
// changed harmlessly, whatever the crashes cut (crashes). sc.wb is w's bytes (sc.worldBytes); the rest of sc it reuses.
func (sys *System[W]) ignores(w W, sc *scratch[W], m Msg, harmless func(before, after W) bool, crashes int) error {
	sc.out = sc.out[:0]
	clear(sc.queues)
	clear(sc.running)
	if sc.queues == nil {
		sc.queues, sc.running = map[string][]queued{}, map[string]*running{}
	}
	s := SysState[W]{World: w, Queues: sc.queues, Running: sc.running, sent: &sc.out}
	sys.publish(&s, m)
	if harmless != nil {
		return sys.ignoresHarmlessly(w, sc, s, harmless, max(crashes, 1), 0)
	}
	changed := func(after W) bool {
		sc.buf = sc.worldBytes(sc.buf, after)
		return !bytes.Equal(sc.buf, sc.wb)
	}
	if sys.Carried != nil && changed(s.World) {
		return fmt.Errorf("it changes the world as it is carried")
	}
	for _, mb := range sys.Members {
		q := s.Queues[mb.qname()]
		if len(q) == 0 { // its queue doesn't take it
			continue
		}
		one := SysState[W]{World: w, Queues: map[string][]queued{mb.qname(): q}, Running: map[string]*running{}, sent: &sc.out}
		n := sys.move(one, SysEvent{Kind: "deliver", Member: mb.name})
		switch {
		case len(sc.out) > 1:
			return fmt.Errorf("a run of it published %s", sc.out[1].msg.Type)
		case len(n.Running) > 0:
			return fmt.Errorf("%s's run of it goes on", mb.name)
		case len(n.Queues) > 0: // it waits or fails: back in the queue
			return fmt.Errorf("%s's run of it doesn't end well: the event comes back", mb.name)
		case changed(n.World):
			return fmt.Errorf("%s's run of it changes the world", mb.name)
		}
	}
	return nil
}

// ignoresHarmlessly runs the members' runs of an ignored event every way they may go (deliveries, every answer, up to
// crashes crashes, no outside event) and checks each world on the way. A crash only cuts this event's runs: what it does to
// the stage's own is the stage's exploration's.
func (sys *System[W]) ignoresHarmlessly(w W, sc *scratch[W], s SysState[W], harmless func(before, after W) bool,
	crashes, depth int) error {
	if depth > 1000 {
		return fmt.Errorf("a run of it doesn't end")
	}
	var evs []SysEvent
	for _, e := range sys.eventsIn(s, nil) { // no outside: its events are not taken
		if e.Kind == "deliver" || e.Kind == "answer" {
			evs = append(evs, e)
		}
	}
	if sc.buf = sc.worldBytes(sc.buf, s.World); !bytes.Equal(sc.buf, sc.wb) && !harmless(w, s.World) {
		return fmt.Errorf("it changes the world")
	}
	if len(evs) == 0 {
		if len(s.Running) > 0 {
			return fmt.Errorf("a run of it is stuck")
		}
		return nil
	}
	if len(s.Running) > 0 && s.Crashes < crashes && planted != plantedNoCrashIgnored {
		evs = append(evs, SysEvent{Kind: "crash"})
	}
	for _, e := range evs {
		n := sys.move(s, e)
		if len(sc.out) > 1 {
			return fmt.Errorf("a run of it published %s", sc.out[1].msg.Type)
		}
		if n.Queues == nil {
			n.Queues = map[string][]queued{}
		}
		if n.Running == nil {
			n.Running = map[string]*running{}
		}
		if err := sys.ignoresHarmlessly(w, sc, n, harmless, crashes, depth+1); err != nil {
			return err
		}
	}
	return nil
}

// scratch is what the checks of ignored events reuse from one to the next, one goroutine's at a time: a world's
// place on the heap to read its bytes without boxing it (appendOf), the bytes of the world checked and of another,
// what a run published, the bus's maps of the first state.
type scratch[W any] struct {
	world   W
	wb, buf []byte
	out     []sent[W]
	queues  map[string][]queued
	running map[string]*running
}

// worldBytes is b with w's bytes in place of its own.
func (sc *scratch[W]) worldBytes(b []byte, w W) []byte {
	sc.world = w
	b = appendOf(b[:0], &sc.world)
	var zero W
	sc.world = zero // nothing kept from it
	return b
}
