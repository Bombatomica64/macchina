package kvasir

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"hash/maphash"
	"maps"
	"slices"
	"sort"
	"strings"
	"sync"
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
// rest on its own; the stage before always stops (its own check), so every state of the whole can reach rest.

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
	Harmless func(before, after W) bool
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
				if err := st.Sys.ignores(s.World, sc, m, st.Harmless); err != nil {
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
		if input {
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
			if a.Shows == nil || a.Own && input {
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
func (st *stage[W]) build(sp *spill, n int, nodes *wnodes, eachEdge func(func(from, to uint32, input bool, labs []uint64)), ends [][]byte) ([]*Interface[W], error) {
	var out []*Interface[W]
	for a := range st.audiences() {
		iface, err := st.buildFor(sp, a, n, nodes, eachEdge, ends)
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

// buildFor makes the Interface the stage shows its a-th audience; its arrays by node and by edge spilled with sp.
func (st *stage[W]) buildFor(sp *spill, a, n int, nodes *wnodes, eachEdge func(func(from, to uint32, input bool, labs []uint64)), ends [][]byte) (*Interface[W], error) {
	iface := &Interface[W]{Labels: st.labelList, Obs: st.obsList, Whole: st.whole}
	iface.Published, iface.Produced, iface.Inputs = sortedMsgs(st.published), sortedMsgs(st.produced), sortedMsgs(st.inputs)
	if st.Obs == nil {
		return iface, nil
	}
	weights := st.weights[:n]
	// the arrays below, released once the interface is built (spilled: unmapped). The steps by node, forward, in two:
	// the internal ones (ioff, ito), which the closures walk, nearly every step; the labelled ones (loff, lto, llab),
	// which a subset's moves read. Spilled, the closures read ito at random: kept apart from the labels, it is the one
	// large array they touch (four bytes a step, not eight)
	var ioff, loff, fill []uint64
	var ito, lto, llab, stamp []uint32
	var end []int32
	defer func() {
		release(sp, ioff)
		release(sp, loff)
		release(sp, fill)
		release(sp, ito)
		release(sp, lto)
		release(sp, llab)
		release(sp, stamp)
		release(sp, end)
	}()
	var err error
	if ioff, err = spillArray[uint64](sp, n+1); err != nil {
		return nil, err
	}
	if loff, err = spillArray[uint64](sp, n+1); err != nil {
		return nil, err
	}
	eachEdge(func(from, _ uint32, _ bool, labs []uint64) {
		if labs[a] == 0 {
			ioff[from+1]++
		} else {
			loff[from+1]++
		}
	})
	for i := 1; i <= n; i++ {
		ioff[i] += ioff[i-1]
		loff[i] += loff[i-1]
	}
	if ito, err = spillArray[uint32](sp, int(ioff[n])); err != nil {
		return nil, err
	}
	if lto, err = spillArray[uint32](sp, int(loff[n])); err != nil {
		return nil, err
	}
	if llab, err = spillArray[uint32](sp, int(loff[n])); err != nil {
		return nil, err
	}
	if fill, err = spillArray[uint64](sp, n); err != nil {
		return nil, err
	}
	copy(fill, ioff[:n])
	eachEdge(func(from, t uint32, _ bool, labs []uint64) {
		if labs[a] == 0 {
			ito[fill[from]] = t
			fill[from]++
		}
	})
	copy(fill, loff[:n])
	eachEdge(func(from, t uint32, _ bool, labs []uint64) {
		if labs[a] != 0 {
			lto[fill[from]], llab[fill[from]] = t, uint32(labs[a])
			fill[from]++
		}
	})
	release(sp, fill)
	fill = nil
	if end, err = spillArray[int32](sp, n); err != nil {
		return nil, err
	}
	for i := range end {
		end[i] = -1
	}
	for _, e := range ends {
		for len(e) > 0 {
			id, k := binary.Uvarint(e)
			e = e[k:]
			o, k := binary.Uvarint(e)
			e = e[k:]
			end[id] = int32(o)
		}
	}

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
	for k := range llab {
		llab[k] = labRank[llab[k]]
	}
	for i := range end {
		if end[i] >= 0 {
			end[i] = obsRank[end[i]]
		}
	}

	// the subset construction over the internal steps' closures
	if stamp, err = spillArray[uint32](sp, n); err != nil {
		return nil, err
	}
	var gen uint32
	closure := func(seeds []uint32) []uint32 {
		gen++
		var set, stack []uint32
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
		slices.Sort(set)
		return set
	}
	seed := maphash.MakeSeed()
	keyOf := func(set []uint32) [2]uint64 {
		var h1, h2 maphash.Hash
		h1.SetSeed(seed)
		h2.SetSeed(seed)
		h2.WriteByte(1)
		var b [4]byte
		for _, v := range set {
			binary.LittleEndian.PutUint32(b[:], v)
			h1.Write(b[:])
			h2.Write(b[:])
		}
		return [2]uint64{h1.Sum64(), h2.Sum64()}
	}
	var roots []uint32
	for i := range n {
		if nodes.at(uint32(i)).parent == uint32(i) {
			roots = append(roots, uint32(i))
		}
	}
	index := map[[2]uint64]int{}
	var next [][]Edge
	var dend []int
	var dweight []float64
	var queue [][]uint32
	intern := func(set []uint32) int {
		k := keyOf(set)
		if id, ok := index[k]; ok {
			return id
		}
		id := len(next)
		index[k] = id
		next = append(next, nil)
		dend = append(dend, -1)
		var wt float64
		for _, v := range set {
			wt += weights[v]
		}
		dweight = append(dweight, wt)
		queue = append(queue, set)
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
		return id
	}
	intern(closure(roots))
	for d := 0; d < len(next); d++ {
		if dend[d] >= 0 {
			continue
		}
		set := queue[0]
		queue[0] = nil // done with: the sets already expanded are not kept to the end
		queue = queue[1:]
		moves := map[uint32][]uint32{}
		obs := map[int]bool{}
		for _, v := range set {
			if end[v] >= 0 {
				obs[int(end[v])] = true
			}
			for k := loff[v]; k < loff[v+1]; k++ {
				moves[llab[k]] = append(moves[llab[k]], lto[k])
			}
		}
		var es []Edge
		for _, l := range slices.Sorted(maps.Keys(moves)) {
			es = append(es, Edge{Label: int(l), To: intern(closure(moves[l]))})
		}
		for _, o := range slices.Sorted(maps.Keys(obs)) {
			es = append(es, Edge{Label: -1, To: sink(o)})
		}
		next[d] = es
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

// minimize is the minimal automaton of a deterministic one (Moore's refinement: states apart while their ends, or
// their steps' labels and targets' classes, differ).
func minimize(start int, next [][]Edge, end []int) (int, [][]Edge, []int, []int) {
	class := make([]int, len(next))
	for i := range class {
		class[i] = end[i] + 1
	}
	for count := -1; ; {
		sigs := map[string]int{}
		nc := make([]int, len(next))
		for i, es := range next {
			var b strings.Builder
			fmt.Fprintf(&b, "%d", class[i])
			sorted := slices.Clone(es)
			sort.Slice(sorted, func(a, c int) bool {
				if sorted[a].Label != sorted[c].Label {
					return sorted[a].Label < sorted[c].Label
				}
				return class[sorted[a].To] < class[sorted[c].To]
			})
			for _, e := range sorted {
				fmt.Fprintf(&b, ",%d:%d", e.Label, class[e.To])
			}
			k := b.String()
			c, ok := sigs[k]
			if !ok {
				c = len(sigs)
				sigs[k] = c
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
// it ends its run at once, publishing nothing and leaving w as it is. With harmless, a member's run of it may go on
// (its commands, every answer each may get) as long as it publishes nothing and every way it ends leaves w as it is or
// changed harmlessly. sc.wb is w's bytes (sc.worldBytes); the rest of sc it reuses.
func (sys *System[W]) ignores(w W, sc *scratch[W], m Msg, harmless func(before, after W) bool) error {
	sc.out = sc.out[:0]
	clear(sc.queues)
	clear(sc.running)
	if sc.queues == nil {
		sc.queues, sc.running = map[string][]queued{}, map[string]*running{}
	}
	s := SysState[W]{World: w, Queues: sc.queues, Running: sc.running, sent: &sc.out}
	sys.publish(&s, m)
	if harmless != nil {
		return sys.ignoresHarmlessly(w, sc, s, harmless, 0)
	}
	for n := 0; len(s.Queues) > 0; n++ {
		if n > 1000 { // a run of it that waits: its event comes back without counting, for ever
			return fmt.Errorf("a run of it doesn't end")
		}
		first := true
		var name string // the first queue by name
		for q := range s.Queues {
			if first || q < name {
				name, first = q, false
			}
		}
		s = sys.move(s, SysEvent{Kind: "deliver", Member: name})
		if len(s.Running) > 0 {
			return fmt.Errorf("%s's run of it goes on", name)
		}
		if s.Queues == nil {
			s.Queues, s.Running = map[string][]queued{}, map[string]*running{}
		}
	}
	if len(sc.out) > 1 {
		return fmt.Errorf("a run of it published %s", sc.out[1].msg.Type)
	}
	if sc.buf = sc.worldBytes(sc.buf, s.World); !bytes.Equal(sc.buf, sc.wb) {
		return fmt.Errorf("it changes the world")
	}
	return nil
}

// ignoresHarmlessly runs the members' runs of an ignored event every way they may go (deliveries, every answer, no
// outside event, no crash: a crash cuts them as it cuts any run) and checks each end.
func (sys *System[W]) ignoresHarmlessly(w W, sc *scratch[W], s SysState[W], harmless func(before, after W) bool,
	depth int) error {
	if depth > 1000 {
		return fmt.Errorf("a run of it doesn't end")
	}
	var evs []SysEvent
	for _, e := range sys.eventsIn(s, nil) { // no outside: its events are not taken
		if e.Kind == "deliver" || e.Kind == "answer" {
			evs = append(evs, e)
		}
	}
	if len(evs) == 0 {
		if len(s.Running) > 0 {
			return fmt.Errorf("a run of it is stuck")
		}
		if sc.buf = sc.worldBytes(sc.buf, s.World); !bytes.Equal(sc.buf, sc.wb) && !harmless(w, s.World) {
			return fmt.Errorf("it changes the world")
		}
		return nil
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
		if err := sys.ignoresHarmlessly(w, sc, n, harmless, depth+1); err != nil {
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
