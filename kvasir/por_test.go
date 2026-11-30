package kvasir

import (
	"errors"
	"fmt"
	"math/rand/v2"
	"reflect"
	"slices"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// The partial-order reduction (Whole.Reduce, por.go) checked against the explorer without it, which the second
// checker confirms (naive_test.go): on random systems, stages and ignoring passes, the same conditions broken, the same
// known bugs, the same interfaces; the states and edges it saves, logged.

// sameVerdict says a reduced report finds what the full one does: complete both, the same conditions broken, the same
// known bugs.
func sameVerdict(full, red WholeReport, ferr, rerr error) error {
	if full.Complete != red.Complete || !slices.Equal(full.Broken, red.Broken) || len(full.Bugs) != len(red.Bugs) ||
		(ferr == nil) != (rerr == nil) {
		return fmt.Errorf("without the reduction complete %v, broken %q, %d bugs, error %v; with it %v, %q, %d, %v",
			full.Complete, full.Broken, len(full.Bugs), ferr != nil, red.Complete, red.Broken, len(red.Bugs), rerr != nil)
	}
	return nil
}

// sameLanguage says two interfaces of one stage are the same automaton (both minimal and numbered canonically, so the
// same arrays), with the same labels, ends and events; not their weights, Raw or Whole, which count states.
func sameLanguage[W any](a, b *Interface[W]) error {
	if a.Start != b.Start || !reflect.DeepEqual(a.Next, b.Next) || !reflect.DeepEqual(a.End, b.End) {
		return fmt.Errorf("the automata differ: start %d, %v, %v; reduced %d, %v, %v", a.Start, a.Next, a.End, b.Start,
			b.Next, b.End)
	}
	// without Obs the labels are in the order they were found (no automaton): compared as sets
	if la, lb := labelKeys(a), labelKeys(b); !slices.Equal(la, lb) || jsonKey(a.Obs) != jsonKey(b.Obs) {
		return fmt.Errorf("the labels or ends differ: %q %s; reduced %q %s", la, jsonKey(a.Obs), lb, jsonKey(b.Obs))
	}
	if jsonKey(a.Published) != jsonKey(b.Published) || jsonKey(a.Produced) != jsonKey(b.Produced) ||
		jsonKey(a.Inputs) != jsonKey(b.Inputs) {
		return fmt.Errorf("the events published differ")
	}
	return nil
}

// labelKeys are an interface's labels, encoded, in order where it has an automaton, else sorted.
func labelKeys[W any](in *Interface[W]) []string {
	var out []string
	for _, l := range in.Labels {
		out = append(out, jsonKey(l))
	}
	if in.Next == nil {
		slices.Sort(out)
	}
	return out
}

// quiet is sys without crashes and with its failures unbounded (each command may fail anywhere): the reduction
// expands one member's answers alone only where no crash may come and no failure counted may (por.go), which most
// random systems never reach.
func quiet(sys *System[rworld]) *System[rworld] {
	sys.Crashes, sys.IdleCrash, sys.BoundFaults = -1, false, false
	sys.Name += ", quiet"
	return sys
}

// saved counts what the reduction spared.
type saved struct{ systems, reduced, states, rstates, edges, redges int }

func (s *saved) add(full, red WholeReport) {
	s.systems++
	s.states, s.rstates, s.edges, s.redges = s.states+full.States, s.rstates+red.States, s.edges+full.Edges,
		s.redges+red.Edges
	if red.States < full.States {
		s.reduced++
	}
}

func (s saved) String() string {
	return fmt.Sprintf("%d systems, %d reduced: states %d → %d (−%.1f%%), edges %d → %d (−%.1f%%)", s.systems,
		s.reduced, s.states, s.rstates, 100*float64(s.states-s.rstates)/float64(max(s.states, 1)), s.edges, s.redges,
		100*float64(s.edges-s.redges)/float64(max(s.edges, 1)))
}

// reducedWhole is a disagreement of the reduction on rsystem(seed), if any.
func reducedWhole(seed uint64, q bool, sv *saved) error {
	sys := rsystem(seed)
	if q {
		sys = quiet(sys)
	}
	o := Whole{Workers: 2, MaxStates: rmax}
	full, ferr := CheckWhole(o, sys)
	if !full.Complete {
		return nil
	}
	o.Reduce = true
	red, rerr := CheckWhole(o, sys)
	if sv != nil {
		sv.add(full, red)
	}
	return sameVerdict(full, red, ferr, rerr)
}

// reducedStage is a disagreement of the reduction on rstage(seed), if any: its verdict, then its interfaces.
func reducedStage(seed uint64, q bool, sv *saved) error {
	st := rstage(seed)
	if q {
		st.Sys = quiet(st.Sys)
	}
	o := Whole{Workers: 2, MaxStates: rmax}
	full, fins, ferr := CheckStageTo(o, st)
	if !full.Complete {
		return nil
	}
	o.Reduce = true
	red, rins, rerr := CheckStageTo(o, st)
	if sv != nil {
		sv.add(full, red)
	}
	if err := sameVerdict(full, red, ferr, rerr); err != nil {
		return err
	}
	if len(fins) != len(rins) {
		return fmt.Errorf("%d interfaces, reduced %d", len(fins), len(rins))
	}
	for i := range fins {
		if err := sameLanguage(fins[i], rins[i]); err != nil {
			return fmt.Errorf("audience %d: %w", i, err)
		}
	}
	return nil
}

// On random systems, the reduction finds what the exploration without it finds.
func TestTheReductionFindsWhatTheWholeFinds(t *testing.T) {
	t.Parallel()
	for _, q := range []bool{false, true} {
		var sv saved
		for seed := range seeds {
			if err := reducedWhole(seed, q, &sv); err != nil {
				t.Errorf("seed %d, quiet %v: %v", seed, q, err)
			}
		}
		t.Logf("quiet %v: %v", q, sv) // few reduced: their members share most of the world (lstage's test reduces)
	}
}

// On random stages, the same conditions broken and the same interfaces.
func TestTheReductionKeepsTheStages(t *testing.T) {
	t.Parallel()
	for _, q := range []bool{false, true} {
		var sv saved
		for seed := range seeds {
			if err := reducedStage(seed, q, &sv); err != nil {
				t.Errorf("seed %d, quiet %v: %v", seed, q, err)
			}
		}
		t.Logf("quiet %v: %v", q, sv) // few reduced: their members share the values the labels read
	}
}

// The ignoring pass over a reduced exploration finds what it finds over the full one, the ignored events' parts among
// the checks'.
func TestTheReductionKeepsTheIgnoringPass(t *testing.T) {
	t.Parallel()
	var sv saved
	for seed := range seeds {
		st := rstage(seed)
		st.Sys = quiet(st.Sys)
		st.Sys.Footprints.Checks = append(st.Sys.Footprints.Checks, ignoredChecks(st.Sys)...)
		o := Whole{Workers: 2, MaxStates: rmax}
		first, _, kept, _ := CheckStageKept(o, st)
		if !first.Complete {
			continue
		}
		o.Reduce = true
		rfirst, _, rkept, _ := CheckStageKept(o, st)
		o.Reduce = false
		full, ferr := kept.CheckIgnores(o, otherIgnores(st))
		red, rerr := rkept.CheckIgnores(o, otherIgnores(st))
		sv.add(first, rfirst)
		if err := sameVerdict(full, red, ferr, rerr); err != nil {
			t.Errorf("seed %d: %v", seed, err)
		}
	}
	t.Logf("%v", sv)
}

// A reduction made unsound on purpose is caught by the comparisons above, on some random system or stage.
func TestTheReductionComparisonSeesAPlantedMistake(t *testing.T) {
	defer func(old string) { planted = old }(planted)
	for _, p := range []string{plantedPORNoFootprints, plantedPORNoProviso} {
		planted = p
		caught := ""
		for seed := range uint64(200) { // as many with the race detector: a mistake shows on some, not on the first
			if err := reducedWhole(seed, true, nil); err != nil {
				caught = fmt.Sprintf("random system %d: %v", seed, err)
				break
			}
			if err := reducedStage(seed, true, nil); err != nil {
				caught = fmt.Sprintf("random stage %d: %v", seed, err)
				break
			}
			if err := reducedPoller(); err != nil {
				caught = fmt.Sprintf("the poller: %v", err)
				break
			}
			if err := reducedLocal(seed, nil, nil); err != nil {
				caught = fmt.Sprintf("random stage %d: %v", seed, err)
				break
			}
		}
		t.Logf("%s: %s", p, caught)
		if caught == "" {
			t.Errorf("%s: never caught", p)
		}
	}
}

// cworld is the counters' world: each member's count, the outside's events left.
type cworld struct {
	N   [4]int `json:"n"`
	Env int    `json:"env,omitempty"`
}

// counters is k members, each counting to c on its own part when the outside's "go" comes: independent runs, the
// case the reduction is for. Settled: every count c.
func counters(k, c int) *System[cworld] {
	sys := &System[cworld]{Name: fmt.Sprintf("%d counters to %d", k, c), Initial: []cworld{{Env: 1}}, Reliable: true,
		Crashes: -1}
	fps := &Footprints[cworld]{Members: map[string]Footprint{}, Env: Footprint{Reads: []string{"env"},
		Writes: []string{"env"}}}
	for i := range k {
		name := fmt.Sprintf("c%d", i)
		con := &Consumer[int]{Name: name, Takes: []string{"go"},
			Machine: macchina.StepFunc[int, In, Out](func(n int, in In) (int, []Out) {
				if in.Name == Deliver || in.Name == "counted" && n < c-1 {
					if in.Name == "counted" {
						n++
					}
					return n, []Out{Do("count", nil)}
				}
				return n, nil
			}), Initial: []int{0}}
		sys.Members = append(sys.Members, Join(con, func(w cworld, m Msg) (int, In) { return 0, Delivery(m.Type, nil) },
			func(w cworld, _ int, _ Out) []Outcome[cworld] {
				w.N[i]++
				return []Outcome[cworld]{{Fact: Fact("counted", nil), World: w}}
			}))
		fps.Members[name] = Footprint{Reads: []string{name}, Writes: []string{name}}
	}
	sys.Env = func(w cworld) []EnvEvent[cworld] {
		if w.Env == 0 {
			return nil
		}
		w.Env--
		return []EnvEvent[cworld]{{Msg: Msg{Type: "go", ID: "go"}, World: w}}
	}
	sys.Settled = []macchina.Invariant[cworld]{{Name: "every count done", Check: func(w cworld) error {
		for i := range k {
			if w.Env == 0 && w.N[i] != c {
				return errors.New("a count is short")
			}
		}
		return nil
	}}}
	sys.Footprints = fps
	return sys
}

// On independent runs the reduction takes one order of their steps, not every one: the states grow with the steps,
// not with their interleavings.
func TestTheReductionOnIndependentRuns(t *testing.T) {
	t.Parallel()
	sys := counters(4, 4)
	full, ferr := CheckWhole(Whole{Workers: 2}, sys)
	red, rerr := CheckWhole(Whole{Workers: 2, Reduce: true}, sys)
	if ferr != nil || rerr != nil || !red.Complete || red.Settled != full.Settled {
		t.Fatalf("without %v (%d at rest), with %v (%d at rest)", ferr, full.Settled, rerr, red.Settled)
	}
	t.Logf("%s: states %d → %d, edges %d → %d, %d states reduced", sys.Name, full.States, red.States, full.Edges,
		red.Edges, red.Reduced)
	if red.States*4 > full.States {
		t.Errorf("states %d → %d: the independent runs not reduced", full.States, red.States)
	}
}

// Random systems with room for independence, for the reduction: the members of rsystem's kind, but each with a part of
// the world of its own (V[4+i]) that most of its commands write and its load may read; the values 0–2 shared, V[3] the
// lock, as rsystem's. The invariant reads a shared value, so a member's own commands are invisible to it.

// lworld is such a system's world.
type lworld struct {
	V   [8]int `json:"v"`
	Env int    `json:"env,omitempty"`
	Up  int    `json:"up,omitempty"`
}

// lmember is a random member with its own part: rmember's, its commands' values by index into lworld.V.
type lmember struct {
	rmember
	own int
}

func genLocal(r *rand.Rand, name string, own int) lmember {
	m := lmember{rmember: genMember(r, name), own: own}
	if r.IntN(4) > 0 {
		m.read = own
	}
	for p := range m.prog {
		for i := range m.prog[p] {
			if r.IntN(6) > 0 {
				m.prog[p][i].j = own
			}
		}
	}
	return m
}

func (m lmember) member() Member[lworld] {
	load := func(w lworld, msg Msg) (rrun, In) { return rrun{R: w.V[m.read]}, Delivery(Taken(m.takes, msg), nil) }
	effect := func(w lworld, s rrun, o Out) []Outcome[lworld] {
		fail := Outcome[lworld]{Fact: Fact(Error, nil), World: w}
		if o.Name == "lock" {
			if w.V[3] != 0 {
				return []Outcome[lworld]{{Fact: Fact("held", nil), World: w}, fail}
			}
			n := w
			n.V[3] = 1
			return []Outcome[lworld]{{Fact: Fact("locked", nil), World: n}, fail}
		}
		n := w
		var j, v int
		if _, err := fmt.Sscanf(o.Name, "set:%d:%d", &j, &v); err == nil {
			n.V[j] = v
		} else if _, err := fmt.Sscanf(o.Name, "inc:%d", &j); err == nil {
			n.V[j] = (n.V[j] + 1) % 3
		} else {
			panic("no command " + o.Name)
		}
		outs := []Outcome[lworld]{{Fact: Fact("done", nil), World: n}, fail}
		if m.partial {
			outs = append(outs, Outcome[lworld]{Fact: Fact(Error, nil), World: n})
		}
		if m.interr {
			outs = append(outs, Outcome[lworld]{Fact: Fact(Error, Interrupted), World: w})
		}
		return outs
	}
	end := func(w lworld, s rrun, e Ended) lworld {
		if s.Lock {
			w.V[3] = 0
		}
		return w
	}
	return JoinEnd(m.consumer(), load, effect, end)
}

// lstage is a random stage of such members: the first (the outside's budget, crashes of its own or none) or a later
// one (its outside an automaton whose inputs may crash), its labels showing V[0] and signalling V[1], ends at rest
// observing every value.
func lstage(seed uint64) Stage[lworld] {
	r := rand.New(rand.NewPCG(seed, 4))
	sys := &System[lworld]{Name: fmt.Sprintf("local %d", seed)}
	fps := &Footprints[lworld]{Members: map[string]Footprint{}}
	for i := range 2 + r.IntN(2) {
		m := genLocal(r, fmt.Sprintf("m%d", i), 4+i)
		sys.Members = append(sys.Members, m.member())
		fps.Members[m.name] = m.footprint()
	}
	sys.Initial = []lworld{{Env: 1 + r.IntN(2)}}
	sys.Env = func(w lworld) []EnvEvent[lworld] {
		if w.Env == 0 {
			return nil
		}
		n := w
		n.Env--
		return []EnvEvent[lworld]{{Msg: Msg{Type: "t0", ID: fmt.Sprintf("env:%d", w.Env)}, World: n}}
	}
	fps.Env = Footprint{Reads: []string{"env"}, Writes: []string{"env"}}
	sys.Crashes = []int{-1, 1}[r.IntN(2)]
	sys.MaxDeliver = 1 + r.IntN(3)
	sys.Reliable = r.IntN(3) == 0
	sys.BoundFaults = r.IntN(3) == 0
	if r.IntN(3) == 0 {
		sys.Carried = func(w lworld, m Msg) lworld {
			if m.Type == DeadType {
				w.V[2] = 2
			}
			return w
		}
		fps.Carried = Footprint{Writes: []string{"v2"}}
	}
	a := r.IntN(3)
	sys.Invariants = []macchina.Invariant[lworld]{{Name: fmt.Sprintf("v%d is not 2", a), Check: func(w lworld) error {
		if w.V[a] == 2 {
			return errors.New("it is")
		}
		return nil
	}}}
	b := 4 + r.IntN(len(sys.Members))
	sys.Settled = []macchina.Invariant[lworld]{{Name: fmt.Sprintf("v%d is not 1", b), Check: func(w lworld) error {
		if w.Env == 0 && w.V[b] == 1 {
			return errors.New("it is")
		}
		return nil
	}}, {Name: "the lock is free", Check: func(w lworld) error {
		if w.V[3] != 0 {
			return errors.New("held")
		}
		return nil
	}}}
	fps.Checks = []string{fmt.Sprintf("v%d", a), "v0", "v1"}
	st := Stage[lworld]{Sys: sys}
	if r.IntN(2) == 0 { // a later stage: the outside an automaton, forward only, whose inputs may crash
		type edge struct {
			to    int
			msgs  []Msg
			crash bool
		}
		ups := 2 + r.IntN(3)
		auto := make([][]edge, ups)
		crashes := make([]bool, ups)
		for i := ups - 2; i >= 0; i-- {
			for range 1 + r.IntN(2) {
				e := edge{to: i + 1 + r.IntN(ups-1-i), crash: r.IntN(4) == 0}
				if r.IntN(3) > 0 {
					e.msgs = append(e.msgs, Msg{Type: rtype(r.IntN(2)), ID: fmt.Sprintf("up:%d", i)})
				}
				auto[i] = append(auto[i], e)
				crashes[i] = crashes[i] || e.crash || crashes[e.to]
			}
		}
		sys.Crashes, sys.Initial = -1, []lworld{{}}
		sys.Env = func(w lworld) []EnvEvent[lworld] {
			var evs []EnvEvent[lworld]
			for _, e := range auto[w.Up] {
				n := w
				n.Up = e.to
				evs = append(evs, EnvEvent[lworld]{World: n, More: e.msgs, Crash: e.crash, Input: true})
			}
			return evs
		}
		fps.Env = Footprint{Reads: []string{"up"}, Writes: []string{"up"}}
		fps.EnvCrash = func(w lworld) bool { return crashes[w.Up] }
	} else {
		st.Shared = func(m Msg) bool { return m.Type == "t0" }
	}
	st.Shows = func(before lworld, m Msg) (Msg, bool) {
		if typeIndex(m.Type)%2 == 0 {
			return m, false
		}
		m.Data = before.V[0]
		return m, true
	}
	st.Signals = func(before, after lworld) []Msg {
		if before.V[1] != after.V[1] {
			return []Msg{{Type: "signal", ID: fmt.Sprint(after.V[1])}}
		}
		return nil
	}
	st.Obs = func(w lworld) lworld { return lworld{V: w.V} }
	sys.Footprints = fps
	return st
}

// On random systems with parts of their own: the same conditions broken and interfaces, the whole and as stages.
func TestTheReductionOnRandomLocalSystems(t *testing.T) {
	t.Parallel()
	var whole, stages saved
	for seed := range seeds {
		if err := reducedLocal(seed, &whole, &stages); err != nil {
			t.Errorf("seed %d: %v", seed, err)
		}
	}
	t.Logf("the whole: %v", whole)
	t.Logf("as stages: %v", stages)
	if whole.reduced < int(seeds)/20 || stages.reduced < int(seeds)/20 {
		t.Errorf("%d systems and %d stages reduced: too few for the test to see", whole.reduced, stages.reduced)
	}
}

// reducedLocal is a disagreement of the reduction on lstage(seed), if any: explored whole, then as a stage.
func reducedLocal(seed uint64, whole, stages *saved) error {
	st := lstage(seed)
	o := Whole{Workers: 2, MaxStates: rmax}
	full, ferr := CheckWhole(o, st.Sys)
	if !full.Complete {
		return nil
	}
	o.Reduce = true
	red, rerr := CheckWhole(o, st.Sys)
	if whole != nil {
		whole.add(full, red)
	}
	if err := sameVerdict(full, red, ferr, rerr); err != nil {
		return fmt.Errorf("the whole: %w", err)
	}
	o.Reduce = false
	full, fins, ferr := CheckStageTo(o, st)
	o.Reduce = true
	red, rins, rerr := CheckStageTo(o, st)
	if stages != nil {
		stages.add(full, red)
	}
	if err := sameVerdict(full, red, ferr, rerr); err != nil {
		return fmt.Errorf("the stage: %w", err)
	}
	for i := range fins {
		if err := sameLanguage(fins[i], rins[i]); err != nil {
			return fmt.Errorf("the stage's interface: %w", err)
		}
	}
	return nil
}

// poller is a member whose run publishes the setter's event, then polls for ever (each answer leaves it as it was),
// and the setter, which breaks the invariant: a reduction that took the poller's answers alone for ever, without the
// cycle proviso, would never deliver the setter's event.
func poller() *System[cworld] {
	con := &Consumer[int]{Name: "poller", Takes: []string{"go"},
		Machine: macchina.StepFunc[int, In, Out](func(n int, in In) (int, []Out) {
			if in.Name == Deliver {
				return n, []Out{Publish("set", "set", nil), Do("poll", nil)}
			}
			if in.Name == "polled" {
				return n, []Out{Do("poll", nil)}
			}
			return n, nil
		}), Initial: []int{0}}
	setter := &Consumer[int]{Name: "setter", Takes: []string{"set"},
		Machine: macchina.StepFunc[int, In, Out](func(n int, in In) (int, []Out) {
			if in.Name == Deliver {
				return n, []Out{Do("set", nil)}
			}
			return n, nil
		}), Initial: []int{0}}
	load := func(w cworld, m Msg) (int, In) { return 0, Delivery(m.Type, nil) }
	sys := &System[cworld]{Name: "a poller and a setter", Initial: []cworld{{Env: 1}}, Reliable: true, Crashes: -1,
		Members: []Member[cworld]{
			Join(con, load, func(w cworld, _ int, _ Out) []Outcome[cworld] {
				w.N[0] = 1
				return []Outcome[cworld]{{Fact: Fact("polled", nil), World: w}}
			}),
			Join(setter, load, func(w cworld, _ int, _ Out) []Outcome[cworld] {
				w.N[1] = 1
				return []Outcome[cworld]{{Fact: Fact("done", nil), World: w}}
			})}}
	sys.Env = func(w cworld) []EnvEvent[cworld] {
		if w.Env == 0 {
			return nil
		}
		w.Env--
		return []EnvEvent[cworld]{{Msg: Msg{Type: "go", ID: "go"}, World: w}}
	}
	sys.Invariants = []macchina.Invariant[cworld]{{Name: "the setter never sets", Check: func(w cworld) error {
		if w.N[1] != 0 {
			return errors.New("it did")
		}
		return nil
	}}}
	sys.Footprints = &Footprints[cworld]{Members: map[string]Footprint{"poller": {Writes: []string{"n0"}},
		"setter": {Writes: []string{"n1"}}}, Env: Footprint{Reads: []string{"env"}, Writes: []string{"env"}},
		Checks: []string{"n1"}}
	return sys
}

// reducedPoller is a disagreement of the reduction on the poller, if any.
func reducedPoller() error {
	sys := poller()
	full, ferr := CheckWhole(Whole{Workers: 2}, sys)
	red, rerr := CheckWhole(Whole{Workers: 2, Reduce: true}, sys)
	if red.Reduced == 0 {
		return fmt.Errorf("nothing reduced")
	}
	return sameVerdict(full, red, ferr, rerr)
}

// A run that polls for ever is reduced, and the cycle proviso lets the rest of the system go on: the setter still
// breaks the invariant, as the poller still never comes to rest.
func TestTheReductionLetsAPollerWait(t *testing.T) {
	t.Parallel()
	if err := reducedPoller(); err != nil {
		t.Fatal(err)
	}
}
