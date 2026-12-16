package kvasir

import (
	"errors"
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/internal/longtest"
)

// Random systems, small, for the second checker (naive.go) to confirm the explorer on: members whose reducers write
// the world, take a lock (released by their host's end, a crash too), publish, fail, wait and get interrupted, a
// shared queue, crashes, bounded faults, a reliable outside, Carried, dead events (all, or one consumer's); and, as stages, the outside of a
// later stage (inputs that carry crashes, the clock), audiences, signals, ends at rest, ignored events and weights.

// rworld is a random system's world: four values (V[3] the lock), the outside's events left, a later stage's place in
// the automaton that stands for the stage before it.
type rworld struct {
	V   [4]int `json:"v"`
	Env int    `json:"env,omitempty"`
	Up  int    `json:"up,omitempty"`
}

// rrun is a random member's reducer state.
type rrun struct {
	R    int  `json:"r"`              // the value its load read
	Lock bool `json:"lock,omitempty"` // it holds the lock
}

// rop is a step of a member's program.
type rop struct {
	kind string // inc, set, lock, publish, fail, wait
	j, v int
	typ  string
}

const rtypes = 4 // t0..t3: a member publishes only types after the one delivered, so the bus ends

// rmember is a random member: what it takes, its two programs (by the value its load reads), which value it reads.
type rmember struct {
	name    string
	takes   []string
	prog    [2][]rop
	read    int
	partial bool // an inc may fail after its write
	interr  bool // a command may be interrupted
}

func rtype(i int) string { return fmt.Sprintf("t%d", i) }

func typeIndex(t string) int {
	var i int
	if _, err := fmt.Sscanf(t, "t%d", &i); err != nil {
		return rtypes // dead
	}
	return i
}

func genMember(r *rand.Rand, name string) rmember {
	m := rmember{name: name, read: r.IntN(4), partial: r.IntN(3) == 0, interr: r.IntN(4) == 0}
	for i := range rtypes {
		if r.IntN(3) == 0 {
			m.takes = append(m.takes, rtype(i))
		}
	}
	switch r.IntN(6) {
	case 0:
		m.takes = append(m.takes, DeadType)
	case 1: // one consumer's dead events alone (a member that isn't there: none)
		m.takes = append(m.takes, DeadOf(fmt.Sprintf("m%d", r.IntN(3))))
	}
	if len(m.takes) == 0 {
		m.takes = []string{rtype(r.IntN(rtypes))}
	}
	for p := range 2 {
		for range 1 + r.IntN(3) {
			op := rop{j: r.IntN(3), v: r.IntN(3), typ: rtype(r.IntN(rtypes))}
			op.kind = []string{"inc", "inc", "set", "lock", "publish", "publish", "fail", "wait"}[r.IntN(8)]
			m.prog[p] = append(m.prog[p], op)
		}
	}
	return m
}

// consumer is m's reducer: on a delivery the commands of its program (a publish only of a later type), each fact
// the next, an error the end, a lock held a wait.
func (m rmember) consumer() *Consumer[rrun] {
	return &Consumer[rrun]{
		Name: m.name, Takes: m.takes,
		Machine: macchina.StepFunc[rrun, In, Out](func(s rrun, in In) (rrun, []Out) {
			switch in.Name {
			case Deliver:
				var outs []Out
				for _, op := range m.prog[s.R%2] {
					switch op.kind {
					case "inc":
						outs = append(outs, Do(fmt.Sprintf("inc:%d", op.j), nil))
					case "set":
						outs = append(outs, Do(fmt.Sprintf("set:%d:%d", op.j, op.v), nil))
					case "lock":
						outs = append(outs, Do("lock", nil))
					case "publish":
						if typeIndex(op.typ) > typeIndex(in.Type) {
							outs = append(outs, Publish(op.typ, fmt.Sprintf("%s:%d", m.name, s.R), nil))
						}
					case "fail":
						if s.R == op.v {
							outs = append(outs, Fail("its value"))
						}
					case "wait":
						if s.R == op.v {
							outs = append(outs, Wait("its value"))
						}
					}
				}
				return s, outs
			case "locked":
				s.Lock = true
			case "held":
				return s, []Out{Wait("the lock is held")}
			}
			return s, nil
		}),
		Initial: []rrun{{}},
	}
}

// member joins m to a system: its load reads its value; its commands' outcomes; its host releases the lock it holds.
func (m rmember) member() Member[rworld] {
	load := func(w rworld, msg Msg) (rrun, In) { return rrun{R: w.V[m.read]}, Delivery(Taken(m.takes, msg), nil) }
	effect := func(w rworld, s rrun, o Out) []Outcome[rworld] {
		var outs []Outcome[rworld]
		fail := Outcome[rworld]{Fact: Fact(Error, nil), World: w}
		if o.Name == "lock" {
			if w.V[3] != 0 {
				return []Outcome[rworld]{{Fact: Fact("held", nil), World: w}, fail}
			}
			n := w
			n.V[3] = 1
			return []Outcome[rworld]{{Fact: Fact("locked", nil), World: n}, fail}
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
		outs = append(outs, Outcome[rworld]{Fact: Fact("done", nil), World: n}, fail)
		if m.partial {
			outs = append(outs, Outcome[rworld]{Fact: Fact(Error, nil), World: n})
		}
		if m.interr {
			outs = append(outs, Outcome[rworld]{Fact: Fact(Error, Interrupted), World: w})
		}
		return outs
	}
	end := func(w rworld, s rrun, e Ended) rworld {
		if s.Lock {
			w.V[3] = 0
		}
		return w
	}
	if !slices.ContainsFunc(slices.Concat(m.prog[0], m.prog[1]), func(op rop) bool { return op.kind == "lock" }) { // a host with nothing to release
		return Join(m.consumer(), load, effect)
	}
	return JoinEnd(m.consumer(), load, effect, end)
}

// footprint is what m's load, effects and end read and write: its value, the values its commands change (an inc
// reads the one it changes), the lock.
func (m rmember) footprint() Footprint {
	var f Footprint
	f.Reads = []string{fmt.Sprintf("v%d", m.read)}
	for _, p := range m.prog {
		for _, op := range p {
			switch op.kind {
			case "inc":
				f.Reads = append(f.Reads, fmt.Sprintf("v%d", op.j))
				f.Writes = append(f.Writes, fmt.Sprintf("v%d", op.j))
			case "set":
				f.Writes = append(f.Writes, fmt.Sprintf("v%d", op.j))
			case "lock":
				f.Reads, f.Writes = append(f.Reads, "v3"), append(f.Writes, "v3")
			}
		}
	}
	return f
}

// typeIndexOf is the index of a random member by its name (m0b, m0's second pod, is m0).
func typeIndexOf(name string) int {
	var i int
	fmt.Sscanf(name, "m%d", &i)
	return i
}

// rsystem is a random system from seed.
func rsystem(seed uint64) *System[rworld] {
	r := rand.New(rand.NewPCG(seed, 1))
	sys := &System[rworld]{Name: fmt.Sprintf("random %d", seed)}
	n := 1 + r.IntN(3)
	var ms []rmember
	for i := range n {
		ms = append(ms, genMember(r, fmt.Sprintf("m%d", i)))
		sys.Members = append(sys.Members, ms[i].member())
	}
	if r.IntN(4) == 0 { // a second pod of m0
		sys.Members = append(sys.Members, Shares(ms[0].member(), "m0b", "m0"))
	}
	envs := 1 + r.IntN(2)
	sys.Initial = []rworld{{Env: envs}}
	if r.IntN(3) == 0 {
		sys.Initial = append(sys.Initial, rworld{Env: envs, V: [4]int{1, 2, 0, 0}})
	}
	second := r.IntN(2) == 0
	sys.Env = func(w rworld) []EnvEvent[rworld] {
		if w.Env == 0 {
			return nil
		}
		n := w
		n.Env--
		evs := []EnvEvent[rworld]{{Msg: Msg{Type: "t0", ID: fmt.Sprintf("env:%d", w.Env)}, World: n}}
		if second {
			evs = append(evs, EnvEvent[rworld]{Msg: Msg{Type: "t1", ID: fmt.Sprintf("env1:%d", w.Env)}, World: n})
		}
		return evs
	}
	a, b := r.IntN(3), r.IntN(3)
	if r.IntN(2) == 0 {
		sys.Invariants = append(sys.Invariants, macchina.Invariant[rworld]{Name: fmt.Sprintf("v%d is not 2", a),
			Check: func(w rworld) error {
				if w.V[a] == 2 {
					return errors.New("it is")
				}
				return nil
			}})
	}
	sys.Settled = append(sys.Settled, macchina.Invariant[rworld]{Name: fmt.Sprintf("v%d is v%d", a, b),
		Check: func(w rworld) error {
			if w.Env == 0 && w.V[a] != w.V[b] {
				return errors.New("they differ")
			}
			return nil
		}}, macchina.Invariant[rworld]{Name: "the lock is free", Check: func(w rworld) error {
		if w.V[3] != 0 {
			return errors.New("held")
		}
		return nil
	}})
	if r.IntN(3) == 0 {
		sys.Carried = func(w rworld, m Msg) rworld {
			if m.Type == DeadType {
				w.V[2] = 2
			}
			return w
		}
	}
	// the footprints, for Whole.Reduce (por_test.go): each member's, the outside's, Carried's; the checks on every
	// state read the invariant's value
	fps := &Footprints[rworld]{Members: map[string]Footprint{}, Env: Footprint{Reads: []string{"env"},
		Writes: []string{"env"}}, Carried: Footprint{Writes: []string{"v2"}}}
	for _, mb := range sys.Members {
		fps.Members[mb.name] = ms[typeIndexOf(mb.name)].footprint()
	}
	if len(sys.Invariants) > 0 {
		fps.Checks = append(fps.Checks, fmt.Sprintf("v%d", a))
	}
	sys.Footprints = fps
	sys.MaxDeliver = 1 + r.IntN(3)
	sys.Crashes = []int{0, 1, -1}[r.IntN(3)]
	sys.IdleCrash = r.IntN(3) == 0
	sys.Faults = r.IntN(3)
	sys.BoundFaults = r.IntN(2) == 0
	sys.Reliable = r.IntN(4) == 0
	if r.IntN(3) == 0 { // a lock found held is the outside failing too
		sys.Fault = func(f In) bool { return f.Name == "held" }
	}
	return sys
}

// rstage is a random stage over a random system: either the first (its outside the clock) or a later one, whose
// outside is a random automaton standing for the stage before (inputs carrying events and crashes).
func rstage(seed uint64) Stage[rworld] {
	sys := rsystem(seed)
	r := rand.New(rand.NewPCG(seed, 2))
	st := Stage[rworld]{Sys: sys}
	if r.IntN(2) == 0 { // a later stage
		type edge struct {
			to    int
			msgs  []Msg
			crash bool
		}
		ups := 2 + r.IntN(3)
		auto := make([][]edge, ups)
		for i := range ups - 1 { // forward only: the stage before ends
			for range 1 + r.IntN(2) {
				e := edge{to: i + 1 + r.IntN(ups-1-i), crash: r.IntN(4) == 0}
				if r.IntN(3) > 0 {
					e.msgs = append(e.msgs, Msg{Type: rtype(r.IntN(2)), ID: fmt.Sprintf("up:%d", i)})
				}
				auto[i] = append(auto[i], e)
			}
		}
		sys.Crashes = -1
		sys.Initial = []rworld{{}}
		sys.Footprints.Env = Footprint{Reads: []string{"up"}, Writes: []string{"up"}}
		crashes := make([]bool, ups) // whether an input that crashes can still come from each place
		for i := ups - 1; i >= 0; i-- {
			for _, e := range auto[i] {
				crashes[i] = crashes[i] || e.crash || crashes[e.to]
			}
		}
		sys.Footprints.EnvCrash = func(w rworld) bool { return crashes[w.Up] }
		sys.Env = func(w rworld) []EnvEvent[rworld] {
			var evs []EnvEvent[rworld]
			for _, e := range auto[w.Up] {
				n := w
				n.Up = e.to
				evs = append(evs, EnvEvent[rworld]{World: n, More: e.msgs, Crash: e.crash, Input: true})
			}
			return evs
		}
	} else {
		sys.IdleCrash = r.IntN(2) == 0
		st.Shared = func(m Msg) bool { return m.Type == "t0" }
	}
	shown := r.IntN(1 << (rtypes + 1))
	shows := func(before rworld, m Msg) (Msg, bool) {
		i := typeIndex(m.Type)
		if shown&(1<<i) == 0 {
			return m, false
		}
		m.Data = before.V[0]
		return m, true
	}
	signals := func(before, after rworld) []Msg {
		if before.V[1] != after.V[1] {
			return []Msg{{Type: "signal", ID: fmt.Sprint(after.V[1])}}
		}
		return nil
	}
	switch r.IntN(3) {
	case 0:
		st.Shows = shows
	case 1:
		st.Shows, st.Signals = shows, signals
	case 2:
		st.To = []Audience[rworld]{{Shows: shows}, {Shows: shows, Signals: signals, Own: true}}
	}
	if r.IntN(4) > 0 {
		st.Obs = func(w rworld) rworld { return rworld{V: [4]int{w.V[0], w.V[1]}} }
	}
	for i := range 2 {
		if r.IntN(2) == 0 {
			st.Ignores = append(st.Ignores, Msg{Type: rtype(rtypes - 1 - i), ID: "other"})
		}
	}
	if r.IntN(3) == 0 {
		st.Ignores = append(st.Ignores, Msg{Type: "nobody's", ID: "other"})
	}
	if r.IntN(3) == 0 && st.Obs == nil { // the last stage's only
		st.Harmless = func(before, after rworld) bool { return after.V[2] >= before.V[2] && after.V[3] == before.V[3] }
	}
	if r.IntN(2) == 0 {
		st.Weight = func(s SysState[rworld]) float64 { return 1 + float64(len(s.Queues)) }
	}
	// the labels read v0 (Shows) and v1 (Signals); an ignored event, what its members and Carried read and write, and
	// what Harmless reads
	fps := sys.Footprints
	fps.Checks = append(fps.Checks, "v0", "v1")
	if len(st.Ignores) > 0 {
		fps.Checks = append(fps.Checks, ignoredChecks(sys)...)
	}
	return st
}

// ignoredChecks are the parts an ignored event's check reads in a random system: every member's, Carried's and
// Harmless's.
func ignoredChecks(sys *System[rworld]) []string {
	out := []string{"v2", "v3"}
	for _, f := range sys.Footprints.Members {
		out = append(append(out, f.Reads...), f.Writes...)
	}
	return out
}

// seeds is how many random systems each test draws (fewer with the race detector: race_test.go).
var seeds uint64 = 400

const rmax = 5_000 // the explorer's states: a random system larger is left out

// small says the explorer finishes sys within rmax states.
func small(sys *System[rworld]) bool {
	rep, _ := CheckWhole(Whole{Workers: 1, MaxStates: rmax}, sys)
	return rep.Complete
}

// The second checker confirms the explorer on random systems: every one the explorer finishes, the second checker
// finishes too, with the same states, edges, states at rest, conditions broken and states that can't come to rest,
// and the multiset reduction a bisimulation of the raw states.
func TestTheSecondCheckerConfirmsTheWhole(t *testing.T) {
	t.Parallel()
	done, broke := 0, 0
	for seed := range seeds {
		sys := rsystem(seed)
		if !small(sys) {
			continue
		}
		rep, nrep, err := ConfirmWhole(Naive{Raw: true, MaxStates: 20 * rmax}, Whole{Workers: 2, MaxStates: rmax}, sys)
		if !rep.Complete {
			continue
		}
		if errors.Is(err, ErrDisagree) {
			t.Errorf("seed %d: %s", seed, disagreement(err))
			continue
		}
		done++
		if len(nrep.Broken) > 0 {
			broke++
		}
	}
	t.Logf("%d random systems confirmed (%d with a condition broken)", done, broke)
	if done < int(seeds)*3/4 {
		t.Errorf("only %d random systems small enough", done)
	}
}

// The same for stages: the interfaces too (the same language, minimal, the same weights, labels, events, ends), the
// ignored events, the inputs and their crashes.
func TestTheSecondCheckerConfirmsTheStages(t *testing.T) {
	t.Parallel()
	done, ifaces := 0, 0
	for seed := range seeds {
		st := rstage(seed)
		if !small(st.Sys) {
			continue
		}
		rep, ins, _, err := ConfirmStageTo(Naive{Raw: true, MaxStates: 20 * rmax}, Whole{Workers: 2, MaxStates: rmax}, st)
		if !rep.Complete {
			continue
		}
		if errors.Is(err, ErrDisagree) {
			t.Errorf("seed %d: %s", seed, disagreement(err))
			continue
		}
		done++
		if len(ins) > 0 && ins[0].Next != nil {
			ifaces++
		}
	}
	t.Logf("%d random stages confirmed (%d with interfaces)", done, ifaces)
	if done < int(seeds)*3/4 {
		t.Errorf("only %d random stages small enough", done)
	}
}

// nworld is a world whose countries end nil or empty by the path they took, as another system's value reducer's do
// (macchina#26): a plan with none leaves them nil, a plan with one leaves them empty once its calendar is read (a
// slice cloned from past its last element is empty, not nil). Left has omitempty, so JSON writes both alike, as
// nothing; Kept hasn't, so JSON writes null apart from [].
type nworld struct {
	Left  []string `json:"left,omitempty"`
	Kept  []string `json:"kept"`
	Plans int      `json:"plans,omitempty"` // the plans the outside has left
}

// countries is the field the world's countries are in: Left, or Kept.
func (w *nworld) countries(kept bool) *[]string {
	if kept {
		return &w.Kept
	}
	return &w.Left
}

// nilOrEmpty is the system: the outside publishes a plan, with a country or none; the calendar reads the first
// country's calendar and takes it off the list.
func nilOrEmpty(kept bool) *System[nworld] {
	calendar := &Consumer[struct{}]{
		Name: "calendar", Takes: []string{"plan"},
		Machine: macchina.StepFunc[struct{}, In, Out](func(s struct{}, in In) (struct{}, []Out) {
			switch in.Name {
			case Deliver:
				return s, []Out{Do("read", nil)}
			case Error:
				return s, []Out{Fail("read failed")}
			}
			return s, nil
		}),
		Initial:    []struct{}{{}},
		Deliveries: func(struct{}) []In { return []In{Delivery("plan", nil)} },
		Answers:    func(struct{}, Out) []In { return []In{Fact("read", nil)} },
	}
	member := Join(calendar, func(w nworld, m Msg) (struct{}, In) {
		return struct{}{}, Delivery(m.Type, nil)
	}, func(w nworld, _ struct{}, _ Out) []Outcome[nworld] {
		read := w
		c := read.countries(kept)
		*c = slices.Clone((*c)[min(1, len(*c)):])
		return []Outcome[nworld]{{Fact: Fact("read", nil), World: read}, {Fact: Fact(Error, nil), World: w}}
	})
	env := func(w nworld) []EnvEvent[nworld] {
		if w.Plans == 0 {
			return nil
		}
		one, none := nworld{}, nworld{}
		*one.countries(kept) = []string{"IT"}
		*none.countries(kept) = slices.Clone([]string(nil))
		return []EnvEvent[nworld]{{Msg: Msg{Type: "plan", ID: "plan:IT"}, World: one},
			{Msg: Msg{Type: "plan", ID: "plan:none"}, World: none}}
	}
	return &System[nworld]{Name: fmt.Sprintf("nil or empty, kept %v", kept), Members: []Member[nworld]{member},
		Initial: []nworld{{Plans: 1}}, Env: env, Reliable: true}
}

// A state that holds a slice as nil on one path and as empty on another is the state JSON says it is: one where its
// field has omitempty (JSON writes neither, the reducers' len reads 0 in both), two where it hasn't (null and []).
// The explorer, the second checker and System.Check count the same states either way (macchina#26: the explorer
// counted two where the others counted one), and the field without omitempty one state more for each the two paths
// meet at.
func TestNilAndEmptyAreOneStateWhereJSONSaysSo(t *testing.T) {
	t.Parallel()
	var states [2]int
	for i, kept := range []bool{false, true} {
		sys := nilOrEmpty(kept)
		rep, nrep, err := ConfirmWhole(Naive{Raw: true}, Whole{Workers: 2}, sys)
		if !rep.Complete || err != nil {
			t.Fatalf("%s: complete %v, %v", sys.Name, rep.Complete, err)
		}
		srep, err := sys.Check()
		if err != nil {
			t.Fatalf("%s: System.Check: %v", sys.Name, err)
		}
		if rep.States != nrep.States || rep.States != srep.States {
			t.Errorf("%s: the explorer %d states, the second checker %d, System.Check %d", sys.Name, rep.States,
				nrep.States, srep.States)
		}
		t.Logf("%s: %d states, %d edges, %d at rest", sys.Name, rep.States, rep.Edges, rep.Settled)
		states[i] = rep.States
	}
	if states[1] <= states[0] {
		t.Errorf("with omitempty %d states, without %d: nil and empty taken for one where JSON tells them apart",
			states[0], states[1])
	}
}

// otherIgnores are the events a random stage's ignoring pass checks: those its Ignores may have, the ones it has left
// out first, then the rest, and another stage's of a type a member takes.
func otherIgnores(st Stage[rworld]) []Msg {
	var out []Msg
	cands := []Msg{{Type: rtype(rtypes - 1), ID: "other"}, {Type: rtype(rtypes - 2), ID: "other"},
		{Type: "nobody's", ID: "other"}, {Type: rtype(1), ID: "later"}}
	for _, m := range cands {
		if !slices.Contains(st.Ignores, m) {
			out = append(out, m)
		}
	}
	return out
}

// The ignoring pass (Explored.CheckIgnores) is the stage's exploration again with the other events to ignore: on
// random stages, the same report as CheckStageTo's with them (states, edges, states at rest, completeness, conditions
// broken, known bugs), and the second checker's, exploring the stage with them again.
func TestTheIgnoringPassIsTheExplorationAgain(t *testing.T) {
	t.Parallel()
	done, broke := 0, 0
	for seed := range seeds {
		st := rstage(seed)
		if !small(st.Sys) {
			continue
		}
		o := Whole{Workers: 2, MaxStates: rmax}
		first, _, kept, _ := CheckStageKept(o, st)
		if !first.Complete {
			continue
		}
		ignores := otherIgnores(st)
		rep, nrep, err := ConfirmIgnores(Naive{Raw: true, MaxStates: 20 * rmax}, o, kept, ignores)
		if errors.Is(err, ErrDisagree) {
			t.Errorf("seed %d: %s", seed, disagreement(err))
			continue
		}
		again := st
		again.Ignores = ignores
		want, _, werr := CheckStageTo(o, again)
		if rep.States != want.States || rep.Edges != want.Edges || rep.Settled != want.Settled ||
			rep.Complete != want.Complete || !slices.Equal(rep.Broken, want.Broken) ||
			len(rep.Bugs) != len(want.Bugs) || (err == nil) != (werr == nil) {
			t.Errorf("seed %d: the ignoring pass %d states, %d edges, %d at rest, broken %q, %d bugs, error %v; "+
				"explored again %d, %d, %d, broken %q, %d bugs, error %v", seed, rep.States, rep.Edges, rep.Settled,
				rep.Broken, len(rep.Bugs), err != nil, want.States, want.Edges, want.Settled, want.Broken, len(want.Bugs),
				werr != nil)
		}
		done++
		if slices.ContainsFunc(nrep.Broken, func(b string) bool { return strings.HasPrefix(b, "ignores ") }) {
			broke++
		}
	}
	t.Logf("%d random ignoring passes confirmed (%d with an ignored event that changes something)", done, broke)
	if done < int(seeds)*3/4 {
		t.Errorf("only %d random stages small enough", done)
	}
	if broke == 0 {
		t.Errorf("no ignoring pass broke an Ignores check: the test sees nothing")
	}
}

// The second checker sees a mistake planted in the explorer: each of these, on the random systems, makes them
// disagree somewhere.
func TestTheSecondCheckerSeesAPlantedMistake(t *testing.T) {
	defer func() { planted = "" }()
	for _, p := range []string{plantedCollisions, plantedQueueFails, plantedMinimize, plantedNoClosure,
		plantedReplayLeaves, plantedReplayWorlds} {
		planted = p
		caught, from := -1, uint64(0)
		if p == plantedReplayLeaves { // the first to show it is 449: the 449 before are a minute under -race
			from = longtest.Size[uint64](449, 0)
		}
		for seed := from; seed < 2000; seed++ {
			var err error
			var complete bool
			if !small(rsystem(seed)) || !small(rstage(seed).Sys) {
				continue
			}
			if p == plantedReplayLeaves {
				st := rstage(seed)
				o := Whole{Workers: 1, MaxStates: rmax}
				var rep WholeReport
				var kept *Explored[rworld]
				if rep, _, kept, _ = CheckStageKept(o, st); rep.Complete {
					rep, _, err = ConfirmIgnores(Naive{Raw: true, MaxStates: 20 * rmax}, o, kept, otherIgnores(st))
				}
				complete = rep.Complete
			} else if p == plantedMinimize || p == plantedNoClosure || p == plantedReplayWorlds {
				var rep WholeReport
				rep, _, _, err = ConfirmStageTo(Naive{Raw: true, MaxStates: 20 * rmax}, Whole{Workers: 1, MaxStates: rmax},
					rstage(seed))
				complete = rep.Complete
			} else {
				var rep WholeReport
				rep, _, err = ConfirmWhole(Naive{Raw: true, MaxStates: 20 * rmax}, Whole{Workers: 1, MaxStates: rmax},
					rsystem(seed))
				complete = rep.Complete
			}
			if complete && errors.Is(err, ErrDisagree) {
				caught = int(seed)
				break
			}
		}
		t.Logf("%s: random world %d disagrees", p, caught)
		if caught < 0 {
			t.Errorf("%s: never caught", p)
		}
	}
}

// minimize, on random deterministic automata: its result has the same language (the same labels and ends after every
// word) and is minimal (every two states told apart), by the second checker's walk and table.
func TestMinimizeOnRandomAutomata(t *testing.T) {
	t.Parallel()
	for seed := range uint64(500) {
		r := rand.New(rand.NewPCG(seed, 3))
		n, labels, obs := 2+r.IntN(30), 1+r.IntN(4), 1+r.IntN(3)
		next := make([][]Edge, n)
		end := make([]int, n)
		d := ndfa{raw: n}
		var ws []rworld
		for o := range obs {
			ws = append(ws, rworld{V: [4]int{o}})
		}
		for i := range n {
			end[i] = -1
			d.next = append(d.next, map[string]int{})
			d.obs = append(d.obs, map[string]bool{})
			d.weight = append(d.weight, 0)
		}
		// the last obs states are the sinks, one for each end's world (as buildFor makes them); the others step on
		// some labels, and end into some sinks
		obs = min(obs, n-1)
		sinks := map[int]int{}
		for o := range obs {
			end[n-1-o] = o
			sinks[n-1-o] = o
		}
		lab := make([]Label, labels+1)
		for l := 1; l <= labels; l++ {
			lab[l] = Label{Env: fmt.Sprintf("l%d", l)}
		}
		for i := range n {
			if end[i] >= 0 {
				continue
			}
			for l := 1; l <= labels; l++ {
				if r.IntN(2) == 0 {
					continue
				}
				to := r.IntN(n)
				if end[to] >= 0 {
					continue
				}
				next[i] = append(next[i], Edge{Label: l, To: to})
				d.next[i][jsonKey(lab[l])] = to
			}
			for s, o := range sinks {
				if r.IntN(3) == 0 {
					next[i] = append(next[i], Edge{Label: -1, To: s})
					d.obs[i][jsonKey(ws[o])] = true
				}
			}
		}
		start, mnext, mend, class := minimize(0, next, end)
		in := &Interface[rworld]{Start: start, Next: mnext, End: mend, Labels: lab, Obs: ws, Raw: n,
			Weight: make([]float64, len(mnext))}
		// only the states reachable from the start count: the others' classes may not be minimal among themselves
		reach := map[int]bool{}
		todo := []int{0}
		for len(todo) > 0 {
			v := todo[0]
			todo = todo[1:]
			if reach[v] {
				continue
			}
			reach[v] = true
			for _, e := range next[v] {
				todo = append(todo, e.To)
			}
		}
		keep := map[int]bool{}
		for v := range reach {
			keep[class[v]] = true
		}
		if len(keep) != len(mnext) {
			in = restrict(in, keep)
		}
		if err := sameInterface(d, in, 10_000); err != nil {
			t.Fatalf("seed %d: %v\n%v %v", seed, err, next, end)
		}
	}
}

// restrict keeps in's states in keep (renumbered), for an automaton with states no word reaches.
func restrict(in *Interface[rworld], keep map[int]bool) *Interface[rworld] {
	ids := slices.Sorted(func(yield func(int) bool) {
		for k := range keep {
			if !yield(k) {
				return
			}
		}
	})
	re := map[int]int{}
	for i, k := range ids {
		re[k] = i
	}
	out := *in
	out.Start = re[in.Start]
	out.Next, out.End, out.Weight = nil, nil, make([]float64, len(ids))
	for _, k := range ids {
		var es []Edge
		for _, e := range in.Next[k] {
			es = append(es, Edge{Label: e.Label, To: re[e.To]})
		}
		out.Next, out.End = append(out.Next, es), append(out.End, in.End[k])
	}
	return &out
}

// disagreement is err's lines that say where the two checkers disagree.
func disagreement(err error) string {
	var out []string
	for _, l := range strings.Split(err.Error(), "\n") {
		if strings.Contains(l, ErrDisagree.Error()) || strings.Contains(l, "not sound") {
			out = append(out, l)
		}
	}
	return strings.Join(out, "\n")
}
