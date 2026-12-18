package kvasir

import (
	"fmt"
	"math/rand/v2"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/internal/longtest"
)

// A harder random comparison for the fused runs than fstage's: in one outside, events that move the member's part (in
// some worlds only) beside events that don't, both carrying events the member takes; longer runs; labels that mostly
// don't read the part, so the outside may go first; crashes and faults on the same event; up to four deliveries.

const mover = "mover" // the mark of an event that may move the part: an event nobody takes

// The stage before may stop: at some of its places, in one to three ways (hEnd + k), no event after; which it may
// choose is a mask of them. hStop + mask is the place that has stopped, which way not chosen yet (EnvEvent.Stop).
const hStop, hEnd = 80, 90

// plantedEndsApart projects two ends a condition tells apart on one.
const plantedEndsApart = "two ends a condition tells apart made one"

// twins has a place of hstage's outside often do what the one before it does, one place further: Fused.Class then takes
// places for one, and the runs are remembered from one to the other.
var twins bool

// hstage is a random stage with its fused runs. ends: the stage before may stop in several ways, chosen once the member is
// at rest (EnvEvent.Last), the conditions at rest telling the first way from the others but never the second from the
// third. apart is then the outside with the three ways as they are; the stage's own has the third as the second (the
// ends projected on what a condition reads), so comparing a fused stage with one with that outside asks both.
//
// clock: the stage has events of its own too (rworld.Env counts them), there whatever the stage before did. takes: an
// end takes away a step of the stage before that isn't marked as an Input, so Fused must refuse the stage.
func hstage(seed uint64, ends, clock bool) (st Stage[rworld], apart func(rworld) []EnvEvent[rworld], takes bool) {
	r := rand.New(rand.NewPCG(seed, 11))
	m := genMember(r, "m0")
	for p := range 2 {
		for range r.IntN(4) {
			op := rop{j: r.IntN(3), v: r.IntN(3), typ: rtype(r.IntN(rtypes))}
			op.kind = []string{"inc", "set", "set", "lock", "publish", "fail", "wait"}[r.IntN(7)]
			m.prog[p] = append(m.prog[p], op)
		}
	}
	if !slices.Contains(m.takes, "t0") {
		m.takes = append(m.takes, "t0")
	}
	sys := &System[rworld]{Name: fmt.Sprintf("hard %d", seed), Members: []Member[rworld]{m.member()}}
	st = Stage[rworld]{Sys: sys}
	type edge struct {
		to    int
		msgs  []Msg
		crash bool
		kind  int // 1: sets V[j] where it is v, 2: adds one to V[j], else nothing
		j, v  int
	}
	ups := 3 + r.IntN(3)
	if twins {
		ups += 3
	}
	auto := make([][]edge, ups)
	ncrash := 0
	for i := range ups - 1 {
		for range 1 + r.IntN(2) {
			e := edge{to: i + 1 + r.IntN(min(2, ups-1-i)), crash: r.IntN(5) == 0, kind: r.IntN(5), j: r.IntN(3), v: r.IntN(3)}
			if i == 0 || r.IntN(2) > 0 {
				e.msgs = append(e.msgs, Msg{Type: rtype(r.IntN(2)), ID: fmt.Sprintf("up:%d", r.IntN(ups))})
			}
			if e.kind == 1 || e.kind == 2 {
				e.msgs = append(e.msgs, Msg{Type: mover, ID: fmt.Sprint(e.j)})
			}
			if e.crash {
				ncrash++
			}
			auto[i] = append(auto[i], e)
		}
	}
	if twins {
		r4 := rand.New(rand.NewPCG(seed, 14))
		for i := 1; i < ups-1; i++ {
			if r4.IntN(3) > 0 {
				auto[i] = slices.Clone(auto[i-1])
				for k := range auto[i] {
					auto[i][k].to = min(auto[i][k].to+1, ups-1)
				}
			}
		}
	}
	input := r.IntN(4) > 0
	r2 := rand.New(rand.NewPCG(seed, 12)) // of its own: without ends the systems stay the same
	stops := make([]int, ups)             // the ways each place may stop in, a mask
	said := r2.IntN(3) > 0                // with the Stop steps
	if ends {
		for i := range stops {
			if len(auto[i]) == 0 || r2.IntN(2) == 0 {
				stops[i] = 1 + r2.IntN(7)
			}
		}
	}
	if !input {
		at := make([]bool, ups)
		at[0] = true
		for i := range at {
			for _, e := range auto[i] {
				at[e.to] = at[e.to] || at[i]
			}
			takes = takes || at[i] && stops[i] != 0 && len(auto[i]) > 0
		}
	}
	var ticks []edge
	ordered := false
	if clock {
		r3 := rand.New(rand.NewPCG(seed, 13))
		for i := range 1 + r3.IntN(2) {
			e := edge{msgs: []Msg{{Type: rtype(r3.IntN(2)), ID: fmt.Sprintf("tick:%d", i)}}, j: r3.IntN(3)}
			if r3.IntN(3) == 0 { // it moves the member's part
				e.kind, e.msgs = 2, append(e.msgs, Msg{Type: mover, ID: fmt.Sprint(e.j)})
			}
			ticks = append(ticks, e)
		}
		if ordered = r3.IntN(3) == 0; ordered { // the last of a step's events heard, or a dead one, stays written
			sys.EveryOrder = true
		}
	}
	before := func(w rworld) []EnvEvent[rworld] {
		var evs []EnvEvent[rworld]
		to := func(up int, last, stop bool) {
			n := w
			n.Up = up
			evs = append(evs, EnvEvent[rworld]{World: n, Input: true, Last: last, Stop: stop})
		}
		ways := func(mask int) {
			for k := range 3 {
				if mask>>k&1 > 0 {
					to(hEnd+k, true, false)
				}
			}
		}
		if w.Up >= hEnd {
			return nil
		}
		if w.Up >= hStop {
			ways(w.Up - hStop)
			return evs
		}
		for _, e := range auto[w.Up] {
			n := w
			n.Up = e.to
			switch {
			case e.kind == 1 && n.V[e.j] == e.v:
				n.V[e.j] = (e.v + 1) % 3
			case e.kind == 2:
				n.V[e.j] = (n.V[e.j] + 1) % 3
			}
			evs = append(evs, EnvEvent[rworld]{World: n, More: e.msgs, Crash: e.crash, Input: input})
		}
		if m := stops[w.Up]; m != 0 {
			ways(m)
			if said && len(auto[w.Up]) > 0 {
				switch m { // one way: the step is to it (stopPlaces)
				case 1, 2, 4:
					to(hEnd+m>>1, false, true)
				default:
					to(hStop+m, false, true)
				}
			}
		}
		return evs
	}
	env := func(w rworld) []EnvEvent[rworld] {
		evs := before(w)
		if w.Env < len(ticks) {
			e, n := ticks[w.Env], w
			n.Env++
			if e.kind == 2 {
				n.V[e.j] = (n.V[e.j] + 1) % 3
			}
			evs = append(evs, EnvEvent[rworld]{World: n, More: e.msgs})
		}
		return evs
	}
	apart = env
	sys.Env = env
	if ends {
		one := func(up int) int { // the third way as the second
			switch {
			case up == hEnd+2 && planted != plantedEndsApart:
				return hEnd + 1
			case up == hEnd+2:
				return hEnd
			case up >= hStop && up < hEnd && (up-hStop)&4 > 0:
				return hStop + ((up-hStop)&3 | 2)
			}
			return up
		}
		sys.Env = func(w rworld) []EnvEvent[rworld] {
			var evs []EnvEvent[rworld]
			for _, e := range env(w) {
				e.World.Up = one(e.World.Up)
				if !slices.ContainsFunc(evs, func(x EnvEvent[rworld]) bool { return e.Last && x.Last && x.World.Up == e.World.Up }) {
					evs = append(evs, e)
				}
			}
			return evs
		}
	}
	sys.Initial = []rworld{{}}
	if r.IntN(3) == 0 {
		sys.Initial = append(sys.Initial, rworld{V: [4]int{1, 2, 0, 0}})
	}
	sys.Crashes = []int{-1, -1, 1}[r.IntN(3)]
	sys.IdleCrash = r.IntN(2) == 0
	sys.MaxDeliver = 1 + r.IntN(4)
	sys.Faults = 1 + r.IntN(2)
	sys.Reliable = r.IntN(2) == 0
	sys.BoundFaults = r.IntN(4) > 0
	if r.IntN(3) == 0 {
		sys.Fault = func(f In) bool { return f.Name == "held" }
	}
	if r.IntN(4) == 0 {
		sys.Carried = func(w rworld, m Msg) rworld {
			if m.Type == DeadType {
				w.V[2] = 2
			}
			return w
		}
	}
	if ordered {
		carried := sys.Carried
		sys.Carried = func(w rworld, m Msg) rworld {
			if carried != nil {
				w = carried(w, m)
			}
			switch m.Type {
			case DeadType:
				w.V[3] = 1
			case "t0":
				w.V[3] = 2
			}
			return w
		}
	}
	a, b := r.IntN(3), r.IntN(3)
	if r.IntN(2) == 0 {
		v := r.IntN(3)
		sys.Invariants = append(sys.Invariants, macchina.Invariant[rworld]{Name: fmt.Sprintf("v%d and v%d are not %d", a, b, v),
			Check: func(w rworld) error {
				if w.V[a] == v && w.V[b] == v {
					return fmt.Errorf("they are")
				}
				return nil
			}})
	}
	sys.Settled = append(sys.Settled, macchina.Invariant[rworld]{Name: fmt.Sprintf("v%d is v%d", a, b),
		Check: func(w rworld) error {
			if len(env(w)) == 0 && w.V[a] != w.V[b] {
				return fmt.Errorf("they differ")
			}
			return nil
		}})
	if ends {
		v := r2.IntN(3)
		sys.Settled = append(sys.Settled, macchina.Invariant[rworld]{Name: fmt.Sprintf("stopped the first way, v%d is not %d", a, v),
			Check: func(w rworld) error {
				if w.Up == hEnd && w.Env == len(ticks) && w.V[a] == v {
					return fmt.Errorf("it is")
				}
				return nil
			}}, macchina.Invariant[rworld]{Name: fmt.Sprintf("stopped another way, v%d is not %d", b, v),
			Check: func(w rworld) error {
				if w.Up > hEnd && w.Env == len(ticks) && w.V[b] == v {
					return fmt.Errorf("it is")
				}
				return nil
			}})
	}
	reads := r.IntN(4) == 0 // the labels read the part
	shown := r.IntN(1 << (rtypes + 1))
	if r.IntN(2) == 0 { // only what the outside and a crash publish
		for _, p := range m.prog {
			for _, op := range p {
				shown &^= 1 << typeIndex(op.typ)
			}
		}
	}
	shows := func(before rworld, m Msg) (Msg, bool) {
		if m.Type == mover || shown&(1<<typeIndex(m.Type)) == 0 {
			return m, false
		}
		if reads {
			m.Data = before.V[0]
		}
		return m, true
	}
	signals := func(before, after rworld) []Msg {
		if before.V[1] != after.V[1] {
			return []Msg{{Type: "signal", ID: fmt.Sprint(after.V[1])}}
		}
		return nil
	}
	switch r.IntN(6) {
	case 0: // the last stage: nobody hears it
	case 1:
		st.Shows, st.Signals = shows, signals
	case 2:
		st.To = []Audience[rworld]{{Shows: shows}, {Shows: shows, Own: true}}
	default:
		st.Shows = shows
	}
	st.Obs = func(w rworld) rworld { return rworld{V: w.V} }
	for i := range 2 {
		if r.IntN(2) == 0 {
			st.Ignores = append(st.Ignores, Msg{Type: rtype(rtypes - 1 - i), ID: "other"})
		}
	}
	left := make([]int, ups)
	for i := ups - 1; i >= 0; i-- {
		for _, e := range auto[i] {
			n := left[e.to]
			if e.crash {
				n++
			}
			left[i] = max(left[i], n)
		}
	}
	sys.Fused = &Fused[rworld]{
		Same: func(a, b rworld) bool { return a.V == b.V },
		With: func(dst, src rworld) rworld { dst.V = src.V; return dst },
		Moves: func(e EnvEvent[rworld]) bool {
			return slices.ContainsFunc(e.More, func(m Msg) bool { return m.Type == mover || reads || ordered && m.Type == "t0" })
		},
		Audit: seed%4 == 0, OutsideFirst: seed%3 > 0, Quiet: true,
	}
	if seed%5 > 0 && (sys.Reliable || sys.BoundFaults) {
		sys.Fused.MoreCrashes = func(w rworld) int {
			if w.Up >= hStop {
				return 0
			}
			return left[w.Up]
		}
	}
	classes := map[string]uint64{}
	of := make([]uint64, ups)
	for i := range ups {
		key := fmt.Sprint(left[i], stops[i])
		for _, e := range auto[i] {
			key += fmt.Sprint(" ", e.msgs, e.crash, e.kind, e.j, e.v, left[e.to])
		}
		if _, ok := classes[key]; !ok {
			classes[key] = uint64(len(classes))
		}
		of[i] = classes[key]
	}
	sys.Fused.Place = func(dst, src rworld) rworld { dst.Up = src.Up; return dst }
	sys.Fused.Class = func(w rworld) uint64 {
		if w.Up >= hStop {
			return uint64(1000 + w.Up)
		}
		return of[w.Up]
	}
	return st, apart, takes
}

// hcount is what the comparison exercised.
type hcount struct{ systems, refused, orders, first, both, forgets, rescued, broken, crash, mid, remembered int }

func hdisagrees(seed uint64, ends, clock bool, c *hcount, sv *saved) error {
	st, apart, takes := hstage(seed, ends, clock)
	o := Whole{Workers: 1, MaxStates: 2_500}
	plain := *st.Sys
	plain.Fused, plain.Env = nil, apart
	fst := st
	fst.Sys = &plain
	full, fins, fkept, ferr := CheckStageKept(o, fst)
	if !full.Complete {
		return nil
	}
	red, rins, rkept, rerr := CheckStageKept(o, st)
	for rerr != nil && (strings.Contains(rerr.Error(), "Quiet") || strings.Contains(rerr.Error(), "fails by itself")) {
		if strings.Contains(rerr.Error(), "Quiet") {
			st.Sys.Fused.Quiet = false
		} else {
			st.Sys.Fused.MoreCrashes = nil
		}
		red, rins, rkept, rerr = CheckStageKept(o, st)
	}
	c.systems++
	if red.Remembered > 0 {
		c.remembered++
	}
	says := func(err error, what string) bool { return err != nil && strings.Contains(err.Error(), what) }
	const byOrder = "by their order"
	if refused := says(rerr, "takes away"); refused || takes && planted != plantedFusedEndTakes && !says(rerr, byOrder) {
		if !refused || !takes {
			return fmt.Errorf("an end takes away a step that isn't an Input: %v, and refused: %v (%v)", takes, refused, rerr)
		}
		c.refused++
		return nil
	}
	// an order that matters (EveryOrder): the fused run asks a run's steps all at once, so its violation has another name
	if a, b := says(ferr, byOrder), says(rerr, byOrder); a || b {
		if a != b {
			return fmt.Errorf("an order that matters: step by step %v, fused %v (%v; %v)", a, b, ferr, rerr)
		}
		c.orders++
		return nil
	}
	sv.add(full, red)
	if red.Reduced > 0 {
		c.first++
		if red.Reduced < red.States-red.Settled {
			c.both++
		}
	}
	if len(full.Broken) > 0 {
		c.broken++
	}
	if st.Sys.Fused.MoreCrashes != nil {
		f := *st.Sys
		g := *f.Fused
		g.MoreCrashes, f.Fused = nil, &g
		nst := st
		nst.Sys = &f
		if rep, _, _ := CheckStageTo(o, nst); rep.States > red.States {
			c.forgets++
		}
	}
	const rest = "comes to rest"
	if red.Reduced > 0 && slices.Contains(full.Broken, rest) && !slices.Contains(red.Broken, rest) {
		// stuck until an event of the outside comes: not asked (TestAuditRescuedByAnInput). Then the whole, the
		// outside's steps its own, must come to rest
		c.rescued++
		p2 := plain
		p2.Env = func(w rworld) []EnvEvent[rworld] {
			evs := plain.Env(w)
			for i := range evs {
				evs[i].Input = false
			}
			return evs
		}
		f2 := fst
		f2.Sys = &p2
		rep, _, _ := CheckStageTo(o, f2)
		if slices.Contains(rep.Broken, rest) {
			return fmt.Errorf("the whole doesn't come to rest, and the fused doesn't say so")
		}
		full.Broken = slices.DeleteFunc(slices.Clone(full.Broken), func(s string) bool { return s == rest })
		if len(full.Broken) == 0 {
			ferr = nil
		}
	}
	if err := sameVerdict(full, red, ferr, rerr); err != nil {
		return fmt.Errorf("%w\n%v", err, rerr)
	}
	for i := range fins {
		if err := sameLanguage(fins[i], rins[i]); err != nil {
			return fmt.Errorf("audience %d: %w", i, err)
		}
	}
	a, aerr := fkept.CheckIgnores(o, otherIgnores(fst))
	b, berr := rkept.CheckIgnores(o, otherIgnores(st))
	drop := func(r *WholeReport) {
		r.Broken = slices.DeleteFunc(slices.Clone(r.Broken), func(s string) bool { return s == rest })
	}
	drop(&a)
	drop(&b)
	if !slices.Equal(a.Broken, b.Broken) {
		return fmt.Errorf("the ignoring pass: %q, fused %q (%v, %v)", a.Broken, b.Broken, aerr != nil, berr != nil)
	}
	return nil
}

func TestHardFusedRuns(t *testing.T) { hardRuns(t, false, false) }

// The same with events of the stage's own beside the stage before's.
func TestHardFusedRunsWithAClock(t *testing.T) { hardRuns(t, false, true) }

// The same with a stage before that stops in several ways (hstage, ends).
func TestHardFusedRunsWithEnds(t *testing.T) { hardRuns(t, true, false) }

func TestHardFusedRunsWithEndsAndAClock(t *testing.T) { hardRuns(t, true, true) }

// Seed 2673 of TestHardFusedRunsWithEnds: the stage before's steps aren't marked as inputs, so the member, stuck, comes
// to rest by them, and an end takes them away. Taken at rest alone, the end leaves no stuck state: the fused run said
// nothing where step by step "comes to rest" is broken. It must be refused.
func TestAnEndThatTakesAStepOfTheStagesOwnIsRefused(t *testing.T) {
	var c hcount
	var sv saved
	if err := hdisagrees(2673, true, false, &c, &sv); err != nil || c.refused != 1 {
		t.Errorf("seed 2673: %v, %d refused, want 1", err, c.refused)
	}
	defer func(old string) { planted = old }(planted)
	planted = plantedFusedEndTakes
	if err := hdisagrees(2673, true, false, &c, &sv); err == nil {
		t.Error("with the check off the fused run and step by step agree: the test no longer sees what the check is for")
	} else {
		t.Logf("the check off: %.200v", err)
	}
}

// The same with an outside that has places alike, so that the runs are remembered from one to another (twins).
func TestHardFusedRunsRemembered(t *testing.T) {
	defer func(most int64) { twins, maxKeptSteps = false, most }(maxKeptSteps)
	twins = true
	hardRuns(t, false, false)
	hardRuns(t, true, true)
	maxKeptSteps = 20 // most runs taken from their own state
	hardRuns(t, false, false)
}

// A mistake in what is remembered is seen by taking a run remembered again (again), and one that could make the
// exploration say something false by the comparison with the whole too, that left out.
func TestHardFusedRunsRememberedSeePlanted(t *testing.T) {
	defer func(old string) { planted, twins, unchecked = old, false, false }(planted)
	twins = true
	for _, mistake := range []string{plantedFusedNoClass, plantedFusedNoFails, plantedFusedNoCounts, plantedFusedNoForget} {
		for _, unchecked = range []bool{false, true} {
			if unchecked && mistake != plantedFusedNoFails && mistake != plantedFusedNoCounts {
				break // NoClass: a step remembered of the outside's isn't there, the exploration panics. NoForget: states
				// alike aren't merged, which says nothing false
			}
			planted = mistake
			var sv saved
			var n hcount
			caught, again, at := 0, 0, uint64(0)
			for seed := range uint64(600) {
				err := hdisagrees(seed, false, false, &n, &sv)
				if err == nil {
					continue
				}
				if strings.Contains(err.Error(), "a run remembered isn't") {
					again++
				}
				if caught++; caught == 1 {
					at = seed
				}
				if caught == longtest.Size(1, 600) {
					break
				}
			}
			t.Logf("%s (unchecked %v): caught by %d of %d, %d by taking it again, the first seed %d", mistake, unchecked, caught,
				n.systems, again, at)
			if caught == 0 || !unchecked && again == 0 {
				t.Errorf("%s (unchecked %v): never caught", mistake, unchecked)
			}
		}
	}
}

func hardRuns(t *testing.T, ends, clock bool) {
	n, _ := strconv.Atoi(os.Getenv("SEEDS"))
	from, _ := strconv.Atoi(os.Getenv("FROM"))
	if n == 0 {
		n = longtest.Size(50, 2000)
	}
	var sv saved
	var c hcount
	bad := 0
	for seed := from; seed < from+n; seed++ {
		at := time.Now()
		err := hdisagrees(uint64(seed), ends, clock, &c, &sv)
		if d := time.Since(at); d > 5*time.Second {
			fmt.Println("slow: seed", seed, d)
		}
		if err != nil {
			t.Errorf("seed %d: %.1500v", seed, err)
			if bad++; bad == 4 {
				break
			}
		}
	}
	t.Logf("%v\n%+v", sv, c)
}

func TestHardFusedRunsSeePlanted(t *testing.T) {
	defer func(old string) { planted = old }(planted)
	for _, c := range []struct {
		mistake string
		ends    bool
		first   uint64 // the first seed to show it: where the search starts, unless MACCHINA_LONG=1
	}{{plantedFusedCrash, false, 56}, {plantedFusedSame, false, 4}, {plantedFusedLoud, false, 4},
		{plantedFusedCrash, true, 81}, {plantedFusedSame, true, 181}, {plantedFusedLoud, true, 9},
		{plantedEndsApart, true, 8}, {plantedFusedNoStop, true, 32}} { // plantedFusedEndTakes: one seed in 2,600 shows it, TestAnEndThatTakesAStepOfTheStagesOwnIsRefused
		planted = c.mistake
		var sv saved
		var n hcount
		caught := 0
		for seed := longtest.Size(c.first, 0); seed < 600; seed++ {
			if hdisagrees(seed, c.ends, false, &n, &sv) != nil {
				if caught++; caught == longtest.Size(1, 600) {
					break
				}
			}
		}
		t.Logf("%s (ends %v): caught by %d of %d", c.mistake, c.ends, caught, n.systems)
		if caught == 0 {
			t.Errorf("%s: never caught", c.mistake)
		}
	}
}
