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

// The stage games (game_stages.go) against the whole: random chains of stages with choice points (go, stop, retry), each solved stage
// by stage and as one arena; whenever the pipeline answers Won, the whole is won and the composed policy wins it
// (checked on the whole arena). And the counterexamples to a naive composition, each pinned, with the mistake that
// would let it through planted to see the test fail.

// cw is a random chain's world: each stage's part (two values), the outside's events left, each later stage's place
// in the interface of the stage before it.
type cw struct {
	P   [3][2]int `json:"p"`
	Env int       `json:"env,omitempty"`
	Up  [3]int    `json:"up,omitempty"`
}

// cop is a step of a chain member's program.
type cop struct {
	kind string // inc, set, publish, fail, wait, choose
	j, v int
	typ  string
}

// cmember is a random member of stage k: what it takes, its program, the value its load reads.
type cmember struct {
	name, takes string
	stage, read int
	prog        []cop
	obs         bool // its choice observes the value read
}

func ctype(stage, i int) string { return fmt.Sprintf("s%d.t%d", stage, i) }

func genCMember(r *rand.Rand, stage, i, stages int) cmember {
	m := cmember{name: fmt.Sprintf("m%d%d", stage, i), stage: stage, read: r.IntN(2), obs: r.IntN(2) == 0,
		takes: ctype(stage, 0)}
	if i == 1 && r.IntN(2) == 0 {
		m.takes = ctype(stage, 1) // fed by its stage's other member
	}
	chose := false
	for range 1 + r.IntN(3) {
		op := cop{j: r.IntN(2), v: r.IntN(3)}
		op.kind = []string{"inc", "set", "publish", "publish", "fail", "wait", "choose", "choose"}[r.IntN(8)]
		switch op.kind {
		case "choose":
			if chose {
				op.kind = "inc"
			}
			chose = true
		case "publish":
			switch {
			case stage+1 < stages && (m.takes == ctype(stage, 1) || r.IntN(3) > 0):
				op.typ = ctype(stage+1, 0)
			case m.takes == ctype(stage, 0):
				op.typ = ctype(stage, 1)
			default:
				op.kind = "set"
			}
		}
		if op.kind == "wait" && slices.ContainsFunc(m.prog, func(o cop) bool { return o.kind == "publish" }) {
			op.kind = "fail" // a wait after a publish republishes for ever: an unbounded queue
		}
		m.prog = append(m.prog, op)
	}
	return m
}

// outs is the program from step i on, up to and with its choice point; ok says the choice is reached.
func (m cmember) outs(s rrun, from int) []Out {
	var outs []Out
	for _, op := range m.prog[from:] {
		switch op.kind {
		case "inc":
			outs = append(outs, Do(fmt.Sprintf("inc:%d", op.j), nil))
		case "set":
			outs = append(outs, Do(fmt.Sprintf("set:%d:%d", op.j, op.v), nil))
		case "publish":
			outs = append(outs, Publish(op.typ, fmt.Sprintf("%s:%d", m.name, s.R), nil))
		case "fail":
			if s.R == op.v {
				return append(outs, Fail("its value"))
			}
		case "wait":
			if s.R == op.v {
				return append(outs, Wait("its value"))
			}
		case "choose":
			o := any(nil)
			if m.obs {
				o = map[string]int{"r": s.R}
			}
			return append(outs, Choose("next", o, "go", "stop", "retry"))
		}
	}
	return outs
}

func (m cmember) member() Member[cw] {
	after := slices.IndexFunc(m.prog, func(o cop) bool { return o.kind == "choose" }) + 1
	c := &Consumer[rrun]{Name: m.name, Takes: []string{m.takes},
		Machine: macchina.StepFunc[rrun, In, Out](func(s rrun, in In) (rrun, []Out) {
			switch in.Name {
			case Deliver:
				return s, m.outs(s, 0)
			case "go":
				return s, m.outs(s, after)
			case "retry":
				return s, []Out{Fail("chosen")}
			case Error:
				return s, []Out{Fail("failed")}
			}
			return s, nil
		}),
		Initial: []rrun{{}},
	}
	load := func(w cw, msg Msg) (rrun, In) { return rrun{R: w.P[m.stage][m.read]}, Delivery(msg.Type, nil) }
	effect := func(w cw, _ rrun, o Out) []Outcome[cw] {
		if outs := ChoiceOutcomes(w, o); outs != nil {
			return outs
		}
		n := w
		var j, v int
		if _, err := fmt.Sscanf(o.Name, "set:%d:%d", &j, &v); err == nil {
			n.P[m.stage][j] = v
		} else if _, err := fmt.Sscanf(o.Name, "inc:%d", &j); err == nil {
			n.P[m.stage][j] = (n.P[m.stage][j] + 1) % 3
		}
		return []Outcome[cw]{{Fact: Fact("done", nil), World: n}, {Fact: Fact(Error, nil), World: w}}
	}
	return Join(c, load, effect)
}

// chain is a random pipeline of 2 or 3 stages and the System it cuts: the same members, conditions and outside.
type chain struct {
	stages     [][]cmember
	conds      [][2]int // each stage's condition at rest, its world done: P[k][a] != b
	invs       []int    // each stage's invariant: P[k][1] != 2, when set (-1 none)
	envs       int
	maxDeliver int
	crashes    int
	reliable   bool
	faults     int
}

func genChain(seed uint64) chain {
	r := rand.New(rand.NewPCG(seed, 31))
	c := chain{envs: 1 + r.IntN(4)/3, maxDeliver: 1 + r.IntN(2), crashes: r.IntN(2), reliable: r.IntN(2) == 0,
		faults: r.IntN(2)}
	n := 2 + r.IntN(2)
	for k := range n {
		var ms []cmember
		for i := range 1 + r.IntN(3)/2 {
			ms = append(ms, genCMember(r, k, i, n))
		}
		c.stages = append(c.stages, ms)
		c.conds = append(c.conds, [2]int{r.IntN(2), r.IntN(3)})
		c.invs = append(c.invs, []int{-1, 1}[r.IntN(2)])
	}
	return c
}

func (c chain) cond(k int) macchina.Invariant[cw] {
	a, b := c.conds[k][0], c.conds[k][1]
	return macchina.Invariant[cw]{Name: fmt.Sprintf("stage %d: p%d is not %d", k, a, b), Check: func(w cw) error {
		if w.P[k][a] == b {
			return errors.New("it is")
		}
		return nil
	}}
}

func (c chain) inv(k int) []macchina.Invariant[cw] {
	if c.invs[k] < 0 {
		return nil
	}
	return []macchina.Invariant[cw]{{Name: fmt.Sprintf("stage %d: p1 is never 2", k), Check: func(w cw) error {
		if w.P[k][1] == 2 {
			return errors.New("it is")
		}
		return nil
	}}}
}

func (c chain) outside(w cw) []EnvEvent[cw] {
	if w.Env == 0 {
		return nil
	}
	n := w
	n.Env--
	return []EnvEvent[cw]{{Msg: Msg{Type: ctype(0, 0), ID: fmt.Sprintf("env:%d", w.Env)}, World: n}}
}

func (c chain) whole() *System[cw] {
	sys := &System[cw]{Name: "whole", Initial: []cw{{Env: c.envs}}, Env: c.outside, MaxDeliver: c.maxDeliver,
		Crashes: c.crashes, Reliable: c.reliable, Faults: c.faults}
	for k, ms := range c.stages {
		for _, m := range ms {
			sys.Members = append(sys.Members, m.member())
		}
		sys.Invariants = append(sys.Invariants, c.inv(k)...)
		cond := c.cond(k)
		sys.Settled = append(sys.Settled, macchina.Invariant[cw]{Name: cond.Name, Check: func(w cw) error {
			if w.Env > 0 {
				return nil
			}
			return cond.Check(w)
		}})
	}
	return sys
}

// interfaceEnv offers the interface's steps as inputs, the stage's place in it at Up[k].
func interfaceEnv[W any](up *Interface[W], at func(W) int, to func(W, int) W) func(W) []EnvEvent[W] {
	return func(w W) []EnvEvent[W] {
		var evs []EnvEvent[W]
		for _, e := range up.Next[at(w)] {
			ev := EnvEvent[W]{World: to(w, e.To), Input: true}
			if e.Label >= 0 {
				l := up.Labels[e.Label]
				ev.Crash, ev.More = l.Crash, l.Msgs
			}
			evs = append(evs, ev)
		}
		return evs
	}
}

func (c chain) pipeline(underPolicy bool) Pipeline[cw] {
	p := Pipeline[cw]{Whole: Whole{Workers: 1}, UnderPolicy: underPolicy}
	for k, ms := range c.stages {
		p.Stages = append(p.Stages, PipelineStage[cw]{Name: fmt.Sprintf("stage %d", k), Build: func(ups [][]*Interface[cw]) Stage[cw] {
			sys := &System[cw]{Name: fmt.Sprintf("stage %d", k), MaxDeliver: c.maxDeliver, Reliable: c.reliable,
				Faults: c.faults, Invariants: c.inv(k)}
			for _, m := range ms {
				sys.Members = append(sys.Members, m.member())
			}
			cond := c.cond(k)
			var done func(cw) bool
			if k == 0 {
				sys.Initial, sys.Env, sys.Crashes, sys.IdleCrash = []cw{{Env: c.envs}}, c.outside, c.crashes, true
				done = func(w cw) bool { return w.Env == 0 }
			} else {
				up := ups[k-1][0]
				init := cw{}
				init.Up[k] = up.Start
				sys.Initial, sys.Crashes = []cw{init}, -1
				sys.Env = interfaceEnv(up, func(w cw) int { return w.Up[k] }, func(w cw, to int) cw { w.Up[k] = to; return w })
				done = func(w cw) bool { return up.End[w.Up[k]] >= 0 }
			}
			sys.Settled = []macchina.Invariant[cw]{{Name: cond.Name, Check: func(w cw) error {
				if !done(w) {
					return nil
				}
				return cond.Check(w)
			}}}
			st := Stage[cw]{Sys: sys}
			if k+1 < len(c.stages) {
				st.Shows = func(_ cw, m Msg) (Msg, bool) { return m, strings.HasPrefix(m.Type, fmt.Sprintf("s%d.", k+1)) }
				st.Obs = func(w cw) cw {
					var o cw
					o.P[k] = w.P[k]
					return o
				}
			}
			return st
		}})
	}
	return p
}

// checkComposed checks the pipeline's answer against the whole: Won means the whole is won, and the composed policy
// wins it.
func checkComposed[W any](t *testing.T, label string, pa *PipelineAnswer[W], whole *System[W], q SettleQuestion) (wholeWins bool) {
	t.Helper()
	wa, err := Settle(Game[W]{Sys: whole}, q)
	if err != nil {
		t.Fatalf("%s: the whole: %v", label, err)
	}
	if pa.Verdict != Won {
		return wa.Wins
	}
	if !wa.Wins {
		t.Fatalf("%s: the stages say won, the whole is lost; counter:\n%v", label, wa.Counter)
	}
	if err := checkOnWhole(pa, wa.Arena, q); err != nil {
		t.Fatalf("%s: %v", label, err)
	}
	return true
}

// checkOnWhole checks the composed policy on the whole arena. A key the composed policy lacks (a stage played under
// the policy of the stage before reaches fewer states) is unreachable under it, by the theorem: it is filled with
// its first alternative, then with its last, and both must win.
func checkOnWhole[W any](pa *PipelineAnswer[W], a *GameArena[W], q SettleQuestion) error {
	for _, last := range []bool{false, true} {
		pick := func(alts []string) string {
			if last {
				return alts[len(alts)-1]
			}
			return alts[0]
		}
		if pa.Randomized != nil {
			rp := RandomPolicy{}
			for k, sup := range pa.Randomized {
				rp[k] = sup
			}
			for _, v := range a.V {
				if _, ok := rp[v.Key]; v.Kind == ChoiceVertex && !ok {
					rp[v.Key] = []string{pick(v.Alts)}
				}
			}
			if err := a.CheckRandomized(rp, q); err != nil {
				return fmt.Errorf("the composed randomized policy loses the whole: %w", err)
			}
			continue
		}
		p := Policy{}
		for k, alt := range pa.Policy {
			p[k] = alt
		}
		for _, v := range a.V {
			if _, ok := p[v.Key]; v.Kind == ChoiceVertex && !ok {
				p[v.Key] = pick(v.Alts)
			}
		}
		if err := a.CheckPolicy(p, q); err != nil {
			return fmt.Errorf("the composed policy loses the whole: %w", err)
		}
	}
	return nil
}

func TestStagesAgreeWithTheWholeOnRandomChains(t *testing.T) {
	n := longtest.Size[uint64](60, 600)
	if seeds < 100 { // the race detector
		n = 12
	}
	type tally struct{ won, unknownWon, unknownLost, skipped int }
	choices, compared := 0, 0
	var counts [3][2]tally
	for seed := range n {
		c := genChain(seed)
		whole := c.whole()
		_, lerr := BuildArena(Game[cw]{Sys: whole, MaxStates: 20_000}, true)
		a, err := BuildArena(Game[cw]{Sys: whole, MaxStates: 20_000}, false)
		if err != nil || lerr != nil {
			if !strings.Contains(fmt.Sprint(err, lerr), "MaxStates") {
				t.Fatalf("seed %d: %v %v", seed, err, lerr)
			}
			counts[0][0].skipped++
			continue
		}
		compared++
		if slices.ContainsFunc(a.V, func(v GameVertex) bool { return v.Kind == ChoiceVertex }) {
			choices++
		}
		for _, fair := range []Fairness{Adversarial, BusFair, StrongFair} {
			for si, safe := range []bool{false, true} {
				q := SettleQuestion{Fair: fair, Safe: safe}
				for _, under := range []bool{false, true} {
					pa, err := SettlePipeline(c.pipeline(under), q)
					if err != nil {
						t.Fatalf("seed %d: %v", seed, err)
					}
					label := fmt.Sprintf("seed %d %s safe %v under %v", seed, fair, safe, under)
					wins := checkComposed(t, label, pa, whole, q)
					if under {
						continue
					}
					switch {
					case pa.Verdict == Won:
						counts[fair][si].won++
					case wins:
						counts[fair][si].unknownWon++
					default:
						counts[fair][si].unknownLost++
					}
				}
			}
		}
	}
	for _, fair := range []Fairness{Adversarial, BusFair, StrongFair} {
		for si, safe := range []bool{false, true} {
			c := counts[fair][si]
			t.Logf("%s safe %v: won by the stages %d; unknown, the whole won %d; unknown, the whole lost %d",
				fair, safe, c.won, c.unknownWon, c.unknownLost)
		}
	}
	t.Logf("%d chains compared (%d with choice points), %d too large for the whole (left out)", compared, choices, counts[0][0].skipped)
}

// Without choice points the stage game under StrongFair is CheckStage's "comes to rest" (and with Safe all its
// conditions but the ignored events'): the stop copy is exactly "without the stage before's events".
func TestStageGameIsCheckStagesComesToRest(t *testing.T) {
	compared := 0
	for seed := range seeds {
		st := rstage(seed)
		st.Ignores, st.Harmless = nil, nil
		if !small(st.Sys) {
			continue
		}
		rep, _, _ := CheckStage(Whole{Workers: 1}, st)
		for _, safe := range []bool{false, true} {
			sa, err := SettleStage(Game[rworld]{Sys: st.Sys}, SettleQuestion{Fair: StrongFair, Safe: safe})
			if err != nil {
				t.Fatalf("seed %d: %v", seed, err)
			}
			want := !slices.Contains(rep.Broken, "comes to rest")
			if safe {
				want = len(rep.Broken) == 0
			}
			if sa.Wins != want {
				t.Fatalf("seed %d safe %v: the stage game says %v, CheckStage broke %q (inputs %v)", seed, safe, sa.Wins, rep.Broken, sa.Inputs)
			}
		}
		compared++
	}
	t.Logf("%d random stages compared", compared)
}

// The stop copy is needed: here the stage before sends "go", then either "release" or, in another world, loops on an
// outside event of its own for ever (never at rest with its outside done, so the interface has no end there). The
// stage after waits on "go" until released. Against the interface without the stop copy it is won (under
// StrongFair, "release" comes); in the whole the second world never releases, and the whole is lost.
type sw struct {
	R, Sent, Rel bool // the stage before: whether it can release, what it sent
	Released     bool // the stage after's part
	Up           int
}

func stopNeeded() (Pipeline[sw], *System[sw]) {
	outside := func(w sw) []EnvEvent[sw] {
		n := w
		switch {
		case !w.Sent:
			n.Sent = true
			return []EnvEvent[sw]{{Msg: Msg{Type: "go", ID: "go"}, World: n}}
		case w.R && !w.Rel:
			n.Rel = true
			return []EnvEvent[sw]{{Msg: Msg{Type: "release", ID: "release"}, World: n}}
		case !w.R:
			return []EnvEvent[sw]{{Msg: Msg{Type: "noise", ID: "noise"}, World: w}}
		}
		return nil
	}
	waiter := func() Member[sw] {
		c := &Consumer[struct{}]{Name: "waiter", Takes: []string{"go", "release"},
			Machine: macchina.StepFunc[struct{}, In, Out](func(s struct{}, in In) (struct{}, []Out) {
				switch in.Name {
				case Deliver:
					if in.Type == "release" {
						return s, []Out{Do("release", nil)}
					}
					return s, []Out{Do("check", nil)}
				case "shut":
					return s, []Out{Wait("not released")}
				}
				return s, nil
			}),
			Initial: []struct{}{{}}}
		return Join(c, func(w sw, m Msg) (struct{}, In) { return struct{}{}, Delivery(m.Type, nil) },
			func(w sw, _ struct{}, o Out) []Outcome[sw] {
				n := w
				switch {
				case o.Name == "release":
					n.Released = true
					return []Outcome[sw]{{Fact: Fact("done", nil), World: n}}
				case w.Released:
					return []Outcome[sw]{{Fact: Fact("open", nil), World: w}}
				}
				return []Outcome[sw]{{Fact: Fact("shut", nil), World: w}}
			})
	}
	idle := func() Member[sw] { // the stage before's member, which nothing is sent to
		c := &Consumer[struct{}]{Name: "idle", Takes: []string{"never"},
			Machine: macchina.StepFunc[struct{}, In, Out](func(s struct{}, in In) (struct{}, []Out) { return s, nil }),
			Initial: []struct{}{{}}}
		return Join(c, func(sw, Msg) (struct{}, In) { return struct{}{}, Delivery("never", nil) },
			func(w sw, _ struct{}, _ Out) []Outcome[sw] { return nil })
	}
	initial := []sw{{R: true}, {R: false}}
	whole := &System[sw]{Name: "whole", Members: []Member[sw]{idle(), waiter()}, Initial: initial, Env: outside,
		Reliable: true, Crashes: 0}
	p := Pipeline[sw]{Whole: Whole{Workers: 1}, Stages: []PipelineStage[sw]{
		{Name: "before", Build: func([][]*Interface[sw]) Stage[sw] {
			return Stage[sw]{Sys: &System[sw]{Name: "before", Members: []Member[sw]{idle()}, Initial: initial,
				Env: outside, Reliable: true, Crashes: 0},
				Shows: func(_ sw, m Msg) (Msg, bool) { return m, m.Type == "go" || m.Type == "release" },
				Obs:   func(sw) sw { return sw{} }}
		}},
		{Name: "after", Build: func(ups [][]*Interface[sw]) Stage[sw] {
			up := ups[0][0]
			return Stage[sw]{Sys: &System[sw]{Name: "after", Members: []Member[sw]{waiter()},
				Initial: []sw{{Up: up.Start}}, Reliable: true, Crashes: -1,
				Env: interfaceEnv(up, func(w sw) int { return w.Up }, func(w sw, to int) sw { w.Up = to; return w })}}
		}},
	}}
	return p, whole
}

func TestStagesTheStageBeforeMayStop(t *testing.T) {
	p, whole := stopNeeded()
	q := SettleQuestion{Fair: StrongFair}
	pa, err := SettlePipeline(p, q)
	if err != nil {
		t.Fatal(err)
	}
	if checkComposed(t, "stop copy", pa, whole, q) || pa.Verdict != Unknown {
		t.Fatalf("the whole is lost and the stages must say unknown: %v %q", pa.Verdict, pa.Why)
	}
	t.Logf("unknown: %q", pa.Why)
	for _, fair := range []Fairness{Adversarial, BusFair} { // the outside cycles: unknown whatever the stages say
		if pa, _ := SettlePipeline(p, SettleQuestion{Fair: fair}); pa.Verdict != Unknown {
			t.Fatalf("%s: %v", fair, pa.Verdict)
		}
	}
	defer func(old string) { planted = old }(planted)
	planted = plantedNoStop
	pa, _ = SettlePipeline(p, q)
	if pa.Verdict != Won {
		t.Fatalf("planted %q: the stages should be fooled (%q)", planted, pa.Why)
	}
}

// Under Adversarial and BusFair the outside must be finite: two independent stages, each with an outside that comes
// back whenever the stage is at rest, each come to rest again and again, but the environment can keep them from
// being at rest at once. StrongFair composes anyway.
type idw struct {
	Busy [2]bool
	Up   int
}

func independent() (Pipeline[idw], *System[idw]) {
	worker := func(i int) Member[idw] {
		name := fmt.Sprintf("w%d", i)
		c := &Consumer[struct{}]{Name: name, Takes: []string{name},
			Machine: macchina.StepFunc[struct{}, In, Out](func(s struct{}, in In) (struct{}, []Out) {
				if in.Name == Deliver {
					return s, []Out{Do("work", nil)}
				}
				return s, nil
			}),
			Initial: []struct{}{{}}}
		return Join(c, func(idw, Msg) (struct{}, In) { return struct{}{}, Delivery(name, nil) },
			func(w idw, _ struct{}, _ Out) []Outcome[idw] {
				w.Busy[i] = false
				return []Outcome[idw]{{Fact: Fact("worked", nil), World: w}}
			})
	}
	outside := func(i int) func(idw) []EnvEvent[idw] {
		return func(w idw) []EnvEvent[idw] {
			if w.Busy[i] {
				return nil
			}
			w.Busy[i] = true
			return []EnvEvent[idw]{{Msg: Msg{Type: fmt.Sprintf("w%d", i), ID: "job"}, World: w}}
		}
	}
	whole := &System[idw]{Name: "whole", Members: []Member[idw]{worker(0), worker(1)}, Initial: []idw{{}},
		Reliable: true, Crashes: 0, Env: func(w idw) []EnvEvent[idw] { return append(outside(0)(w), outside(1)(w)...) }}
	p := Pipeline[idw]{Whole: Whole{Workers: 1}, Stages: []PipelineStage[idw]{
		{Name: "first", Build: func([][]*Interface[idw]) Stage[idw] {
			return Stage[idw]{Sys: &System[idw]{Name: "first", Members: []Member[idw]{worker(0)}, Initial: []idw{{}},
				Env: outside(0), Reliable: true, Crashes: 0},
				Shows: func(_ idw, m Msg) (Msg, bool) { return m, false }, Obs: func(idw) idw { return idw{} }}
		}},
		{Name: "second", Build: func(ups [][]*Interface[idw]) Stage[idw] {
			up := ups[0][0]
			in := interfaceEnv(up, func(w idw) int { return w.Up }, func(w idw, to int) idw { w.Up = to; return w })
			return Stage[idw]{Sys: &System[idw]{Name: "second", Members: []Member[idw]{worker(1)},
				Initial: []idw{{Up: up.Start}}, Reliable: true, Crashes: -1,
				Env: func(w idw) []EnvEvent[idw] { return append(outside(1)(w), in(w)...) }}}
		}},
	}}
	return p, whole
}

func TestStagesNeedAFiniteOutsideUnlessStrongFair(t *testing.T) {
	p, whole := independent()
	for _, fair := range []Fairness{Adversarial, BusFair, StrongFair} {
		q := SettleQuestion{Fair: fair}
		pa, err := SettlePipeline(p, q)
		if err != nil {
			t.Fatal(err)
		}
		wins := checkComposed(t, fair.String(), pa, whole, q)
		if wins != (fair == StrongFair) || (pa.Verdict == Won) != (fair == StrongFair) {
			t.Fatalf("%s: the whole wins %v, the stages %v %q", fair, wins, pa.Verdict, pa.Why)
		}
		for _, r := range pa.Stages {
			if !r.Game.Wins || r.Game.OutsideCycle == "" {
				t.Fatalf("%s: stage %s: wins %v, outside cycle %q", fair, r.Name, r.Game.Wins, r.Game.OutsideCycle)
			}
		}
	}
	defer func(old string) { planted = old }(planted)
	planted = plantedOutsideCycles
	if pa, _ := SettlePipeline(p, SettleQuestion{Fair: Adversarial}); pa.Verdict != Won {
		t.Fatalf("planted %q: the stages should be fooled", planted)
	}
}

// Feedback: the stage after publishes an event the stage before takes, and the two loop for ever. Each stage alone
// comes to rest; the ignoring pass finds the stage before changed by the other's event.
type fw struct {
	Ticks int
	Up    int
}

func feedback() (Pipeline[fw], *System[fw]) {
	relay := func(name, takes1, takes2, pub string) Member[fw] {
		c := &Consumer[struct{}]{Name: name, Takes: []string{takes1, takes2},
			Machine: macchina.StepFunc[struct{}, In, Out](func(s struct{}, in In) (struct{}, []Out) {
				if in.Name == Deliver {
					return s, []Out{Publish(pub, pub, nil)}
				}
				return s, nil
			}),
			Initial: []struct{}{{}}}
		return Join(c, func(_ fw, m Msg) (struct{}, In) { return struct{}{}, Delivery(m.Type, nil) },
			func(w fw, _ struct{}, _ Out) []Outcome[fw] { return nil })
	}
	ticks := func(w fw) []EnvEvent[fw] {
		if w.Ticks == 0 {
			return nil
		}
		w.Ticks--
		return []EnvEvent[fw]{{Msg: Msg{Type: "tick", ID: "tick"}, World: w}}
	}
	first := func() Member[fw] { return relay("first", "tick", "back", "item") }
	second := func() Member[fw] { return relay("second", "item", "none", "back") }
	whole := &System[fw]{Name: "whole", Members: []Member[fw]{first(), second()}, Initial: []fw{{Ticks: 1}},
		Env: ticks, Reliable: true, Crashes: 0}
	p := Pipeline[fw]{Whole: Whole{Workers: 1}, Stages: []PipelineStage[fw]{
		{Name: "first", Build: func([][]*Interface[fw]) Stage[fw] {
			return Stage[fw]{Sys: &System[fw]{Name: "first", Members: []Member[fw]{first()}, Initial: []fw{{Ticks: 1}},
				Env: ticks, Reliable: true, Crashes: 0},
				Shows: func(_ fw, m Msg) (Msg, bool) { return m, m.Type == "item" }, Obs: func(fw) fw { return fw{} }}
		}},
		{Name: "second", Build: func(ups [][]*Interface[fw]) Stage[fw] {
			up := ups[0][0]
			return Stage[fw]{Sys: &System[fw]{Name: "second", Members: []Member[fw]{second()},
				Initial: []fw{{Up: up.Start}}, Reliable: true, Crashes: -1,
				Env: interfaceEnv(up, func(w fw) int { return w.Up }, func(w fw, to int) fw { w.Up = to; return w })}}
		}},
	}}
	return p, whole
}

func TestStagesRefuseFeedback(t *testing.T) {
	p, whole := feedback()
	for _, fair := range []Fairness{Adversarial, BusFair, StrongFair} {
		q := SettleQuestion{Fair: fair}
		pa, err := SettlePipeline(p, q)
		if err != nil {
			t.Fatal(err)
		}
		if checkComposed(t, fair.String(), pa, whole, q) || pa.Verdict != Unknown ||
			!slices.ContainsFunc(pa.Why, func(s string) bool { return strings.Contains(s, "ignores back") }) {
			t.Fatalf("%s: the whole loops for ever; the stages say %v %q", fair, pa.Verdict, pa.Why)
		}
	}
	defer func(old string) { planted = old }(planted)
	planted = plantedNoIgnoring
	if pa, _ := SettlePipeline(p, SettleQuestion{Fair: StrongFair}); pa.Verdict != Won {
		t.Fatalf("planted %q: the stages should be fooled (%q)", planted, pa.Why)
	}
}
