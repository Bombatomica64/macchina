package kvasir_test

import (
	"fmt"
	"testing"
	"time"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/internal/longtest"
	"github.com/Bombatomica64/macchina/kvasir"
)

// The demo (game_demo_test.go) cut into three stages, planner → writer → compensator, solved stage by stage
// (docs/games-kvasir.md, section 10), and a longer synthetic chain; each against the whole arena: when the stages say
// won, the whole is won and the composed policy wins it; and what each costs.

// pdw is the demo's world with a part per stage: the planner's (Ticks, Planned), the writer's (Pushed, Attempts,
// Rejecting, CompSent: a compensate published, recorded as it goes on the bus), the compensator's (Compensated), and
// the later stages' places in the interfaces before them.
type pdw struct {
	Ticks       int  `json:"ticks,omitempty"`
	Planned     bool `json:"planned,omitempty"`
	Pushed      bool `json:"pushed,omitempty"`
	Attempts    int  `json:"attempts,omitempty"`
	Rejecting   bool `json:"rejecting,omitempty"`
	CompSent    bool `json:"compSent,omitempty"`
	Compensated bool `json:"compensated,omitempty"`
	Up1         int  `json:"up1,omitempty"`
	Up2         int  `json:"up2,omitempty"`
}

// pdemo are the demo's three members over pdw: its reducers, loads and effects, the compensator's unplan its own
// part's (Compensated; the planner's Planned is the planner's alone, and the condition reads Compensated first).
func pdemo(blind, anytime bool) (planner, writer, compensator kvasir.Member[pdw]) {
	planner = kvasir.Join(dplanner, func(w pdw, m kvasir.Msg) (dplan, kvasir.In) {
		return dplan{}, kvasir.Delivery(m.Type, nil)
	}, func(w pdw, _ dplan, o kvasir.Out) []kvasir.Outcome[pdw] {
		n := w
		n.Planned = true
		return []kvasir.Outcome[pdw]{{Fact: kvasir.Fact("planned", nil), World: n}, {Fact: kvasir.Fact(kvasir.Error, nil), World: w}}
	})
	writer = kvasir.Join(dwriter(), func(w pdw, m kvasir.Msg) (dwrite, kvasir.In) {
		return dwrite{Attempts: w.Attempts, Blind: blind}, kvasir.Delivery(m.Type, nil)
	}, func(w pdw, _ dwrite, o kvasir.Out) []kvasir.Outcome[pdw] {
		if outs := kvasir.ChoiceOutcomes(w, o); outs != nil {
			return outs
		}
		ok, failed := w, w
		ok.Pushed = true
		failed.Attempts++
		if w.Rejecting {
			return []kvasir.Outcome[pdw]{{Fact: kvasir.Fact("rejected", nil), World: failed}}
		}
		outs := []kvasir.Outcome[pdw]{{Fact: kvasir.Fact("ok", nil), World: ok}, {Fact: kvasir.Fact("transient", nil), World: failed}}
		if anytime {
			outs = append(outs, kvasir.Outcome[pdw]{Fact: kvasir.Fact("rejected", nil), World: failed})
		}
		return append(outs, kvasir.Outcome[pdw]{Fact: kvasir.Fact(kvasir.Error, nil), World: w})
	})
	compensator = kvasir.Join(dcompensator, func(w pdw, m kvasir.Msg) (struct{}, kvasir.In) {
		return struct{}{}, kvasir.Delivery(m.Type, nil)
	}, func(w pdw, _ struct{}, o kvasir.Out) []kvasir.Outcome[pdw] {
		n := w
		n.Compensated = true
		return []kvasir.Outcome[pdw]{{Fact: kvasir.Fact("unplanned", nil), World: n}, {Fact: kvasir.Fact(kvasir.Error, nil), World: w}}
	})
	return
}

func pticks(w pdw) []kvasir.EnvEvent[pdw] {
	if w.Ticks == 0 {
		return nil
	}
	n := w
	n.Ticks--
	return []kvasir.EnvEvent[pdw]{{Msg: kvasir.Msg{Type: "tick", ID: fmt.Sprintf("tick:%d", w.Ticks)}, World: n}}
}

func compSent(w pdw, m kvasir.Msg) pdw {
	if m.Type == "compensate" {
		w.CompSent = true
	}
	return w
}

// leftPlanned is what the workflow is for: at rest with the outside done, a planned listing is pushed or compensated.
func leftPlanned(planned, pushed, compensated bool) error {
	if planned && !pushed && !compensated {
		return fmt.Errorf("planned, left")
	}
	return nil
}

type demoCase struct {
	ticks                       int
	blind, rejecting, anytime   bool
	maxDeliver                  int
	reliable                    bool
}

func (c demoCase) String() string {
	return fmt.Sprintf("ticks %d blind %v rejecting %v anytime %v", c.ticks, c.blind, c.rejecting, c.anytime)
}

func (c demoCase) initial() []pdw {
	in := []pdw{{Ticks: c.ticks}}
	if c.rejecting {
		in = append(in, pdw{Ticks: c.ticks, Rejecting: true})
	}
	return in
}

// whole is the demo as one System over pdw.
func (c demoCase) whole() *kvasir.System[pdw] {
	p, w, k := pdemo(c.blind, c.anytime)
	return &kvasir.System[pdw]{Name: "listing sync, whole", Members: []kvasir.Member[pdw]{p, w, k},
		Initial: c.initial(), MaxDeliver: c.maxDeliver, Reliable: c.reliable, Env: pticks, Carried: compSent,
		Fault: func(kvasir.In) bool { return false },
		Settled: []macchina.Invariant[pdw]{{Name: "a planned listing is pushed or compensated", Check: func(w pdw) error {
			if w.Ticks > 0 {
				return nil
			}
			return leftPlanned(w.Planned, w.Pushed, w.Compensated)
		}}}}
}

// pipeline is the demo in three stages. With split, the condition is checked where it is decided: the writer
// guarantees a listing planned (the planner's part, from its interface's end) is pushed or a compensate sent, the
// compensator that a compensate sent is compensated. Without, the compensator checks the whole condition alone, the
// writer's choices its environment's (its interface stands for every writer policy): Unknown.
func (c demoCase) pipeline(split, underPolicy bool) kvasir.Pipeline[pdw] {
	sys := func(name string, m kvasir.Member[pdw]) *kvasir.System[pdw] {
		return &kvasir.System[pdw]{Name: name, Members: []kvasir.Member[pdw]{m}, MaxDeliver: c.maxDeliver,
			Reliable: c.reliable, Fault: func(kvasir.In) bool { return false }}
	}
	p, w, k := pdemo(c.blind, c.anytime)
	at1, to1 := func(w pdw) int { return w.Up1 }, func(w pdw, to int) pdw { w.Up1 = to; return w }
	at2, to2 := func(w pdw) int { return w.Up2 }, func(w pdw, to int) pdw { w.Up2 = to; return w }
	return kvasir.Pipeline[pdw]{Whole: kvasir.Whole{Workers: 1}, UnderPolicy: underPolicy, Stages: []kvasir.PipelineStage[pdw]{
		{Name: "planner", Build: func([][]*kvasir.Interface[pdw]) kvasir.Stage[pdw] {
			s := sys("planner", p)
			s.Initial, s.Env, s.IdleCrash = []pdw{{Ticks: c.ticks}}, pticks, true
			return kvasir.Stage[pdw]{Sys: s,
				Shows: func(_ pdw, m kvasir.Msg) (kvasir.Msg, bool) { return m, m.Type == "listing" },
				Obs:   func(w pdw) pdw { return pdw{Planned: w.Planned} }}
		}},
		{Name: "writer", Build: func(ups [][]*kvasir.Interface[pdw]) kvasir.Stage[pdw] {
			up := ups[0][0]
			s := sys("writer", w)
			s.Crashes, s.Carried, s.Env = -1, compSent, stageEnv(up, at1, to1)
			for _, in := range c.initial() {
				s.Initial = append(s.Initial, pdw{Rejecting: in.Rejecting, Up1: up.Start})
			}
			if split {
				s.Settled = []macchina.Invariant[pdw]{{Name: "a planned listing is pushed or a compensate sent", Check: func(w pdw) error {
					if up.End[w.Up1] < 0 {
						return nil
					}
					return leftPlanned(up.Obs[up.End[w.Up1]].Planned, w.Pushed, w.CompSent)
				}}}
			}
			return kvasir.Stage[pdw]{Sys: s,
				Shows: func(_ pdw, m kvasir.Msg) (kvasir.Msg, bool) { return m, m.Type == "compensate" },
				Obs: func(w pdw) pdw {
					o := pdw{Pushed: w.Pushed, CompSent: w.CompSent}
					if e := up.End[w.Up1]; e >= 0 {
						o.Planned = up.Obs[e].Planned
					}
					return o
				}}
		}},
		{Name: "compensator", Build: func(ups [][]*kvasir.Interface[pdw]) kvasir.Stage[pdw] {
			up := ups[1][0]
			s := sys("compensator", k)
			s.Crashes, s.Initial, s.Env = -1, []pdw{{Up2: up.Start}}, stageEnv(up, at2, to2)
			s.Settled = []macchina.Invariant[pdw]{{Name: "a planned listing is pushed or compensated", Check: func(w pdw) error {
				if up.End[w.Up2] < 0 {
					return nil
				}
				o := up.Obs[up.End[w.Up2]]
				if split {
					if o.CompSent && !w.Compensated {
						return fmt.Errorf("a compensate sent, not compensated")
					}
					return nil
				}
				return leftPlanned(o.Planned, o.Pushed, w.Compensated)
			}}}
			return kvasir.Stage[pdw]{Sys: s}
		}},
	}}
}

// stageEnv offers the interface's steps as the stage's inputs, its place in it read and moved by at and to.
func stageEnv[W any](up *kvasir.Interface[W], at func(W) int, to func(W, int) W) func(W) []kvasir.EnvEvent[W] {
	return func(w W) []kvasir.EnvEvent[W] {
		var evs []kvasir.EnvEvent[W]
		for _, e := range up.Next[at(w)] {
			ev := kvasir.EnvEvent[W]{World: to(w, e.To), Input: true}
			if e.Label >= 0 {
				l := up.Labels[e.Label]
				ev.Crash, ev.More = l.Crash, l.Msgs
			}
			evs = append(evs, ev)
		}
		return evs
	}
}

// agree checks a pipeline answer against the whole's (wa): won means the whole won, and the composed policy wins it.
func agree[W any](t *testing.T, label string, pa *kvasir.PipelineAnswer[W], wa *kvasir.SettleAnswer[W], q kvasir.SettleQuestion) {
	t.Helper()
	if pa.Verdict != kvasir.Won {
		return
	}
	if !wa.Wins {
		t.Fatalf("%s: the stages say won, the whole is lost:\n%v", label, wa.Counter)
	}
	// a key the composed policy lacks (UnderPolicy) is unreachable under it: filled first one way, then the other
	for _, last := range []bool{false, true} {
		p := kvasir.Policy{}
		for k, alt := range pa.Policy {
			p[k] = alt
		}
		for _, v := range wa.Arena.V {
			if _, ok := p[v.Key]; v.Kind == kvasir.ChoiceVertex && !ok {
				p[v.Key] = v.Alts[0]
				if last {
					p[v.Key] = v.Alts[len(v.Alts)-1]
				}
			}
		}
		if pa.Randomized != nil {
			t.Fatalf("%s: a randomized composed policy where a pure one was expected", label)
		}
		if err := wa.Arena.CheckPolicy(p, q); err != nil {
			t.Fatalf("%s: the composed policy loses the whole: %v", label, err)
		}
	}
}

// stageCost is a pipeline's sizes and times, summed over its stages.
type stageCost struct {
	base, vertices, largest int
	explore, game, ignore   time.Duration
}

func costOf[W any](pa *kvasir.PipelineAnswer[W]) stageCost {
	var c stageCost
	for _, r := range pa.Stages {
		c.base += r.Game.BaseVertices
		c.vertices += r.Game.Vertices
		c.largest = max(c.largest, r.Game.Vertices)
		c.explore += r.Explore
		c.game += r.Game.Build + r.Game.Solve + r.Game.Check + r.Game.Enumerate
		c.ignore += r.IgnorePass
	}
	return c
}

func (c stageCost) String() string {
	return fmt.Sprintf("stages %d vertices (%d before the stop copies, largest stage %d); CheckStage %v, games %v, ignoring pass %v",
		c.vertices, c.base, c.largest, c.explore.Round(time.Microsecond), c.game.Round(time.Microsecond), c.ignore.Round(time.Microsecond))
}

func TestDemoInStages(t *testing.T) {
	cases := []demoCase{
		{ticks: 1, rejecting: true, maxDeliver: 3, reliable: true},
		{ticks: 1, anytime: true, maxDeliver: 3, reliable: true},
		{ticks: 1, anytime: true, blind: true, maxDeliver: 3, reliable: true},
		{ticks: 2, anytime: true, maxDeliver: 3, reliable: true},
	}
	if longtest.Enabled() {
		cases = append(cases, demoCase{ticks: 2, rejecting: true, maxDeliver: 3, reliable: true},
			demoCase{ticks: 3, anytime: true, maxDeliver: 3, reliable: true})
	}
	for _, c := range cases {
		for _, fair := range []kvasir.Fairness{kvasir.Adversarial, kvasir.BusFair, kvasir.StrongFair} {
			q := kvasir.SettleQuestion{Fair: fair, Safe: true}
			t0 := time.Now()
			wa, err := kvasir.Settle(kvasir.Game[pdw]{Sys: c.whole()}, q)
			if err != nil {
				t.Fatal(err)
			}
			whole := time.Since(t0)
			for _, under := range []bool{false, true} {
				label := fmt.Sprintf("%v %s under %v", c, fair, under)
				pa, err := kvasir.SettlePipeline(c.pipeline(true, under), q)
				if err != nil {
					t.Fatalf("%s: %v", label, err)
				}
				agree(t, label, pa, wa, q)
				// the stages are won wherever the whole has a policy (at 2 ticks under Safe it has none within MaxPolicies:
				// the writer's attempts, counted in the world across both listings, give 3¹² candidate policies)
				if wholePolicy := wa.Policy != nil || wa.Randomized != nil; !wa.Wins || wholePolicy && pa.Verdict != kvasir.Won {
					t.Fatalf("%s: the whole wins %v (%s), the stages %v %q", label, wa.Wins, wa.PolicySource, pa.Verdict, pa.Why)
				}
				if under {
					continue
				}
				t.Logf("%s: whole %d vertices (%d states), %v (%.40s); %s; pipeline %v: %v (policy: %d keys)", label, wa.Vertices,
					wa.Arena.Arena.States, whole.Round(time.Microsecond), wa.PolicySource, costOf(pa), pa.Elapsed.Round(time.Microsecond), pa.Verdict, len(pa.Policy))
			}
			// the condition checked only at the end, the writer's choices the compensator's environment: unknown
			pa, err := kvasir.SettlePipeline(c.pipeline(false, false), q)
			if err != nil {
				t.Fatal(err)
			}
			if pa.Verdict != kvasir.Unknown {
				t.Fatalf("%v %s: the unsplit condition should leave it unknown", c, fair)
			}
		}
	}
}

// A synthetic chain: the planner, then n-1 writers, each pushing what the one before published (ok, or transient
// and a choice: retry, up to MaxDeliver deliveries then dead, or skip) and publishing it on; each checks at rest that
// it pushed or skipped at least as many as it got (a crash between a push and its publish pushes again). The whole grows with the items in flight at once; the stages stay small.
const maxChain = 10

type chw struct {
	Ticks int              `json:"ticks,omitempty"`
	Got   [maxChain]int8   `json:"got"`
	Done  [maxChain]int8   `json:"done"`
	Att   [maxChain]int8   `json:"att"`
	Up    [maxChain]uint16 `json:"up"`
}

type chrun struct {
	Att int `json:"att,omitempty"`
}

func chType(i int) string { return fmt.Sprintf("s%d", i) }

func chMember(i, n int) kvasir.Member[chw] {
	if i == 0 {
		c := &kvasir.Consumer[struct{}]{Name: "planner", Takes: []string{"tick"},
			Machine: macchina.StepFunc[struct{}, kvasir.In, kvasir.Out](func(s struct{}, in kvasir.In) (struct{}, []kvasir.Out) {
				switch in.Name {
				case kvasir.Deliver:
					return s, []kvasir.Out{kvasir.Do("plan", nil)}
				case "planned":
					return s, []kvasir.Out{kvasir.Publish(chType(1), "item", nil)}
				}
				return s, nil
			}),
			Initial: []struct{}{{}}}
		return kvasir.Join(c, func(chw, kvasir.Msg) (struct{}, kvasir.In) { return struct{}{}, kvasir.Delivery("tick", nil) },
			func(w chw, _ struct{}, _ kvasir.Out) []kvasir.Outcome[chw] {
				return []kvasir.Outcome[chw]{{Fact: kvasir.Fact("planned", nil), World: w}}
			})
	}
	c := &kvasir.Consumer[chrun]{Name: fmt.Sprintf("writer%d", i), Takes: []string{chType(i)},
		Machine: macchina.StepFunc[chrun, kvasir.In, kvasir.Out](func(s chrun, in kvasir.In) (chrun, []kvasir.Out) {
			switch in.Name {
			case kvasir.Deliver:
				return s, []kvasir.Out{kvasir.Do("push", nil)}
			case "ok":
				if i+1 < n {
					return s, []kvasir.Out{kvasir.Publish(chType(i+1), "item", nil)}
				}
			case "transient":
				return s, []kvasir.Out{kvasir.Choose("recovery", map[string]int{"att": s.Att + 1}, "retry", "skip")}
			case "retry":
				return s, []kvasir.Out{kvasir.Fail("retry")}
			case "skip":
				return s, []kvasir.Out{kvasir.Do("skip", nil)}
			case kvasir.Error:
				return s, []kvasir.Out{kvasir.Fail("failed")}
			}
			return s, nil
		}),
		Initial: []chrun{{}, {Att: 1}}}
	return kvasir.Join(c, func(w chw, m kvasir.Msg) (chrun, kvasir.In) {
		return chrun{Att: int(w.Att[i])}, kvasir.Delivery(m.Type, nil)
	}, func(w chw, _ chrun, o kvasir.Out) []kvasir.Outcome[chw] {
		if outs := kvasir.ChoiceOutcomes(w, o); outs != nil {
			return outs
		}
		done, failed := w, w
		done.Done[i]++
		done.Att[i] = 0
		if o.Name == "skip" {
			return []kvasir.Outcome[chw]{{Fact: kvasir.Fact("skipped", nil), World: done}}
		}
		failed.Att[i] = min(failed.Att[i]+1, 2)
		return []kvasir.Outcome[chw]{{Fact: kvasir.Fact("ok", nil), World: done}, {Fact: kvasir.Fact("transient", nil), World: failed}}
	})
}

func chGot(w chw, m kvasir.Msg) chw {
	var i int
	if _, err := fmt.Sscanf(m.Type, "s%d", &i); err == nil && i < maxChain {
		w.Got[i]++
	}
	return w
}

// chGotOf is stage i's Carried: what it got, its own part only.
func chGotOf(i int) func(chw, kvasir.Msg) chw {
	return func(w chw, m kvasir.Msg) chw {
		if m.Type == chType(i) {
			w.Got[i]++
		}
		return w
	}
}

func chTicks(w chw) []kvasir.EnvEvent[chw] {
	if w.Ticks == 0 {
		return nil
	}
	n := w
	n.Ticks--
	return []kvasir.EnvEvent[chw]{{Msg: kvasir.Msg{Type: "tick", ID: "tick"}, World: n}}
}

func chCond(i int, done func(chw) bool) macchina.Invariant[chw] {
	return macchina.Invariant[chw]{Name: fmt.Sprintf("writer%d: as many pushed or skipped as got", i), Check: func(w chw) error {
		if i > 0 && done(w) && w.Done[i] < w.Got[i] { // a crash after a push and before its publish pushes again
			return fmt.Errorf("%d got, %d done", w.Got[i], w.Done[i])
		}
		return nil
	}}
}

func chWhole(n, ticks int) *kvasir.System[chw] {
	sys := &kvasir.System[chw]{Name: fmt.Sprintf("chain %d, whole", n), Initial: []chw{{Ticks: ticks}}, Env: chTicks,
		MaxDeliver: 3, Reliable: true, Carried: chGot}
	for i := range n {
		sys.Members = append(sys.Members, chMember(i, n))
		sys.Settled = append(sys.Settled, chCond(i, func(w chw) bool { return w.Ticks == 0 }))
	}
	return sys
}

func chPipeline(n, ticks int) kvasir.Pipeline[chw] {
	p := kvasir.Pipeline[chw]{Whole: kvasir.Whole{Workers: 1}}
	for i := range n {
		p.Stages = append(p.Stages, kvasir.PipelineStage[chw]{Name: fmt.Sprintf("stage %d", i), Build: func(ups [][]*kvasir.Interface[chw]) kvasir.Stage[chw] {
			sys := &kvasir.System[chw]{Name: fmt.Sprintf("stage %d", i), Members: []kvasir.Member[chw]{chMember(i, n)},
				MaxDeliver: 3, Reliable: true, Carried: chGotOf(i)}
			done := func(w chw) bool { return w.Ticks == 0 }
			if i == 0 {
				sys.Initial, sys.Env, sys.IdleCrash = []chw{{Ticks: ticks}}, chTicks, true
			} else {
				up := ups[i-1][0]
				var init chw
				init.Up[i] = uint16(up.Start)
				sys.Initial, sys.Crashes = []chw{init}, -1
				sys.Env = stageEnv(up, func(w chw) int { return int(w.Up[i]) }, func(w chw, to int) chw { w.Up[i] = uint16(to); return w })
				done = func(w chw) bool { return up.End[w.Up[i]] >= 0 }
			}
			sys.Settled = []macchina.Invariant[chw]{chCond(i, done)}
			st := kvasir.Stage[chw]{Sys: sys}
			if i+1 < n {
				st.Shows = func(_ chw, m kvasir.Msg) (kvasir.Msg, bool) { return m, m.Type == chType(i+1) }
				st.Obs = func(chw) chw { return chw{} }
			}
			return st
		}})
	}
	return p
}

func TestChainInStages(t *testing.T) {
	maxN, maxTicks := 4, 2
	if longtest.Enabled() {
		maxN, maxTicks = maxChain, 3
	}
	for ticks := 1; ticks <= maxTicks; ticks++ {
		tooLarge := false
		for n := 2; n <= maxN; n++ {
			for _, fair := range []kvasir.Fairness{kvasir.StrongFair, kvasir.Adversarial} {
				q := kvasir.SettleQuestion{Fair: fair, Safe: true}
				label := fmt.Sprintf("chain %d ticks %d %s", n, ticks, fair)
				pa, err := kvasir.SettlePipeline(chPipeline(n, ticks), q)
				if err != nil {
					t.Fatalf("%s: %v", label, err)
				}
				if pa.Verdict != kvasir.Won {
					t.Fatalf("%s: %q", label, pa.Why)
				}
				wholeText := "too large (skipped)"
				if !tooLarge {
					t0 := time.Now()
					wa, err := kvasir.Settle(kvasir.Game[chw]{Sys: chWhole(n, ticks), MaxStates: longtest.Size(30_000, 400_000)}, q)
					switch {
					case err != nil:
						tooLarge, wholeText = true, "too large: "+err.Error()
					default:
						agree(t, label, pa, wa, q)
						wholeText = fmt.Sprintf("%d vertices (%d states), %v", wa.Vertices, wa.Arena.Arena.States, time.Since(t0).Round(time.Microsecond))
					}
				}
				t.Logf("%s: whole %s; %s; pipeline %v", label, wholeText, costOf(pa), pa.Elapsed.Round(time.Microsecond))
			}
		}
	}
}
