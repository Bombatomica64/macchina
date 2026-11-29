package kvasir

// Audit (PR #41): a stronger random generator than genChain. genChain only ever publishes forward (s(k+1).t0) or
// within a stage (s(k).t1) with member-unique ids, and its stages are a chain: C1 holds by construction, the ignoring
// pass is never exercised, and no two stages ever publish the same message. Here:
//   - topology: a chain of 2-3 stages, or a fork (stage 0 feeds stages 1 and 2 through two audiences, To);
//   - a member may publish backward (to an earlier stage's entry type, the outside's type included), and to a
//     "shared" topic that members of several stages take;
//   - ids may be shared ("x", or the outside's "env:1"), so two stages can publish the very same message.
// Every Won must agree with the whole System's Settle, and its composed policy must win the whole arena.

import (
	"fmt"
	"math/rand/v2"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/internal/longtest"
)

type amember struct {
	name   string
	takes  []string
	stage  int
	read   int
	prog   []cop
	obs    bool
	idMode int // 0: per member and value (genChain's), 1: "x", 2: the outside's "env:1"
}

type agen struct {
	fork       bool
	stages     [][]amember
	conds      [][2]int
	invs       []int
	envs       int
	maxDeliver int
	crashes    int
	reliable   bool
	faults     int
}

func (g agen) children(k int) []int {
	switch {
	case g.fork && k == 0:
		return []int{1, 2}
	case !g.fork && k+1 < len(g.stages):
		return []int{k + 1}
	}
	return nil
}

// auditHostile ($AUDIT_HOSTILE=1) biases the generator to backward publishes with colliding ids.
var auditHostile = os.Getenv("AUDIT_HOSTILE") == "1"

func genAudit(seed uint64) agen {
	r := rand.New(rand.NewPCG(seed, 77))
	th := [4]int{5, 7, 8, 9}
	idModes := []int{0, 0, 1, 2}
	if auditHostile {
		th, idModes = [4]int{3, 4, 8, 9}, []int{0, 1, 2, 2}
	}
	g := agen{fork: r.IntN(3) == 0, envs: 1 + r.IntN(4)/3, maxDeliver: 1 + r.IntN(2), crashes: r.IntN(2),
		reliable: r.IntN(2) == 0, faults: r.IntN(2)}
	n := 2 + r.IntN(2)
	if g.fork {
		n = 3
	}
	for k := range n {
		var ms []amember
		for i := range 1 + r.IntN(3)/2 {
			m := amember{name: fmt.Sprintf("m%d%d", k, i), stage: k, read: r.IntN(2), obs: r.IntN(2) == 0,
				takes: []string{ctype(k, 0)}, idMode: idModes[r.IntN(4)]}
			if i == 1 && r.IntN(2) == 0 {
				m.takes = []string{ctype(k, 1)}
			}
			if r.IntN(4) == 0 {
				m.takes = append(m.takes, "shared")
			}
			ms = append(ms, m)
		}
		g.stages = append(g.stages, ms)
		g.conds = append(g.conds, [2]int{r.IntN(2), r.IntN(3)})
		g.invs = append(g.invs, []int{-1, 1}[r.IntN(2)])
	}
	for k := range g.stages {
		for i := range g.stages[k] {
			m := &g.stages[k][i]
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
					kids := g.children(k)
					switch x := r.IntN(10); {
					case x < th[0] && len(kids) > 0:
						op.typ = ctype(kids[r.IntN(len(kids))], 0)
					case x < th[1] && m.takes[0] == ctype(k, 0):
						op.typ = ctype(k, 1)
					case x < th[2] && k > 0:
						op.typ = ctype(r.IntN(k), 0) // backward
					case x < th[3]:
						op.typ = "shared"
					default:
						op.kind = "set"
					}
				}
				if op.kind == "wait" && slices.ContainsFunc(m.prog, func(o cop) bool { return o.kind == "publish" }) {
					op.kind = "fail"
				}
				m.prog = append(m.prog, op)
			}
		}
	}
	return g
}

func (m amember) id(s rrun) string {
	switch m.idMode {
	case 1:
		return "x"
	case 2:
		return "env:1"
	}
	return fmt.Sprintf("%s:%d", m.name, s.R)
}

func (m amember) outs(s rrun, from int) []Out {
	var outs []Out
	for _, op := range m.prog[from:] {
		switch op.kind {
		case "inc":
			outs = append(outs, Do(fmt.Sprintf("inc:%d", op.j), nil))
		case "set":
			outs = append(outs, Do(fmt.Sprintf("set:%d:%d", op.j, op.v), nil))
		case "publish":
			outs = append(outs, Publish(op.typ, m.id(s), nil))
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

func (m amember) member() Member[cw] {
	after := slices.IndexFunc(m.prog, func(o cop) bool { return o.kind == "choose" }) + 1
	c := &Consumer[rrun]{Name: m.name, Takes: m.takes,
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

func (g agen) chain() chain { // for cond, inv, outside
	return chain{conds: g.conds, invs: g.invs, envs: g.envs}
}

func (g agen) whole() *System[cw] {
	c := g.chain()
	sys := &System[cw]{Name: "whole", Initial: []cw{{Env: g.envs}}, Env: c.outside, MaxDeliver: g.maxDeliver,
		Crashes: g.crashes, Reliable: g.reliable, Faults: g.faults}
	for k, ms := range g.stages {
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

// parent is the stage whose interface stage k reads, and which of its audiences it is.
func (g agen) parent(k int) (int, int) {
	if g.fork {
		return 0, k - 1
	}
	return k - 1, 0
}

func (g agen) pipeline(underPolicy bool) Pipeline[cw] {
	c := g.chain()
	p := Pipeline[cw]{Whole: Whole{Workers: 1}, UnderPolicy: underPolicy}
	for k, ms := range g.stages {
		p.Stages = append(p.Stages, PipelineStage[cw]{Name: fmt.Sprintf("stage %d", k), Build: func(ups [][]*Interface[cw]) Stage[cw] {
			sys := &System[cw]{Name: fmt.Sprintf("stage %d", k), MaxDeliver: g.maxDeliver, Reliable: g.reliable,
				Faults: g.faults, Invariants: c.inv(k)}
			for _, m := range ms {
				sys.Members = append(sys.Members, m.member())
			}
			cond := c.cond(k)
			var done func(cw) bool
			if k == 0 {
				sys.Initial, sys.Env, sys.Crashes, sys.IdleCrash = []cw{{Env: g.envs}}, c.outside, g.crashes, true
				done = func(w cw) bool { return w.Env == 0 }
			} else {
				pk, pa := g.parent(k)
				up := ups[pk][pa]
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
			kids := g.children(k)
			obs := func(w cw) cw {
				var o cw
				o.P[k] = w.P[k]
				return o
			}
			switch {
			case len(kids) == 1:
				pre := fmt.Sprintf("s%d.", kids[0])
				st.Shows = func(_ cw, m Msg) (Msg, bool) { return m, strings.HasPrefix(m.Type, pre) }
				st.Obs = obs
			case len(kids) > 1:
				for _, kid := range kids {
					pre := fmt.Sprintf("s%d.", kid)
					st.To = append(st.To, Audience[cw]{Shows: func(_ cw, m Msg) (Msg, bool) { return m, strings.HasPrefix(m.Type, pre) }})
				}
				st.Obs = obs
			}
			return st
		}})
	}
	return p
}

func TestAuditStagesAgreeWithTheWholeOnHarderPipelines(t *testing.T) {
	seed0, _ := strconv.ParseUint(os.Getenv("AUDIT_SEED0"), 10, 64)
	n, _ := strconv.ParseUint(os.Getenv("AUDIT_SEEDS"), 10, 64)
	if n == 0 {
		n = longtest.Size[uint64](40, 150) // AUDIT_SEEDS, or 150 under MACCHINA_LONG=1 (-race: 120 s)
	}
	var won, wrong, unknownWon, unknownLost, skipped, forks, backward, sharedIDs int
	var bad []string
	for seed := seed0; seed < seed0+n; seed++ {
		g := genAudit(seed)
		whole := g.whole()
		_, lerr := BuildArena(Game[cw]{Sys: whole, MaxStates: 20_000}, true)
		_, err := BuildArena(Game[cw]{Sys: whole, MaxStates: 20_000}, false)
		if err != nil || lerr != nil {
			skipped++
			continue
		}
		if g.fork {
			forks++
		}
		for k, ms := range g.stages {
			for _, m := range ms {
				if m.idMode > 0 {
					sharedIDs++
				}
				for _, op := range m.prog {
					if op.kind == "publish" && (op.typ == "shared" || op.typ < ctype(k, 0)) {
						backward++
					}
				}
			}
		}
		for _, fair := range []Fairness{Adversarial, BusFair, StrongFair} {
			for _, safe := range []bool{false, true} {
				q := SettleQuestion{Fair: fair, Safe: safe}
				wa, err := Settle(Game[cw]{Sys: whole}, q)
				if err != nil {
					t.Fatalf("seed %d: whole: %v", seed, err)
				}
				for _, under := range []bool{false, true} {
					pa, err := SettlePipeline(g.pipeline(under), q)
					if err != nil {
						t.Fatalf("seed %d: %v", seed, err)
					}
					label := fmt.Sprintf("seed %d fork %v %s safe %v under %v", seed, g.fork, fair, safe, under)
					switch {
					case pa.Verdict == Won && !wa.Wins:
						wrong++
						bad = append(bad, label)
					case pa.Verdict == Won:
						won++
						if err := checkOnWhole(pa, wa.Arena, q); err != nil {
							wrong++
							bad = append(bad, label+": composed policy: "+err.Error())
						}
					case wa.Wins:
						unknownWon++
					default:
						unknownLost++
					}
				}
			}
		}
	}
	t.Logf("seeds %d..%d: %d compared (%d forks; %d members with shared ids; %d backward/shared publishes), %d too large",
		seed0, seed0+n, int(n)-skipped, forks, sharedIDs, backward, skipped)
	t.Logf("answers: Won and agreed %d, Won but WRONG %d, Unknown/whole won %d, Unknown/whole lost %d", won, wrong, unknownWon, unknownLost)
	for i, b := range bad {
		if i < 30 {
			t.Errorf("BUG: the stages say Won, the whole disagrees: %s", b)
		}
	}
}

// TestAuditReplaySeed93 replays the hostile generator's seed 93: a 2-3 stage chain where a later stage publishes a
// message an earlier stage also publishes, so the ignoring pass skips it.
func TestAuditReplaySeed93(t *testing.T) {
	old := auditHostile
	auditHostile = true
	defer func() { auditHostile = old }()
	g := genAudit(93)
	for k, ms := range g.stages {
		for _, m := range ms {
			t.Logf("stage %d: %s takes %v id mode %d prog %+v", k, m.name, m.takes, m.idMode, m.prog)
		}
	}
	q := SettleQuestion{Fair: StrongFair}
	pa, err := SettlePipeline(g.pipeline(false), q)
	if err != nil {
		t.Fatal(err)
	}
	for k, r := range pa.Stages {
		t.Logf("stage %d published: %v", k, r.Interfaces[0].Published)
	}
	wa, err := Settle(Game[cw]{Sys: g.whole()}, q)
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("pipeline %v %q; whole wins %v", pa.Verdict, pa.Why, wa.Wins)
	if pa.Verdict == Won && !wa.Wins {
		t.Errorf("BUG: the stages say Won, the whole is lost; counter:\n%v", wa.Counter)
	}
}
