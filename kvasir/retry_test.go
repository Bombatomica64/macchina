package kvasir

import (
	"slices"
	"strings"
	"testing"
)

func TestCrashOnlyDeliveryCounts(t *testing.T) {
	for _, tc := range []struct {
		name                    string
		crashes, limit          int
		external, forced, merge bool
		faults                  int
	}{
		{"one crash", 1, 2, false, false, true, 0},
		{"two crashes", 2, 3, false, false, true, 0},
		{"can die", 2, 2, false, false, false, 0},
		{"external crash", 1, 2, true, false, false, 0},
		{"fails after command", 1, 2, false, true, false, 0},
		{"fault and crash", 1, 2, false, false, true, 1},
		{"two faults", 1, 2, false, false, true, 2},
		{"forced after spending", 1, 2, false, true, false, 1},
		{"external after spending", 1, 2, true, false, false, 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			prog := []rop{{kind: "set", j: 1, v: 1}}
			if tc.forced {
				prog = append(prog, rop{kind: "fail"})
			}
			m := rmember{name: "worker", takes: []string{"t0"}, prog: [2][]rop{prog, prog}}
			sys := &System[rworld]{Name: tc.name, Reliable: tc.faults == 0, BoundFaults: tc.faults > 0, Faults: tc.faults, Crashes: tc.crashes, MaxDeliver: tc.limit, IdleCrash: true, Initial: []rworld{{Env: 2}}, Members: []Member[rworld]{m.member()},
				Env: func(w rworld) []EnvEvent[rworld] {
					if w.Env == 0 {
						return nil
					}
					w.Env--
					return []EnvEvent[rworld]{{World: w, Msg: Msg{Type: "t0", ID: "same"}, Crash: tc.external && w.Env == 0}}
				}}
			st := Stage[rworld]{Sys: sys, Obs: func(w rworld) rworld { return w }}
			o := Whole{Workers: 2, MaxStates: 10000, Dir: t.TempDir()}
			full, a, _, err := checkStageOnce(o, st, false)
			if err != nil {
				t.Fatal(err)
			}
			got, b, _, kept, err := ConfirmStageKept(Naive{Raw: true}, o, st)
			if err != nil {
				t.Fatal(err)
			}
			if got.CrashOnly != (tc.merge && tc.faults == 0) || got.SpentRetries != (tc.merge && tc.faults > 0) || !got.Complete || (got.States < full.States) != tc.merge || (got.Edges < full.Edges) != tc.merge {
				t.Fatalf("full %+v, result %+v", full, got)
			}
			if tc.faults > 0 && !slices.ContainsFunc(b[0].Published, func(m Msg) bool { return m.Type == DeadType }) {
				t.Fatal("lost the dead letter on the last budgeted step")
			}
			if err := sameLanguage(a[0], b[0]); err != nil {
				t.Fatal(err)
			}
			if _, _, err := ConfirmIgnores(Naive{Raw: true}, o, kept, nil); err != nil {
				t.Fatal(err)
			}
		})
	}
}

// A fault reported as a fact spends the last unit before the second
// command finishes. A previous crash can make this delivery fatal.
func TestPendingFaultKeepsDeliveryCount(t *testing.T) {
	prog := []rop{{kind: "set", j: 1}, {kind: "set", j: 2}}
	mb := rmember{name: "worker", takes: []string{"t0"}, prog: [2][]rop{prog, prog}}.member()
	mb.effect = func(w rworld, _ any, c Out) []Outcome[rworld] {
		out := []Outcome[rworld]{{World: w, Fact: Fact("done", nil)}}
		if c.Name == "set:1:0" {
			out = append(out, Outcome[rworld]{World: w, Fact: Fact("failed", nil)})
		}
		return out
	}
	step := mb.step
	mb.step = func(r any, f In) (any, []Out) {
		next, out := step(r, f)
		run := next.(Run[rrun])
		if f.Name == "failed" {
			run.Failed = true
		}
		return run, out
	}
	sys := &System[rworld]{Name: "delayed failure", BoundFaults: true, IdleCrash: true, Fault: func(f In) bool { return f.Name == "failed" }, Members: []Member[rworld]{mb}, Initial: []rworld{{Env: 2}},
		Env: func(w rworld) []EnvEvent[rworld] {
			if w.Env == 0 {
				return nil
			}
			w.Env--
			return []EnvEvent[rworld]{{World: w, Msg: Msg{Type: "t0", ID: "same"}}}
		}}
	st := Stage[rworld]{Sys: sys, Obs: func(w rworld) rworld { return w }, Shows: func(_ rworld, m Msg) (Msg, bool) { return m, m.Type == DeadType }}
	o := Whole{Workers: 2, MaxStates: 10000}
	full, a, _, err := checkStageOnce(o, st, false)
	if err != nil {
		t.Fatal(err)
	}
	got, b, _, err := ConfirmStageTo(Naive{Raw: true}, o, st)
	if err != nil {
		t.Fatal(err)
	}
	if !got.SpentRetries || got.States >= full.States || !slices.ContainsFunc(b[0].Published, func(m Msg) bool { return m.Type == DeadType }) {
		t.Fatalf("full %+v, reduced %+v", full, got)
	}
	if err := sameLanguage(a[0], b[0]); err != nil {
		t.Fatal(err)
	}
}

func TestRetryCountsStayOnSelfFailingQueue(t *testing.T) {
	worker := rmember{name: "worker", takes: []string{"t0"}, prog: [2][]rop{{{kind: "set"}}}}
	forced := rmember{name: "forced", takes: []string{"t1"}, prog: [2][]rop{{{kind: "fail"}}}}
	sys := &System[rworld]{Name: "separate queues", BoundFaults: true, IdleCrash: true, Members: []Member[rworld]{worker.member(), forced.member()}, Initial: []rworld{{Env: 1}},
		Env: func(w rworld) []EnvEvent[rworld] {
			if w.Env == 0 {
				return nil
			}
			w.Env--
			return []EnvEvent[rworld]{{World: w, Msg: Msg{Type: "t0"}, More: []Msg{{Type: "t0"}, {Type: "t1"}}}}
		}}
	st := Stage[rworld]{Sys: sys, Obs: func(w rworld) rworld { return w }}
	o := Whole{Workers: 2, MaxStates: 10000}
	full, a, _, err := checkStageOnce(o, st, false)
	if err != nil {
		t.Fatal(err)
	}
	got, b, _, err := ConfirmStageTo(Naive{Raw: true}, o, st)
	if err != nil {
		t.Fatal(err)
	}
	if got.Restarts != 1 || got.DiscardedStates == 0 || !got.SpentRetries || got.retryKeep[0] != "forced" || got.States >= full.States {
		t.Fatalf("full %+v, reduced %+v", full, got)
	}
	if err := sameLanguage(a[0], b[0]); err != nil {
		t.Fatal(err)
	}
}

func TestPendingDeliveryInCounterexample(t *testing.T) {
	r := &running{Msg: queued{Fails: ^1}}
	s := SysState[int]{Running: map[string]*running{"worker": r}}
	if output := string(pathJSON(s)); !strings.Contains(output, `"fails": 1`) || s.Running["worker"].Msg.Fails != ^1 {
		t.Fatalf("pending count was not decoded on a copy: %s", output)
	}
}
