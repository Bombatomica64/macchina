package kvasir_test

import (
	"fmt"
	"slices"
	"testing"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/kvasir"
)

// A two-consumer system, the smallest that shows each layer: a tick makes the planner plan an item (a write) and
// publish "item"; the writer writes it. What it is for: once at rest, an item planned is written. The planner's
// redelivery after a crash between its write and its publish is the classic cross-run bug: a planner that reads "already
// planned" and stops publishes nothing, and the item is never written (buggy below).

type world struct {
	Planned bool `json:"planned,omitempty"`
	Written bool `json:"written,omitempty"`
	Ticks   int  `json:"ticks,omitempty"` // ticks left
	Up      int  `json:"up,omitempty"`    // the writer's stage: its place in the planner's interface
}

type plan struct {
	Already bool `json:"already,omitempty"` // the load found the item planned
	Planned bool `json:"planned,omitempty"`
}

func planner(buggy bool) *kvasir.Consumer[plan] {
	return &kvasir.Consumer[plan]{
		Name: "planner", Takes: []string{"tick"},
		Machine: macchina.StepFunc[plan, kvasir.In, kvasir.Out](func(s plan, in kvasir.In) (plan, []kvasir.Out) {
			switch in.Name {
			case kvasir.Deliver:
				if s.Already && buggy {
					return s, nil // planned already: nothing to do (wrong: its publish may never have gone)
				}
				return s, []kvasir.Out{kvasir.Do("plan", nil)}
			case "planned":
				s.Planned = true
				return s, []kvasir.Out{kvasir.Publish("item", "item:1", nil)}
			case kvasir.Error:
				return s, []kvasir.Out{kvasir.Fail("plan failed")}
			}
			return s, nil
		}),
		Initial:    []plan{{}, {Already: true}},
		Deliveries: func(plan) []kvasir.In { return []kvasir.In{kvasir.Delivery("tick", nil)} },
		Answers:    func(plan, kvasir.Out) []kvasir.In { return []kvasir.In{kvasir.Fact("planned", nil)} },
	}
}

var writer = &kvasir.Consumer[struct{}]{
	Name: "writer", Takes: []string{"item"},
	Machine: macchina.StepFunc[struct{}, kvasir.In, kvasir.Out](func(s struct{}, in kvasir.In) (struct{}, []kvasir.Out) {
		switch in.Name {
		case kvasir.Deliver:
			return s, []kvasir.Out{kvasir.Do("write", nil)}
		case kvasir.Error:
			return s, []kvasir.Out{kvasir.Fail("write failed")}
		}
		return s, nil
	}),
	Initial:    []struct{}{{}},
	Deliveries: func(struct{}) []kvasir.In { return []kvasir.In{kvasir.Delivery("item", nil)} },
	Answers:    func(struct{}, kvasir.Out) []kvasir.In { return []kvasir.In{kvasir.Fact("written", nil)} },
}

func plannerMember(buggy bool) kvasir.Member[world] {
	return kvasir.Join(planner(buggy), func(w world, m kvasir.Msg) (plan, kvasir.In) {
		return plan{Already: w.Planned}, kvasir.Delivery(m.Type, nil)
	}, func(w world, _ plan, o kvasir.Out) []kvasir.Outcome[world] {
		done := w
		done.Planned = true
		return []kvasir.Outcome[world]{{Fact: kvasir.Fact("planned", nil), World: done},
			{Fact: kvasir.Fact(kvasir.Error, nil), World: w}}
	})
}

var writerMember = kvasir.Join(writer, func(w world, m kvasir.Msg) (struct{}, kvasir.In) {
	return struct{}{}, kvasir.Delivery(m.Type, nil)
}, func(w world, _ struct{}, o kvasir.Out) []kvasir.Outcome[world] {
	done := w
	done.Written = true
	return []kvasir.Outcome[world]{{Fact: kvasir.Fact("written", nil), World: done},
		{Fact: kvasir.Fact(kvasir.Error, nil), World: w}}
})

func ticks(w world) []kvasir.EnvEvent[world] {
	if w.Ticks == 0 {
		return nil
	}
	n := w
	n.Ticks--
	return []kvasir.EnvEvent[world]{{Msg: kvasir.Msg{Type: "tick", ID: fmt.Sprintf("tick:%d", w.Ticks)}, World: n}}
}

// written is what the system is for, at rest with the outside done.
var written = macchina.Invariant[world]{Name: "an item planned is written", Check: func(w world) error {
	if w.Ticks == 0 && w.Planned && !w.Written {
		return fmt.Errorf("planned, never written")
	}
	return nil
}}

func whole(buggy bool) *kvasir.System[world] {
	return &kvasir.System[world]{Name: "plan and write", Members: []kvasir.Member[world]{plannerMember(buggy), writerMember},
		Initial: []world{{Ticks: 1}}, Env: ticks, Settled: []macchina.Invariant[world]{written}, Reliable: true}
}

// Layer 1: a consumer's reducer, every run of it.
func TestAReducerIsCheckedRunByRun(t *testing.T) {
	for _, c := range []interface{ Check() (kvasir.Report, error) }{planner(false), writer} {
		if _, err := c.Check(); err != nil {
			t.Error(err)
		}
	}
}

// Layer 2: the system, every interleaving of its runs, redeliveries and one crash. The buggy planner's item is lost
// when the crash cuts it between its write and its publish.
func TestASystemFindsTheCrossRunBug(t *testing.T) {
	for _, buggy := range []bool{false, true} {
		rep, err := kvasir.CheckWhole(kvasir.Whole{Workers: 2}, whole(buggy))
		if !rep.Complete {
			t.Fatalf("buggy %v: not complete", buggy)
		}
		if got := slices.Contains(rep.Broken, "settled: "+written.Name); got != buggy || (err != nil) != buggy {
			t.Errorf("buggy %v: broken %q, err %v", buggy, rep.Broken, err)
		}
	}
}

// Stages: the planner explored alone, the writer against its interface, the condition checked at the end with the
// planner's part from where it came to rest. Same verdicts as the whole, both ways.
func TestStagesFindWhatTheWholeFinds(t *testing.T) {
	for _, buggy := range []bool{false, true} {
		whole, _ := kvasir.CheckWhole(kvasir.Whole{Workers: 2}, whole(buggy))

		first := &kvasir.System[world]{Name: "planner", Members: []kvasir.Member[world]{plannerMember(buggy)},
			Initial: []world{{Ticks: 1}}, Env: ticks, Reliable: true, IdleCrash: true}
		rep1, up, err := kvasir.CheckStage(kvasir.Whole{Workers: 2}, kvasir.Stage[world]{Sys: first,
			Shows: func(_ world, m kvasir.Msg) (kvasir.Msg, bool) { return m, m.Type == "item" },
			Obs:   func(w world) world { return world{Planned: w.Planned} }})
		if err != nil || !rep1.Complete {
			t.Fatalf("buggy %v: the planner's stage: %v", buggy, err)
		}

		var second *kvasir.System[world]
		env := func(w world) []kvasir.EnvEvent[world] {
			var evs []kvasir.EnvEvent[world]
			for _, e := range up.Next[w.Up] {
				n := w
				n.Up = e.To
				ev := kvasir.EnvEvent[world]{World: n, Input: true}
				if e.Label >= 0 {
					l := up.Labels[e.Label]
					ev.Crash, ev.More = l.Crash, l.Msgs
				}
				evs = append(evs, ev)
			}
			return evs
		}
		second = &kvasir.System[world]{Name: "writer", Members: []kvasir.Member[world]{writerMember},
			Initial: []world{{}}, Env: env, Reliable: true, Crashes: -1,
			Settled: []macchina.Invariant[world]{{Name: written.Name, Check: func(w world) error {
				if len(env(w)) > 0 || up.End[w.Up] < 0 {
					return nil
				}
				merged := w
				merged.Planned = up.Obs[up.End[w.Up]].Planned
				return written.Check(merged)
			}}}}
		rep2, _, _ := kvasir.CheckStage(kvasir.Whole{Workers: 2}, kvasir.Stage[world]{Sys: second})
		if !rep2.Complete || !slices.Equal(whole.Broken, rep2.Broken) {
			t.Errorf("buggy %v: the whole broke %q, the stages %q", buggy, whole.Broken, rep2.Broken)
		}
		t.Logf("buggy %v: whole %d states; stages %d + %d (interface %d states)", buggy, whole.States, rep1.States,
			rep2.States, len(up.Next))
	}
}

// A stage's strict Ignores check ends on a member that waits on the ignored event (it comes back without counting a
// delivery, for ever): the event is not ignored.
func TestIgnoresEndsOnAWait(t *testing.T) {
	waiter := &kvasir.Consumer[struct{}]{
		Name: "waiter", Takes: []string{"other"},
		Machine: macchina.StepFunc[struct{}, kvasir.In, kvasir.Out](func(s struct{}, in kvasir.In) (struct{}, []kvasir.Out) {
			return s, []kvasir.Out{kvasir.Wait("a lock")}
		}),
		Initial: []struct{}{{}},
	}
	m := kvasir.Join(waiter, func(w world, msg kvasir.Msg) (struct{}, kvasir.In) {
		return struct{}{}, kvasir.Delivery(msg.Type, nil)
	}, func(w world, _ struct{}, o kvasir.Out) []kvasir.Outcome[world] { return nil })
	sys := &kvasir.System[world]{Name: "waits", Members: []kvasir.Member[world]{m}, Initial: []world{{}}}
	rep, _, _ := kvasir.CheckStage(kvasir.Whole{Workers: 1}, kvasir.Stage[world]{Sys: sys,
		Ignores: []kvasir.Msg{{Type: "other", ID: "x"}}})
	if !slices.Contains(rep.Broken, "ignores other x") {
		t.Fatalf("broken %q", rep.Broken)
	}
}

// A later stage's input that carries the crash keeps what the crash leaves: here the lock a run held, released by its
// host's end. (Before, the input's world, computed before the crash, came after it: the lock held for ever, and the
// event redelivered waiting on it for ever.)
func TestACrashInputKeepsWhatTheCrashLeaves(t *testing.T) {
	type lw struct {
		Go      bool `json:"go,omitempty"`      // the event sent
		Crashed bool `json:"crashed,omitempty"` // the crash input taken
		Lock    bool `json:"lock,omitempty"`
	}
	type held struct {
		Lock bool `json:"lock,omitempty"`
	}
	locker := &kvasir.Consumer[held]{
		Name: "locker", Takes: []string{"go"},
		Machine: macchina.StepFunc[held, kvasir.In, kvasir.Out](func(s held, in kvasir.In) (held, []kvasir.Out) {
			switch in.Name {
			case kvasir.Deliver:
				return s, []kvasir.Out{kvasir.Do("lock", nil)}
			case "locked":
				s.Lock = true
				return s, []kvasir.Out{kvasir.Do("work", nil)}
			case "held":
				return s, []kvasir.Out{kvasir.Wait("the lock is held")}
			}
			return s, nil
		}),
		Initial: []held{{}},
	}
	m := kvasir.JoinEnd(locker, func(w lw, msg kvasir.Msg) (held, kvasir.In) {
		return held{}, kvasir.Delivery(msg.Type, nil)
	}, func(w lw, _ held, o kvasir.Out) []kvasir.Outcome[lw] {
		n := w
		switch {
		case o.Name == "lock" && w.Lock:
			return []kvasir.Outcome[lw]{{Fact: kvasir.Fact("held", nil), World: w}}
		case o.Name == "lock":
			n.Lock = true
			return []kvasir.Outcome[lw]{{Fact: kvasir.Fact("locked", nil), World: n}}
		}
		return []kvasir.Outcome[lw]{{Fact: kvasir.Fact("done", nil), World: n}}
	}, func(w lw, s held, _ kvasir.Ended) lw {
		if s.Lock {
			w.Lock = false
		}
		return w
	})
	sys := &kvasir.System[lw]{Name: "a crash input", Members: []kvasir.Member[lw]{m}, Initial: []lw{{}},
		Crashes: -1, Reliable: true, MaxDeliver: 3,
		Env: func(w lw) []kvasir.EnvEvent[lw] {
			var evs []kvasir.EnvEvent[lw]
			if !w.Go {
				n := w
				n.Go = true
				evs = append(evs, kvasir.EnvEvent[lw]{Msg: kvasir.Msg{Type: "go", ID: "go"}, World: n, Input: true})
			}
			if !w.Crashed {
				n := w
				n.Crashed = true
				evs = append(evs, kvasir.EnvEvent[lw]{World: n, Crash: true, Input: true})
			}
			return evs
		},
		Settled: []macchina.Invariant[lw]{{Name: "the lock is free", Check: func(w lw) error {
			if w.Lock {
				return fmt.Errorf("held")
			}
			return nil
		}}}}
	if rep, err := kvasir.CheckWhole(kvasir.Whole{Workers: 1}, sys); err != nil || !rep.Complete {
		t.Fatalf("%v %q", err, rep.Broken)
	}
}

// A member that takes DeadOf a consumer has only that consumer's dead events delivered, as that type; one that takes
// DeadType has every consumer's. Here two consumers fail every event they take, to dead; at rest, "own" heard only
// a's, "all" both.
func TestAMemberTakesOneConsumersDeadEvents(t *testing.T) {
	type dw struct {
		Sent bool     `json:"sent,omitempty"`
		Own  []string `json:"own,omitempty"` // what "own" was delivered: the type, and whose dead event
		All  []string `json:"all,omitempty"`
	}
	failing := func(name string) kvasir.Member[dw] {
		c := &kvasir.Consumer[struct{}]{Name: name, Takes: []string{"go"},
			Machine: macchina.StepFunc[struct{}, kvasir.In, kvasir.Out](func(s struct{}, in kvasir.In) (struct{}, []kvasir.Out) {
				return s, []kvasir.Out{kvasir.Fail("always")}
			}),
			Initial: []struct{}{{}}}
		return kvasir.Join(c, func(w dw, m kvasir.Msg) (struct{}, kvasir.In) {
			return struct{}{}, kvasir.Delivery(m.Type, nil)
		}, func(dw, struct{}, kvasir.Out) []kvasir.Outcome[dw] { return nil })
	}
	hearing := func(name string, takes string, heard func(*dw) *[]string) kvasir.Member[dw] {
		c := &kvasir.Consumer[string]{Name: name, Takes: []string{takes},
			Machine: macchina.StepFunc[string, kvasir.In, kvasir.Out](func(s string, in kvasir.In) (string, []kvasir.Out) {
				if in.Name == kvasir.Deliver {
					return s, []kvasir.Out{kvasir.Do("hear", in.Type+" from "+s)}
				}
				return s, nil
			}),
			Initial:    []string{"a"},
			Deliveries: func(string) []kvasir.In { return []kvasir.In{kvasir.Delivery(takes, nil)} },
			Answers:    func(string, kvasir.Out) []kvasir.In { return []kvasir.In{kvasir.Fact("heard", nil)} }}
		if _, err := c.Check(); err != nil {
			t.Fatal(err)
		}
		return kvasir.Join(c, func(w dw, m kvasir.Msg) (string, kvasir.In) {
			return kvasir.DeadFrom(m), kvasir.Delivery(kvasir.Taken(c.Takes, m), nil)
		}, func(w dw, _ string, o kvasir.Out) []kvasir.Outcome[dw] {
			n := w
			h := heard(&n)
			*h = append(slices.Clone(*h), o.Payload.(string))
			slices.Sort(*h)
			return []kvasir.Outcome[dw]{{Fact: kvasir.Fact("heard", nil), World: n}}
		})
	}
	sys := &kvasir.System[dw]{Name: "own dead", Initial: []dw{{}}, Reliable: true, Crashes: -1, MaxDeliver: 1,
		Members: []kvasir.Member[dw]{failing("a"), failing("b"),
			hearing("own", kvasir.DeadOf("a"), func(w *dw) *[]string { return &w.Own }),
			hearing("all", kvasir.DeadType, func(w *dw) *[]string { return &w.All })},
		Env: func(w dw) []kvasir.EnvEvent[dw] {
			if w.Sent {
				return nil
			}
			return []kvasir.EnvEvent[dw]{{Msg: kvasir.Msg{Type: "go", ID: "go"}, World: dw{Sent: true}}}
		},
		Settled: []macchina.Invariant[dw]{{Name: "each heard its dead events", Check: func(w dw) error {
			own, all := []string{"dead.a from a"}, []string{"dead from a", "dead from b"}
			if w.Sent && (!slices.Equal(w.Own, own) || !slices.Equal(w.All, all)) {
				return fmt.Errorf("own heard %q, all %q", w.Own, w.All)
			}
			return nil
		}}}}
	if rep, err := kvasir.CheckWhole(kvasir.Whole{Workers: 1}, sys); err != nil || !rep.Complete {
		t.Fatalf("%v %q", err, rep.Broken)
	}
	// dead and a consumer's own together: the second is in the first
	both := &kvasir.Consumer[struct{}]{Name: "both", Takes: []string{kvasir.DeadType, kvasir.DeadOf("a")},
		Machine: macchina.StepFunc[struct{}, kvasir.In, kvasir.Out](func(s struct{}, _ kvasir.In) (struct{}, []kvasir.Out) {
			return s, nil
		}),
		Initial: []struct{}{{}}, Deliveries: func(struct{}) []kvasir.In { return nil }}
	if _, err := both.Check(); err == nil {
		t.Error("a consumer taking dead and dead.a passed")
	}
}
