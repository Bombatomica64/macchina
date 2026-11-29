package kvasir

// Audit (splp/audit-games): the bus's fairness, System.Check's livelock check against the game's BusFair, and the
// game's StrongFair against CheckWhole, on hand-built systems where the definitions part. Each test asserts the
// behaviour found today; a test that fails means that behaviour changed (a fix): update or remove it.

import (
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

type aw struct {
	Sent bool `json:"sent,omitempty"`
	Lock bool `json:"lock,omitempty"`
	Flag bool `json:"flag,omitempty"`
}

type nothing struct{}

// consumerOf is a consumer whose reducer is f, its answers those given.
func consumerOf(name string, takes []string, f func(s nothing, in In) []Out, answers ...string) *Consumer[nothing] {
	return &Consumer[nothing]{
		Name: name, Takes: takes,
		Machine: macchina.StepFunc[nothing, In, Out](func(s nothing, in In) (nothing, []Out) { return s, f(s, in) }),
		Initial: []nothing{{}},
		Deliveries: func(nothing) []In {
			var ins []In
			for _, t := range takes {
				ins = append(ins, Delivery(t, nil))
			}
			return ins
		},
		Answers: func(_ nothing, o Out) []In {
			if ins := ChoiceAnswers(o); ins != nil {
				return ins
			}
			var ins []In
			for _, a := range answers {
				ins = append(ins, Fact(a, nil))
			}
			return ins
		},
	}
}

// loadPlain hands the delivered event to the reducer as is.
func loadPlain(_ aw, m Msg) (nothing, In) { return nothing{}, Delivery(m.Type, nil) }

func noEffect(w aw, _ nothing, o Out) []Outcome[aw] {
	if outs := ChoiceOutcomes(w, o); outs != nil {
		return outs
	}
	return nil
}

// once publishes the given events once (the outside's budget: Sent).
func once(msgs ...Msg) func(aw) []EnvEvent[aw] {
	return func(w aw) []EnvEvent[aw] {
		if w.Sent {
			return nil
		}
		n := w
		n.Sent = true
		return []EnvEvent[aw]{{Msg: msgs[0], World: n, More: msgs[1:]}}
	}
}

// sharedRepublisher: pods a and b share queue a. a acks a ping; b republishes it. The only way the cycle never comes
// to rest is b taking the ping every time: a livelock under the bus's fairness (every queued event is delivered,
// here by b), which neither strong fairness (a's delivery is enabled infinitely often) nor CheckWhole see.
func sharedRepublisher() *System[aw] {
	a := Join(consumerOf("a", []string{"ping"}, func(_ nothing, in In) []Out { return nil }), loadPlain, noEffect)
	b := Join(consumerOf("bcode", []string{"ping"}, func(_ nothing, in In) []Out {
		if in.Name == Deliver {
			return []Out{Publish("ping", "ping:1", nil)}
		}
		return nil
	}), loadPlain, noEffect)
	return &System[aw]{
		Name: "shared queue, b republishes", Members: []Member[aw]{a, Shares(b, "b", "a")},
		Initial: []aw{{}}, Env: once(Msg{Type: "ping", ID: "ping:1"}), Reliable: true, Crashes: -1,
		MaxStates: 5000,
	}
}

// CONFIRMED, pre-existing in System.Check (docs/games-kvasir.md section 9 suspects it): on a shared queue the
// liveness exploration's queue requests are per member ("queue:a", answered only by "deliver:a"), so every delivery
// by the second pod leaves one more request pending. The pending counts are part of the explored state, so the b-only
// livelock is no cycle of the explored graph: System.Check never reports it. It reports "not all explored" instead
// (at any MaxStates: the counts grow without bound). The game's BusFair (obligations per queue) finds the livelock,
// with a fair loop in which only b delivers.
func TestAuditSystemCheckMissesSharedQueueLivelock(t *testing.T) {
	sys := sharedRepublisher()
	_, err := sys.Check()
	if err == nil {
		t.Fatal("System.Check passed a system with a bus-fair livelock")
	}
	if strings.Contains(err.Error(), macchina.CheckLivelock) {
		t.Fatalf("System.Check now reports the livelock (fixed? update this test): %v", err)
	}
	if !strings.Contains(err.Error(), "not all explored") {
		t.Fatalf("System.Check: %v", err)
	}
	t.Logf("System.Check: %v", err)

	ans, err := Settle(Game[aw]{Sys: sys}, SettleQuestion{Fair: BusFair})
	if err != nil {
		t.Fatal(err)
	}
	if ans.Wins || ans.Counter == nil || ans.Counter.LoopFrom < 0 {
		t.Fatalf("the bus-fair game: wins %v, counter %v", ans.Wins, ans.Counter)
	}
	for _, e := range ans.Counter.Steps[ans.Counter.LoopFrom:] {
		if e.Member == "a" {
			t.Fatalf("the livelock's loop has a step of a: %s", ans.Counter)
		}
	}
	t.Logf("the game's counterexample:\n%s", ans.Counter)

	// the other two notions: rest is reachable from everywhere
	rep, _ := CheckWhole(Whole{Workers: 1}, sys)
	if len(rep.Broken) != 0 {
		t.Fatalf("CheckWhole: %v", rep.Violations)
	}
	sf, err := Settle(Game[aw]{Sys: sys}, SettleQuestion{Fair: StrongFair})
	if err != nil || !sf.Wins {
		t.Fatalf("strong-fair: %v %v", err, sf)
	}
}

// sharedWaiter: a holder takes a lock and releases it in its next command; pods x1 and x2 share a queue and wait
// (NAK, not counted) while the lock is held. Under the bus's fairness the holder's run takes its next step, so the
// cycle always comes to rest: no livelock. With shared, the queue has two pods.
func sharedWaiter(shared bool) *System[aw] {
	holder := Join(consumerOf("h", []string{"h"}, func(_ nothing, in In) []Out {
		switch in.Name {
		case Deliver:
			return []Out{Do("take", nil)}
		case "taken":
			return []Out{Do("release", nil)}
		}
		return nil
	}), loadPlain, func(w aw, _ nothing, o Out) []Outcome[aw] {
		n := w
		if o.Name == "take" {
			n.Lock = true
			return []Outcome[aw]{{Fact: Fact("taken", nil), World: n}}
		}
		n.Lock = false
		return []Outcome[aw]{{Fact: Fact("released", nil), World: n}}
	})
	waiter := func(name string) Member[aw] {
		return Join(&Consumer[aw]{
			Name: name, Takes: []string{"x"},
			Machine: macchina.StepFunc[aw, In, Out](func(s aw, in In) (aw, []Out) {
				if in.Name == Deliver && s.Lock {
					return s, []Out{Wait("locked")}
				}
				return s, nil
			}),
			Initial:    []aw{{}, {Lock: true}},
			Deliveries: func(aw) []In { return []In{Delivery("x", nil)} },
		}, func(w aw, m Msg) (aw, In) { return w, Delivery(m.Type, nil) }, func(w aw, _ aw, o Out) []Outcome[aw] { return nil })
	}
	members := []Member[aw]{holder, waiter("x1")}
	if shared {
		members = append(members, Shares(waiter("x2"), "x2", "x1"))
	}
	return &System[aw]{
		Name: "lock and waiters", Members: members, Initial: []aw{{}},
		Env:      once(Msg{Type: "h", ID: "h:1"}, Msg{Type: "x", ID: "x:1"}),
		Reliable: true, Crashes: -1, MaxStates: 5000,
	}
}

// CONFIRMED, pre-existing in System.Check: the same per-member request makes a correct system fail. A wait loop on a
// shared queue (x2 NAKs while the holder's run is pending) grows the pending count of "queue:x1" with every x2
// delivery, so the liveness exploration never completes: System.Check fails a system that has no livelock, with one
// pod it passes. The game's BusFair wins both. (TestWithoutChoicesTheGameIsTheExistingChecks skips every system on
// which System.Check reports "not all explored", which is where this difference lives.)
func TestAuditSystemCheckSharedQueueWaitLoopNeverCompletes(t *testing.T) {
	if _, err := sharedWaiter(false).Check(); err != nil {
		t.Fatalf("one pod: %v", err)
	}
	_, err := sharedWaiter(true).Check()
	if err == nil {
		t.Fatal("two pods: System.Check passes now (fixed? update this test)")
	}
	if !strings.Contains(err.Error(), "not all explored") {
		t.Fatalf("two pods: %v", err)
	}
	t.Logf("two pods: %v", err)
	for _, shared := range []bool{false, true} {
		ans, err := Settle(Game[aw]{Sys: sharedWaiter(shared)}, SettleQuestion{Fair: BusFair})
		if err != nil {
			t.Fatal(err)
		}
		if !ans.Wins {
			t.Fatalf("shared %v: the bus-fair game loses: %s", shared, ans.Counter)
		}
	}
}

// starver: one member takes x and y. y waits (NAK, not counted) until x has run; x sets the flag. The System's own
// bus model says "a NAKed one comes back later, after others", and docs/games-kvasir.md says BusFair is "every queued
// event delivered": under either, x is delivered and the cycle comes to rest.
func starver() *System[aw] {
	m := Join(&Consumer[aw]{
		Name: "m", Takes: []string{"x", "y"},
		Machine: macchina.StepFunc[aw, In, Out](func(s aw, in In) (aw, []Out) {
			switch {
			case in.Name == Deliver && in.Type == "x":
				return s, []Out{Do("set", nil)}
			case in.Name == Deliver && in.Type == "y" && !s.Flag:
				return s, []Out{Wait("x first")}
			}
			return s, nil
		}),
		Initial:    []aw{{}, {Flag: true}},
		Deliveries: func(aw) []In { return []In{Delivery("x", nil), Delivery("y", nil)} },
		Answers:    func(aw, Out) []In { return []In{Fact("set", nil)} },
	}, func(w aw, m Msg) (aw, In) { return w, Delivery(m.Type, nil) }, func(w aw, _ aw, o Out) []Outcome[aw] {
		n := w
		n.Flag = true
		return []Outcome[aw]{{Fact: Fact("set", nil), World: n}}
	})
	return &System[aw]{
		Name: "y waits for x", Members: []Member[aw]{m}, Initial: []aw{{}},
		Env:      once(Msg{Type: "x", ID: "x:1"}, Msg{Type: "y", ID: "y:1"}),
		Reliable: true, Crashes: -1,
	}
}

// FIXED in the game's labels and docs (was CONFIRMED, docs overstated; System.Check's part is pre-existing): the bus's
// fairness is per queue, not per event. A loop that redelivers y for ever while x sits in the same queue answers
// "queue:m" every time, so System.Check reports a livelock and the bus-fair game loses with a loop in which x is queued
// in every state and never delivered. The counterexample used to say "every queued event delivered"; BusFair is now
// documented and labelled as what it assumes: every non-empty queue served, fair per queue (an event may wait for ever
// behind others of its queue). The verdict is conservative: per-event fairness (JetStream's) would win here.
func TestAuditBusFairnessIsPerQueueNotPerEvent(t *testing.T) {
	sys := starver()
	_, err := sys.Check()
	if err == nil || !strings.Contains(err.Error(), macchina.CheckLivelock) {
		t.Fatalf("System.Check: %v (no livelock reported: per-event fairness now? update this test)", err)
	}
	ans, err := Settle(Game[aw]{Sys: sys}, SettleQuestion{Fair: BusFair})
	if err != nil {
		t.Fatal(err)
	}
	if ans.Wins || ans.Counter == nil || ans.Counter.LoopFrom < 0 {
		t.Fatalf("the bus-fair game: wins %v", ans.Wins)
	}
	c := ans.Counter
	for i := c.LoopFrom; i < len(c.Steps); i++ {
		s := c.States[i]
		hasX := false
		for _, q := range s.Queues["m"] {
			hasX = hasX || q.Msg.Type == "x"
		}
		if r := s.Running["m"]; r != nil && r.Msg.Msg.Type == "x" {
			t.Fatalf("x runs in the loop: %s", c)
		}
		if !hasX && s.Running["m"] == nil {
			t.Fatalf("x not queued at loop step %d: %s", i, c)
		}
	}
	if !strings.Contains(c.Why, "every non-empty queue served") || !strings.Contains(c.Why, "fair per queue") {
		t.Fatalf("why: %s", c.Why)
	}
	t.Logf("a 'fair' counterexample that starves x:\n%s", c)
	sf, err := Settle(Game[aw]{Sys: sys}, SettleQuestion{Fair: StrongFair})
	if err != nil || !sf.Wins {
		t.Fatalf("strong-fair: %v", err)
	}
}

// CONFIRMED (sound): the three environments part where they should on one system. The lock and one waiter: the
// adversarial environment starves the holder's run (the waiter NAKs for ever) and wins; the bus-fair one must step the
// holder and loses, and so does the strongly fair one.
func TestAuditThreeEnvironmentsPart(t *testing.T) {
	want := map[Fairness]bool{Adversarial: false, BusFair: true, StrongFair: true}
	for fair, wins := range want {
		ans, err := Settle(Game[aw]{Sys: sharedWaiter(false)}, SettleQuestion{Fair: fair})
		if err != nil {
			t.Fatal(err)
		}
		if ans.Wins != wins {
			t.Errorf("lock and waiter, %s: wins %v", fair, ans.Wins)
		}
		if !ans.Wins && fair == Adversarial {
			t.Logf("adversarial:\n%s", ans.Counter)
		}
	}
}
