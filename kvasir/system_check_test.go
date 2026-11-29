package kvasir

// System.Check on a shared queue (Shares) and with failures a command can't avoid: reproducers of two bugs in the
// liveness exploration, each failing before the fix.

import (
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

type scWorld struct {
	Sent bool `json:"sent,omitempty"`
	Lock bool `json:"lock,omitempty"`
}

type scNothing struct{}

// scConsumer is a consumer whose reducer is f, its answers those given.
func scConsumer(name string, takes []string, f func(in In) []Out, answers ...string) *Consumer[scNothing] {
	return &Consumer[scNothing]{
		Name: name, Takes: takes,
		Machine: macchina.StepFunc[scNothing, In, Out](func(s scNothing, in In) (scNothing, []Out) { return s, f(in) }),
		Initial: []scNothing{{}},
		Deliveries: func(scNothing) []In {
			var ins []In
			for _, t := range takes {
				ins = append(ins, Delivery(t, nil))
			}
			return ins
		},
		Answers: func(scNothing, Out) []In {
			var ins []In
			for _, a := range answers {
				ins = append(ins, Fact(a, nil))
			}
			return ins
		},
	}
}

func scLoad[W any](_ W, m Msg) (scNothing, In) { return scNothing{}, Delivery(m.Type, nil) }

// scOnce publishes the given events once (the outside's budget: Sent).
func scOnce(msgs ...Msg) func(scWorld) []EnvEvent[scWorld] {
	return func(w scWorld) []EnvEvent[scWorld] {
		if w.Sent {
			return nil
		}
		n := w
		n.Sent = true
		return []EnvEvent[scWorld]{{Msg: msgs[0], World: n, More: msgs[1:]}}
	}
}

// Pods a and b share a's queue; a acks a ping, b republishes it. b taking the ping every time is a livelock under the
// bus's fairness (the queue is served, by b). Before the fix the queue's requests were answered by a's deliveries
// only, so each of b's left one more pending: the counts grew without bound, the loop was no cycle of the explored
// graph, and System.Check said "not all explored" at any MaxStates instead of the livelock.
func TestSystemCheckSharedQueueLivelock(t *testing.T) {
	a := Join(scConsumer("a", []string{"ping"}, func(In) []Out { return nil }), scLoad[scWorld],
		func(scWorld, scNothing, Out) []Outcome[scWorld] { return nil })
	b := Join(scConsumer("bcode", []string{"ping"}, func(in In) []Out {
		if in.Name == Deliver {
			return []Out{Publish("ping", "ping:1", nil)}
		}
		return nil
	}), scLoad[scWorld], func(scWorld, scNothing, Out) []Outcome[scWorld] { return nil })
	sys := &System[scWorld]{
		Name: "shared queue, b republishes", Members: []Member[scWorld]{a, Shares(b, "b", "a")},
		Initial: []scWorld{{}}, Env: scOnce(Msg{Type: "ping", ID: "ping:1"}), Reliable: true, Crashes: -1,
		MaxStates: 5000,
	}
	_, err := sys.Check()
	if err == nil || !strings.Contains(err.Error(), macchina.CheckLivelock) || strings.Contains(err.Error(), "not all explored") {
		t.Fatalf("System.Check: %v", err)
	}
	sys.Bugs = map[string]string{macchina.CheckLivelock: "b republishes what it takes"}
	if _, err := sys.Check(); err != nil {
		t.Fatalf("the livelock as a known bug: %v", err)
	}
}

// scWaiters: a holder takes a lock and releases it in its next command; waiters on one queue (x1, and with shared
// x2, a second pod) NAK without counting while the lock is held. Under the bus's fairness the holder's run steps, so
// the cycle always comes to rest. Before the fix, every x2 delivery left a request pending: System.Check failed the
// two-pod system ("not all explored") that has no livelock, and passed the one-pod one.
func scWaiters(shared bool) *System[scWorld] {
	holder := Join(scConsumer("h", []string{"h"}, func(in In) []Out {
		switch in.Name {
		case Deliver:
			return []Out{Do("take", nil)}
		case "taken":
			return []Out{Do("release", nil)}
		}
		return nil
	}), scLoad[scWorld], func(w scWorld, _ scNothing, o Out) []Outcome[scWorld] {
		n := w
		if o.Name == "take" {
			n.Lock = true
			return []Outcome[scWorld]{{Fact: Fact("taken", nil), World: n}}
		}
		n.Lock = false
		return []Outcome[scWorld]{{Fact: Fact("released", nil), World: n}}
	})
	waiter := func(name string) Member[scWorld] {
		return Join(&Consumer[scWorld]{
			Name: name, Takes: []string{"x"},
			Machine: macchina.StepFunc[scWorld, In, Out](func(s scWorld, in In) (scWorld, []Out) {
				if in.Name == Deliver && s.Lock {
					return s, []Out{Wait("locked")}
				}
				return s, nil
			}),
			Initial:    []scWorld{{}, {Lock: true}},
			Deliveries: func(scWorld) []In { return []In{Delivery("x", nil)} },
		}, func(w scWorld, m Msg) (scWorld, In) { return w, Delivery(m.Type, nil) },
			func(scWorld, scWorld, Out) []Outcome[scWorld] { return nil })
	}
	members := []Member[scWorld]{holder, waiter("x1")}
	if shared {
		members = append(members, Shares(waiter("x2"), "x2", "x1"))
	}
	return &System[scWorld]{
		Name: "lock and waiters", Members: members, Initial: []scWorld{{}},
		Env:      scOnce(Msg{Type: "h", ID: "h:1"}, Msg{Type: "x", ID: "x:1"}),
		Reliable: true, Crashes: -1, MaxStates: 5000,
	}
}

func TestSystemCheckSharedQueueWaitLoopCompletes(t *testing.T) {
	for _, shared := range []bool{false, true} {
		if _, err := scWaiters(shared).Check(); err != nil {
			t.Errorf("shared %v: %v", shared, err)
		}
	}
}

// scPoison: w takes job and calls; every outcome of the call is an error, so the run fails (redelivered up to
// MaxDeliver, then dead), and d, taking w's dead events, publishes the job again. No outside failure is needed for
// the loop (the System Reliable): a livelock. Before the fix each forced failure was counted in Faults, so the states
// never repeated and System.Check said "not all explored" instead.
func scPoison(tweak func(*System[scWorld])) *System[scWorld] {
	w := Join(scConsumer("w", []string{"job"}, func(in In) []Out {
		switch in.Name {
		case Deliver:
			return []Out{Do("call", nil)}
		case Error:
			return []Out{Fail("call failed")}
		}
		return nil
	}, "ok"), scLoad[scWorld], func(w scWorld, _ scNothing, _ Out) []Outcome[scWorld] {
		return []Outcome[scWorld]{{Fact: Fact(Error, nil), World: w}}
	})
	d := Join(scConsumer("d", []string{DeadOf("w")}, func(in In) []Out {
		if in.Name == Deliver {
			return []Out{Publish("job", "job:again", nil)}
		}
		return nil
	}), func(scWorld, Msg) (scNothing, In) { return scNothing{}, Delivery(DeadOf("w"), nil) },
		func(scWorld, scNothing, Out) []Outcome[scWorld] { return nil })
	sys := &System[scWorld]{
		Name: "poison job", Members: []Member[scWorld]{w, d}, Initial: []scWorld{{}},
		Env: scOnce(Msg{Type: "job", ID: "job:1"}), Reliable: true, MaxStates: 3000,
	}
	if tweak != nil {
		tweak(sys)
	}
	return sys
}

func TestSystemCheckForcedFailureLoopIsALivelock(t *testing.T) {
	for _, c := range []struct {
		name  string
		tweak func(*System[scWorld])
	}{
		{"reliable", nil},
		{"unreliable, bounded faults", func(s *System[scWorld]) { s.Reliable, s.BoundFaults = false, true }},
		{"unreliable, three faults", func(s *System[scWorld]) { s.Reliable, s.Faults, s.MaxDeliver = false, 3, 3 }},
	} {
		_, err := scPoison(c.tweak).Check()
		if err == nil || !strings.Contains(err.Error(), macchina.CheckLivelock) || strings.Contains(err.Error(), "not all explored") {
			t.Errorf("%s: System.Check: %v", c.name, err)
		}
	}
	// a failure the outside makes (another outcome possible) is still counted: Faults bounds the loop
	bounded := scPoison(func(s *System[scWorld]) { s.Reliable = false })
	bounded.Members[0] = Join(scConsumer("w", []string{"job"}, func(in In) []Out {
		switch in.Name {
		case Deliver:
			return []Out{Do("call", nil)}
		case Error:
			return []Out{Fail("call failed")}
		}
		return nil
	}, "ok"), scLoad[scWorld], func(w scWorld, _ scNothing, _ Out) []Outcome[scWorld] {
		return []Outcome[scWorld]{{Fact: Fact("ok", nil), World: w}, {Fact: Fact(Error, nil), World: w}}
	})
	if _, err := bounded.Check(); err != nil {
		t.Errorf("failures the outside makes, finitely many: %v", err)
	}
}
