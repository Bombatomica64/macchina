package kvasir

import (
	"errors"
	"fmt"
	"slices"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// busw is the world of the bus's options' examples.
type busw struct {
	Asks int  `json:"asks,omitempty"`
	Want bool `json:"want,omitempty"`
	Ran  int  `json:"ran,omitempty"`
}

type busrun struct {
	W  busw   `json:"w"`
	T  string `json:"t"`
	ID string `json:"id,omitempty"`
}

// busMember is a consumer whose run of an event is next's commands, each answered "ok" with effect's world.
func busMember(name string, takes []string, next func(busrun) []Out, effect func(busw, Out) busw) Member[busw] {
	c := &Consumer[busrun]{Name: name, Takes: takes, Initial: []busrun{{}},
		Machine: macchina.StepFunc[busrun, In, Out](func(s busrun, in In) (busrun, []Out) {
			if in.Name == Deliver {
				return s, next(s)
			}
			return s, nil
		})}
	return Join(c, func(w busw, m Msg) (busrun, In) { return busrun{W: w, T: m.Type, ID: m.ID}, Delivery(m.Type, nil) },
		func(w busw, _ busrun, o Out) []Outcome[busw] {
			return []Outcome[busw]{{Fact: Fact("ok:"+o.Name, nil), World: effect(w, o)}}
		})
}

func brokenOf(t *testing.T, sys System[busw]) (int, []string) {
	t.Helper()
	rep, _ := CheckWhole(Whole{Workers: 1}, &sys)
	if !rep.Complete {
		t.Fatalf("%s: not complete: %s", sys.Name, rep.Stopped)
	}
	if _, err := sys.Check(); (err != nil) != (len(rep.Broken) > 0) { // the other explorer, on the same bus
		t.Errorf("%s: CheckWhole breaks %q, Check %v", sys.Name, rep.Broken, err)
	}
	return rep.States, rep.Broken
}

// Drops: a request announced twice with one id. The second announcement may be dropped once the first was handled, and
// what it asked for is never done.
func TestDropsLosesAnAnnouncement(t *testing.T) {
	asker := busMember("asker", []string{"ask"}, func(busrun) []Out {
		return []Out{Do("want", nil), Publish("work", "work", nil)}
	}, func(w busw, _ Out) busw { w.Want = true; return w })
	worker := busMember("worker", []string{"work"}, func(busrun) []Out { return []Out{Do("done", nil)} },
		func(w busw, _ Out) busw { w.Want = false; return w })
	sys := System[busw]{Name: "drops", Members: []Member[busw]{asker, worker}, Initial: []busw{{}}, Crashes: -1, Reliable: true,
		Env: func(w busw) []EnvEvent[busw] {
			if w.Asks == 2 {
				return nil
			}
			w.Asks++
			return []EnvEvent[busw]{{Msg: Msg{Type: "ask", ID: "ask:" + string(rune('0'+w.Asks))}, World: w}}
		},
		Settled: []macchina.Invariant[busw]{{Name: "nothing wanted", Check: func(w busw) error {
			if w.Want {
				return errors.New("wanted, and no work on the bus")
			}
			return nil
		}}}}
	if _, b := brokenOf(t, sys); len(b) > 0 {
		t.Fatalf("with every duplicate delivered: %q", b)
	}
	sys.Drops = true
	if _, b := brokenOf(t, sys); !slices.Contains(b, "settled: nothing wanted") {
		t.Fatalf("with duplicates dropped: %q", b)
	}
	if _, _, err := CheckStage(Whole{Workers: 1}, Stage[busw]{Sys: &sys}); err == nil {
		t.Fatal("a stage with Drops was explored: it doesn't see what the others published")
	}
}

// LostAcks: a run counts one; its ack lost, the event runs again and counts two.
func TestLostAcksRunsADoneEventAgain(t *testing.T) {
	counter := busMember("counter", []string{"x"}, func(busrun) []Out { return []Out{Do("count", nil)} },
		func(w busw, _ Out) busw { w.Ran++; return w })
	sys := System[busw]{Name: "lost acks", Members: []Member[busw]{counter}, Initial: []busw{{}}, Reliable: true,
		Env: func(w busw) []EnvEvent[busw] {
			if w.Asks == 1 {
				return nil
			}
			w.Asks++
			return []EnvEvent[busw]{{Msg: Msg{Type: "x", ID: "x"}, World: w}}
		},
		Invariants: []macchina.Invariant[busw]{{Name: "once", Check: func(w busw) error {
			if w.Ran > 1 {
				return errors.New("ran twice")
			}
			return nil
		}}}}
	if _, b := brokenOf(t, sys); len(b) > 0 {
		t.Fatalf("with the end and its ack one step: %q", b)
	}
	sys.LostAcks = 1
	if _, b := brokenOf(t, sys); !slices.Contains(b, "once") {
		t.Fatalf("with an ack lost: %q", b)
	}
}

// Copies: a request comes twice, and its worker announces the next step by a name of its own. Named by the request's id
// alone the second announcement is the first one's duplicate and may be dropped, the work left for good; named by the
// message it is another one, and nothing is lost.
func TestCopiesNamesEachMessage(t *testing.T) {
	for _, named := range []bool{false, true} {
		first := busMember("first", []string{"ask"}, func(s busrun) []Out {
			return []Out{Do("want", nil), Publish("work", s.ID, nil)}
		}, func(w busw, _ Out) busw { w.Want = true; return w })
		first.start = func(start func(busw, Msg) any) func(busw, Msg) any {
			return func(w busw, m Msg) any {
				m.ID = fmt.Sprintf("next:%s:%d", m.ID, m.Copy)
				return start(w, m)
			}
		}(first.start)
		worker := busMember("worker", []string{"work"}, func(busrun) []Out { return []Out{Do("done", nil)} },
			func(w busw, _ Out) busw { w.Want = false; return w })
		sys := System[busw]{Name: "copies", Members: []Member[busw]{first, worker}, Initial: []busw{{}}, Crashes: -1,
			Reliable: true, Drops: true,
			Env: func(w busw) []EnvEvent[busw] {
				if w.Asks == 2 {
					return nil
				}
				w.Asks++
				return []EnvEvent[busw]{{Msg: Msg{Type: "ask", ID: "ask"}, World: w}}
			},
			Settled: []macchina.Invariant[busw]{{Name: "nothing wanted is left", Check: func(w busw) error {
				if w.Want {
					return errors.New("left")
				}
				return nil
			}}}}
		if named {
			sys.Copies = []string{"ask"}
		}
		states, broken := brokenOf(t, sys)
		if (len(broken) == 0) != named {
			t.Errorf("named by the message %v: %d states, broken %q", named, states, broken)
		}
	}
}

// OnePlace: a worker asked twice may stop between the two. Where any event of its queue may come next, the second request
// overtakes the first, given back by the crash; with one place it never does.
func TestOnePlaceKeepsTheOrderOfWhatIsGivenBack(t *testing.T) {
	for _, one := range []bool{false, true} {
		w := busMember("worker", []string{"work"}, func(s busrun) []Out { return []Out{Do("begin "+s.ID, nil), Do("done "+s.ID, nil)} },
			func(w busw, o Out) busw {
				switch {
				case o.Name == "begin a":
					w.Want = true // a is begun, not done
				case o.Name == "done a":
					w.Want = false
				case w.Want:
					w.Ran = 9 // b in the middle of a
				}
				return w
			})
		w.start = func(start func(busw, Msg) any) func(busw, Msg) any { // it reads nothing of the world
			return func(_ busw, m Msg) any { return start(busw{}, m) }
		}(w.start)
		sys := System[busw]{Name: "one place", Members: []Member[busw]{w}, Initial: []busw{{}}, Reliable: true, MaxDeliver: 3,
			Env: func(w busw) []EnvEvent[busw] {
				if w.Asks == 2 {
					return nil
				}
				w.Asks++
				return []EnvEvent[busw]{{Msg: Msg{Type: "work", ID: string(rune('a' + w.Asks - 1))}, World: w}}
			},
			Invariants: []macchina.Invariant[busw]{{Name: "never in the middle", Check: func(w busw) error {
				if w.Ran == 9 {
					return errors.New("b ran in the middle of a")
				}
				return nil
			}}}}
		if one {
			sys.OnePlace = []string{"worker"}
		}
		states, broken := brokenOf(t, sys)
		if (len(broken) == 0) != one {
			t.Errorf("one place %v: %d states, broken %q", one, states, broken)
		}
	}
}

// Two copies in one queue at once are two events, though their type, id and data are the same.
func TestCopiesInOneQueueStayApart(t *testing.T) {
	w := busMember("worker", []string{"ask"}, func(busrun) []Out { return []Out{Do("ran", nil)} },
		func(w busw, _ Out) busw { w.Ran++; return w })
	w.start = func(start func(busw, Msg) any) func(busw, Msg) any {
		return func(w busw, m Msg) any {
			if m.Copy == 1 && w.Ran == 0 { // the second came first
				w.Want = true
			}
			return start(w, m)
		}
	}(w.start)
	sys := System[busw]{Name: "apart", Members: []Member[busw]{w}, Initial: []busw{{}}, Crashes: -1, Reliable: true,
		Copies: []string{"ask"}, Env: func(w busw) []EnvEvent[busw] {
			if w.Asks == 2 {
				return nil
			}
			w.Asks++
			return []EnvEvent[busw]{{Msg: Msg{Type: "ask", ID: "ask"}, World: w}}
		}}
	apart, _ := brokenOf(t, sys)
	sys.Copies = nil
	if one, _ := brokenOf(t, sys); one >= apart {
		t.Errorf("%d states with the copies apart, %d without: the two are one in the queue", apart, one)
	}
}
