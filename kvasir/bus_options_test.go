package kvasir

import (
	"errors"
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
	W busw   `json:"w"`
	T string `json:"t"`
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
	return Join(c, func(w busw, m Msg) (busrun, In) { return busrun{W: w, T: m.Type}, Delivery(m.Type, nil) },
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
