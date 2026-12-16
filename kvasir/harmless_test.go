package kvasir

import (
	"errors"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// Harmless is a simulation checked on every state (harmless.go): the smallest systems where the change looks harmless by
// its end alone and the whole is broken, and one where it is.

// Harmless accepts a change another member reads: the states after it are never explored.
func TestHarmlessChangeIsRead(t *testing.T) {
	page := gmember("page", []string{"x"}, func(gaps) []Out { return []Out{Do("write", nil)} }, nil,
		func(w gapw, _ gaps, _ Out) gapw { w.Page = true; return w }, nil)
	reader := gmember("reader", []string{"own"}, func(s gaps) []Out {
		if s.W.Page {
			return []Out{Do("break", nil)}
		}
		return nil
	}, nil, func(w gapw, _ gaps, _ Out) gapw { w.Bad = true; return w }, nil)
	s, w := stageAndWhole(t, System[gapw]{Name: "harmless read", Members: []Member[gapw]{page, reader}, Initial: []gapw{{}},
		Crashes: -1, Invariants: invBad, Env: func(w gapw) []EnvEvent[gapw] {
			if w.A {
				return nil
			}
			w.A = true
			return []EnvEvent[gapw]{{Msg: Msg{Type: "own", ID: "own"}, World: w}}
		}}, []Msg{{Type: "x", ID: "x"}}, func(b, a gapw) bool { b.Page = a.Page; return a == b })
	refused(t, s, w)
}

// A harmless run's worlds between its commands are not checked (nor compared).
func TestHarmlessMiddle(t *testing.T) {
	m := gmember("m", []string{"x"}, func(gaps) []Out { return []Out{Do("bad", nil), Do("good", nil)} }, nil,
		func(w gapw, _ gaps, o Out) gapw { w.Bad = o.Name == "bad"; w.Page = true; return w }, nil)
	s, w := stageAndWhole(t, System[gapw]{Name: "harmless middle", Members: []Member[gapw]{m}, Initial: []gapw{{}},
		Crashes: -1, Invariants: invBad}, []Msg{{Type: "x", ID: "x"}},
		func(b, a gapw) bool { b.Page = a.Page; return a == b })
	refused(t, s, w)
}

// A crash in the middle of a harmless run: its end (Crashed) and its dead event are not checked.
func TestHarmlessCrash(t *testing.T) {
	m := gmember("m", []string{"x"}, func(gaps) []Out { return []Out{Do("write", nil)} }, nil,
		func(w gapw, _ gaps, o Out) gapw { w.Page = true; return w }, func(w gapw, _ gaps, e Ended) gapw {
			w.Bad = w.Bad || e.Crashed
			return w
		})
	h := func(b, a gapw) bool { b.Page = a.Page; return a == b }
	s, w := stageAndWhole(t, System[gapw]{Name: "harmless crash", Members: []Member[gapw]{m}, Initial: []gapw{{}}, IdleCrash: true,
		Invariants: invBad}, []Msg{{Type: "x", ID: "x"}}, h)
	refused(t, s, w)
	// one failure and the crash: MaxDeliver 2 is reached, a dead event nobody checked
	m2 := gmember("m", []string{"x"}, func(gaps) []Out { return []Out{Do("write", nil)} }, nil,
		func(w gapw, _ gaps, o Out) gapw { w.Page = true; return w }, nil)
	eff := m2.effect
	m2.effect = func(w gapw, r any, o Out) []Outcome[gapw] {
		return append(eff(w, r, o), Outcome[gapw]{Fact: Fact(Error, nil), World: w})
	}
	heim := gmember("alarm", []string{DeadType}, func(gaps) []Out { return []Out{Do("ring", nil)} }, nil,
		func(w gapw, _ gaps, o Out) gapw { w.Bad = true; return w }, nil)
	s, w = stageAndWhole(t, System[gapw]{Name: "harmless dead", Members: []Member[gapw]{m2, heim}, Initial: []gapw{{}}, IdleCrash: true,
		BoundFaults: true, Invariants: invBad}, []Msg{{Type: "x", ID: "x"}}, h)
	refused(t, s, w)
}

// A crash cuts every run in one step, one member after the other: an ignored event's may be cut between two of the
// stage's own, in a world the stage is never in (here the page without its end), and what its host does there no state
// shows.
func TestHarmlessCrashBetweenTwo(t *testing.T) {
	two := func(gaps) []Out { return []Out{Do("begin", nil), Do("go on", nil)} }
	first := gmember("1 first", []string{"own"}, two, nil, func(w gapw, _ gaps, _ Out) gapw { return w },
		func(w gapw, _ gaps, e Ended) gapw { w.Page = e.Crashed && w.B; return w })
	page := gmember("2 page", []string{"x"}, func(gaps) []Out { return []Out{Do("write", nil)} }, nil,
		func(w gapw, _ gaps, _ Out) gapw { w.Crash = true; return w },
		func(w gapw, _ gaps, e Ended) gapw { w.Bad = w.Bad || e.Crashed && w.Page; return w })
	last := gmember("3 last", []string{"own"}, two, nil, func(w gapw, _ gaps, _ Out) gapw { w.B = true; return w },
		func(w gapw, _ gaps, _ Ended) gapw { w.B, w.Page = false, false; return w })
	members := []Member[gapw]{first, page, last}
	for i := range members { // they read nothing of the world
		start := members[i].start
		members[i].start = func(_ gapw, m Msg) any { return start(gapw{}, m) }
	}
	s, w := stageAndWhole(t, System[gapw]{Name: "harmless between two", Members: members,
		Initial: []gapw{{}}, IdleCrash: true, Reliable: true, MaxDeliver: 3, Invariants: invBad,
		Env: func(w gapw) []EnvEvent[gapw] {
			if w.A {
				return nil
			}
			w.A = true
			return []EnvEvent[gapw]{{Msg: Msg{Type: "own", ID: "own"}, World: w}}
		}}, []Msg{{Type: "x", ID: "x"}}, func(b, a gapw) bool { b.Crash = a.Crash; return a == b })
	refused(t, s, w)
}

// Two ignored events in a row: the second is checked on the worlds the stage reached, not on the one the first left.
func TestHarmlessChain(t *testing.T) {
	m := gmember("m", []string{"x", "y"}, func(s gaps) []Out {
		if s.T == "x" {
			return []Out{Do("page", nil)}
		}
		if s.W.Page {
			return []Out{Do("bad", nil)}
		}
		return nil
	}, nil, func(w gapw, _ gaps, o Out) gapw {
		if o.Name == "page" {
			w.Page = true
		} else {
			w.Bad = true
		}
		return w
	}, nil)
	s, w := stageAndWhole(t, System[gapw]{Name: "harmless chain", Members: []Member[gapw]{m}, Initial: []gapw{{}},
		Crashes: -1, Invariants: invBad}, []Msg{{Type: "x", ID: "x"}, {Type: "y", ID: "y"}},
		func(b, a gapw) bool { b.Page = a.Page; return a == b })
	refused(t, s, w)
}

// A change that is harmless: a page written again, which one condition wants and nothing else reads. The stage passes,
// and so does the whole; with the condition the other way round (no page), both break.
func TestHarmlessPasses(t *testing.T) {
	page := func() Member[gapw] {
		return gmember("page", []string{"x"}, func(gaps) []Out { return []Out{Do("write", nil)} }, nil,
			func(w gapw, _ gaps, _ Out) gapw { w.Page = true; return w }, nil)
	}
	h := func(b, a gapw) bool { b.Page = a.Page || b.Page; return a == b }
	for _, wrong := range []bool{false, true} {
		sys := System[gapw]{Name: "harmless", Members: []Member[gapw]{page()}, Initial: []gapw{{}}, IdleCrash: true, MaxDeliver: 2,
			Invariants: []macchina.Invariant[gapw]{{Name: "no page yet", Check: func(w gapw) error {
				if wrong && w.Page {
					return errors.New("a page")
				}
				return nil
			}}}}
		// Reliable: no fault, so the crash alone never kills the event
		sys.Reliable = true
		s, w := stageAndWhole(t, sys, []Msg{{Type: "x", ID: "x"}}, h)
		if (len(s) > 0) != wrong || (len(w) > 0) != wrong {
			t.Errorf("wrong %v: the stage breaks %q, the whole %q", wrong, s, w)
		}
	}
}
