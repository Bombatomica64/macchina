package kvasir

// An ignored event is checked step by step: the smallest systems where a check of the last world alone passes the
// stage and the whole is broken. Each is a hypothesis of the ignoring rule's proof, left out.

import (
	"errors"
	"slices"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// gapw is the world of every counterexample here.
type gapw struct {
	Sent  bool `json:"sent,omitempty"`
	A     bool `json:"a,omitempty"`
	B     bool `json:"b,omitempty"`
	Bad   bool `json:"bad,omitempty"`
	Page  bool `json:"page,omitempty"`
	Crash bool `json:"crash,omitempty"`
}

// gstep is one member's reducer: the world as the run loaded it, and its next command by step.
type gaps struct {
	W  gapw   `json:"w"`
	T  string `json:"t"`
	ID string `json:"id"`
}

func gmember(name string, takes []string, onDeliver func(s gaps) []Out, after func(s gaps, in In) []Out,
	effect func(w gapw, s gaps, o Out) gapw, end func(w gapw, s gaps, e Ended) gapw) Member[gapw] {
	c := &Consumer[gaps]{Name: name, Takes: takes, Initial: []gaps{{}},
		Machine: macchina.StepFunc[gaps, In, Out](func(s gaps, in In) (gaps, []Out) {
			if in.Name == Deliver {
				return s, onDeliver(s)
			}
			if after == nil {
				return s, nil
			}
			return s, after(s, in)
		})}
	load := func(w gapw, m Msg) (gaps, In) { return gaps{W: w, T: m.Type, ID: m.ID}, Delivery(m.Type, nil) }
	eff := func(w gapw, s gaps, o Out) []Outcome[gapw] {
		return []Outcome[gapw]{{Fact: Fact("ok:"+o.Name, nil), World: effect(w, s, o)}}
	}
	if end != nil {
		return JoinEnd(c, load, eff, end)
	}
	return Join(c, load, eff)
}

func notBad(w gapw) error {
	if w.Bad {
		return errors.New("bad")
	}
	return nil
}

var invBad = []macchina.Invariant[gapw]{{Name: "never bad", Check: notBad}}

// stageAndWhole runs the stage alone (with later ignored) and the whole, where later is published by a later stage
// at any moment (here: the outside, once, for the outside is what a later stage is to this one).
func stageAndWhole(t *testing.T, sys System[gapw], later []Msg, harmless func(b, a gapw) bool) (stage, whole []string) {
	t.Helper()
	alone := sys
	rep, _, _ := CheckStage(Whole{Workers: 1}, Stage[gapw]{Sys: &alone, Ignores: later, Harmless: harmless})
	second := sys // the second checker agrees
	_, _, nrep, _ := ConfirmStageTo(Naive{}, Whole{Workers: 1}, Stage[gapw]{Sys: &second, Ignores: later, Harmless: harmless})
	if (len(nrep.Broken) == 0) != (len(rep.Broken) == 0) {
		t.Errorf("the checker breaks %q, the second %q", rep.Broken, nrep.Broken)
	}
	all := sys
	env := sys.Env
	all.Env = func(w gapw) []EnvEvent[gapw] {
		var evs []EnvEvent[gapw]
		if env != nil {
			evs = env(w)
		}
		if !w.Sent {
			n := w
			n.Sent = true
			evs = append(evs, EnvEvent[gapw]{Msg: later[0], World: n, More: later[1:]})
		}
		return evs
	}
	wrep, _ := CheckWhole(Whole{Workers: 1}, &all)
	if !rep.Complete || !wrep.Complete {
		t.Fatal("not complete")
	}
	return rep.Broken, wrep.Broken
}

// refused: the whole is broken, and so the stage must not pass.
func refused(t *testing.T, stage, whole []string) {
	t.Helper()
	if len(whole) == 0 {
		t.Fatal("the whole isn't broken: the test shows nothing")
	}
	if len(stage) == 0 {
		t.Errorf("the stage passes, the whole breaks %q", whole)
	}
}

// A second pod on the queue (Shares) whose run of the event is not the owner's.
func TestIgnoresEveryPodOfTheQueue(t *testing.T) {
	nop := func(gaps) []Out { return nil }
	a := gmember("a", []string{"x"}, nop, nil, nil, nil)
	b := Shares(gmember("bcode", []string{"x"}, func(gaps) []Out { return []Out{Do("break", nil)} }, nil,
		func(w gapw, _ gaps, _ Out) gapw { w.Bad = true; return w }, nil), "b", "a")
	s, w := stageAndWhole(t, System[gapw]{Name: "shared", Members: []Member[gapw]{a, b}, Initial: []gapw{{}}, Crashes: -1,
		Invariants: invBad}, []Msg{{Type: "x", ID: "x"}}, nil)
	refused(t, s, w)
}

// Carried changes the world, the member's own end puts it back: only the last world is compared.
func TestIgnoresWhatCarriedDid(t *testing.T) {
	a := gmember("a", []string{"x"}, func(gaps) []Out { return nil }, nil, nil,
		func(w gapw, _ gaps, _ Ended) gapw { w.Bad = false; return w })
	s, w := stageAndWhole(t, System[gapw]{Name: "carried undone", Members: []Member[gapw]{a}, Initial: []gapw{{}}, Crashes: -1,
		Invariants: invBad, Carried: func(w gapw, m Msg) gapw { w.Bad = true; return w }}, []Msg{{Type: "x", ID: "x"}}, nil)
	refused(t, s, w)
}

// Two members take the event, one changes the world and the other puts it back; the order is the bus's.
func TestIgnoresEachTakerOnItsOwn(t *testing.T) {
	a := gmember("a", []string{"x"}, func(gaps) []Out { return nil }, nil, nil, func(w gapw, _ gaps, _ Ended) gapw { w.Bad = true; return w })
	b := gmember("b", []string{"x"}, func(gaps) []Out { return nil }, nil, nil, func(w gapw, _ gaps, _ Ended) gapw { w.Bad = false; return w })
	s, w := stageAndWhole(t, System[gapw]{Name: "two takers", Members: []Member[gapw]{a, b}, Initial: []gapw{{}}, Crashes: -1,
		Invariants: invBad}, []Msg{{Type: "x", ID: "x"}}, nil)
	refused(t, s, w)
}

// A harmless event's run, failed once and cut by the crash: it is dead at its second delivery, and the dead event reaches
// a consumer this stage says never hears it.
func TestIgnoresWhatKillsAHarmlessEvent(t *testing.T) {
	page := gmember("page", []string{"x"}, func(gaps) []Out { return []Out{Do("write", nil)} }, nil,
		func(w gapw, _ gaps, _ Out) gapw { w.Page = true; return w }, nil)
	write := page.effect
	page.effect = func(w gapw, s any, o Out) []Outcome[gapw] { // or it fails
		return append(write(w, s, o), Outcome[gapw]{Fact: In{Name: Error, Data: errors.New("down")}, World: w})
	}
	dead := gmember("dead", []string{DeadType}, func(gaps) []Out { return []Out{Do("note", nil)} }, nil,
		func(w gapw, _ gaps, _ Out) gapw { w.Bad = true; return w }, nil)
	sys := System[gapw]{Name: "a harmless event dead", Members: []Member[gapw]{page, dead}, Initial: []gapw{{}},
		Invariants: invBad, BoundFaults: true, IdleCrash: true}
	harmless := func(_, after gapw) bool { return !after.Bad }
	s, w := stageAndWhole(t, sys, []Msg{{Type: "x", ID: "x"}}, harmless)
	refused(t, s, w)
	defer func(old string) { planted = old }(planted)
	planted = plantedNoCrashIgnored
	alone := sys
	if rep, _, _ := CheckStage(Whole{Workers: 1}, Stage[gapw]{Sys: &alone, Ignores: []Msg{{Type: "x", ID: "x"}}, Harmless: harmless}); len(rep.Broken) > 0 {
		t.Errorf("planted %q: the stage breaks %q (the test no longer sees the old rule)", planted, rep.Broken)
	}
	planted = ""
	sys.Reliable = true // with nothing failing, the crash alone kills nothing
	if s, w = stageAndWhole(t, sys, []Msg{{Type: "x", ID: "x"}}, harmless); len(s)+len(w) > 0 {
		t.Errorf("reliable: the stage breaks %q, the whole %q", s, w)
	}
}

// A run of the stage's own, killed by a crash that came with the stage before's label: its dead event is this stage's, not
// the stage before's. Another stage must hear it or ignore it (Produced), and an audience told only what is the stage's
// Own is told.
func TestTheDeadOfAnotherStagesCrashAreTheStagesOwn(t *testing.T) {
	sys := System[gapw]{Name: "killed by the label", Initial: []gapw{{}}, Reliable: true, MaxDeliver: 1, Crashes: -1,
		Members: []Member[gapw]{gmember("a", []string{"x"}, func(gaps) []Out { return []Out{Do("work", nil)} }, nil,
			func(w gapw, _ gaps, _ Out) gapw { return w }, nil)},
		Env: func(w gapw) []EnvEvent[gapw] {
			var evs []EnvEvent[gapw]
			if n := w; !w.Sent {
				n.Sent = true
				evs = append(evs, EnvEvent[gapw]{Msg: Msg{Type: "x", ID: "x"}, World: n})
			}
			if n := w; !w.Crash {
				n.Crash = true
				evs = append(evs, EnvEvent[gapw]{Crash: true, Input: true, World: n})
			}
			return evs
		}}
	all := func(_ gapw, m Msg) (Msg, bool) { return m, m.Type == DeadType }
	st := Stage[gapw]{Sys: &sys, To: []Audience[gapw]{{Shows: all, Own: true}}, Obs: func(gapw) gapw { return gapw{} }}
	dead := func(ms []Msg) bool { return slices.ContainsFunc(ms, func(m Msg) bool { return m.Type == DeadType }) }
	find := func(ifs []*Interface[gapw]) (produced, told bool) {
		return dead(ifs[0].Produced), slices.ContainsFunc(ifs[0].Labels, func(l Label) bool { return dead(l.Msgs) })
	}
	_, ifs, _, err := ConfirmStageTo(Naive{}, Whole{Workers: 1}, st) // the second checker's interface is the same
	if err != nil {
		t.Fatal(err)
	}
	if produced, told := find(ifs); !produced || !told {
		t.Errorf("its dead event: the stage's own %v, its audience told %v", produced, told)
	}
	defer func(old string) { planted = old }(planted)
	planted = plantedDeadIsInput
	_, ifs, _ = CheckStageTo(Whole{Workers: 1}, st)
	if produced, told := find(ifs); produced || told {
		t.Errorf("planted %q: the stage's own %v, told %v (the test no longer sees the old rule)", planted, produced, told)
	}
}
