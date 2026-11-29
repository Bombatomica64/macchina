package kvasir

// Audit (PR #41): counterexamples and stronger generators for SettlePipeline.

import (
	"slices"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

func auditRelay(name string, takes []string, pub, id string) Member[fw] {
	c := &Consumer[struct{}]{Name: name, Takes: takes,
		Machine: macchina.StepFunc[struct{}, In, Out](func(s struct{}, in In) (struct{}, []Out) {
			if in.Name == Deliver {
				return s, []Out{Publish(pub, id, nil)}
			}
			return s, nil
		}),
		Initial: []struct{}{{}}}
	return Join(c, func(_ fw, m Msg) (struct{}, In) { return struct{}{}, Delivery(m.Type, nil) },
		func(w fw, _ struct{}, _ Out) []Outcome[fw] { return nil })
}

// Feedback through an event the stage before also publishes: the later stage publishes exactly the outside's
// "tick" (same type, id, data), which the first stage takes. The ignoring pass checks a stage only against the events
// the others publish "and it never does"; the first stage publishes tick itself (its outside's publish is recorded in
// Interface.Published), so the feedback event is never checked. Each stage alone settles; the whole loops for ever
// (tick -> first -> item -> second -> tick -> ...).
func auditSameEventFeedback() (Pipeline[fw], *System[fw]) {
	ticks := func(w fw) []EnvEvent[fw] {
		if w.Ticks == 0 {
			return nil
		}
		w.Ticks--
		return []EnvEvent[fw]{{Msg: Msg{Type: "tick", ID: "tick"}, World: w}}
	}
	first := func() Member[fw] { return auditRelay("first", []string{"tick"}, "item", "item") }
	second := func() Member[fw] { return auditRelay("second", []string{"item"}, "tick", "tick") }
	whole := &System[fw]{Name: "whole", Members: []Member[fw]{first(), second()}, Initial: []fw{{Ticks: 1}},
		Env: ticks, Reliable: true, Crashes: 0}
	p := Pipeline[fw]{Whole: Whole{Workers: 1}, Stages: []PipelineStage[fw]{
		{Name: "first", Build: func([][]*Interface[fw]) Stage[fw] {
			return Stage[fw]{Sys: &System[fw]{Name: "first", Members: []Member[fw]{first()}, Initial: []fw{{Ticks: 1}},
				Env: ticks, Reliable: true, Crashes: 0},
				Shows: func(_ fw, m Msg) (Msg, bool) { return m, m.Type == "item" }, Obs: func(fw) fw { return fw{} }}
		}},
		{Name: "second", Build: func(ups [][]*Interface[fw]) Stage[fw] {
			up := ups[0][0]
			return Stage[fw]{Sys: &System[fw]{Name: "second", Members: []Member[fw]{second()},
				Initial: []fw{{Up: up.Start}}, Reliable: true, Crashes: -1,
				Env: interfaceEnv(up, func(w fw) int { return w.Up }, func(w fw, to int) fw { w.Up = to; return w })}}
		}},
	}}
	return p, whole
}

func TestAuditStagesFeedbackThroughAnEventBothPublish(t *testing.T) {
	p, whole := auditSameEventFeedback()
	for _, fair := range []Fairness{Adversarial, BusFair, StrongFair} {
		q := SettleQuestion{Fair: fair}
		pa, err := SettlePipeline(p, q)
		if err != nil {
			t.Fatal(err)
		}
		wa, err := Settle(Game[fw]{Sys: whole}, q)
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("%s: pipeline %v %q; whole wins %v", fair, pa.Verdict, pa.Why, wa.Wins)
		if pa.Verdict == Won && !wa.Wins {
			t.Errorf("BUG %s: the stages say Won, the whole is lost (counter: %v)", fair, wa.Counter)
		}
		if !slices.ContainsFunc(pa.Why, func(s string) bool { return strings.Contains(s, "ignores") }) && !wa.Wins {
			t.Logf("%s: no ignoring failure reported", fair)
		}
	}
}

// A consumer in two stages is refused (its deliveries serve both): the pipeline answers Unknown, naming it.
func TestAuditStagesRefuseAConsumerInTwoStages(t *testing.T) {
	p, _ := feedback()
	second := p.Stages[1].Build
	p.Stages[1].Build = func(ups [][]*Interface[fw]) Stage[fw] {
		st := second(ups)
		st.Sys.Members = []Member[fw]{auditRelay("first", []string{"item"}, "none", "none")}
		return st
	}
	pa, err := SettlePipeline(p, SettleQuestion{Fair: StrongFair})
	if err != nil {
		t.Fatal(err)
	}
	if pa.Verdict != Unknown || !slices.ContainsFunc(pa.Why, func(s string) bool { return strings.Contains(s, `share the consumer or queue "first"`) }) {
		t.Fatalf("a consumer in two stages: %v %q", pa.Verdict, pa.Why)
	}
}

// The fix for the case above: an event a later stage produces is checked against the earlier stage even when the
// earlier stage publishes the same event itself (here its outside's tick), so the pipeline answers Unknown, naming the
// ignoring failure. Planting the rule as it was (every event a stage publishes itself exempt) answers Won again.
func TestStagesCheckAnEventBothStagesProduce(t *testing.T) {
	p, _ := auditSameEventFeedback()
	for _, fair := range []Fairness{Adversarial, BusFair, StrongFair} {
		pa, err := SettlePipeline(p, SettleQuestion{Fair: fair})
		if err != nil {
			t.Fatal(err)
		}
		if pa.Verdict == Won || !slices.ContainsFunc(pa.Why, func(s string) bool { return strings.Contains(s, "ignores") }) {
			t.Errorf("%s: %v %q", fair, pa.Verdict, pa.Why)
		}
	}
	defer func(old string) { planted = old }(planted)
	planted = plantedOwnEventsExempt
	if pa, err := SettlePipeline(p, SettleQuestion{Fair: BusFair}); err != nil || pa.Verdict != Won {
		t.Errorf("planted %q: %v %v %q (the test no longer sees the old rule)", planted, err, pa.Verdict, pa.Why)
	}
}

// A stage whose exploration stops short (MaxStates) proves nothing: Unknown, saying so (the audit's mutant S8, the
// completeness check dropped, survived every test before this one).
func TestStagesAnIncompleteExplorationIsUnknown(t *testing.T) {
	p, _ := auditSameEventFeedback()
	p.Whole.MaxStates = 2
	pa, err := SettlePipeline(p, SettleQuestion{Fair: StrongFair})
	if err != nil {
		t.Fatal(err)
	}
	if pa.Verdict == Won || !slices.ContainsFunc(pa.Why, func(s string) bool { return strings.Contains(s, "not complete") }) {
		t.Fatalf("%v %q", pa.Verdict, pa.Why)
	}
}
