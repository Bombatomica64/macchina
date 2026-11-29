package kvasir

// Audit (splp/audit-games): what the arena builder refuses at a choice point (games-kvasir.md section 1).

import (
	"strings"
	"testing"
)

// choiceWith is chooser(1) with the choice's outcomes given by outs and System.Fault by fault.
func choiceWith(outs func(w iw) []Outcome[iw], fault func(In) bool, alts ...string) *System[iw] {
	sys := chooser(1)
	w := Join(consumerOf("w", []string{"job"}, func(_ nothing, in In) []Out {
		if in.Name == Deliver {
			return []Out{Choose("p", nil, alts...)}
		}
		return nil
	}), func(_ iw, m Msg) (nothing, In) { return nothing{}, Delivery(m.Type, nil) },
		func(w iw, _ nothing, o Out) []Outcome[iw] { return outs(w) })
	sys.Members = []Member[iw]{w}
	sys.Fault = fault
	sys.Reliable = false // the outside may fail: a failure outcome is not filtered away
	return sys
}

// CONFIRMED (sound, as documented): the builder refuses a choice with an error outcome, one that changes the world,
// alternatives out of order or missing, an alternative named wait, and an alternative System.Fault calls a failure
// by its name.
func TestAuditChoiceRefusals(t *testing.T) {
	f := func(name string) Outcome[iw] { return Outcome[iw]{Fact: Fact(name, nil), World: iw{Sent: true}} }
	cases := []struct {
		name  string
		sys   *System[iw]
		error string
	}{
		{"an error outcome too", choiceWith(func(w iw) []Outcome[iw] { return []Outcome[iw]{f("good"), f("bad"), f(Error)} }, nil, "good", "bad"), "not its alternative"},
		{"changes the world", choiceWith(func(w iw) []Outcome[iw] {
			n := w
			n.Bad = true
			return []Outcome[iw]{{Fact: Fact("good", nil), World: w}, {Fact: Fact("bad", nil), World: n}}
		}, nil, "good", "bad"), "changes the world"},
		{"out of order", choiceWith(func(w iw) []Outcome[iw] { return []Outcome[iw]{f("bad"), f("good")} }, nil, "good", "bad"), "not its alternative"},
		{"missing", choiceWith(func(w iw) []Outcome[iw] { return []Outcome[iw]{f("good")} }, nil, "good", "bad"), "alternatives explored"},
		{"named wait", choiceWith(func(w iw) []Outcome[iw] { return []Outcome[iw]{f("good"), f(WaitFact)} }, nil, "good", WaitFact), "not a choice"},
		{"a failure by name", choiceWith(func(w iw) []Outcome[iw] { return []Outcome[iw]{f("good"), f("bad")} },
			func(in In) bool { return in.Name == "bad" }, "good", "bad"), "calls a failure"},
	}
	for _, c := range cases {
		_, err := BuildArena(Game[iw]{Sys: c.sys}, false)
		if err == nil || !strings.Contains(err.Error(), c.error) {
			t.Errorf("%s: %v", c.name, err)
		}
	}
}

// FIXED (was CONFIRMED, gap in the refusal): the check that no alternative is a failure asked System.Fault about
// Fact(alt, nil), the name alone, so a Fault that reads the fact's data ("a store's fault a command reports in its
// fact") was not consulted on the data the choice really answers, and outside the liveness exploration such a choice
// was accepted. The builder now asks System.Fault about the fact the choice answers, and refuses a choice answered
// with data at all (a host answers with the alternative alone: Policy.Answer).
func TestAuditChoiceFaultByDataAccepted(t *testing.T) {
	sys := choiceWith(func(w iw) []Outcome[iw] {
		return []Outcome[iw]{{Fact: Fact("good", "store fault"), World: w}, {Fact: Fact("bad", nil), World: w}}
	}, func(in In) bool { return in.Data == "store fault" }, "good", "bad")
	if !sys.fault(Fact("good", "store fault")) {
		t.Fatal("the fixture's fact is no failure")
	}
	for _, live := range []bool{false, true} {
		if _, err := BuildArena(Game[iw]{Sys: sys}, live); err == nil || !strings.Contains(err.Error(), "calls a failure") {
			t.Fatalf("live %v: %v", live, err)
		}
	}
	data := choiceWith(func(w iw) []Outcome[iw] {
		return []Outcome[iw]{{Fact: Fact("good", "detail"), World: w}, {Fact: Fact("bad", nil), World: w}}
	}, nil, "good", "bad")
	if _, err := BuildArena(Game[iw]{Sys: data}, false); err == nil || !strings.Contains(err.Error(), "with data") {
		t.Fatalf("data: %v", err)
	}
}
