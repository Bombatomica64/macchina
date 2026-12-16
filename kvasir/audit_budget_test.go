package kvasir

import (
	"errors"
	"slices"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// The failures (Faults) are one budget for the whole, and each stage has a copy of it: a stage that comes to rest only
// by a failure must not count on it.

type gapWorld struct {
	Go [2]bool // the outside's one event of each stage, still to come
	Up int
}

// gapPoller runs "poll" until its answer says the thing it polls is gone, an answer that is the outside failing (Fault):
// with the failures bounded and spent, it polls for ever.
func gapPoller() Member[gapWorld] {
	c := &Consumer[struct{}]{Name: "poller", Takes: []string{"a"},
		Machine: macchina.StepFunc[struct{}, In, Out](func(s struct{}, in In) (struct{}, []Out) {
			if in.Name == Deliver || in.Name == "again" {
				return s, []Out{Do("poll", nil)}
			}
			return s, nil
		}), Initial: []struct{}{{}}}
	return Join(c, func(_ gapWorld, m Msg) (struct{}, In) { return struct{}{}, Delivery(m.Type, nil) },
		func(w gapWorld, _ struct{}, _ Out) []Outcome[gapWorld] {
			return []Outcome[gapWorld]{{Fact: Fact("again", nil), World: w}, {Fact: Fact("gone", nil), World: w}}
		})
}

func gapOnce() Member[gapWorld] {
	c := &Consumer[struct{}]{Name: "once", Takes: []string{"b"},
		Machine: macchina.StepFunc[struct{}, In, Out](func(s struct{}, in In) (struct{}, []Out) {
			if in.Name == Deliver {
				return s, []Out{Do("do", nil)}
			}
			return s, nil
		}), Initial: []struct{}{{}}}
	return Join(c, func(_ gapWorld, m Msg) (struct{}, In) { return struct{}{}, Delivery(m.Type, nil) },
		func(w gapWorld, _ struct{}, _ Out) []Outcome[gapWorld] {
			return []Outcome[gapWorld]{{Fact: Fact("ok", nil), World: w}, {Fact: Fact("gone", nil), World: w}}
		})
}

// The whole, one failure spent by one member, polls for ever. Alone, the poller's stage could still fail: the stages
// said it comes to rest (planting the rule as it was says so again).
func TestStagesComeToRestWithoutTheSharedFailure(t *testing.T) {
	outside := func(k int, typ string) func(gapWorld) []EnvEvent[gapWorld] {
		return func(w gapWorld) []EnvEvent[gapWorld] {
			if !w.Go[k] {
				return nil
			}
			w.Go[k] = false
			return []EnvEvent[gapWorld]{{Msg: Msg{Type: typ, ID: typ}, World: w}}
		}
	}
	sys := func(name string, ms ...Member[gapWorld]) *System[gapWorld] {
		return &System[gapWorld]{Name: name, Members: ms, Initial: []gapWorld{{Go: [2]bool{true, true}}}, Crashes: -1,
			Faults: 1, BoundFaults: true, Fault: func(f In) bool { return f.Name == "gone" }}
	}
	whole := sys("whole", gapPoller(), gapOnce())
	whole.Env = func(w gapWorld) []EnvEvent[gapWorld] { return append(outside(0, "a")(w), outside(1, "b")(w)...) }
	wrep, _ := CheckWhole(Whole{Workers: 1}, whole)
	if !wrep.Complete || !slices.Equal(wrep.Broken, []string{"comes to rest"}) {
		t.Fatalf("the whole: complete %v, broken %q", wrep.Complete, wrep.Broken)
	}
	stages := func(confirm bool) []string {
		check := func(s Stage[gapWorld]) (WholeReport, *Interface[gapWorld]) {
			if confirm { // the second checker says the same
				if _, _, _, err := ConfirmStageTo(Naive{Raw: true}, Whole{Workers: 1}, s); errors.Is(err, ErrDisagree) {
					t.Error(err)
				}
			}
			rep, iface, _ := CheckStage(Whole{Workers: 1}, s)
			if !rep.Complete {
				t.Fatal("a stage is not complete")
			}
			return rep, iface
		}
		a := sys("a", gapPoller())
		a.Env = outside(0, "a")
		arep, iface := check(Stage[gapWorld]{Sys: a, Shows: func(_ gapWorld, m Msg) (Msg, bool) { return m, false },
			Obs: func(gapWorld) gapWorld { return gapWorld{} }})
		b := sys("b", gapOnce())
		b.Initial[0].Up = iface.Start
		up := interfaceEnv(iface, func(w gapWorld) int { return w.Up }, func(w gapWorld, to int) gapWorld { w.Up = to; return w })
		b.Env = func(w gapWorld) []EnvEvent[gapWorld] { return append(outside(1, "b")(w), up(w)...) }
		brep, _ := check(Stage[gapWorld]{Sys: b})
		return append(arep.Broken, brep.Broken...)
	}
	if got := stages(true); !slices.Equal(got, []string{"comes to rest"}) {
		t.Errorf("the whole never comes to rest, the stages break %q", got)
	}
	defer func(old string) { planted = old }(planted)
	planted = plantedOwnBudget
	if got := stages(false); len(got) != 0 {
		t.Errorf("planted %q: the stages break %q (the test no longer sees the old rule)", planted, got)
	}
}
