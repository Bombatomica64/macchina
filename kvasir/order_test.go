package kvasir

import (
	"slices"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// Two things one step does at once, done in another order: where the world, or what a stage tells the next, depends on
// it, the composition by stages can take an order the whole never has, or miss the one it has.

type orderWorld struct {
	Go    bool
	Heard []string
}

// orderRuns is a member that takes typ and waits on one command: a crash finds it running.
func orderRuns(name, typ string) Member[orderWorld] {
	c := &Consumer[struct{}]{Name: name, Takes: []string{typ},
		Machine: macchina.StepFunc[struct{}, In, Out](func(s struct{}, in In) (struct{}, []Out) {
			if in.Name == Deliver {
				return s, []Out{Do("do", nil)}
			}
			return s, nil
		}), Initial: []struct{}{{}}}
	return Join(c, func(_ orderWorld, m Msg) (struct{}, In) { return struct{}{}, Delivery(m.Type, nil) },
		func(w orderWorld, _ struct{}, _ Out) []Outcome[orderWorld] {
			return []Outcome[orderWorld]{{Fact: Fact("ok", nil), World: w}}
		})
}

func TestEveryOrderOfAStepsEvents(t *testing.T) {
	outside := func(w orderWorld) []EnvEvent[orderWorld] {
		if !w.Go {
			return nil
		}
		w.Go = false
		return []EnvEvent[orderWorld]{{World: w, Msg: Msg{Type: "a", ID: "a"}, More: []Msg{{Type: "b", ID: "b"}}, Input: true}}
	}
	last := func(w orderWorld, m Msg) orderWorld { // the last one heard
		w.Heard = []string{m.ID}
		return w
	}
	all := func(w orderWorld, m Msg) orderWorld { // a set
		w.Heard = append(slices.Clone(w.Heard), m.ID)
		slices.Sort(w.Heard)
		return w
	}
	dead := func(of func(orderWorld, Msg) orderWorld) func(orderWorld, Msg) orderWorld { // the dead events only
		return func(w orderWorld, m Msg) orderWorld {
			if m.Type != DeadType {
				return w
			}
			return of(w, m)
		}
	}
	first := func(before orderWorld, m Msg) (Msg, bool) { // the event that finds nothing heard
		return m, len(before.Heard) == 0
	}
	for _, c := range []struct {
		name    string
		carried func(orderWorld, Msg) orderWorld
		shows   func(orderWorld, Msg) (Msg, bool)
		refused bool
	}{
		{"the events a label carries, the last one heard", last, nil, true},
		{"two runs a crash kills, the last one's dead event", dead(last), nil, true},
		{"each one heard", all, nil, false},
		{"each one heard, the first one told", all, first, true},
	} {
		t.Run(c.name, func(t *testing.T) {
			explore := func(every bool) WholeReport {
				sys := &System[orderWorld]{Name: c.name, Initial: []orderWorld{{Go: true}}, Env: outside, Carried: c.carried,
					Members: []Member[orderWorld]{orderRuns("x", "a"), orderRuns("y", "b")}, MaxDeliver: 1, EveryOrder: every}
				rep, _, _ := CheckStage(Whole{}, Stage[orderWorld]{Sys: sys, Shows: c.shows,
					Obs: func(w orderWorld) orderWorld { return w }})
				return rep
			}
			plain, rep := explore(false), explore(true)
			if len(plain.Broken) > 0 {
				t.Fatalf("without EveryOrder it broke %q: it shows nothing", plain.Broken)
			}
			if c.refused != slices.Contains(rep.Broken, "a step the model can't take") {
				t.Errorf("broke %q", rep.Broken)
			}
			if !c.refused && (rep.States != plain.States || rep.Edges != plain.Edges) {
				t.Errorf("%d states, %d edges; without EveryOrder %d, %d", rep.States, rep.Edges, plain.States, plain.Edges)
			}
		})
	}
}

// With the runs atomic (Fused): the crash comes with an event and kills a run, and the one heard last is what stays. No
// kept state has a run in progress there, so the order must be asked inside the run.
func TestEveryOrderInsideAFusedRun(t *testing.T) {
	outside := func(w orderWorld) []EnvEvent[orderWorld] {
		if !w.Go {
			return nil
		}
		evs := []EnvEvent[orderWorld]{{World: w, Msg: Msg{Type: "a", ID: "a"}, Input: true}}
		if len(w.Heard) > 0 { // a was sent
			w.Go = false
			evs[0] = EnvEvent[orderWorld]{World: w, Crash: true, More: []Msg{{Type: "b", ID: "b"}}, Input: true}
		}
		return evs
	}
	for _, keep := range []bool{false, true} { // every event heard, or the last one only
		sys := &System[orderWorld]{Name: "a crash with an event", Initial: []orderWorld{{Go: true}}, Env: outside, Crashes: -1,
			Members: []Member[orderWorld]{orderRuns("x", "a")}, MaxDeliver: 1, EveryOrder: true, Reliable: true,
			Carried: func(w orderWorld, m Msg) orderWorld {
				if !keep {
					w.Heard = nil
				}
				w.Heard = append(slices.Clone(w.Heard), m.ID)
				slices.Sort(w.Heard)
				return w
			}}
		fused := *sys
		fused.Fused = &Fused[orderWorld]{Same: func(a, b orderWorld) bool { return slices.Equal(a.Heard, b.Heard) },
			With:  func(dst, src orderWorld) orderWorld { dst.Heard = src.Heard; return dst },
			Moves: func(EnvEvent[orderWorld]) bool { return true }}
		for _, s := range []*System[orderWorld]{sys, &fused} {
			_, _, err := CheckStage(Whole{Workers: 1}, Stage[orderWorld]{Sys: s})
			if refused := err != nil && strings.Contains(err.Error(), "by their order"); refused == keep {
				t.Errorf("atomic runs %v, every event kept %v: %v", s.Fused != nil, keep, err)
			}
		}
	}
}
