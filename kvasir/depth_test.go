package kvasir_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina/kvasir"
)

// countdown is a System with no member whose outside counts down from n, one state a step: a path n steps deep.
func countdown(n int) *kvasir.System[int] {
	return &kvasir.System[int]{Name: "countdown", Initial: []int{n}, Reliable: true,
		Env: func(w int) []kvasir.EnvEvent[int] {
			if w == 0 {
				return nil
			}
			return []kvasir.EnvEvent[int]{{Msg: kvasir.Msg{Type: "tick", ID: fmt.Sprint(w)}, World: w - 1}}
		}}
}

// A path deeper than 65,535 steps is counted as it is: the depth kept per state was 16 bits, so the report's MaxDepth
// stopped at 65,536 (and the shallowest stuck state was chosen by wrapped depths).
func TestCheckWholeCountsADepthPast16Bits(t *testing.T) {
	const n = 70_000
	rep, err := kvasir.CheckWhole(kvasir.Whole{Workers: 1}, countdown(n))
	if err != nil {
		t.Fatal(err)
	}
	if !rep.Complete || rep.States != n+1 || rep.MaxDepth != n {
		t.Fatalf("complete %v, %d states, depth %d; want %d states, depth %d", rep.Complete, rep.States, rep.MaxDepth, n+1, n)
	}
}

// More initial worlds than a state's 16-bit root can name are an error, not a trace from the wrong world.
func TestCheckWholeRefusesMoreInitialWorldsThanItCanName(t *testing.T) {
	sys := countdown(0)
	sys.Initial = make([]int, 1<<16+1)
	for i := range sys.Initial {
		sys.Initial[i] = i
	}
	if _, err := kvasir.CheckWhole(kvasir.Whole{Workers: 1}, sys); err == nil || !strings.Contains(err.Error(), "initial worlds") {
		t.Fatalf("got %v", err)
	}
	sys.Initial = sys.Initial[:1<<16]
	if _, err := kvasir.CheckWhole(kvasir.Whole{Workers: 1}, sys); err != nil {
		t.Fatal(err)
	}
}

// A stage's Interface is numbered the same on every run: its labels and observations in the order of their encodings,
// each state's steps taken in that order. Before, a map's order numbered the subset construction's states and the
// workers' order the labels, so two runs of one exploration gave differently numbered automata.
func TestAStagesInterfaceIsNumberedTheSameEveryRun(t *testing.T) {
	first := &kvasir.System[world]{Name: "planner", Members: []kvasir.Member[world]{plannerMember(false)},
		Initial: []world{{Ticks: 3}}, Env: ticks, Reliable: true, IdleCrash: true}
	var want string
	for i := range 40 {
		_, up, err := kvasir.CheckStage(kvasir.Whole{Workers: 4}, kvasir.Stage[world]{Sys: first,
			Shows: func(_ world, m kvasir.Msg) (kvasir.Msg, bool) { return m, m.Type == "item" },
			Obs:   func(w world) world { return world{Planned: w.Planned} }})
		if err != nil {
			t.Fatal(err)
		}
		got := fmt.Sprintf("%d %v %v %v %v", up.Start, up.Next, up.End, up.Labels, up.Obs)
		if i == 0 {
			want = got
			if len(up.Labels) < 3 {
				t.Fatalf("an interface with %d labels shows nothing about ordering", len(up.Labels))
			}
			continue
		}
		if got != want {
			t.Fatalf("run %d:\n%s\nrun 0:\n%s", i, got, want)
		}
	}
}
