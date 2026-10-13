package macchina_test

import (
	"encoding/json"
	"fmt"
	"slices"
	"testing"

	"github.com/Bombatomica64/macchina"
)

func errorf(format string, a ...any) error { return fmt.Errorf(format, a...) }

func events[S, E, O any](t macchina.Trace[S, E, O]) []E {
	var evs []E
	for _, s := range t.Steps {
		evs = append(evs, s.Event)
	}
	return evs
}

func TestTrafficLightHolds(t *testing.T) {
	rep := macchina.Explore(trafficSpec(false), macchina.Options{Walks: 20, WalkLength: 50, Seed: 1})
	if err := rep.Err(); err != nil {
		t.Fatal(err)
	}
	// red, red+walk, green, yellow.
	if !rep.Complete || rep.States != 4 {
		t.Fatalf("complete=%v states=%d, want complete with 4 states", rep.Complete, rep.States)
	}
}

func TestTrafficLightInvariantShortestCounterexample(t *testing.T) {
	rep := macchina.Explore(trafficSpec(true), macchina.Options{})
	v, ok := rep.Violation("invariant:walk only on red")
	if !ok {
		t.Fatalf("invariant violation not found:\n%v", rep.Err())
	}
	if got := events(v.Trace); !slices.Equal(got, []string{"next", "button"}) {
		t.Fatalf("counterexample %v, want [next button]\n%s", got, v)
	}
}

func TestTrafficLightWithoutRestingPhaseLivelocks(t *testing.T) {
	spec := trafficSpec(false)
	spec.Quiescent = nil
	rep := macchina.Explore(spec, macchina.Options{})
	v, ok := rep.Violation(macchina.CheckLivelock)
	if !ok {
		t.Fatal("an endless light with no terminal or resting phase must be reported as a livelock")
	}
	if v.Trace.LoopFrom != 0 || len(v.Trace.Steps) == 0 {
		t.Fatalf("want a loop from the initial state:\n%s", v)
	}
}

func TestQueueLivenessBugIsFound(t *testing.T) {
	rep := macchina.Explore(queueSpec(true), macchina.Options{})
	v, ok := rep.Violation(macchina.CheckLivelock)
	if !ok {
		t.Fatalf("seeded liveness bug not found; violations: %v", rep.Err())
	}
	t.Logf("explorer found:\n%s", v)
	if got := events(v.Trace); !slices.Equal(got, []string{"arrive", "arrive", "arrive", "done", "tick"}) {
		t.Fatalf("counterexample %v, want three arrivals, done, then ticking forever", got)
	}
	if v.Trace.LoopFrom != 4 {
		t.Fatalf("loop starts at step %d, want 4", v.Trace.LoopFrom)
	}
	if last := v.Trace.Steps[3].State; last.Busy != 0 || len(last.Waiting) != 2 {
		t.Fatalf("want two stranded items and nothing in flight, got %+v", last)
	}
	if len(rep.Violations) != 1 {
		t.Fatalf("want only the livelock, got:\n%v", rep.Err())
	}
}

func TestQueueFixedIsLive(t *testing.T) {
	rep := macchina.Explore(queueSpec(false), macchina.Options{Walks: 50, Seed: 7, WalkLength: 30})
	if err := rep.Err(); err != nil {
		t.Fatal(err)
	}
}

func TestQueueUnansweredCommand(t *testing.T) {
	spec := queueSpec(false)
	inner := spec.Events
	spec.Events = func(s queue) []string {
		return slices.DeleteFunc(inner(s), func(e string) bool { return e == "done" && s.Arrived == 2 })
	}
	rep := macchina.Explore(spec, macchina.Options{SkipLiveness: true})
	v, ok := rep.Violation(macchina.CheckUnanswered)
	if !ok {
		t.Fatalf("want an unanswered Process command, got: %v", rep.Err())
	}
	if got := events(v.Trace); !slices.Equal(got, []string{"arrive", "arrive"}) {
		t.Fatalf("counterexample %v", got)
	}
}

func TestDeadlock(t *testing.T) {
	spec := macchina.Spec[int, string, out]{
		Machine:  macchina.StepFunc[int, string, out](func(s int, _ string) (int, []out) { return s + 1, nil }),
		Initial:  []int{0},
		Events:   func(s int) []string { return map[bool][]string{true: {"inc"}}[s < 2] },
		Terminal: func(s int) bool { return s == 5 },
	}
	v, ok := macchina.Explore(spec, macchina.Options{}).Violation(macchina.CheckDeadlock)
	if !ok || len(v.Trace.Steps) != 2 {
		t.Fatalf("want a deadlock after two events, got %v %+v", ok, v)
	}
}

func TestRetryTerminatesWithinBudget(t *testing.T) {
	rep := macchina.Explore(retrySpec(false), macchina.Options{Budget: eventBudget, Walks: 100, Seed: 3})
	if err := rep.Err(); err != nil {
		t.Fatal(err)
	}
	if !rep.Complete {
		t.Fatal("exploration should be exhaustive")
	}
	t.Logf("retry: %d states, %d edges, depth %d", rep.States, rep.Edges, rep.Depth)
}

func TestRetryTimerStormBreaksTermination(t *testing.T) {
	rep := macchina.Explore(retrySpec(true), macchina.Options{Budget: eventBudget})
	v, ok := rep.Violation(macchina.CheckBudget)
	if !ok {
		t.Fatalf("free stray timers make the machine non-terminating; got: %v", rep.Err())
	}
	t.Logf("explorer found:\n%s", v)
	if v.Trace.LoopFrom < 0 || events(v.Trace)[len(v.Trace.Steps)-1] != "timer" {
		t.Fatalf("want a timer cycle:\n%s", v)
	}
	// The cycle keeps Fetch pending, so it is unfair and not a livelock.
	if _, ok := rep.Violation(macchina.CheckLivelock); ok {
		t.Fatal("a cycle with a command pending throughout is not fair")
	}
}

func TestRetryBudgetTooSmall(t *testing.T) {
	v, ok := macchina.Explore(retrySpec(false), macchina.Options{Budget: eventBudget - 1}).Violation(macchina.CheckBudget)
	if !ok || len(v.Trace.Steps) != eventBudget-1 {
		t.Fatalf("want a %d-event path to a live state, got %v\n%s", eventBudget-1, ok, v)
	}
}

func TestWalksOnly(t *testing.T) {
	rep := macchina.Explore(trafficSpec(true), macchina.Options{MaxStates: -1, Walks: 10, WalkLength: 20, Seed: 42})
	if rep.States != 0 || rep.WalkSteps == 0 {
		t.Fatalf("want walks only, got states=%d walk steps=%d", rep.States, rep.WalkSteps)
	}
	if _, ok := rep.Violation("invariant:walk only on red"); !ok {
		t.Fatal("random walks should hit the invariant violation")
	}
}

func TestTerminalMustSelfLoop(t *testing.T) {
	spec := retrySpec(false)
	inner := spec.Machine
	spec.Machine = macchina.StepFunc[fetch, string, out](func(s fetch, e string) (fetch, []out) {
		if s.Phase == "done" && e == "start" {
			return fetch{Phase: "idle", Left: eventBudget}, nil
		}
		return inner.Step(s, e)
	})
	v, ok := macchina.Explore(spec, macchina.Options{}).Violation(macchina.CheckTerminal)
	if !ok || !slices.Equal(events(v.Trace), []string{"start", "ok", "start"}) {
		t.Fatalf("want terminal self-loop violation after start, ok, start; got %v\n%s", ok, v)
	}
}

func TestMaxStatesMakesReportIncomplete(t *testing.T) {
	rep := macchina.Explore(retrySpec(false), macchina.Options{MaxStates: 5})
	if rep.Complete {
		t.Fatal("want incomplete exploration")
	}
}

func TestViolationJSON(t *testing.T) {
	v, _ := macchina.Explore(queueSpec(true), macchina.Options{}).Violation(macchina.CheckLivelock)
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatal(err)
	}
	var back macchina.Violation[queue, string, out]
	if err := json.Unmarshal(b, &back); err != nil {
		t.Fatal(err)
	}
	if back.Check != macchina.CheckLivelock || len(back.Trace.Steps) != 5 || back.Trace.Steps[0].Outputs[0].Kind != macchina.KindCommand {
		t.Fatalf("round trip lost data: %s", b)
	}
}

func TestCross(t *testing.T) {
	got := macchina.Cross([]string{"a", "b"}, []int{1, 2}, func(s string, n int) string { return fmt.Sprint(s, n) })
	if !slices.Equal(got, []string{"a1", "a2", "b1", "b2"}) {
		t.Fatal(got)
	}
}

func TestAllViolationsReportsEachState(t *testing.T) {
	const check = "invariant:walk only on red"
	if n := len(macchina.Explore(trafficSpec(true), macchina.Options{}).Violations); n != 1 {
		t.Fatalf("default mode keeps one violation per check, got %d", n)
	}
	rep := macchina.Explore(trafficSpec(true), macchina.Options{AllViolations: true})
	if len(rep.Violations) != 2 || rep.Truncated {
		t.Fatalf("want the walk signal on during green and during yellow, got:\n%v", rep.Err())
	}
	for i, want := range [][]string{{"next", "button"}, {"next", "next", "button"}} {
		if v := rep.Violations[i]; v.Check != check || !slices.Equal(events(v.Trace), want) {
			t.Fatalf("violation %d: %s %v, want shortest trace %v", i, v.Check, events(v.Trace), want)
		}
	}
	if rep.Violations[0].State != `{"color":"green","walk":true}` {
		t.Fatalf("state key %s", rep.Violations[0].State)
	}
	if v, _ := rep.Violation(check); len(v.Trace.Steps) != 2 {
		t.Fatal("Violation(check) must return the shortest")
	}
	if one := macchina.Explore(trafficSpec(true), macchina.Options{AllViolations: true, MaxViolations: 1}); len(one.Violations) != 1 || !one.Truncated {
		t.Fatalf("MaxViolations: got %d, truncated=%v", len(one.Violations), one.Truncated)
	}
}

// The allow-list pattern: a known violation is accepted, a new violation of
// the same check is still caught even though its trace is longer.
func TestAllowList(t *testing.T) {
	allowed := []macchina.ViolationKey{{Check: "invariant:walk only on red", State: `{"color":"green","walk":true}`}}
	rep := macchina.Explore(trafficSpec(true), macchina.Options{AllViolations: true})
	got := rep.Unexpected(allowed)
	if len(got) != 1 || got[0].State != `{"color":"yellow","walk":true}` {
		t.Fatalf("want only the yellow violation unexpected, got %+v", got)
	}
	allowed = append(allowed, got[0].Key())
	if got := rep.Unexpected(allowed); len(got) != 0 {
		t.Fatalf("everything is allowed now, got %+v", got)
	}
}

func TestAllViolationsBudgetCycles(t *testing.T) {
	rep := macchina.Explore(retrySpec(true), macchina.Options{Budget: eventBudget, AllViolations: true})
	var n int
	for _, v := range rep.Violations {
		if v.Check == macchina.CheckBudget {
			n++
			if v.Trace.LoopFrom < 0 {
				t.Fatalf("budget cycles must come with a loop:\n%s", v)
			}
		}
	}
	// Stray timers are free while idle and while requesting at each attempt.
	if n < 2 {
		t.Fatalf("want every timer cycle, got %d:\n%v", n, rep.Err())
	}
	t.Logf("%d budget cycles", n)
}
