package macchina_test

import (
	"testing"

	"github.com/Bombatomica64/macchina"
)

// A consumer of one queued message. The message is published ("publish") and answered by its delivery ("deliver").
// With the bug, the delivery publishes the message again: the queue never empties, though every request is answered.
// A waiting state ("wait"), requested by "hold" and never answered inside the cycle, is the host's fault instead.
type fairState struct {
	Queued  bool
	Holding bool
	Done    bool
}

func fairSpec(republish, hold bool) macchina.Spec[fairState, string, macchina.Output[any]] {
	step := func(s fairState, e string) (fairState, []macchina.Output[any]) {
		switch e {
		case "start":
			s.Queued = true
			out := []macchina.Output[any]{macchina.Command[any]("publish", nil)}
			if hold {
				s.Holding = true
				out = append(out, macchina.Command[any]("hold", nil))
			}
			return s, out
		case "deliver":
			if s.Holding {
				// the lock is busy: the message goes back
				return s, []macchina.Output[any]{macchina.Command[any]("publish", nil)}
			}
			if republish {
				return s, []macchina.Output[any]{macchina.Command[any]("publish", nil)}
			}
			s.Queued, s.Done = false, true
			return s, nil
		case "release":
			s.Holding = false
			return s, nil
		}
		return s, nil
	}
	return macchina.Spec[fairState, string, macchina.Output[any]]{
		Machine: macchina.StepFunc[fairState, string, macchina.Output[any]](step),
		Initial: []fairState{{}},
		Events: func(s fairState) []string {
			switch {
			case !s.Queued && !s.Done:
				return []string{"start"}
			case s.Queued && s.Holding:
				return []string{"deliver", "release"}
			case s.Queued:
				return []string{"deliver"}
			}
			return nil
		},
		Quiescent: func(s fairState) bool { return s.Done },
		Answers:   map[string][]string{"publish": {"deliver"}, "hold": {"release"}},
	}
}

func TestSelfAnsweringCycleIsALivelock(t *testing.T) {
	rep := macchina.Explore(fairSpec(true, false), macchina.Options{})
	v, ok := rep.Violation(macchina.CheckLivelock)
	if !ok {
		t.Fatalf("a delivery that publishes its message again should livelock: %v", rep.Err())
	}
	if v.Trace.LoopFrom < 0 || len(v.Trace.Steps) == 0 || v.Trace.Steps[len(v.Trace.Steps)-1].Event != "deliver" {
		t.Fatalf("the loop should be the delivery: %s", v.Trace)
	}
}

func TestUnansweredHoldExcusesACycle(t *testing.T) {
	// the busy delivery loops while "hold" stays pending and is never answered inside the loop: the host's fault
	rep := macchina.Explore(fairSpec(false, true), macchina.Options{})
	if err := rep.Err(); err != nil {
		t.Fatal(err)
	}
}

func TestFixedConsumerIsLive(t *testing.T) {
	rep := macchina.Explore(fairSpec(false, false), macchina.Options{})
	if err := rep.Err(); err != nil {
		t.Fatal(err)
	}
}
