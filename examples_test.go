package macchina_test

import (
	"slices"

	"github.com/Bombatomica64/macchina"
)

type out = macchina.Output[any]

// Traffic light: three colours and a pedestrian button. The walk signal may
// only be on while the light is red. Leaving green and yellow is driven by a
// host timer: the machine requests it with the Wait command and the host
// answers with "next". Without that declaration, pressing the button forever
// while green would be a fair livelock.

type light struct {
	Color string `json:"color"`
	Walk  bool   `json:"walk,omitempty"`
}

func trafficLight(buggyButton bool) macchina.StepFunc[light, string, out] {
	return func(s light, e string) (light, []out) {
		switch e {
		case "next":
			next := map[string]string{"red": "green", "green": "yellow", "yellow": "red"}[s.Color]
			outs := []out{macchina.Command[any]("SetLamp", next)}
			if next != "red" {
				outs = append(outs, macchina.Command[any]("Wait", next))
			}
			return light{Color: next}, outs
		case "button":
			if s.Color == "red" || buggyButton {
				if !s.Walk {
					return light{Color: s.Color, Walk: true}, []out{macchina.Decision[any]("WalkOn", nil)}
				}
			}
		}
		return s, nil
	}
}

func trafficSpec(buggyButton bool) macchina.Spec[light, string, out] {
	return macchina.Spec[light, string, out]{
		Machine:   trafficLight(buggyButton),
		Initial:   []light{{Color: "red"}},
		Events:    func(light) []string { return []string{"next", "button"} },
		Quiescent: func(s light) bool { return s.Color == "red" },
		Answers:   map[string][]string{"Wait": {"next"}},
		Invariants: []macchina.Invariant[light]{{Name: "walk only on red", Check: func(s light) error {
			if s.Walk && s.Color != "red" {
				return errorf("walk signal on while %s", s.Color)
			}
			return nil
		}}},
		Phase: func(s light) string { return s.Color },
	}
}

// Bounded queue: at most three items arrive; one is processed at a time and up
// to two wait. Processing is a command answered by "done". The seeded bug: when
// the queue is full at "done", the next item is not dispatched, so the waiting
// items are stranded while only timer ticks arrive.

const queueCap, queueArrivals = 2, 3

type queue struct {
	Waiting []int `json:"waiting,omitempty"`
	Busy    int   `json:"busy,omitempty"`
	Arrived int   `json:"arrived"`
}

func boundedQueue(buggy bool) macchina.StepFunc[queue, string, out] {
	return func(s queue, e string) (queue, []out) {
		switch e {
		case "arrive":
			s.Arrived++
			switch {
			case s.Busy == 0:
				s.Busy = s.Arrived
				return s, []out{macchina.Command[any]("Process", s.Busy)}
			case len(s.Waiting) < queueCap:
				s.Waiting = append(slices.Clone(s.Waiting), s.Arrived)
				return s, []out{macchina.Decision[any]("Queued", s.Arrived)}
			default:
				return s, []out{macchina.Decision[any]("Dropped", s.Arrived)}
			}
		case "done":
			outs := []out{macchina.Fact[any]("Processed", s.Busy)}
			s.Busy = 0
			if len(s.Waiting) > 0 && (!buggy || len(s.Waiting) < queueCap) {
				s.Busy, s.Waiting = s.Waiting[0], slices.Clone(s.Waiting[1:])
				outs = append(outs, macchina.Command[any]("Process", s.Busy))
			}
			return s, outs
		}
		return s, nil // tick
	}
}

func queueSpec(buggy bool) macchina.Spec[queue, string, out] {
	return macchina.Spec[queue, string, out]{
		Machine: boundedQueue(buggy),
		Initial: []queue{{}},
		Events: func(s queue) []string {
			evs := []string{"tick"}
			if s.Arrived < queueArrivals {
				evs = append(evs, "arrive")
			}
			if s.Busy != 0 {
				evs = append(evs, "done")
			}
			return evs
		},
		Quiescent: func(s queue) bool { return s.Busy == 0 && len(s.Waiting) == 0 },
		Answers:   map[string][]string{"Process": {"done"}},
		Invariants: []macchina.Invariant[queue]{{Name: "capacity", Check: func(s queue) error {
			if len(s.Waiting) > queueCap {
				return errorf("%d items waiting", len(s.Waiting))
			}
			return nil
		}}},
		Phase: func(s queue) string {
			switch {
			case s.Busy != 0:
				return "processing"
			case len(s.Waiting) > 0:
				return "waiting"
			}
			return "idle"
		},
	}
}

// Retry with budget: fetch something, retry with backoff up to three
// attempts. Every event spends one unit of an event budget; when it runs out
// the machine fails, so it terminates under any event order. The buggy variant
// does not charge stray timer events, so a timer storm keeps it alive forever.

const maxAttempts, eventBudget = 3, 8

type fetch struct {
	Phase   string `json:"phase"`
	Attempt int    `json:"attempt,omitempty"`
	Left    int    `json:"left"`
}

func fetchTerminal(s fetch) bool { return s.Phase == "done" || s.Phase == "failed" }

func retry(maxAttempts int, freeStrayTimers bool) macchina.StepFunc[fetch, string, out] {
	return func(s fetch, e string) (fetch, []out) {
		if fetchTerminal(s) {
			return s, nil
		}
		stray := e == "timer" && s.Phase != "backoff"
		if !(stray && freeStrayTimers) {
			s.Left--
		}
		var outs []out
		switch {
		case e == "start" && s.Phase == "idle":
			s.Phase, s.Attempt = "requesting", 1
			outs = append(outs, macchina.Command[any]("Fetch", s.Attempt))
		case e == "ok" && s.Phase == "requesting":
			s.Phase = "done"
			return s, append(outs, macchina.Fact[any]("Fetched", s.Attempt))
		case e == "err" && s.Phase == "requesting" && s.Attempt < maxAttempts:
			s.Phase = "backoff"
			outs = append(outs, macchina.Decision[any]("Retry", s.Attempt))
		case e == "err" && s.Phase == "requesting":
			s.Phase = "failed"
			return s, append(outs, macchina.Fact[any]("GaveUp", s.Attempt))
		case e == "timer" && s.Phase == "backoff":
			s.Phase = "requesting"
			s.Attempt++
			outs = append(outs, macchina.Command[any]("Fetch", s.Attempt))
		}
		if s.Left <= 0 {
			s.Phase = "failed"
			outs = append(outs, macchina.Decision[any]("BudgetExhausted", nil))
		}
		return s, outs
	}
}

func retrySpec(freeStrayTimers bool) macchina.Spec[fetch, string, out] {
	return macchina.Spec[fetch, string, out]{
		Machine: retry(maxAttempts, freeStrayTimers),
		Initial: []fetch{{Phase: "idle", Left: eventBudget}},
		Events: func(s fetch) []string {
			switch s.Phase {
			case "idle":
				return []string{"start", "timer"}
			case "requesting":
				return []string{"ok", "err", "timer"}
			case "backoff":
				return []string{"timer"}
			}
			return []string{"start", "ok", "err", "timer"}
		},
		Terminal:  fetchTerminal,
		Quiescent: func(s fetch) bool { return s.Phase == "idle" },
		Answers:   map[string][]string{"Fetch": {"ok", "err"}},
		Invariants: []macchina.Invariant[fetch]{{Name: "attempts", Check: func(s fetch) error {
			if s.Attempt > maxAttempts {
				return errorf("attempt %d", s.Attempt)
			}
			return nil
		}}},
		Phase: func(s fetch) string { return s.Phase },
	}
}
