package macchina_test

import (
	"errors"
	"runtime"
	"runtime/metrics"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// heavy is a state with a large part its key leaves out: what the explorer holds of it shows in the heap.
type heavy struct {
	N       int    `json:"n"`
	Via     string `json:"via,omitempty"`
	Payload []byte `json:"-"`
}

func liveHeap() uint64 {
	runtime.GC()
	s := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
	metrics.Read(s)
	return s[0].Value.Uint64()
}

// The explorer keeps a state's key, not the state, once it has expanded it: 2,000 states of 64 KiB each (125 MiB if
// they were kept) leave the heap at a few MiB, and a counterexample still shows the states whole, rebuilt by stepping
// again from the initial state.
func TestTheExplorerKeepsNoStateItHasExpanded(t *testing.T) {
	const n, size = 2000, 64 << 10
	var live uint64
	rep := macchina.Explore(macchina.Spec[heavy, string, macchina.Output[any]]{
		Machine: macchina.StepFunc[heavy, string, macchina.Output[any]](func(s heavy, e string) (heavy, []macchina.Output[any]) {
			if s.N == n {
				return s, nil
			}
			return heavy{N: s.N + 1, Payload: make([]byte, size)}, []macchina.Output[any]{macchina.Fact[any]("At", s.N+1)}
		}),
		Initial:   []heavy{{Payload: make([]byte, size)}},
		Events:    func(heavy) []string { return []string{"next"} },
		Quiescent: func(s heavy) bool { return s.N == n },
		Invariants: []macchina.Invariant[heavy]{{Name: "measure", Check: func(s heavy) error {
			if s.N == n-1 {
				live = liveHeap()
			}
			if s.N == 5 {
				return errors.New("five")
			}
			return nil
		}}},
	}, macchina.Options{Walks: -1})
	if rep.States != n+1 {
		t.Fatalf("%d states, want %d", rep.States, n+1)
	}
	if live > 32<<20 {
		t.Errorf("live heap %d MiB with %d states of 64 KiB explored: the explorer keeps the states", live>>20, n)
	}
	v, ok := rep.Violation("invariant:measure")
	if !ok || len(v.Trace.Steps) != 5 {
		t.Fatalf("no shortest counterexample: %v", rep.Err())
	}
	last := v.Trace.Steps[4]
	if last.State.N != 5 || len(last.State.Payload) != size || len(last.Outputs) != 1 || last.Outputs[0].Payload != 5 {
		t.Errorf("the counterexample's last step is not rebuilt whole: n %d, payload %d, outputs %v", last.State.N,
			len(last.State.Payload), last.Outputs)
	}
}

// A trace shows, after each step, the state the explorer first reached with that key (its own path's), not the one
// the step leads to when the key leaves something out; the next step's outputs are from that state.
func TestATraceShowsTheStatesFirstReached(t *testing.T) {
	// 0 -a-> 1 -c-> 3, 0 -b-> 2 -d-> 3 -e-> 2: 3 is first reached through c, and the loop 2 -d-> 3 -e-> 2 is a livelock
	next := map[[2]any]int{{0, "a"}: 1, {0, "b"}: 2, {1, "c"}: 3, {2, "d"}: 3, {3, "e"}: 2}
	enabled := map[int][]string{0: {"a", "b"}, 1: {"c"}, 2: {"d"}, 3: {"e"}}
	rep := macchina.Explore(macchina.Spec[heavy, string, macchina.Output[any]]{
		Machine: macchina.StepFunc[heavy, string, macchina.Output[any]](func(s heavy, e string) (heavy, []macchina.Output[any]) {
			return heavy{N: next[[2]any{s.N, e}], Via: e}, []macchina.Output[any]{macchina.Fact[any]("From", s.Via)}
		}),
		Initial: []heavy{{}},
		Events:  func(s heavy) []string { return enabled[s.N] },
		Key:     func(s heavy) string { return string(rune('0' + s.N)) },
	}, macchina.Options{Walks: -1})
	v, ok := rep.Violation(macchina.CheckLivelock)
	if !ok {
		t.Fatalf("no livelock: %v", rep.Err())
	}
	var got []string
	for _, st := range v.Trace.Steps {
		got = append(got, st.Event+">"+string(rune('0'+st.State.N))+st.State.Via+"("+st.Outputs[0].Payload.(string)+")")
	}
	if want := "b>2b() d>3c(b) e>2b(c)"; strings.Join(got, " ") != want {
		t.Errorf("trace %s, want %s", strings.Join(got, " "), want)
	}
}

// A Step that isn't deterministic is caught when a trace steps again, not shown as a wrong counterexample.
func TestANondeterministicStepIsCaughtOnReplay(t *testing.T) {
	calls := 0
	defer func() {
		if r := recover(); r == nil || !strings.Contains(r.(string), "deterministic") {
			t.Errorf("recovered %v, want the determinism panic", r)
		}
	}()
	macchina.Explore(macchina.Spec[heavy, string, macchina.Output[any]]{
		Machine: macchina.StepFunc[heavy, string, macchina.Output[any]](func(s heavy, e string) (heavy, []macchina.Output[any]) {
			calls++
			if calls > 3 {
				return heavy{N: s.N + 5}, nil
			}
			return heavy{N: s.N + 1}, nil
		}),
		Initial: []heavy{{}},
		Events:  func(heavy) []string { return []string{"next"} },
		Invariants: []macchina.Invariant[heavy]{{Name: "three", Check: func(s heavy) error {
			if s.N == 3 {
				return errors.New("three")
			}
			return nil
		}}},
	}, macchina.Options{Walks: -1, MaxStates: 10})
}
