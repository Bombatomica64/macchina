package macchina_test

// Audit (PR #42): traces rebuilt by stepping again from the initial state a node was first reached from.

import (
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// A violation reachable only from the second initial state: its trace must start there, and each state shown must be
// the one the exploration found (a rebuild from Spec.Initial[0] would show other states, or panic).
func TestAuditTraceFromTheSecondInitialState(t *testing.T) {
	rep := macchina.Explore(macchina.Spec[heavy, string, macchina.Output[any]]{
		Machine: macchina.StepFunc[heavy, string, macchina.Output[any]](func(s heavy, e string) (heavy, []macchina.Output[any]) {
			return heavy{N: s.N + 1, Via: s.Via + e}, nil
		}),
		Initial: []heavy{{N: 0, Via: "A"}, {N: 10, Via: "B"}},
		Events: func(s heavy) []string {
			if s.N%10 < 3 {
				return []string{"x"}
			}
			return nil
		},
		Quiescent: func(s heavy) bool { return s.N%10 == 3 },
		Invariants: []macchina.Invariant[heavy]{{Name: "not 12", Check: func(s heavy) error {
			if s.N == 12 {
				return errString("12")
			}
			return nil
		}}},
	}, macchina.Options{Walks: -1})
	v, ok := rep.Violation("invariant:not 12")
	if !ok {
		t.Fatalf("no violation: %v", rep.Err())
	}
	var got []string
	got = append(got, v.Trace.Initial.Via)
	for _, st := range v.Trace.Steps {
		got = append(got, st.State.Via)
	}
	if want := "B Bx Bxx"; strings.Join(got, " ") != want {
		t.Errorf("trace %s, want %s", strings.Join(got, " "), want)
	}
}

type errString string

func (e errString) Error() string { return string(e) }
