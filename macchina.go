// Package macchina is a small kit for writing state machines as pure reducers
// and checking them.
//
// A machine is one function, state + event → new state + ordered outputs. The
// host executes the commands among the outputs and feeds their results back as
// events (facts). Because the reducer is pure, the same function drives
// production, replay of recorded traces, exhaustive exploration and the
// generated phase diagram.
package macchina

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"reflect"
)

// Machine is a pure, deterministic reducer. Step must not read the clock,
// perform I/O, or depend on anything but its arguments; time enters as event
// data. Step must not mutate its input state in place: the explorer steps from
// a state once for each of its events. Being deterministic matters to it too:
// it keeps a state's key, not the state, once it has expanded it, and a trace
// steps again from the initial state to rebuild the states it shows.
type Machine[S, E, O any] interface {
	Step(state S, event E) (S, []O)
}

// StepFunc adapts a plain function to Machine.
type StepFunc[S, E, O any] func(S, E) (S, []O)

// Step calls f.
func (f StepFunc[S, E, O]) Step(s S, e E) (S, []O) { return f(s, e) }

// Kind classifies an output.
type Kind uint8

const (
	// KindCommand asks the host to do something; the host answers with a fact event.
	KindCommand Kind = iota + 1
	// KindFact records something the reducer established.
	KindFact
	// KindDecision records a policy choice, for audit and display.
	KindDecision
)

var kindNames = [...]string{"", "command", "fact", "decision"}

func (k Kind) String() string {
	if int(k) < len(kindNames) && k != 0 {
		return kindNames[k]
	}
	return fmt.Sprintf("kind(%d)", uint8(k))
}

// MarshalText encodes the kind as its name.
func (k Kind) MarshalText() ([]byte, error) { return []byte(k.String()), nil }

// UnmarshalText decodes a kind name.
func (k *Kind) UnmarshalText(b []byte) error {
	for i, n := range kindNames {
		if n != "" && n == string(b) {
			*k = Kind(i)
			return nil
		}
	}
	return fmt.Errorf("macchina: unknown output kind %q", b)
}

// Classified is implemented by outputs the explorer can classify. Output
// implements it; a custom output type can too, or Spec.Classify can be set.
type Classified interface {
	OutputKind() Kind
	OutputName() string
}

// Output is a ready-made output type: a kind, a stable name and a payload.
// Names are part of the contract: traces, fairness declarations and diagrams
// refer to them, so keep them as constants.
type Output[P any] struct {
	Kind    Kind   `json:"kind"`
	Name    string `json:"name"`
	Payload P      `json:"payload,omitempty"`
}

// Command returns a command output.
func Command[P any](name string, payload P) Output[P] { return Output[P]{KindCommand, name, payload} }

// Fact returns a fact output.
func Fact[P any](name string, payload P) Output[P] { return Output[P]{KindFact, name, payload} }

// Decision returns a decision output.
func Decision[P any](name string, payload P) Output[P] { return Output[P]{KindDecision, name, payload} }

// OutputKind implements Classified.
func (o Output[P]) OutputKind() Kind { return o.Kind }

// OutputName implements Classified.
func (o Output[P]) OutputName() string { return o.Name }

// Named is implemented by events that know their stable name. Event names
// label diagram transitions and match Spec.Answers.
type Named interface {
	Name() string
}

// EventName returns e's name: Name() if e implements Named, the value itself
// for string-kinded types, otherwise the type name.
func EventName[E any](e E) string {
	if n, ok := any(e).(Named); ok {
		return n.Name()
	}
	v := reflect.ValueOf(e)
	if !v.IsValid() {
		return "nil"
	}
	if v.Kind() == reflect.String {
		return v.String()
	}
	t := v.Type()
	for t.Kind() == reflect.Pointer {
		t = t.Elem()
	}
	return t.Name()
}

// Hash returns a short stable hash of v's JSON encoding. Go encodes map keys in
// sorted order, so equal values hash equally.
func Hash[S any](v S) string {
	sum := sha256.Sum256(mustJSON(v))
	return hex.EncodeToString(sum[:8])
}

func mustJSON(v any) []byte {
	b, err := json.Marshal(v)
	if err != nil {
		panic(fmt.Sprintf("macchina: value %T is not JSON-encodable (set a Key/Hash function): %v", v, err))
	}
	return b
}

// Cross returns f(a, b) for every pair, in order: a helper for event
// generators over small finite parameter domains.
func Cross[A, B, E any](as []A, bs []B, f func(A, B) E) []E {
	out := make([]E, 0, len(as)*len(bs))
	for _, a := range as {
		for _, b := range bs {
			out = append(out, f(a, b))
		}
	}
	return out
}
