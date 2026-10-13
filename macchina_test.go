package macchina_test

import (
	"encoding/json"
	"testing"

	"github.com/Bombatomica64/macchina"
)

type namedEvent struct{ ID int }

func (namedEvent) Name() string { return "Named" }

type plainEvent struct{ ID int }

type stringEvent string

func TestEventName(t *testing.T) {
	for _, tc := range []struct {
		e    any
		want string
	}{{namedEvent{}, "Named"}, {plainEvent{}, "plainEvent"}, {&plainEvent{}, "plainEvent"}, {stringEvent("tick"), "tick"}, {nil, "nil"}} {
		if got := macchina.EventName(tc.e); got != tc.want {
			t.Errorf("EventName(%#v) = %q, want %q", tc.e, got, tc.want)
		}
	}
}

func TestOutputJSON(t *testing.T) {
	outs := []macchina.Output[int]{macchina.Command("Fetch", 1), macchina.Fact("Fetched", 2), macchina.Decision("Retry", 3)}
	b, err := json.Marshal(outs)
	if err != nil {
		t.Fatal(err)
	}
	want := `[{"kind":"command","name":"Fetch","payload":1},{"kind":"fact","name":"Fetched","payload":2},{"kind":"decision","name":"Retry","payload":3}]`
	if string(b) != want {
		t.Fatalf("got %s", b)
	}
	var back []macchina.Output[int]
	if err := json.Unmarshal(b, &back); err != nil || back[2] != outs[2] {
		t.Fatalf("round trip: %v %+v", err, back)
	}
	var c macchina.Classified = outs[0]
	if c.OutputKind() != macchina.KindCommand || c.OutputName() != "Fetch" {
		t.Fatal("Output must classify itself")
	}
	if err := json.Unmarshal([]byte(`{"kind":"wish"}`), &back[0]); err == nil {
		t.Fatal("unknown kinds must be rejected")
	}
}

func TestHashIsStable(t *testing.T) {
	a := map[string]int{"x": 1, "y": 2}
	b := map[string]int{"y": 2, "x": 1}
	if macchina.Hash(a) != macchina.Hash(b) || len(macchina.Hash(a)) != 16 {
		t.Fatal("equal values must hash equally")
	}
	if macchina.Hash(a) == macchina.Hash(map[string]int{"x": 1}) {
		t.Fatal("different values should hash differently")
	}
}

func TestStepFunc(t *testing.T) {
	var m macchina.Machine[int, string, macchina.Output[any]] = macchina.StepFunc[int, string, macchina.Output[any]](
		func(s int, e string) (int, []macchina.Output[any]) { return s + len(e), nil })
	if s, _ := m.Step(1, "ab"); s != 3 {
		t.Fatal(s)
	}
}
