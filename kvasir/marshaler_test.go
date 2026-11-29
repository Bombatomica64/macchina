package kvasir

import (
	"encoding/json"
	"math/big"
	"net/netip"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// opaque is data whose JSON a marshaler writes from an unexported field: its fields alone say nothing.
type opaque struct{ v int }

func (o opaque) MarshalJSON() ([]byte, error) { return json.Marshal(o.v) }

// opaqueText is the same through encoding.TextMarshaler, with a pointer receiver.
type opaqueText struct{ v int }

func (o *opaqueText) MarshalText() ([]byte, error) {
	return []byte(big.NewInt(int64(o.v)).String()), nil
}

// Two states whose JSON differs only in data a marshaler writes have different bytes: the encoder was never coarser
// than the JSON except there (big.Int, netip.Addr and any type with its own MarshalJSON looked alike for every value).
func TestTheEncoderSeesWhatAMarshalerWrites(t *testing.T) {
	for name, pair := range map[string][2]any{
		"big.Int":      {big.NewInt(1), big.NewInt(2)},
		"netip.Addr":   {netip.MustParseAddr("10.0.0.1"), netip.MustParseAddr("10.0.0.2")},
		"MarshalJSON":  {opaque{1}, opaque{2}},
		"*MarshalText": {&opaqueText{1}, &opaqueText{2}},
		"in a map key": {map[netip.Addr]int{netip.MustParseAddr("10.0.0.1"): 1}, map[netip.Addr]int{netip.MustParseAddr("10.0.0.2"): 1}},
	} {
		s1 := SysState[int]{Queues: map[string][]queued{"m": {{Msg: Msg{Type: "x", Data: pair[0]}}}}}
		s2 := SysState[int]{Queues: map[string][]queued{"m": {{Msg: Msg{Type: "x", Data: pair[1]}}}}}
		j1, _ := json.Marshal(s1)
		j2, _ := json.Marshal(s2)
		if string(j1) == string(j2) {
			t.Fatalf("%s: same JSON %s", name, j1)
		}
		if string(appendOf(nil, &s1)) == string(appendOf(nil, &s2)) {
			t.Errorf("%s: two JSONs, one encoding:\n  %s\n  %s", name, j1, j2)
		}
		// and equal values still encode alike
		s3 := SysState[int]{Queues: map[string][]queued{"m": {{Msg: Msg{Type: "x", Data: pair[0]}}}}}
		if string(appendOf(nil, &s1)) != string(appendOf(nil, &s3)) {
			t.Errorf("%s: one value, two encodings", name)
		}
	}
}

type seenWorld struct {
	Seen string `json:"seen"`
	Env  int    `json:"env"`
}

// CheckWhole explores both states: the outside publishes (1, 1) or (1, 2) as *big.Int data into the same world, a member
// records each delivery, "seen 1,2" is reachable. With the fingerprint blind to big.Int's value the (1, 2) state was
// taken for the (1, 1) one and never expanded, and the violation went unreported.
func TestCheckWholeTellsMarshaledDataApart(t *testing.T) {
	type run struct{ data string }
	msg := func(v int64) Msg { return Msg{Type: "x", ID: "a", Data: big.NewInt(v)} }
	rec := Member[seenWorld]{
		name:   "rec",
		takes:  []string{"x"},
		start:  func(_ seenWorld, m Msg) any { return run{m.Data.(*big.Int).String()} },
		step:   func(r any, _ In) (any, []Out) { return r, nil },
		queue:  func(any) []Out { return nil },
		ended:  func(any) (bool, bool, bool) { return true, false, false },
		effect: func(seenWorld, any, Out) []Outcome[seenWorld] { return nil },
		end: func(w seenWorld, r any, _ Ended) seenWorld {
			if w.Seen != "" {
				w.Seen += ","
			}
			w.Seen += r.(run).data
			return w
		},
	}
	sys := &System[seenWorld]{Name: "marshaled data", Members: []Member[seenWorld]{rec}, Initial: []seenWorld{{}},
		Reliable: true, Crashes: -1,
		Env: func(w seenWorld) []EnvEvent[seenWorld] {
			if w.Env != 0 {
				return nil
			}
			after := seenWorld{Env: 1}
			return []EnvEvent[seenWorld]{
				{Msg: msg(1), More: []Msg{msg(1)}, World: after},
				{Msg: msg(1), More: []Msg{msg(2)}, World: after},
			}
		},
		Invariants: []macchina.Invariant[seenWorld]{{Name: "never 1 then 2", Check: func(w seenWorld) error {
			if strings.HasPrefix(w.Seen, "1,2") {
				return errSeen
			}
			return nil
		}}},
	}
	rep, err := CheckWhole(Whole{Workers: 1}, sys)
	if err == nil || !strings.Contains(err.Error(), "never 1 then 2") {
		t.Fatalf("the reachable violation is not reported (%d states, %v)", rep.States, err)
	}
}

var errSeen = seenErr("seen 1 then 2")

type seenErr string

func (e seenErr) Error() string { return string(e) }

// level is a scalar with its own text: its value is its bytes already.
type level uint8

func (l level) MarshalText() ([]byte, error) { return []byte([]string{"low", "high"}[l%2]), nil }

// A scalar's marshaler is a function of a value its bytes already hold whole, so it is not asked: distinct values still
// encode apart, and encoding allocates nothing (macchina.Kind on every the reference system output cost 4 allocations and 7x the
// time when it was).
func TestAScalarWithAMarshalerIsEncodedAsItsValue(t *testing.T) {
	type out struct {
		Kind  level
		Kinds [2]level
	}
	a, b := out{Kind: 0}, out{Kind: 1}
	if string(appendOf(nil, &a)) == string(appendOf(nil, &b)) {
		t.Fatal("two values, one encoding")
	}
	buf := make([]byte, 0, 64)
	if n := testing.AllocsPerRun(100, func() { buf = appendOf(buf[:0], &a) }); n != 0 {
		t.Fatalf("%v allocations per encoding", n)
	}
}
