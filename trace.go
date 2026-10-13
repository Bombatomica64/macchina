package macchina

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"reflect"
	"time"
)

// Record is one line of a trace: the event delivered at a host-supplied
// time, the hash of the state it was applied to, the outputs and the state
// after.
type Record[S, E, O any] struct {
	At              time.Time `json:"at"`
	Event           E         `json:"event"`
	StateBeforeHash string    `json:"state_before_hash"`
	Outputs         []O       `json:"outputs"`
	StateAfter      S         `json:"state_after"`
}

// Recorder runs a machine and writes each step as a JSON line.
type Recorder[S, E, O any] struct {
	Machine Machine[S, E, O]
	// Hash hashes the state before each step; default: Hash.
	Hash func(S) string
	enc  *json.Encoder
}

// NewRecorder returns a Recorder writing to w.
func NewRecorder[S, E, O any](m Machine[S, E, O], w io.Writer) *Recorder[S, E, O] {
	return &Recorder[S, E, O]{Machine: m, Hash: Hash[S], enc: json.NewEncoder(w)}
}

// Step applies e to s, writes the record and returns the step's result. The
// result is returned even when writing fails.
func (r *Recorder[S, E, O]) Step(at time.Time, s S, e E) (S, []O, error) {
	before := r.Hash(s)
	s2, out := r.Machine.Step(s, e)
	err := r.enc.Encode(Record[S, E, O]{At: at, Event: e, StateBeforeHash: before, Outputs: out, StateAfter: s2})
	return s2, out, err
}

// RawRecord is a trace line with its payloads left undecoded, so traces can
// be read whatever the concrete event and output types are.
type RawRecord struct {
	At              time.Time       `json:"at"`
	Event           json.RawMessage `json:"event"`
	StateBeforeHash string          `json:"state_before_hash"`
	Outputs         json.RawMessage `json:"outputs"`
	StateAfter      json.RawMessage `json:"state_after"`
}

// ReadTrace reads a JSON-lines trace. Blank lines are skipped.
func ReadTrace(r io.Reader) ([]RawRecord, error) {
	var recs []RawRecord
	sc := bufio.NewScanner(r)
	sc.Buffer(make([]byte, 64*1024), 64<<20)
	for line := 1; sc.Scan(); line++ {
		if len(bytes.TrimSpace(sc.Bytes())) == 0 {
			continue
		}
		var rec RawRecord
		if err := json.Unmarshal(sc.Bytes(), &rec); err != nil {
			return recs, fmt.Errorf("macchina: trace line %d: %w", line, err)
		}
		recs = append(recs, rec)
	}
	return recs, sc.Err()
}

// ReplayOptions configure Replay.
type ReplayOptions[S, E any] struct {
	// Hash must match the hash used when recording; default: Hash.
	Hash func(S) string
	// DecodeEvent decodes a recorded event; default: json.Unmarshal into E.
	// Set it when E is an interface.
	DecodeEvent func([]byte) (E, error)
	// Observe, when set, sees every replayed step, e.g. to feed a
	// DiagramBuilder from production traces.
	Observe func(before S, event E, after S)
}

// Divergence reports the first record where the code disagrees with a trace.
type Divergence struct {
	Index int       `json:"index"` // 0-based record index
	At    time.Time `json:"at"`
	Field string    `json:"field"` // state_before_hash, outputs or state_after
	Want  string    `json:"want"`  // recorded
	Got   string    `json:"got"`   // replayed
}

func (d *Divergence) Error() string {
	return fmt.Sprintf("macchina: replay diverges at record %d (%s), %s:\n  recorded %s\n  replayed %s", d.Index, d.At.Format(time.RFC3339Nano), d.Field, d.Want, d.Got)
}

// Replay re-runs the recorded events through m starting from initial and
// returns the final state. It stops at the first record whose state hash,
// outputs or resulting state differ from what the code produces, returning a
// *Divergence. Payloads are compared as JSON values, so field order and
// whitespace do not matter and a null output list equals an empty one.
func Replay[S, E, O any](m Machine[S, E, O], initial S, recs []RawRecord, opt ReplayOptions[S, E]) (S, error) {
	if opt.Hash == nil {
		opt.Hash = Hash[S]
	}
	if opt.DecodeEvent == nil {
		opt.DecodeEvent = func(b []byte) (E, error) {
			var e E
			err := json.Unmarshal(b, &e)
			return e, err
		}
	}
	s := initial
	for i, rec := range recs {
		diverge := func(field string, want, got []byte) (S, error) {
			return s, &Divergence{Index: i, At: rec.At, Field: field, Want: string(want), Got: string(got)}
		}
		if h := opt.Hash(s); rec.StateBeforeHash != "" && h != rec.StateBeforeHash {
			return diverge("state_before_hash", []byte(rec.StateBeforeHash), []byte(h))
		}
		e, err := opt.DecodeEvent(rec.Event)
		if err != nil {
			return s, fmt.Errorf("macchina: record %d: decode event: %w", i, err)
		}
		s2, out := m.Step(s, e)
		if got := mustJSON(out); !jsonEqual(rec.Outputs, got, true) {
			return diverge("outputs", rec.Outputs, got)
		}
		if got := mustJSON(s2); !jsonEqual(rec.StateAfter, got, false) {
			return diverge("state_after", rec.StateAfter, got)
		}
		if opt.Observe != nil {
			opt.Observe(s, e, s2)
		}
		s = s2
	}
	return s, nil
}

func jsonEqual(a, b []byte, list bool) bool {
	va, ea := decodeAny(a, list)
	vb, eb := decodeAny(b, list)
	return ea == nil && eb == nil && reflect.DeepEqual(va, vb)
}

func decodeAny(b []byte, list bool) (any, error) {
	if t := bytes.TrimSpace(b); list && (len(t) == 0 || string(t) == "null") {
		return []any{}, nil
	}
	d := json.NewDecoder(bytes.NewReader(b))
	d.UseNumber()
	var v any
	err := d.Decode(&v)
	return v, err
}
