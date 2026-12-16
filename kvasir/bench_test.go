package kvasir

import (
	"fmt"
	"testing"
	"time"
)

// The explorer's hot paths, for before and after a change to them: a stage's exploration with ignored events checked
// in every state (its last stage's, in the reference system) and its ignoring pass, on the random stages; and a state's bytes,
// for a world shaped like a real one (structs in structs, maps, slices, an interface's data).

// BenchmarkStageIgnores explores the random stages small enough, each with the events of otherIgnores to ignore
// (every other one harmlessly), then runs its ignoring pass with the events it left out.
func BenchmarkStageIgnores(b *testing.B) {
	var stages []Stage[rworld]
	for seed := range uint64(100) {
		st := rstage(seed)
		if !small(st.Sys) {
			continue
		}
		st.Ignores = otherIgnores(st)
		if seed%2 == 0 && st.Obs == nil && st.Harmless == nil {
			st.Harmless = func(before, after rworld) bool { return after.V[2] >= before.V[2] && after.V[3] == before.V[3] }
		}
		stages = append(stages, st)
	}
	o := Whole{Workers: 1, MaxStates: rmax}
	b.ReportAllocs()
	for b.Loop() {
		for _, st := range stages {
			_, _, kept, _ := CheckStageKept(o, st)
			if _, err := kept.CheckIgnores(o, []Msg{{Type: rtype(1), ID: "later"}}); err != nil {
				_ = err
			}
		}
	}
}

// bworld is a world shaped like the reference system's: parts, each a struct of rows, lists and runs.
type bworld struct {
	In    int               `json:"in"`
	Parts [3]bpart          `json:"parts"`
	Rows  map[string]brow   `json:"rows,omitempty"`
	Sent  []Msg             `json:"sent,omitempty"`
	Last  *brow             `json:"last,omitempty"`
	At    time.Time         `json:"at"`
	Seen  map[int]bool      `json:"seen,omitempty"`
	Note  string            `json:"-"`
	Tags  map[string]string `json:"tags,omitempty"`
}

type bpart struct {
	Runs    []brow   `json:"runs,omitempty"`
	Alarms  []string `json:"alarms,omitempty"`
	Done    bool     `json:"done,omitempty"`
	Pending int      `json:"pending,omitempty"`
	Ratio   float64  `json:"ratio,omitempty"`
}

type brow struct {
	ID    string `json:"id"`
	State string `json:"state"`
	N     int64  `json:"n"`
	Ok    bool   `json:"ok"`
	B     []byte `json:"b,omitempty"`
	Any   any    `json:"any,omitempty"`
}

func benchWorld() SysState[bworld] {
	w := bworld{In: 7, Rows: map[string]brow{}, Seen: map[int]bool{3: true, 1: false}, Tags: map[string]string{"a": "b"},
		At: time.Date(2026, 10, 21, 3, 0, 0, 0, time.UTC)}
	for p := range w.Parts {
		for i := range 4 {
			w.Parts[p].Runs = append(w.Parts[p].Runs, brow{ID: fmt.Sprintf("r%d", i), State: "merged", N: int64(i)})
		}
		w.Parts[p].Alarms = []string{"stale:DE"}
		w.Parts[p].Ratio = 0.5
	}
	for i := range 8 {
		w.Rows[fmt.Sprintf("k%d", i)] = brow{ID: fmt.Sprint(i), B: []byte("xy"), Any: map[string]any{"n": i}}
	}
	w.Sent = []Msg{{Type: "urd.merged", ID: "1", Data: map[string]any{"market": "DE", "runs": []any{"a", "b"}}},
		{Type: "syn.changed", ID: "2", Data: "GB"}}
	w.Last = &brow{ID: "last", Any: 3}
	return SysState[bworld]{World: w, Queues: map[string][]queued{"syn": {{Msg: w.Sent[0]}, {Msg: w.Sent[1], Fails: 1}}},
		Running: map[string]*running{"frigg": {Msg: queued{Msg: w.Sent[1]}, Run: Run[brow]{S: brow{ID: "x"}}}}}
}

// BenchmarkAppendState is a state's bytes, and its world's alone.
func BenchmarkAppendState(b *testing.B) {
	s := benchWorld()
	var buf []byte
	b.Run("state", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			buf = appendState(buf[:0], s)
		}
	})
	b.Run("world", func(b *testing.B) {
		b.ReportAllocs()
		for b.Loop() {
			buf = appendState(buf[:0], s.World)
		}
	})
}
