package kvasir

import (
	"bytes"
	"maps"
	"math/rand/v2"
	"reflect"
	"slices"
	"strings"
	"testing"
	"time"
	"unsafe"
)

type partsInner struct {
	L []int          `json:"l,omitempty"`
	M map[string]int `json:"m"`
	S string
	F float64
}

type partsEmbedded struct{ E []string }

// partsWorld has every kind of part: nested and embedded structs, small arrays of structs and one too long to take
// apart, slices, maps, pointers, interfaces, a time, scalars, and a field JSON doesn't write.
type partsWorld struct {
	partsEmbedded
	A, B   partsInner
	Two    [2]partsInner
	Many   [20]int
	P      *partsInner
	Any    any
	T      time.Time
	N      int8
	Hidden []int `json:"-"`
	last   int
}

// change changes some of w's fields as a step does, on copies.
func (w partsWorld) change(r *rand.Rand) partsWorld {
	inner := func(i partsInner) partsInner {
		switch r.IntN(6) {
		case 0:
			i.L = append(slices.Clone(i.L), r.IntN(300))
		case 1:
			if len(i.L) > 0 {
				i.L = i.L[:r.IntN(len(i.L))] // the same memory, shorter
			}
		case 2:
			i.M = maps.Clone(i.M)
			if i.M == nil {
				i.M = map[string]int{}
			}
			i.M[strings.Repeat("k", r.IntN(4))] = r.IntN(3)
		case 3:
			i.S = strings.Repeat("s", r.IntN(200))
		case 4:
			i.F = float64(r.IntN(3)) / 7
		case 5:
			i.L, i.M = nil, nil
		}
		return i
	}
	for range r.IntN(4) {
		switch r.IntN(11) {
		case 0:
			w.A = inner(w.A)
		case 1:
			w.B = inner(w.B)
		case 2:
			k := r.IntN(2)
			w.Two[k] = inner(w.Two[k])
		case 3:
			w.Many[r.IntN(20)]++
		case 4:
			p := inner(partsInner{})
			w.P = &p
		case 5:
			w.P = nil
		case 6:
			w.Any = []any{nil, 1, "x", inner(partsInner{}), &partsInner{S: "p"}, []int{1}}[r.IntN(6)]
		case 7:
			w.T = w.T.Add(time.Duration(r.IntN(3)))
		case 8:
			w.N--
		case 9:
			w.E = append(slices.Clone(w.E), "e")
		case 10:
			w.Hidden, w.last = []int{1}, w.last+1
		}
	}
	return w
}

// deltaEncoder writes each state as the encoder does that reads all of it, whatever the steps changed and left.
func TestADeltaIsTheWholeEncoding(t *testing.T) {
	r := rand.New(rand.NewPCG(3, 9))
	enc := encoderOf(reflect.TypeFor[SysState[partsWorld]]()).enc
	d := &deltaEncoder[partsWorld]{e: newSysEncoder[partsWorld]()}
	if d.e.parts == nil || d.e.parts.last < 20 {
		t.Fatal("the world isn't taken apart")
	}
	events := pool()
	run := func() *running {
		w := partsWorld{}.change(r)
		return &running{Msg: events[r.IntN(len(events))], Run: []any{w, &w, w.A, w.Any, r.IntN(3)}[r.IntN(5)]}
	}
	taken := 0
	for range 3000 {
		s := &SysState[partsWorld]{Running: map[string]*running{}, Queues: map[string][]queued{"q": {events[0]}}}
		s.World = s.World.change(r).change(r)
		for _, name := range []string{"a", "b", "c"} {
			if r.IntN(2) == 0 {
				s.Running[name] = run()
			}
		}
		d.begin(s)
		if !bytes.Equal(d.old, enc(nil, unsafe.Pointer(s))) {
			t.Fatal("the first state's bytes aren't its encoding")
		}
		for range 5 {
			n := &SysState[partsWorld]{World: s.World.change(r), Running: maps.Clone(s.Running), Queues: maps.Clone(s.Queues),
				Crashes: r.IntN(2), Faults: r.IntN(2)}
			for name, old := range s.Running {
				switch r.IntN(4) {
				case 0:
					delete(n.Running, name)
				case 1:
					n.Running[name] = run()
				case 2: // the same run gone on
					if w, ok := old.Run.(partsWorld); ok {
						n.Running[name] = &running{Msg: old.Msg, Run: w.change(r)}
						taken++
					}
				}
			}
			if r.IntN(3) == 0 {
				n.Queues["r"] = []queued{events[r.IntN(len(events))].withBytes()}
			}
			if r.IntN(5) == 0 {
				n.Running = nil
			}
			if got, want := d.append(nil, n), enc(nil, unsafe.Pointer(n)); !bytes.Equal(got, want) {
				t.Fatalf("a delta of other bytes:\n%x\n%x", got, want)
			}
			if got, want := d.appendWorld(nil, &n.World), enc(nil, unsafe.Pointer(n)); !bytes.HasPrefix(want, got) {
				t.Fatalf("a world's delta of other bytes:\n%x\n%x", got, want)
			}
		}
		if !d.unchanged() {
			t.Fatal("a state nobody wrote said changed")
		}
	}
	if taken == 0 {
		t.Fatal("no run went on")
	}
}

// A model that writes in place the state a step starts from stops the exploration, naming it: the bytes taken from the
// state before would say nothing of it.
func TestAStepThatWritesTheStateBeforeIsFound(t *testing.T) {
	type world struct {
		N int
		L []int
	}
	for _, inPlace := range []bool{false, true} {
		sys := &System[world]{Name: "writes in place", Initial: []world{{L: []int{0}}}, Env: func(w world) []EnvEvent[world] {
			if w.N == 3 {
				return nil
			}
			n := world{N: w.N + 1, L: w.L}
			if !inPlace {
				n.L = slices.Clone(n.L)
			}
			n.L[0]++
			return []EnvEvent[world]{{Msg: Msg{Type: "e"}, World: n}}
		}}
		rep, _ := CheckWhole(Whole{Workers: 1}, sys)
		if got := slices.Contains(rep.Broken, writesBefore); got != inPlace {
			t.Errorf("in place %v: broken %v", inPlace, rep.Broken)
		}
	}
}
