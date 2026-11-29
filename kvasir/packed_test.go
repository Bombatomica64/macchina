package kvasir

import (
	"bytes"
	"encoding/json"
	"math/rand/v2"
	"runtime/metrics"
	"slices"
	"strings"
	"sync/atomic"
	"testing"
	"time"
	"unsafe"
)

// pool are queued events made to tell memory from bytes apart: the same bytes in other memory (a cloned string, a
// pointer to another copy of the same value), the same memory copied, and bytes that differ only where JSON can't
// tell them apart (1 as an int and as a float64).
func pool() []queued {
	type payload struct{ A, B int }
	p1, p2 := &payload{1, 2}, &payload{1, 2}
	id := "m1:0"
	return []queued{
		{Msg: Msg{Type: "t3", ID: id}},
		{Msg: Msg{Type: "t3", ID: strings.Clone(id)}},
		{Msg: Msg{Type: "t3", ID: id}, Fails: 1},
		{Msg: Msg{Type: "t3", ID: id, Data: p1}},
		{Msg: Msg{Type: "t3", ID: id, Data: p2}},
		{Msg: Msg{Type: "t3", ID: id, Data: 1}},
		{Msg: Msg{Type: "t3", ID: id, Data: 1.0}},
		{Msg: Msg{Type: "t3", ID: id, Data: map[string]any{"a": 1}}},
		{Msg: Msg{Type: "t3", ID: id, Data: map[string]any{"a": 1}}},
		{Msg: Msg{Type: "t2", ID: id}},
		{Msg: Msg{Type: "t2", ID: "m0:1"}},
	}
}

// randomQueues are queues drawn from pool, with runs of one element copied (the same memory).
func randomQueues(n int) [][]queued {
	r := rand.New(rand.NewPCG(7, 7))
	p := pool()
	var out [][]queued
	for range n {
		var q []queued
		for range r.IntN(12) {
			e := p[r.IntN(len(p))]
			for range 1 + r.IntN(3) {
				q = append(q, e)
			}
		}
		out = append(out, q)
	}
	return out
}

func sign(c int) int { return max(-1, min(1, c)) }

// queueBytes compares each event with the one before it as their bytes compare, whether or not their memory is the
// same.
func TestQueueBytesComparesAsTheBytes(t *testing.T) {
	var qb queueBytes
	for _, q := range randomQueues(5000) {
		for i := 1; i < len(q); i++ {
			want := bytes.Compare(appendOf(nil, &q[i]), appendOf(nil, &q[i-1]))
			if got := qb.compare(q, i); sign(got) != sign(want) {
				t.Fatalf("event %d of %v: compare %d, the bytes %d", i, q, got, want)
			}
		}
	}
}

// canonical is the queue stably sorted by its events' bytes (the queue itself when already sorted).
func TestCanonicalIsTheStableSortOfTheBytes(t *testing.T) {
	for _, q := range randomQueues(5000) {
		want := slices.Clone(q)
		slices.SortStableFunc(want, func(a, b queued) int { return bytes.Compare(appendOf(nil, &a), appendOf(nil, &b)) })
		got := canonical(slices.Clone(q))
		if len(got) != len(want) {
			t.Fatalf("%v: canonical %v", q, got)
		}
		for i := range got { // the same event, in memory: its fields and its Data's words
			g, w := got[i], want[i]
			if g.Fails != w.Fails || g.Msg.Type != w.Msg.Type || g.Msg.ID != w.Msg.ID ||
				*(*[2]unsafe.Pointer)(unsafe.Pointer(&g.Msg.Data)) != *(*[2]unsafe.Pointer)(unsafe.Pointer(&w.Msg.Data)) {
				t.Fatalf("%v: canonical %v, the stable sort %v", q, got, want)
			}
		}
	}
}

// A state packed and unpacked has the same bytes and the same JSON as before, on the random systems' states and on
// queues of the pool, and a queue is packed into one run for each stretch of events with the same bytes.
func TestPackKeepsTheState(t *testing.T) {
	var qb queueBytes
	check := func(s SysState[rworld]) {
		p := pack(s, &qb)
		u := p.unpack()
		b, ub := appendOf(nil, &s), appendOf(nil, &u)
		js, _ := json.Marshal(s)
		ujs, _ := json.Marshal(u)
		if !bytes.Equal(b, ub) || !bytes.Equal(js, ujs) {
			t.Fatalf("packed and unpacked:\n%s\nwas\n%s", ujs, js)
		}
		for name, q := range s.Queues {
			runs := 0
			for i := range q {
				if i == 0 || !bytes.Equal(appendOf(nil, &q[i]), appendOf(nil, &q[i-1])) {
					runs++
				}
			}
			if len(p.queues[name]) != runs {
				t.Fatalf("queue %v packed into %d runs, want %d", q, len(p.queues[name]), runs)
			}
		}
	}
	n := 0
	for seed := range seeds {
		sys := rsystem(seed)
		frontier := []SysState[rworld]{}
		for _, w := range sys.Initial {
			frontier = append(frontier, SysState[rworld]{World: w})
		}
		for ; len(frontier) > 0 && n < 300*int(seed+1); n++ {
			s := frontier[0]
			frontier = frontier[1:]
			check(s)
			for _, e := range sys.events(s) {
				frontier = append(frontier, sys.move(s, e))
			}
		}
	}
	for _, q := range randomQueues(2000) {
		check(SysState[rworld]{Queues: map[string][]queued{"m0": q, "m1": canonical(slices.Clone(q))}})
	}
	if n < 50*int(seeds) {
		t.Fatalf("only %d states packed", n)
	}
}

// CheckWhole's depth-first stack holds packed states: on random system 276, whose queues grow with the depth (a run
// that publishes, waits and is redelivered publishes again), 12,000 states (depth 7,000, about 220 MiB of live heap
// with the states kept whole) keep the heap at a few MiB.
func TestCheckWholeStackIsPacked(t *testing.T) {
	var peak atomic.Uint64
	done := make(chan struct{})
	go func() {
		live := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
		for {
			select {
			case <-done:
				return
			case <-time.After(5 * time.Millisecond):
			}
			metrics.Read(live)
			if v := live[0].Value.Uint64(); v > peak.Load() {
				peak.Store(v)
			}
		}
	}()
	rep, _ := CheckWhole(Whole{Workers: 1, MaxStates: 12_000}, rsystem(276))
	close(done)
	if rep.MaxDepth < 5000 {
		t.Fatalf("depth %d: system 276 no longer grows its queues with the depth, the test sees nothing", rep.MaxDepth)
	}
	if peak.Load() > 48<<20 {
		t.Errorf("live heap %d MiB at %d states, depth %d: the stack keeps the queues whole", peak.Load()>>20,
			rep.States, rep.MaxDepth)
	}
}
