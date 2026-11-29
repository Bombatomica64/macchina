package kvasir

import (
	"bytes"
	"encoding/json"
	"math"
	"math/big"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"
	"time"
	"unsafe"
)

// Audit (PR #44): pack∘unpack, queueBytes and canonical against their definitions, on queues drawn from a wide pool
// of event shapes (int 1 and float64 1, NaN payloads, -0 and 0, nil and empty maps and slices, pointers shared and
// not, unexported content, time, big.Int, nested Msg, cloned strings), with runs of copies (same memory), of equal
// fresh values (other memory), and very long runs; one queueBytes reused across every queue and state, so a stale
// cached encoding would show.

type auditPtr struct{ A int }

// auditEvent is event k of the pool, fresh (its own memory) unless shared.
func auditEvent(kind, k int, shared *auditPtr) queued {
	id := "i"
	if k%3 == 1 {
		id = strings.Clone("i")
	}
	typ := []string{"a", "b"}[k%2]
	var d any
	switch kind % 20 {
	case 0:
		d = nil
	case 1:
		d = k % 2
	case 2:
		d = float64(k % 2)
	case 3:
		d = math.NaN()
	case 4:
		d = math.Float64frombits(0x7ff8000000000001)
	case 5:
		d = math.Copysign(0, -1)
	case 6:
		d = 0.0
	case 7:
		d = map[string]any{"a": k % 2}
	case 8:
		d = map[string]any(nil)
	case 9:
		d = map[string]any{}
	case 10:
		d = []any(nil)
	case 11:
		d = []any{}
	case 12:
		d = &auditPtr{k % 2}
	case 13:
		d = shared
	case 14:
		d = strings.Clone("x")
	case 15:
		d = big.NewInt(int64(k % 3))
		if !audit3OpaquePool {
			d = int64(k % 3)
		}
	case 16:
		d = secret{k % 3}
		if !audit3OpaquePool {
			d = uint8(k % 3)
		}
	case 17:
		d = time.Unix(int64(k%2), 0)
	case 18:
		d = Msg{Type: "n", Data: k % 2}
	case 19:
		d = []int{k % 2}
	}
	return queued{Msg: Msg{Type: typ, ID: id, Data: d}, Fails: (k / 2) % 2}
}

// auditQueue draws a queue from r: runs of one event copied (the same memory), of equal fresh events, and sometimes
// one very long run.
func auditQueue(r *rand.Rand) []queued {
	shared := &auditPtr{1}
	var q []queued
	for range r.IntN(8) {
		kind, k := r.IntN(20), r.IntN(6)
		n := 1 + r.IntN(4)
		if r.IntN(20) == 0 {
			n = 500 + r.IntN(1500)
		}
		e := auditEvent(kind, k, shared)
		for range n {
			if r.IntN(3) == 0 {
				q = append(q, auditEvent(kind, k, shared)) // equal bytes, other memory
			} else {
				q = append(q, e)
			}
		}
	}
	if q == nil && r.IntN(2) == 0 {
		q = []queued{}
	}
	return q
}

func auditBytes[T any](v T) []byte { return appendOf(nil, &v) }

// auditCheckPack checks pack∘unpack on s with qb, and returns how many events it compared.
func auditCheckPack(t testing.TB, s SysState[rworld], qb *queueBytes) {
	t.Helper()
	p := pack(s, qb)
	if p.s.Queues != nil {
		t.Fatalf("packed state keeps its queues")
	}
	u := p.unpack()
	if !bytes.Equal(auditBytes(s), auditBytes(u)) {
		t.Fatalf("pack∘unpack changed the state's bytes")
	}
	js, jerr := json.Marshal(s)
	ujs, uerr := json.Marshal(u)
	if (jerr == nil) != (uerr == nil) || !bytes.Equal(js, ujs) {
		t.Fatalf("pack∘unpack changed the JSON:\n%.600s\n%.600s (%v %v)", js, ujs, jerr, uerr)
	}
	if (s.Queues == nil) != (u.Queues == nil) || len(s.Queues) != len(u.Queues) {
		t.Fatalf("queues map: %v, unpacked %v", s.Queues == nil, u.Queues == nil)
	}
	for name, q := range s.Queues {
		uq, ok := u.Queues[name]
		if !ok || (q == nil) != (uq == nil) || len(q) != len(uq) {
			t.Fatalf("queue %s: len %d nil %v, unpacked len %d nil %v", name, len(q), q == nil, len(uq), uq == nil)
		}
		for i := range q {
			if !bytes.Equal(appendOf(nil, &q[i]), appendOf(nil, &uq[i])) {
				t.Fatalf("queue %s event %d: other bytes unpacked", name, i)
			}
		}
	}
	if checkKey(s) != checkKey(u) {
		t.Fatalf("pack∘unpack changed System.Check's key")
	}
}

// auditCheckQueue checks queueBytes and canonical on q, qb reused.
func auditCheckQueue(t testing.TB, q []queued, qb *queueBytes) {
	t.Helper()
	for i := 1; i < len(q); i++ {
		want := bytes.Compare(appendOf(nil, &q[i]), appendOf(nil, &q[i-1]))
		if got := qb.compare(q, i); sign(got) != sign(want) {
			t.Fatalf("compare(q, %d) = %d, bytes %d", i, got, want)
		}
	}
	want := slices.Clone(q)
	slices.SortStableFunc(want, func(a, b queued) int { return bytes.Compare(appendOf(nil, &a), appendOf(nil, &b)) })
	got := canonical(slices.Clone(q))
	if len(got) != len(want) {
		t.Fatalf("canonical: len %d, want %d", len(got), len(want))
	}
	for i := range got {
		if !sameQueued(&got[i], &want[i]) {
			t.Fatalf("canonical: event %d is not the stable sort's", i)
		}
	}
}

func auditState(r *rand.Rand) SysState[rworld] {
	s := SysState[rworld]{World: rworld{Env: r.IntN(3)}}
	if r.IntN(5) == 0 {
		return s // no queues
	}
	s.Queues = map[string][]queued{}
	for j := range r.IntN(4) {
		q := auditQueue(r)
		if r.IntN(2) == 0 {
			q = canonical(slices.Clone(q))
		}
		s.Queues[string(rune('m'+j))] = q
	}
	if r.IntN(4) == 0 {
		s.Queues["nil"] = nil
	}
	return s
}

func TestAudit3PackQueueBytesProperties(t *testing.T) {
	var qb queueBytes // reused across every queue and state
	r := rand.New(rand.NewPCG(2026, 11))
	for range 4000 {
		s := auditState(r)
		auditCheckPack(t, s, &qb)
		for _, q := range s.Queues {
			auditCheckQueue(t, q, &qb)
		}
	}
}

func FuzzAudit3Pack(f *testing.F) {
	for _, s := range []uint64{0, 1, 2, 276, 1 << 40} {
		f.Add(s, s+1)
	}
	f.Fuzz(func(t *testing.T, a, b uint64) {
		var qb queueBytes
		r := rand.New(rand.NewPCG(a, b))
		for range 4 {
			s := auditState(r)
			auditCheckPack(t, s, &qb)
			for _, q := range s.Queues {
				auditCheckQueue(t, q, &qb)
			}
		}
	})
}

// Aliasing: a packed state does not share its queues' memory with the state packed (a sibling or the caller writing
// into the same backing array later can't change it), and moveIn's successors of one state share no queue memory
// with each other or the parent (each packed right after it is made, as CheckWhole does, and unpacked after all were
// made, is still what was made).
func TestAudit3PackAndSuccessorsDoNotAlias(t *testing.T) {
	var qb queueBytes
	backing := make([]queued, 3, 16)
	for i := range backing {
		backing[i] = queued{Msg: Msg{Type: "t", ID: "a"}}
	}
	s := SysState[rworld]{Queues: map[string][]queued{"m0": backing[:3]}}
	before := auditBytes(s)
	p := pack(s, &qb)
	_ = append(backing[:1], queued{Msg: Msg{Type: "z", ID: "z"}}, queued{Msg: Msg{Type: "z", ID: "z"}}) // a sibling's write
	if u := p.unpack(); !bytes.Equal(auditBytes(u), before) {
		t.Fatalf("a write into the packed state's old backing array changed it")
	}
	n := 0
	for seed := range uint64(80) {
		sys := rsystem(seed)
		frontier := []SysState[rworld]{}
		for _, w := range sys.Initial {
			frontier = append(frontier, SysState[rworld]{World: w})
		}
		for k := 0; k < 400 && len(frontier) > 0; k++ {
			s := frontier[0]
			frontier = frontier[1:]
			parent := auditBytes(s)
			ps := pack(s, &qb)
			fs := ps.unpack()
			var kids []packedState[rworld]
			var snaps [][]byte
			for _, e := range sys.events(fs) {
				s2 := sys.move(fs, e)
				snaps = append(snaps, auditBytes(s2))
				kids = append(kids, pack(s2, &qb))
				frontier = append(frontier, s2)
			}
			for i := range kids {
				if u := kids[i].unpack(); !bytes.Equal(auditBytes(u), snaps[i]) {
					t.Fatalf("seed %d: successor %d changed by a later sibling", seed, i)
				}
				n++
			}
			if !bytes.Equal(auditBytes(s), parent) || !bytes.Equal(auditBytes(fs), parent) {
				t.Fatalf("seed %d: the parent changed while its successors were made", seed)
			}
		}
	}
	if n < 1000 {
		t.Fatalf("only %d successors", n)
	}
}

var _ = unsafe.Pointer(nil)

// audit3OpaquePool puts payloads whose content the encoder can't see (big.Int, unexported) in the pool: off for the
// properties above (their bytes hide what JSON shows, TestAudit3PackChangesOpaqueEvents shows the consequence).
var audit3OpaquePool = false

// A queue [big 1, big 2] (one run: the same bytes) comes back [big 1, big 1]: another JSON, another value for a
// model to read. Fails on PR #44 (wrong-answer evidence; the system-level effect is in audit_opaque_test.go).
func TestAudit3PackChangesOpaqueEvents(t *testing.T) {
	var qb queueBytes
	s := SysState[rworld]{Queues: map[string][]queued{"m0": {
		{Msg: Msg{Type: "t", ID: "x", Data: big.NewInt(1)}}, {Msg: Msg{Type: "t", ID: "x", Data: big.NewInt(2)}}}}}
	p := pack(s, &qb)
	u := p.unpack()
	js, _ := json.Marshal(s)
	ujs, _ := json.Marshal(u)
	if !bytes.Equal(js, ujs) {
		t.Errorf("pack∘unpack changed the state: %s became %s", js, ujs)
	}
}
