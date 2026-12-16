package kvasir

import (
	"cmp"
	"encoding/binary"
	"math/bits"
	"math/rand/v2"
	"os"
	"runtime"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
)

// wholeShard is the table the explorer had: every bit of the fingerprint in the slot (16 bytes) and the id apart (4),
// grown by a quarter at four fifths full. Kept here as what the compact table (seenTable) must answer like.
type wholeShard struct {
	mu   sync.Mutex
	fps  []fingerprint
	ids  []uint32
	used int
}

func (sh *wholeShard) lookup(f fingerprint, next func() uint32) (uint32, bool) {
	sh.mu.Lock()
	defer sh.mu.Unlock()
	first := func(f fingerprint, n int) int {
		hi, _ := bits.Mul64(f[0]&^0xff, uint64(n))
		return int(hi)
	}
	if 5*(sh.used+1) > 4*len(sh.fps) {
		fps, ids := sh.fps, sh.ids
		n := max(len(fps)+len(fps)/4, 1024)
		sh.fps, sh.ids = make([]fingerprint, n), make([]uint32, n)
		for k, f := range fps {
			if f == (fingerprint{}) {
				continue
			}
			i := first(f, n)
			for sh.fps[i] != (fingerprint{}) {
				i = (i + 1) % n
			}
			sh.fps[i], sh.ids[i] = f, ids[k]
		}
	}
	for i := first(f, len(sh.fps)); ; i = (i + 1) % len(sh.fps) {
		switch sh.fps[i] {
		case f:
			return sh.ids[i], false
		case fingerprint{}:
			id := next()
			sh.fps[i], sh.ids[i] = f, id
			sh.used++
			return id, true
		}
	}
}

// seenFingerprints are n fingerprints as an exploration looks them up, each a few times, with what a hash never
// gives on purpose: keys side by side (one run of slots for all of them), one key under many tags and many shards,
// and fingerprints one bit apart in each part a slot keeps.
func seenFingerprints(n int, seed uint64) []fingerprint {
	r := rand.New(rand.NewPCG(seed, 1))
	fps := make([]fingerprint, 0, n)
	for len(fps) < n {
		f := fingerprint{r.Uint64(), r.Uint64() | 1}
		switch r.IntN(8) {
		case 0: // a run of keys side by side, in one shard
			for k := range uint64(1 + r.IntN(48)) {
				fps = append(fps, fingerprint{f[0], f[1] + 2*k})
			}
		case 1: // one key, under other tags and in other shards
			for range 1 + r.IntN(16) {
				fps = append(fps, fingerprint{f[0]&^0xffffffffff | r.Uint64N(1<<40), f[1]})
			}
		case 2: // one bit apart: in the key, in the tag, in the shard
			fps = append(fps, f, fingerprint{f[0], f[1] ^ 1<<(1+r.IntN(63))}, fingerprint{f[0] ^ 1<<(8+r.IntN(32)), f[1]},
				fingerprint{f[0] ^ 1<<r.IntN(8), f[1]})
		case 3: // seen before
			if len(fps) > 0 {
				f = fps[r.IntN(len(fps))]
			}
			fps = append(fps, f)
		default:
			fps = append(fps, f)
		}
	}
	return fps[:n]
}

// The table gives every fingerprint the answer the table of whole fingerprints gave: new or seen, and the id it was
// added with. The fingerprints here differ in a part the slot keeps (its key, its tag, its shard); two that differ only
// in the 20 bits it drops are one to it, the chance the collision bound counts (GUIDE.md).
func TestTheCompactTableAnswersAsTheTableOfWholeFingerprints(t *testing.T) {
	n := 2_000_000
	if testing.Short() || raceOn { // the race detector's lookups take twenty times as long
		n = 200_000
	}
	for _, maxHeap := range []uint64{0, uint64(n) * seenSlot * 5 / 4 * 16 / 15} { // no limit, and one the fingerprints nearly fill
		whole := make([]wholeShard, 256)
		seen := newSeenTable(maxHeap)
		var nextWhole, nextSeen uint32
		for k, f := range seenFingerprints(n, maxHeap) {
			got, gotNew, ok := seen.lookup(f, func() uint32 { nextSeen++; return nextSeen - 1 })
			if !ok {
				if maxHeap == 0 {
					t.Fatalf("fingerprint %d: the table without a limit is full", k)
				}
				break // full at its limit: every answer before it was the same
			}
			id, isNew := whole[f[0]%256].lookup(f, func() uint32 { nextWhole++; return nextWhole - 1 })
			if got != id || gotNew != isNew {
				t.Fatalf("limit %d, fingerprint %d (%x): id %d new %v, the table of whole fingerprints said id %d new %v",
					maxHeap, k, f, got, gotNew, id, isNew)
			}
		}
		slots, used := seen.size()
		if maxHeap > 0 && slots*seenSlot > int(maxHeap) {
			t.Errorf("%d slots, past %d bytes", slots, maxHeap)
		}
		if used != int(nextSeen) {
			t.Errorf("limit %d: %d slots used for %d fingerprints", maxHeap, used, nextSeen)
		}
		t.Logf("limit %d: %d fingerprints in %d slots", maxHeap, used, slots)
	}
}

// A shard at its limit takes fingerprints until it is seven eighths full, then refuses a new one: it neither grows past
// the limit nor searches a full table for ever. What it took it still finds, each with its id.
func TestAShardAtItsLimitRefuses(t *testing.T) {
	for _, limit := range []int{64, 1024, 2000, 5000, 100_000} {
		sh := seenShard{limit: limit}
		fps := seenFingerprints(2*limit, uint64(limit))
		for i := range fps {
			fps[i][0] &^= seenShards - 1 // one shard's
		}
		ids := map[fingerprint]uint32{}
		refused := false
		for _, f := range fps {
			id, isNew, ok := sh.lookup(f, func() uint32 { return uint32(len(ids)) })
			if !ok {
				refused = true
				if _, was := ids[f]; was {
					t.Fatalf("limit %d: full, and it doesn't find what it has", limit)
				}
				continue
			}
			if isNew {
				if refused {
					t.Fatalf("limit %d: it took a fingerprint after it refused one", limit)
				}
				ids[f] = id
			}
		}
		tab := sh.tab.Load()
		if int(tab.n) != limit || len(ids) != int(tab.room) || 8*int(tab.room) > 7*limit || 8*(int(tab.room)+8) < 7*limit {
			t.Errorf("limit %d: %d slots, %d taken, room for %d", limit, tab.n, len(ids), tab.room)
		}
		for f, id := range ids {
			if got, isNew, ok := sh.lookup(f, nil); !ok || isNew || got != id {
				t.Fatalf("limit %d: %x has id %d new %v, added with %d", limit, f, got, isNew, id)
			}
		}
	}
}

// Many workers at once on the same fingerprints, few shards, so they meet on a slot, on a state being numbered (the
// numbering, between a slot's two writes, stops its worker at random) and on growths: each fingerprint is numbered once,
// every worker gets its one id, and the ids are the first integers. With a limit, the same for what the table took.
// Under the race detector too.
func TestTheTableByManyWorkersAtOnce(t *testing.T) {
	n, rounds, workers := 60_000, 12, 8
	if testing.Short() || raceOn {
		n, rounds = 15_000, 6
	}
	for round := range rounds {
		seen := newSeenTable(0)
		shards := uint64(1) << (round % 4) // one to eight
		for i := range seen.shards {
			seen.shards[i].first = 8 + round // many growths
			if round%3 == 2 {
				seen.shards[i].limit = n / int(shards) / 3
			}
		}
		fps := seenFingerprints(n, uint64(round))
		for i := range fps {
			fps[i][0] = fps[i][0]&^(seenShards-1) | fps[i][0]%shards
		}
		distinct := map[fingerprint]bool{}
		for _, f := range fps {
			f[0] &= 1<<(seenShardBits+32) - 1 // what a slot keeps
			distinct[f] = true
		}
		var count atomic.Uint32
		var added atomic.Int64
		got := make([][]int64, workers)
		var wg sync.WaitGroup
		for w := range workers {
			got[w] = make([]int64, n)
			wg.Add(1)
			go func() {
				defer wg.Done()
				r := rand.New(rand.NewPCG(uint64(w), uint64(round)))
				next := func() uint32 {
					if r.IntN(64) == 0 {
						runtime.Gosched()
					}
					return count.Add(1) - 1
				}
				at := r.IntN(n)
				if w%2 == 0 {
					at = 0 // half of them side by side, the others apart
				}
				for k := range n {
					i := (at + k) % n
					seen.touch(fps[i])
					id, isNew, ok := seen.lookup(fps[i], next)
					if isNew {
						added.Add(1)
					}
					got[w][i] = int64(id)
					if !ok {
						got[w][i] = -1
					}
				}
			}()
		}
		wg.Wait()
		slots, used := seen.size()
		if int(count.Load()) != used || int(added.Load()) != used || used > slots {
			t.Fatalf("round %d: %d numbered, %d said new, %d used of %d slots", round, count.Load(), added.Load(), used, slots)
		}
		limited := round%3 == 2
		if !limited && used != len(distinct) {
			t.Fatalf("round %d: %d fingerprints in the table, %d distinct", round, used, len(distinct))
		}
		ids := make([]fingerprint, used)
		for i, f := range fps {
			f[0] &= 1<<(seenShardBits+32) - 1
			id, isNew, ok := seen.lookup(f, func() uint32 { t.Fatal("numbered after the end"); return 0 })
			if !ok && limited {
				continue
			}
			if !ok || isNew || int(id) >= used || ids[id] != (fingerprint{}) && ids[id] != f {
				t.Fatalf("round %d: %x has id %d (new %v, ok %v), which is %x's", round, f, id, isNew, ok, ids[id])
			}
			ids[id] = f
			for w := range workers {
				if g := got[w][i]; g != int64(id) && !(limited && g == -1) {
					t.Fatalf("round %d: worker %d got id %d for %x, it is %d", round, w, g, f, id)
				}
			}
		}
		for id, f := range ids {
			if f == (fingerprint{}) {
				t.Fatalf("round %d: no fingerprint has id %d", round, id)
			}
		}
	}
}

// lockedShard is the table the explorer had until this one: the same slots, each shard (256) with a lock. Kept for
// BenchmarkSeen.
const lockedShards = 256

const lockedSlot = 16 // the key (8), the id (4), the tag (4)

type lockedShard struct {
	mu    sync.Mutex
	tab   []byte
	used  int
	room  int                    // the slots it may use before it grows
	first int                    // its first size, in slots (0: 1024)
	limit int                    // the most slots it may have (0: no limit)
	view  atomic.Pointer[[]byte] // tab as it is now, for touch: set at each growth
}

// touch reads, without the lock, the slot where f's search starts, so the table's memory a lookup reads is in the
// cache when it does: a worker touches each of a state's successors' slots first, then looks them up, and the reads,
// independent, overlap (a lookup alone waits for its read: the table is gigabytes, read at random). The word read is
// only returned, never used: a growth (view is the table before it, kept until no touch holds it) or a write under the
// lock at the same time only reads something stale. Not under the race detector, where it is a read the detector
// would report (raceOn).
func (sh *lockedShard) touch(f fingerprint) uint64 {
	if raceOn {
		return 0
	}
	v := sh.view.Load()
	if v == nil {
		return 0
	}
	t := *v
	return uint64(t[slot(f[1], uint64(len(t)/lockedSlot))*lockedSlot])
}

// lookup finds f, or adds it with the id next gives, under the shard's lock; not ok: the shard is at its limit and
// full.
func (sh *lockedShard) lookup(f fingerprint, next func() uint32) (id uint32, isNew, ok bool) {
	key, tag := f[1], uint32(f[0]>>8)
	sh.mu.Lock()
	defer sh.mu.Unlock()
	if sh.used >= sh.room && !sh.grow() {
		return 0, false, false
	}
	t := sh.tab
	for i := slot(key, uint64(len(t)/lockedSlot)) * lockedSlot; ; {
		s := t[i : i+lockedSlot : i+lockedSlot]
		switch k := binary.LittleEndian.Uint64(s); {
		case k == key && binary.LittleEndian.Uint32(s[12:]) == tag:
			return binary.LittleEndian.Uint32(s[8:]), false, true
		case k == 0:
			id := next()
			binary.LittleEndian.PutUint64(s, key)
			binary.LittleEndian.PutUint32(s[8:], id)
			binary.LittleEndian.PutUint32(s[12:], tag)
			sh.used++
			return id, true, true
		}
		if i += lockedSlot; i == uint64(len(t)) {
			i = 0
		}
	}
}

// grow makes room for one more, or says there is none (the shard is at its limit, seven eighths full).
func (sh *lockedShard) grow() bool {
	old := sh.tab
	was := len(old) / lockedSlot
	n := max(was+was/4, cmp.Or(sh.first, 1024))
	sh.room = n / 5 * 4
	if sh.limit > 0 && n >= sh.limit {
		n = max(sh.limit, was)
		sh.room = n / 8 * 7
		if sh.used >= sh.room {
			return false
		}
		if n == was {
			return true
		}
	}
	t := make([]byte, n*lockedSlot)
	for o := 0; o < len(old); o += lockedSlot {
		s := old[o : o+lockedSlot : o+lockedSlot]
		k := binary.LittleEndian.Uint64(s)
		if k == 0 {
			continue
		}
		i := slot(k, uint64(n)) * lockedSlot
		for binary.LittleEndian.Uint64(t[i:]) != 0 {
			if i += lockedSlot; i == uint64(len(t)) {
				i = 0
			}
		}
		copy(t[i:i+lockedSlot], s)
	}
	sh.tab = t
	sh.view.Store(&t)
	return true
}

// BenchmarkSeen is the two tables under an exploration's lookups: each state added, then SEEN_HITS (11) seen ones looked up
// at random, touched first as the explorer does, a state's successors at once; by GOMAXPROCS workers, SEEN_STATES (20M)
// states. The time of a lookup on each worker, and the table's bytes a state when it ends.
//
//	go test -run '^$' -bench Seen -benchtime 1x ./kvasir/
func BenchmarkSeen(b *testing.B) {
	env := func(name string, or int) int {
		if v, err := strconv.Atoi(os.Getenv(name)); err == nil {
			return v
		}
		return or
	}
	n, hits, workers := env("SEEN_STATES", 20_000_000), env("SEEN_HITS", 11), runtime.GOMAXPROCS(0)
	mix := func(k uint64) uint64 { // a bijection, so the states are distinct
		k = (k ^ k>>30) * 0xbf58476d1ce4e5b9
		k = (k ^ k>>27) * 0x94d049bb133111eb
		return k ^ k>>31
	}
	fp := func(k uint64) fingerprint { return fingerprint{mix(k + 1), mix(k+1<<60) | 1} }
	run := func(b *testing.B, look func(f fingerprint, next func() uint32) uint32, touch func(f fingerprint) uint64, size func() int) {
		for range b.N {
			var count atomic.Uint32
			var wg sync.WaitGroup
			for w := range workers {
				wg.Add(1)
				go func() {
					defer wg.Done()
					next := func() uint32 { return count.Add(1) - 1 }
					fs := make([]fingerprint, hits+1)
					sum := uint64(0)
					for k := w; k < n; k += workers {
						fs[0] = fp(uint64(k))
						for h := range hits {
							j := mix(uint64(k)<<8|uint64(h)) % uint64(k/workers+1)
							fs[h+1] = fp(j*uint64(workers) + uint64(w))
						}
						for _, f := range fs {
							sum += touch(f)
						}
						for _, f := range fs {
							sum += uint64(look(f, next))
						}
					}
					touchedSink.Add(sum)
				}()
			}
			wg.Wait()
			if int(count.Load()) != n {
				b.Errorf("%d states, %d numbered", n, count.Load())
			}
		}
		b.ReportMetric(float64(b.Elapsed().Nanoseconds())*float64(workers)/float64(b.N*n*(hits+1)), "ns/lookup")
		b.ReportMetric(float64(size())/float64(n), "bytes/state")
	}
	heap := uint64(n) * 16 * 8 / 7 * 106 / 100 * 16 / 15
	for _, limit := range []uint64{0, heap} {
		name := ""
		if limit > 0 {
			name = "-at-its-limit"
		}
		b.Run("locked"+name, func(b *testing.B) {
			seen := make([]lockedShard, lockedShards)
			for i := range seen {
				seen[i].first, seen[i].limit = 1024+i, int(limit/16*15/(lockedShards*lockedSlot))
			}
			run(b, func(f fingerprint, next func() uint32) uint32 {
				got, _, ok := seen[f[0]%lockedShards].lookup(f, next)
				if !ok {
					b.Errorf("full")
				}
				return got
			}, func(f fingerprint) uint64 { return seen[f[0]%lockedShards].touch(f) }, func() (size int) {
				for i := range seen {
					size += len(seen[i].tab)
				}
				return size
			})
		})
		b.Run("lockless"+name, func(b *testing.B) {
			seen := newSeenTable(limit)
			run(b, func(f fingerprint, next func() uint32) uint32 {
				got, _, ok := seen.lookup(f, next)
				if !ok {
					b.Errorf("full")
				}
				return got
			}, seen.touch, func() int { slots, _ := seen.size(); return slots * seenSlot })
		})
	}
}
