package kvasir

import (
	"cmp"
	"math/bits"
	"runtime"
	"sync"
	"sync/atomic"
)

// seenTable is the fingerprints seen, each with its state's id: an open-addressing table of two words a slot, side by
// side (a lookup reads one cache line), looked up and added to by every worker at once without a lock (the pattern of
// Laarman, van de Pol and Weber, arXiv 1004.2772), in shards that each grow on their own.
//
// A slot keeps 107 of the fingerprint's 127 bits: its second word whole (the key, 63 bits that count: it chooses the
// slot too, so a shard is rehashed from what it holds), 32 bits of the first (the tag) and, by the shard it is in, 12
// more. Two states taken for one: at most n²/2¹⁰⁸, 1.2·10⁻¹⁴ at two billion states.
//
// A slot's first word is its key: slotEmpty, then a key or slotFrozen, once, for good. Its second is the id plus one
// and the tag: zero, then that, once. So:
//
//   - An insertion takes an empty slot by a compare-and-swap of its first word, then numbers the state and stores the
//     second. Two workers with one fingerprint search the same slots in the same order, and a slot once taken stays
//     taken: both come to the same first empty slot, one wins it, the other reads the slot again and finds its own
//     key there. No fingerprint is in a shard twice, and none is numbered twice.
//   - A lookup that finds its key waits for the second word (the few instructions between the winner's two writes), so
//     an id is never read before it is set. Go's atomics are sequentially consistent: who reads the second word sees
//     the first one's value and all that came before. What is behind the id (the state's node) is written after it, as
//     it was with a lock: only the worker that added the state, and whoever it hands it to by a mutex, reads it.
//   - A growth, one at a time a shard (mu), freezes each empty slot of the old table (a compare-and-swap to
//     slotFrozen) and copies each taken one, waiting for its second word, then publishes the new table. An insertion
//     that lost its slot to the freeze waits for the new table and starts again there; one that won its slot before is
//     copied. A lookup that finds its key in the old table has its answer (an id never changes); one that comes to a
//     frozen slot starts again in the new one. So nothing is added to a table after it was copied, nothing is lost.
//   - There is always an empty or frozen slot to end a search: an insertion first takes its place in used, which never
//     passes room, less than the slots.
//
// It grows by a quarter at four fifths full, each shard from a first size of its own, so the shards don't all grow at
// the same state count. There are many shards because a growth stops every worker that adds to its shard: with 256,
// 32 workers were all waiting on one shard's copy within a few hundred lookups, and the copies, four times the table
// in all, ran one at a time. With a limit (the slots a shard may have, from MaxHeap), the last growth is to the limit,
// and the shard then fills to seven eighths: the table ends in the memory given, not a growth short of it.
type seenTable struct {
	shards []seenShard
}

const (
	seenShardBits = 12
	seenShards    = 1 << seenShardBits
	seenSlot      = 16 // bytes
)

const (
	slotEmpty  = 0
	slotFrozen = 2 // a key is odd
)

type seenShard struct {
	tab   atomic.Pointer[seenTab]
	mu    sync.Mutex // held by a growth
	first int        // its first size, in slots (0: 64)
	limit int        // the most slots it may have (0: no limit)
	_     [24]byte   // a shard a cache line
}

// seenTab is a shard's table at one size.
type seenTab struct {
	w    []uint64 // two a slot
	n    uint64   // the slots
	room int64    // the slots it may use before the shard grows
	_    [64]byte // used is written at each insertion, the rest read at each lookup
	used atomic.Int64
	_    [56]byte
}

// newSeenTable is an empty table; with maxHeap, fifteen sixteenths of it are the most its slots may take.
func newSeenTable(maxHeap uint64) *seenTable {
	t := &seenTable{shards: make([]seenShard, seenShards)}
	for i := range t.shards {
		// each shard's sizes its own, a quarter apart in all
		t.shards[i].first = 256 + i*64/seenShards
		if maxHeap > 0 {
			t.shards[i].limit = max(int(maxHeap/16*15/(seenShards*seenSlot)), 64)
		}
	}
	return t
}

func (t *seenTable) shard(f fingerprint) *seenShard { return &t.shards[f[0]%seenShards] }

// lookup finds f, or adds it with the id next gives; not ok: f is new and its shard is at its limit and full.
func (t *seenTable) lookup(f fingerprint, next func() uint32) (id uint32, isNew, ok bool) {
	return t.shard(f).lookup(f, next)
}

// touch reads the slot where f's search starts, so the table's memory a lookup reads is in the cache when it does: a
// worker touches each of a state's successors' slots first, then looks them up, and the reads, independent, overlap (a
// lookup alone waits for its read: the table is gigabytes, read at random). The word is only returned, never used.
func (t *seenTable) touch(f fingerprint) uint64 {
	tab := t.shard(f).tab.Load()
	if tab == nil {
		return 0
	}
	return atomic.LoadUint64(&tab.w[2*slot(f[1], tab.n)])
}

// size is the table's slots and how many are used.
func (t *seenTable) size() (slots, used int) {
	for i := range t.shards {
		if tab := t.shards[i].tab.Load(); tab != nil {
			slots, used = slots+int(tab.n), used+int(tab.used.Load())
		}
	}
	return slots, used
}

func (sh *seenShard) lookup(f fingerprint, next func() uint32) (id uint32, isNew, ok bool) {
	key, tag := f[1], uint32(f[0]>>seenShardBits)
table:
	for {
		t := sh.tab.Load()
		if t == nil {
			sh.grow(nil)
			continue
		}
		reserved := false
		for i := 2 * slot(key, t.n); ; {
			k := atomic.LoadUint64(&t.w[i])
			if k == slotEmpty {
				if !reserved {
					if t.used.Add(1) > t.room {
						t.used.Add(-1)
						if !sh.grow(t) {
							return 0, false, false
						}
						continue table
					}
					reserved = true
				}
				if atomic.CompareAndSwapUint64(&t.w[i], slotEmpty, key) {
					id := next()
					atomic.StoreUint64(&t.w[i+1], uint64(id+1)<<32|uint64(tag))
					return id, true, true
				}
				k = atomic.LoadUint64(&t.w[i]) // another's key, or frozen
			}
			switch k {
			case key:
				if v := t.second(i); uint32(v) == tag {
					if reserved {
						t.used.Add(-1)
					}
					return uint32(v>>32) - 1, false, true
				}
			case slotFrozen:
				sh.mu.Lock() // until the growth that froze it has published the new table
				sh.mu.Unlock()
				continue table
			}
			if i += 2; i == uint64(len(t.w)) {
				i = 0
			}
		}
	}
}

// second is the second word of the slot at i, whose first is taken: waited for, if its state is being numbered.
func (t *seenTab) second(i uint64) uint64 {
	for n := 0; ; n++ {
		if v := atomic.LoadUint64(&t.w[i+1]); v != 0 {
			return v
		}
		if n > 100 { // its worker was stopped between its two writes
			runtime.Gosched()
		}
	}
}

// grow gives the shard a larger table than t, or finds that another worker did, or says there is none (the shard is
// at its limit, seven eighths full).
func (sh *seenShard) grow(t *seenTab) bool {
	sh.mu.Lock()
	defer sh.mu.Unlock()
	if sh.tab.Load() != t {
		return true
	}
	n := cmp.Or(sh.first, 64)
	if t != nil {
		n = int(t.n + t.n/4)
	}
	room := n / 5 * 4
	if sh.limit > 0 && n >= sh.limit {
		if t != nil && int(t.n) >= sh.limit {
			return false
		}
		n = sh.limit
		room = n / 8 * 7
	}
	to := &seenTab{w: make([]uint64, 2*n), n: uint64(n), room: int64(room)}
	used := int64(0)
	if t != nil {
		for o := uint64(0); o < uint64(len(t.w)); o += 2 {
			k := atomic.LoadUint64(&t.w[o])
			if k == slotEmpty {
				if atomic.CompareAndSwapUint64(&t.w[o], slotEmpty, slotFrozen) {
					continue
				}
				k = atomic.LoadUint64(&t.w[o])
			}
			v := t.second(o)
			i := 2 * slot(k, to.n)
			for to.w[i] != slotEmpty { // no one else has the new table yet
				if i += 2; i == uint64(len(to.w)) {
					i = 0
				}
			}
			to.w[i], to.w[i+1] = k, v
			used++
		}
	}
	to.used.Store(used)
	sh.tab.Store(to)
	return true
}

// slot is a key's first slot in a table of n: the key's high bits times n.
func slot(key, n uint64) uint64 {
	hi, _ := bits.Mul64(key, n)
	return hi
}
