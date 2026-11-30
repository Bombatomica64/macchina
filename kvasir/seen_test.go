package kvasir

import (
	"math/bits"
	"math/rand/v2"
	"sync"
	"testing"
)

// wholeShard is the table the explorer had: every bit of the fingerprint in the slot (16 bytes) and the id apart (4),
// grown by a quarter at four fifths full. Kept here as what the compact table (seenShard) must answer like.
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

// The compact table gives every fingerprint the answer the table of whole fingerprints gave: new or seen, and the id
// it was added with. The fingerprints here differ in a part the slot keeps (its key, its tag, its shard); two that
// differ only in the 24 bits it drops are one to it, the chance the collision bound counts (GUIDE.md).
func TestTheCompactTableAnswersAsTheTableOfWholeFingerprints(t *testing.T) {
	n := 2_000_000
	if testing.Short() || raceOn { // the race detector's lookups take twenty times as long
		n = 200_000
	}
	for _, limit := range []int{0, n / seenShards * 5 / 4} { // without a limit, and one the fingerprints nearly fill
		whole := make([]wholeShard, seenShards)
		seen := make([]seenShard, seenShards)
		for i := range seen {
			seen[i].first, seen[i].limit = 1024+i, limit
		}
		var nextWhole, nextSeen uint32
		for k, f := range seenFingerprints(n, uint64(limit)) {
			id, isNew := whole[f[0]%seenShards].lookup(f, func() uint32 { nextWhole++; return nextWhole - 1 })
			got, gotNew, ok := seen[f[0]%seenShards].lookup(f, func() uint32 { nextSeen++; return nextSeen - 1 })
			if !ok {
				if limit == 0 {
					t.Fatalf("fingerprint %d: the table without a limit is full", k)
				}
				break // full at its limit: every answer before it was the same
			}
			if got != id || gotNew != isNew {
				t.Fatalf("limit %d, fingerprint %d (%x): id %d new %v, the table of whole fingerprints said id %d new %v",
					limit, k, f, got, gotNew, id, isNew)
			}
		}
		slots, used := 0, 0
		for i := range seen {
			slots, used = slots+len(seen[i].tab)/seenSlot, used+seen[i].used
			if limit > 0 && len(seen[i].tab)/seenSlot > limit {
				t.Errorf("shard %d has %d slots, past its limit of %d", i, len(seen[i].tab)/seenSlot, limit)
			}
		}
		if used != int(nextSeen) {
			t.Errorf("limit %d: %d slots used for %d fingerprints", limit, used, nextSeen)
		}
		t.Logf("limit %d: %d fingerprints in %d slots", limit, used, slots)
	}
}

// A shard at its limit takes fingerprints until it is seven eighths full, then refuses: it neither grows past the
// limit nor searches a full table for ever. What it took it still finds, each with its id.
func TestAShardAtItsLimitRefuses(t *testing.T) {
	for _, limit := range []int{1024, 2000, 5000, 100_000} {
		sh := seenShard{limit: limit}
		fps := seenFingerprints(2*limit, uint64(limit))
		for i := range fps {
			fps[i][0] &^= 0xff // one shard's
		}
		ids := map[fingerprint]uint32{}
		for _, f := range fps {
			id, isNew, ok := sh.lookup(f, func() uint32 { return uint32(len(ids)) })
			if !ok {
				break
			}
			if isNew {
				ids[f] = id
			}
		}
		if slots := len(sh.tab) / seenSlot; slots != limit || len(ids) != sh.room || 8*sh.room > 7*limit ||
			8*(sh.room+8) < 7*limit {
			t.Errorf("limit %d: %d slots, %d taken, room for %d", limit, slots, len(ids), sh.room)
		}
		for f, id := range ids {
			if got, isNew, ok := sh.lookup(f, nil); ok && (isNew || got != id) {
				t.Fatalf("limit %d: %x has id %d new %v, added with %d", limit, f, got, isNew, id)
			}
		}
	}
}

// BenchmarkSeen is the two tables under an exploration's lookups (each state added, then eight seen ones looked up at
// random, by four workers): the time of a lookup, and the table's bytes a state when it ends.
//
//	go test -run '^$' -bench Seen -benchtime 1x ./kvasir/
func BenchmarkSeen(b *testing.B) {
	const n, hits, workers = 40_000_000, 8, 4
	fp := func(k uint64) fingerprint {
		r := rand.New(rand.NewPCG(k, 7))
		return fingerprint{r.Uint64(), r.Uint64() | 1}
	}
	run := func(b *testing.B, look func(f fingerprint, id uint32) uint32, size func() int) {
		for range b.N {
			var wg sync.WaitGroup
			for w := range workers {
				wg.Add(1)
				go func() {
					defer wg.Done()
					for k := uint64(w); k < n; k += workers {
						if got := look(fp(k), uint32(k)); got != uint32(k) {
							b.Errorf("new %d got id %d", k, got)
							return
						}
						r := rand.New(rand.NewPCG(k, 9))
						for range hits {
							j := r.Uint64N(k/workers+1)*workers + uint64(w)
							if got := look(fp(j), ^uint32(0)); got != uint32(j) {
								b.Errorf("seen %d got id %d", j, got)
								return
							}
						}
					}
				}()
			}
			wg.Wait()
		}
		b.ReportMetric(float64(b.Elapsed().Nanoseconds())*workers/float64(b.N*n*(hits+1)), "ns/lookup")
		b.ReportMetric(float64(size())/n, "bytes/state")
	}
	b.Run("whole", func(b *testing.B) {
		whole := make([]wholeShard, seenShards)
		run(b, func(f fingerprint, id uint32) uint32 {
			got, _ := whole[f[0]%seenShards].lookup(f, func() uint32 { return id })
			return got
		}, func() (size int) {
			for i := range whole {
				size += 20 * len(whole[i].fps)
			}
			return size
		})
	})
	for _, limit := range []int{0, n / seenShards * 8 / 7 * 101 / 100} {
		name := "compact"
		if limit > 0 {
			name = "compact-at-its-limit"
		}
		b.Run(name, func(b *testing.B) {
			seen := make([]seenShard, seenShards)
			for i := range seen {
				seen[i].first, seen[i].limit = 1024+i, limit
			}
			run(b, func(f fingerprint, id uint32) uint32 {
				got, _, ok := seen[f[0]%seenShards].lookup(f, func() uint32 { return id })
				if !ok {
					b.Errorf("full")
				}
				return got
			}, func() (size int) {
				for i := range seen {
					size += len(seen[i].tab)
				}
				return size
			})
		})
	}
}
