package kvasir

import (
	"encoding/binary"
	"math/bits"
	"slices"
	"sync"
	"sync/atomic"
)

// The passes after an exploration (its tail): the interface's arrays, "comes to rest", the ignoring pass's tree. They
// read the exploration's records, billions of edges on a large stage, and arrays by node, hundreds of millions: one
// core reading them took as long as the exploration itself on all of them. What is here lets them use every worker
// and read the records once in order, from each worker's log at once.

// records are an exploration's edges: per worker, each node it expanded as one record (explore): its id, its
// successors' count, each successor's id less its own, and in a stage, after each, whether it is an input and its
// label for each audience; then the record's length, four bytes, so the records can be read backwards too. A node is
// expanded once, so its edges are all in one record, in one worker's log: a pass over the logs at once that writes only
// a node's own entries (its count, its range of an array) needs no lock.
type records struct {
	logs      [][]byte
	labelled  bool // a stage's: each edge with whether it is an input and its labels
	audiences int
	workers   int // the logs read at once
}

// decode calls f for each edge of the node's record at the start of e (f nil: none), and returns its node and its
// length (without the length that follows it). labs is f's, one for each audience.
func (r *records) decode(e []byte, labs []uint64, f func(from, to uint32, input bool, labs []uint64)) (uint32, int) {
	size := len(e)
	from, k := binary.Uvarint(e)
	e = e[k:]
	n, k := binary.Uvarint(e)
	e = e[k:]
	for range n {
		d, k := binary.Varint(e)
		e = e[k:]
		var input bool
		if r.labelled {
			in, k := binary.Uvarint(e)
			e = e[k:]
			input = in == 1
			for a := range labs {
				labs[a], k = binary.Uvarint(e)
				e = e[k:]
			}
		}
		if f != nil {
			f(uint32(from), uint32(int64(from)+d), input, labs)
		}
	}
	return uint32(from), size - len(e)
}

// each calls f for every edge, one log after the other.
func (r *records) each(f func(from, to uint32, input bool, labs []uint64)) {
	labs := make([]uint64, r.audiences)
	for _, e := range r.logs {
		for len(e) > 0 {
			_, size := r.decode(e, labs, f)
			e = e[size+4:]
		}
	}
}

// eachRecord calls f with each record of every log, its node and its labels' scratch, the logs at once (at most
// r.workers), each log's records in order: f is called at once from several goroutines, never twice at once for a
// log.
func (r *records) eachRecord(f func(rec []byte, from uint32, labs []uint64)) {
	r.eachLog(func(e []byte) {
		labs := make([]uint64, r.audiences)
		for len(e) > 0 {
			from, size := r.decode(e, labs, nil)
			f(e[:size], from, labs)
			e = e[size+4:]
		}
	})
}

// eachLog calls f with each log, at most r.workers at once.
func (r *records) eachLog(f func(log []byte)) {
	var wg sync.WaitGroup
	sem := make(chan struct{}, max(r.workers, 1))
	for _, e := range r.logs {
		wg.Add(1)
		sem <- struct{}{}
		go func() {
			defer func() { <-sem; wg.Done() }()
			f(e)
		}()
	}
	wg.Wait()
}

// chunking cuts [0, n) for workers: chunks of size, a few a worker so one slow chunk doesn't hold the others; on any n,
// small ones too, so the tests' small stages take the same path as the large. One chunk with one worker.
func chunking(n, workers int) (size, chunks int) {
	if workers <= 1 || n < 2 {
		return n, 1
	}
	size = (n + 4*workers - 1) / (4 * workers)
	return size, (n + size - 1) / size
}

// parallelChunks calls f with each chunk of [0, n) (chunking), its index, at most workers at once, each chunk read in
// order by one: the passes over an array by node, sequential within a chunk. One chunk: f called here.
func parallelChunks(n, workers int, f func(c, lo, hi int)) {
	size, chunks := chunking(n, workers)
	if chunks == 1 {
		f(0, 0, n)
		return
	}
	var wg sync.WaitGroup
	sem := make(chan struct{}, workers)
	for c := range chunks {
		wg.Add(1)
		sem <- struct{}{}
		go func() {
			defer func() { <-sem; wg.Done() }()
			f(c, c*size, min((c+1)*size, n))
		}()
	}
	wg.Wait()
}

// parallelRange is parallelChunks without the chunks' indices.
func parallelRange(n, workers int, f func(lo, hi int)) {
	parallelChunks(n, workers, func(_, lo, hi int) { f(lo, hi) })
}

// prefixSums makes a[i] the sum of a[0..i], in place: each chunk's sum at once, the chunks' running sums in order,
// then each chunk's own at once. The same sums, integers, in any order.
func prefixSums[T uint32 | uint64](a []T, workers int) {
	n := len(a)
	_, chunks := chunking(n, workers)
	if chunks == 1 {
		for i := 1; i < n; i++ {
			a[i] += a[i-1]
		}
		return
	}
	sums := make([]T, chunks)
	parallelChunks(n, workers, func(c, lo, hi int) {
		var s T
		for _, v := range a[lo:hi] {
			s += v
		}
		sums[c] = s
	})
	var carry T
	for c, s := range sums {
		sums[c], carry = carry, carry+s
	}
	parallelChunks(n, workers, func(c, lo, hi int) {
		s := sums[c]
		for i := lo; i < hi; i++ {
			s += a[i]
			a[i] = s
		}
	})
}

// wideClosure is the subset construction's closure when one is computed at a time (a stage of hundreds of millions of
// states, whose sets may hold most of them): every worker within it. Breadth first, level by level, each level's nodes
// by chunks at once, a node taken by the first worker that sets its bit in seen (a bit a node, in memory: 57 MB at
// 453 million states). The set is the nodes reached, in order: sorted, when it is a small part of the nodes; read off
// seen by chunks, when it is a large one (no sort of hundreds of millions). The same set, in the same order, as the
// depth-first closure on one core.
type wideClosure struct {
	workers int
	ioff    []uint64
	ito     []uint32
	seen    []uint64
}

func newWideClosure(n, workers int, ioff []uint64, ito []uint32) *wideClosure {
	return &wideClosure{workers: workers, ioff: ioff, ito: ito, seen: make([]uint64, (n+63)/64)}
}

// mark sets v's bit, and says it was not set.
func (c *wideClosure) mark(v uint32) bool {
	bit := uint64(1) << (v % 64)
	return atomic.OrUint64(&c.seen[v/64], bit)&bit == 0
}

// closure is the nodes reached from seeds over the internal steps (follow false: the seeds alone), sorted.
func (c *wideClosure) closure(seeds []uint32, follow bool) []uint32 {
	var frontier []uint32
	for _, s := range seeds {
		if c.mark(s) {
			frontier = append(frontier, s)
		}
	}
	// the nodes reached, while they are few enough to sort: past a sixteenth of the nodes, they are read off seen
	listMax := 4 * len(c.seen)
	list := slices.Clone(frontier)
	listed := true
	var mu sync.Mutex
	for follow && len(frontier) > 0 {
		var next []uint32
		step := func(vs []uint32, out []uint32) []uint32 {
			for _, v := range vs {
				for k := c.ioff[v]; k < c.ioff[v+1]; k++ {
					if t := c.ito[k]; c.mark(t) {
						out = append(out, t)
					}
				}
			}
			return out
		}
		if len(frontier) < 64 {
			next = step(frontier, nil)
		} else {
			parallelRange(len(frontier), c.workers, func(lo, hi int) {
				out := step(frontier[lo:hi], nil)
				mu.Lock()
				next = append(next, out...)
				mu.Unlock()
			})
		}
		if listed {
			if len(list)+len(next) <= listMax {
				list = append(list, next...)
			} else {
				listed, list = false, nil
			}
		}
		frontier = next
	}
	if listed {
		for _, v := range list {
			c.seen[v/64] = 0 // every bit set is this closure's
		}
		slices.Sort(list)
		return list
	}
	_, chunks := chunking(len(c.seen), c.workers)
	parts := make([][]uint32, chunks)
	parallelChunks(len(c.seen), c.workers, func(k, lo, hi int) {
		var out []uint32
		for w := lo; w < hi; w++ {
			for word := c.seen[w]; word != 0; word &= word - 1 {
				out = append(out, uint32(64*w+bits.TrailingZeros64(word)))
			}
			c.seen[w] = 0
		}
		parts[k] = out
	})
	return slices.Concat(parts...)
}
