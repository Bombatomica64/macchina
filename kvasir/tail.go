package kvasir

import (
	"encoding/binary"
	"sync"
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

// parallelRange calls f with [lo, hi) chunks of [0, n), at most workers at once, each chunk read in order by one: the
// passes over an array by node, sequential within a chunk. A few chunks a worker, so one slow chunk doesn't hold the
// others; on any n, small ones too, so the tests' small stages take the same path as the large.
func parallelRange(n, workers int, f func(lo, hi int)) {
	if workers <= 1 || n < 2 {
		f(0, n)
		return
	}
	size := (n + 4*workers - 1) / (4 * workers)
	var wg sync.WaitGroup
	sem := make(chan struct{}, workers)
	for lo := 0; lo < n; lo += size {
		hi := min(lo+size, n)
		wg.Add(1)
		sem <- struct{}{}
		go func() {
			defer func() { <-sem; wg.Done() }()
			f(lo, hi)
		}()
	}
	wg.Wait()
}

// prefixSums makes a[i] the sum of a[0..i], in place: each chunk's sum at once, the chunks' running sums in order,
// then each chunk's own at once. The same sums, integers, in any order.
func prefixSums[T uint32 | uint64](a []T, workers int) {
	n := len(a)
	if workers <= 1 || n < 2 {
		for i := 1; i < n; i++ {
			a[i] += a[i-1]
		}
		return
	}
	size := (n + 4*workers - 1) / (4 * workers)
	sums := make([]T, (n+size-1)/size)
	parallelRange(len(sums), workers, func(lo, hi int) {
		for c := lo; c < hi; c++ {
			var s T
			for _, v := range a[c*size : min((c+1)*size, n)] {
				s += v
			}
			sums[c] = s
		}
	})
	var carry T
	for c, s := range sums {
		sums[c], carry = carry, carry+s
	}
	parallelRange(len(sums), workers, func(lo, hi int) {
		for c := lo; c < hi; c++ {
			s := sums[c]
			for i := c * size; i < min((c+1)*size, n); i++ {
				s += a[i]
				a[i] = s
			}
		}
	})
}
