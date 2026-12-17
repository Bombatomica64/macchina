package kvasir

import (
	"encoding/binary"
	"slices"
)

// audienceGraph is the stage before determinization. Label zero is internal.
type audienceGraph struct {
	ioff, loff     []uint64
	ito, lto, llab []uint32
	end            []int32
}

// representatives computes strong bisimulation for this audience. Each
// split keeps the old class and distinguishes sets of (label, class).
// Multiplicity is invisible. Internal edges must match too, so both a
// closure and a labelled move commute with projection onto the classes.
// An unfinished refinement is unsafe: abandon it if it takes too much work.
func (g audienceGraph) representatives() []uint32 {
	n := len(g.end)
	class, next := make([]uint32, n), make([]uint32, n)
	for i, o := range g.end {
		class[i] = uint32(o + 1)
	}
	// On a DAG all child classes are final in postorder. On a cycle
	// use simultaneous refinement, never a partial postorder.
	order := g.postorder()
	dag := order != nil
	if !dag {
		order = make([]uint32, n)
		for i := range order {
			order[i] = uint32(i)
		}
	}
	var pairs []uint64
	var key []byte
	for range 64 {
		classes := make(map[string]uint32)
		changed := false
		for _, i := range order {
			pairs = pairs[:0]
			for _, v := range g.ito[g.ioff[i]:g.ioff[i+1]] {
				pairs = append(pairs, uint64(class[v]))
			}
			for k := g.loff[i]; k < g.loff[i+1]; k++ {
				pairs = append(pairs, uint64(g.llab[k])<<32|uint64(class[g.lto[k]]))
			}
			slices.Sort(pairs)
			key = binary.LittleEndian.AppendUint32(key[:0], class[i])
			for _, p := range slices.Compact(pairs) {
				key = binary.LittleEndian.AppendUint64(key, p)
			}
			r, ok := classes[string(key)]
			if !ok {
				r = uint32(i)
				classes[string(key)] = r
			}
			next[i] = r
			changed = changed || r != class[i]
			if dag {
				class[i] = r
			}
		}
		if len(classes) == n {
			return nil
		}
		if dag || !changed {
			return next
		}
		class, next = next, class
	}
	return nil
}

func (g audienceGraph) postorder() []uint32 {
	state := make([]byte, len(g.end))
	order := make([]uint32, 0, len(state))
	var visit func(uint32) bool
	visit = func(v uint32) bool {
		if state[v] != 0 {
			return state[v] == 2
		}
		state[v] = 1
		for _, t := range g.ito[g.ioff[v]:g.ioff[v+1]] {
			if !visit(t) {
				return false
			}
		}
		for _, t := range g.lto[g.loff[v]:g.loff[v+1]] {
			if !visit(t) {
				return false
			}
		}
		state[v] = 2
		order = append(order, v)
		return true
	}
	for i := range state {
		if !visit(uint32(i)) {
			return nil
		}
	}
	return order
}

// unionWeights follows the original graph and the minimal interface together.
// An internal edge keeps the interface state. A concrete node can contribute
// to several interface states, but only once to each. Bound scratch memory
// independently of the size of the product.
func (g audienceGraph) unionWeights(roots []uint32, weights []float64, start int, next [][]Edge) []float64 {
	type pair struct {
		v uint32
		q int
	}
	out := make([]float64, len(next))
	// Most nodes occur at a single interface state. Keep that first
	// pair directly, reserving the map for additional states.
	first := make([]int, len(g.end))
	seen := make(map[pair]bool)
	var todo []pair
	add := func(p pair) {
		if first[p.v] == 0 {
			first[p.v] = p.q + 1
			todo = append(todo, p)
		} else if first[p.v] != p.q+1 && !seen[p] {
			seen[p] = true
			todo = append(todo, p)
		}
	}
	for _, v := range roots {
		add(pair{v, start})
	}
	for len(todo) > 0 {
		if len(seen) > 1<<20 {
			return nil
		}
		p := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		v, q := p.v, p.q
		out[q] += weights[v]
		for _, t := range g.ito[g.ioff[v]:g.ioff[v+1]] {
			add(pair{t, q})
		}
		es := next[q]
		for k := g.loff[v]; k < g.loff[v+1]; k++ {
			l := int(g.llab[k])
			i, ok := slices.BinarySearchFunc(es, l, func(e Edge, l int) int { return e.Label - l })
			if !ok {
				return nil
			}
			add(pair{g.lto[k], es[i].To})
		}
	}
	return out
}
