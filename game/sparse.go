package game

import (
	"container/heap"
	"fmt"
	"math/big"
)

// Exact sparse linear algebra for policy evaluation. The systems the solvers build for a fixed strategy pair are
// (I - lambda P) v = r (discounted, strictly diagonally dominant), (I - P_TT) x = c on the transient vertices of a
// Markov chain and its transpose restricted to a closed class minus one vertex (nonsingular M-matrices). Gaussian
// elimination with diagonal pivots never meets a zero pivot on such matrices, in any order (their Schur complements
// stay in the same class), so the order is free to minimize fill: Markowitz's rule, pivot k minimizing
// (|row k| - 1) (|column k| - 1). An arena's strategy graph has one or a few successors per vertex, so the
// elimination is close to linear where the dense one is cubic (2678 vertices: seconds instead of hours).

// sparseRow is one row of a sparse matrix: column -> nonzero coefficient.
type sparseRow map[int]*big.Rat

// solveSparse returns the unique solution of M x = b, M given by its rows (they are consumed). A zero pivot (a
// matrix outside the classes above) falls back to dense elimination with row exchanges.
func solveSparse(rows []sparseRow, b []*big.Rat) ([]*big.Rat, error) {
	n := len(rows)
	rhs := make([]*big.Rat, n)
	for i := range b {
		rhs[i] = new(big.Rat).Set(b[i])
	}
	// colRows[j]: the active rows other than j with a nonzero in column j
	colRows := make([]map[int]bool, n)
	for j := range colRows {
		colRows[j] = map[int]bool{}
	}
	for i, r := range rows {
		for j, c := range r {
			if c.Sign() == 0 {
				delete(r, j)
				continue
			}
			if j != i {
				colRows[j][i] = true
			}
		}
	}
	active := make([]bool, n)
	for i := range active {
		active[i] = true
	}
	cost := func(k int) int { return (len(rows[k]) - 1) * len(colRows[k]) }
	h := &pivotHeap{}
	for k := 0; k < n; k++ {
		heap.Push(h, pivotItem{cost(k), k})
	}
	order := make([]int, 0, n)
	t := new(big.Rat)
	for len(order) < n {
		it := heap.Pop(h).(pivotItem)
		k := it.k
		if !active[k] {
			continue
		}
		if c := cost(k); it.cost != c { // stale: costs only ever get re-pushed, so k is re-queued at its cost
			heap.Push(h, pivotItem{c, k})
			continue
		}
		p := rows[k][k]
		if p == nil || p.Sign() == 0 {
			return denseFallback(rows, rhs, active, order)
		}
		active[k] = false
		order = append(order, k)
		for j := range rows[k] {
			if j != k {
				delete(colRows[j], k)
			}
		}
		for i := range colRows[k] {
			ri := rows[i]
			f := new(big.Rat).Quo(ri[k], p)
			delete(ri, k)
			for j, c := range rows[k] {
				if j == k {
					continue
				}
				t.Mul(f, c)
				if x, ok := ri[j]; ok {
					x.Sub(x, t)
					if x.Sign() == 0 {
						delete(ri, j)
						if j != i {
							delete(colRows[j], i)
						}
					}
				} else {
					ri[j] = new(big.Rat).Neg(t)
					if j != i {
						colRows[j][i] = true
					}
				}
				heap.Push(h, pivotItem{cost(j), j})
			}
			rhs[i].Sub(rhs[i], t.Mul(f, rhs[k]))
			heap.Push(h, pivotItem{cost(i), i})
		}
		colRows[k] = nil
	}
	x := make([]*big.Rat, n)
	for o := n - 1; o >= 0; o-- {
		k := order[o]
		s := new(big.Rat).Set(rhs[k])
		for j, c := range rows[k] {
			if j != k {
				s.Sub(s, t.Mul(c, x[j]))
			}
		}
		x[k] = s.Quo(s, rows[k][k])
	}
	return x, nil
}

// denseFallback finishes an elimination whose next diagonal pivot is zero: the remaining active rows and columns
// are solved densely (with row exchanges), then the eliminated pivots are substituted back.
func denseFallback(rows []sparseRow, rhs []*big.Rat, active []bool, order []int) ([]*big.Rat, error) {
	var idx []int
	pos := map[int]int{}
	for k, a := range active {
		if a {
			pos[k] = len(idx)
			idx = append(idx, k)
		}
	}
	m := make([][]*big.Rat, len(idx))
	b := make([]*big.Rat, len(idx))
	for r, k := range idx {
		m[r] = zeroVec(len(idx))
		for j, c := range rows[k] {
			p, ok := pos[j]
			if !ok {
				return nil, fmt.Errorf("game: sparse elimination: row %d refers to eliminated column %d", k, j)
			}
			m[r][p].Set(c)
		}
		b[r] = rhs[k]
	}
	y, err := solveLinear(m, b)
	if err != nil {
		return nil, err
	}
	x := make([]*big.Rat, len(rows))
	for r, k := range idx {
		x[k] = y[r]
	}
	t := new(big.Rat)
	for o := len(order) - 1; o >= 0; o-- {
		k := order[o]
		s := new(big.Rat).Set(rhs[k])
		for j, c := range rows[k] {
			if j != k {
				s.Sub(s, t.Mul(c, x[j]))
			}
		}
		x[k] = s.Quo(s, rows[k][k])
	}
	return x, nil
}

type pivotItem struct{ cost, k int }

type pivotHeap []pivotItem

func (h pivotHeap) Len() int { return len(h) }
func (h pivotHeap) Less(i, j int) bool {
	return h[i].cost < h[j].cost || h[i].cost == h[j].cost && h[i].k < h[j].k
}
func (h pivotHeap) Swap(i, j int) { h[i], h[j] = h[j], h[i] }
func (h *pivotHeap) Push(x any)   { *h = append(*h, x.(pivotItem)) }
func (h *pivotHeap) Pop() any {
	old := *h
	x := old[len(old)-1]
	*h = old[:len(old)-1]
	return x
}
