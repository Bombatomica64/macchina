package audit

import (
	"fmt"
	"math/big"

	"github.com/Bombatomica64/macchina/game"
)

// An independent brute force for games, written for the audit without reading game/oracle_test.go: enumerate
// every pair of positional strategies, evaluate the induced Markov chain exactly, and take max-min and min-max per
// vertex. Positional determinacy holds for every objective tested (discounted, mean payoff and reachability-type
// on stochastic games; parity on deterministic or chance-resolved games), so the two must agree.

// bEdge is an edge of the audit's own arena representation.
type bEdge struct {
	to   int
	w    *big.Rat
	p    *big.Rat // nil off Random vertices
	gIdx int      // index of the edge in the game.Arena built by toGame
}

// bArena is the audit's own arena: owners, priorities and outgoing edges per vertex.
type bArena struct {
	owner []game.Owner
	prio  []int
	out   [][]bEdge
}

func (b *bArena) n() int { return len(b.owner) }

// toGame builds the game.Arena and records each edge's index.
func (b *bArena) toGame() *game.Arena {
	a := game.New()
	for v, o := range b.owner {
		a.AddVertex(o, fmt.Sprint(v))
		if b.prio != nil {
			a.SetPriority(v, b.prio[v])
		}
	}
	for v := range b.out {
		for k := range b.out[v] {
			e := &b.out[v][k]
			if b.owner[v] == game.Random {
				e.gIdx = a.AddRandomEdge(v, e.to, e.w, e.p, "")
			} else {
				e.gIdx = a.AddEdge(v, e.to, e.w, "")
			}
		}
	}
	return a
}

// bObjective is what the brute force evaluates.
type bObjective struct {
	kind   game.Kind
	target map[int]bool
	lambda *big.Rat
}

// resolvedOwner is v's owner after Chance resolution (resolve: 0 none, 1 adversarial->Min, 2 cooperative->Max).
func (b *bArena) resolvedOwner(v, resolve int) game.Owner {
	o := b.owner[v]
	if o == game.Random {
		switch resolve {
		case 1:
			return game.Min
		case 2:
			return game.Max
		}
	}
	return o
}

// chain is the Markov chain of a full positional choice: P and the expected one-step weight r.
func (b *bArena) chain(choice []int) ([][]*big.Rat, []*big.Rat) {
	n := b.n()
	P := make([][]*big.Rat, n)
	r := make([]*big.Rat, n)
	for v := 0; v < n; v++ {
		P[v] = make([]*big.Rat, n)
		for j := range P[v] {
			P[v][j] = new(big.Rat)
		}
		r[v] = new(big.Rat)
		if choice[v] >= 0 {
			e := b.out[v][choice[v]]
			P[v][e.to].Add(P[v][e.to], big.NewRat(1, 1))
			r[v].Set(e.w)
			continue
		}
		for _, e := range b.out[v] {
			P[v][e.to].Add(P[v][e.to], e.p)
			r[v].Add(r[v], new(big.Rat).Mul(e.p, e.w))
		}
	}
	return P, r
}

// reachSet: vertices from which some vertex of goal is reachable in P's support graph.
func reachSet(P [][]*big.Rat, goal map[int]bool) map[int]bool {
	n := len(P)
	z := map[int]bool{}
	for g := range goal {
		z[g] = true
	}
	for changed := true; changed; {
		changed = false
		for u := 0; u < n; u++ {
			if z[u] {
				continue
			}
			for v := 0; v < n; v++ {
				if P[u][v].Sign() > 0 && z[v] {
					z[u], changed = true, true
					break
				}
			}
		}
	}
	return z
}

// reachProb is the probability of eventually visiting goal (time 0 included).
func reachProb(P [][]*big.Rat, goal map[int]bool) []*big.Rat {
	n := len(P)
	z := reachSet(P, goal)
	var U []int
	pos := map[int]int{}
	for u := 0; u < n; u++ {
		if z[u] && !goal[u] {
			pos[u] = len(U)
			U = append(U, u)
		}
	}
	x := make([]*big.Rat, n)
	for u := 0; u < n; u++ {
		x[u] = new(big.Rat)
		if goal[u] {
			x[u].SetInt64(1)
		}
	}
	if len(U) == 0 {
		return x
	}
	M := make([][]*big.Rat, len(U))
	rhs := make([]*big.Rat, len(U))
	for i, u := range U {
		M[i] = make([]*big.Rat, len(U))
		for j, w := range U {
			M[i][j] = new(big.Rat).Neg(P[u][w])
			if i == j {
				M[i][j].Add(M[i][j], big.NewRat(1, 1))
			}
		}
		rhs[i] = new(big.Rat)
		for g := range goal {
			rhs[i].Add(rhs[i], P[u][g])
		}
	}
	sol := solveLinear(M, rhs)
	for i, u := range U {
		x[u] = sol[i]
	}
	return x
}

// bsccs returns the bottom strongly connected components of P's support graph.
func bsccs(P [][]*big.Rat) [][]int {
	n := len(P)
	fwd := make([]map[int]bool, n)
	for u := 0; u < n; u++ {
		fwd[u] = map[int]bool{u: true}
		stack := []int{u}
		for len(stack) > 0 {
			x := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			for y := 0; y < n; y++ {
				if P[x][y].Sign() > 0 && !fwd[u][y] {
					fwd[u][y] = true
					stack = append(stack, y)
				}
			}
		}
	}
	seen := map[int]bool{}
	var out [][]int
	for u := 0; u < n; u++ {
		if seen[u] {
			continue
		}
		bottom := true // u is recurrent iff everything reachable from u reaches back to u
		for v := range fwd[u] {
			if !fwd[v][u] {
				bottom = false
				break
			}
		}
		if !bottom {
			continue
		}
		var c []int
		for v := 0; v < n; v++ {
			if fwd[u][v] {
				c = append(c, v)
				seen[v] = true
			}
		}
		out = append(out, c)
	}
	return out
}

// gain is the expected long-run average weight from every vertex (liminf = lim almost surely on a finite chain).
func gain(P [][]*big.Rat, r []*big.Rat) []*big.Rat {
	n := len(P)
	g := make([]*big.Rat, n)
	rec := map[int]bool{}
	for _, c := range bsccs(P) {
		k := len(c)
		// pi (P_CC - I) = 0, sum pi = 1: rows are equations over unknowns pi_c
		M := make([][]*big.Rat, k)
		rhs := make([]*big.Rat, k)
		for i := 0; i < k; i++ { // equation for column c[i]
			M[i] = make([]*big.Rat, k)
			for j := 0; j < k; j++ {
				M[i][j] = new(big.Rat).Set(P[c[j]][c[i]])
				if i == j {
					M[i][j].Sub(M[i][j], big.NewRat(1, 1))
				}
			}
			rhs[i] = new(big.Rat)
		}
		for j := 0; j < k; j++ {
			M[k-1][j] = big.NewRat(1, 1)
		}
		rhs[k-1] = big.NewRat(1, 1)
		pi := solveLinear(M, rhs)
		gc := new(big.Rat)
		for j := 0; j < k; j++ {
			gc.Add(gc, new(big.Rat).Mul(pi[j], r[c[j]]))
		}
		for _, v := range c {
			g[v] = gc
			rec[v] = true
		}
	}
	var T []int
	for u := 0; u < n; u++ {
		if !rec[u] {
			T = append(T, u)
		}
	}
	if len(T) == 0 {
		return g
	}
	M := make([][]*big.Rat, len(T))
	rhs := make([]*big.Rat, len(T))
	for i, u := range T {
		M[i] = make([]*big.Rat, len(T))
		for j, w := range T {
			M[i][j] = new(big.Rat).Neg(P[u][w])
			if i == j {
				M[i][j].Add(M[i][j], big.NewRat(1, 1))
			}
		}
		rhs[i] = new(big.Rat)
		for v := 0; v < n; v++ {
			if rec[v] {
				rhs[i].Add(rhs[i], new(big.Rat).Mul(P[u][v], g[v]))
			}
		}
	}
	sol := solveLinear(M, rhs)
	for i, u := range T {
		g[u] = sol[i]
	}
	return g
}

// eval is the value vector of the full positional choice for objective o.
func (b *bArena) eval(choice []int, o bObjective) []*big.Rat {
	n := b.n()
	P, r := b.chain(choice)
	switch o.kind {
	case game.Discounted:
		M := make([][]*big.Rat, n)
		for i := range M {
			M[i] = make([]*big.Rat, n)
			for j := range M[i] {
				M[i][j] = new(big.Rat).Mul(o.lambda, P[i][j])
				M[i][j].Neg(M[i][j])
				if i == j {
					M[i][j].Add(M[i][j], big.NewRat(1, 1))
				}
			}
		}
		return solveLinear(M, r)
	case game.MeanPayoff:
		return gain(P, r)
	case game.Reachability, game.StochasticReach:
		return reachProb(P, o.target)
	case game.Safety:
		bad := map[int]bool{}
		for v := 0; v < n; v++ {
			if !o.target[v] {
				bad[v] = true
			}
		}
		x := reachProb(P, bad)
		for i := range x {
			x[i] = new(big.Rat).Sub(big.NewRat(1, 1), x[i])
		}
		return x
	case game.Parity, game.Buchi, game.CoBuchi:
		val := make([]*big.Rat, n)
		for s := 0; s < n; s++ {
			pos := map[int]int{}
			var path []int
			v := s
			for {
				if _, ok := pos[v]; ok {
					break
				}
				pos[v] = len(path)
				path = append(path, v)
				if choice[v] < 0 {
					panic("parity brute force on an unresolved random vertex")
				}
				v = b.out[v][choice[v]].to
			}
			cycle := path[pos[v]:]
			win := false
			switch o.kind {
			case game.Parity:
				mx := -1
				for _, u := range cycle {
					mx = max(mx, b.prio[u])
				}
				win = mx%2 == 0
			case game.Buchi:
				for _, u := range cycle {
					win = win || o.target[u]
				}
			case game.CoBuchi:
				win = true
				for _, u := range cycle {
					win = win && o.target[u]
				}
			}
			val[s] = new(big.Rat)
			if win {
				val[s].SetInt64(1)
			}
		}
		return val
	}
	panic(o.kind)
}

// bruteResult is the brute force's answer.
type bruteResult struct {
	value      []*big.Rat
	maxVerts   []int
	minVerts   []int
	maxChoices [][]int // all positional choices of Max (indices into maxVerts' out lists)
	minChoices [][]int
	table      [][][]*big.Rat // table[i][j] = eval(maxChoices[i], minChoices[j])
	nOptMax    int
	nOptMin    int
}

func product(degs []int) [][]int {
	out := [][]int{{}}
	for _, d := range degs {
		var next [][]int
		for _, p := range out {
			for k := 0; k < d; k++ {
				q := append(append([]int{}, p...), k)
				next = append(next, q)
			}
		}
		out = next
	}
	return out
}

// pairs is the number of strategy pairs the brute force will evaluate.
func (b *bArena) pairs(resolve int) int {
	k := 1
	for v := range b.owner {
		if b.resolvedOwner(v, resolve) != game.Random {
			k *= len(b.out[v])
		}
	}
	return k
}

// brute solves the game by enumeration; it returns an error if max-min and min-max differ.
func (b *bArena) brute(o bObjective, resolve int) (*bruteResult, error) {
	n := b.n()
	res := &bruteResult{}
	var dMax, dMin []int
	for v := 0; v < n; v++ {
		switch b.resolvedOwner(v, resolve) {
		case game.Max:
			res.maxVerts = append(res.maxVerts, v)
			dMax = append(dMax, len(b.out[v]))
		case game.Min:
			res.minVerts = append(res.minVerts, v)
			dMin = append(dMin, len(b.out[v]))
		}
	}
	res.maxChoices, res.minChoices = product(dMax), product(dMin)
	res.table = make([][][]*big.Rat, len(res.maxChoices))
	for i, s := range res.maxChoices {
		res.table[i] = make([][]*big.Rat, len(res.minChoices))
		for j, t := range res.minChoices {
			choice := make([]int, n)
			for v := range choice {
				choice[v] = -1
			}
			for k, v := range res.maxVerts {
				choice[v] = s[k]
			}
			for k, v := range res.minVerts {
				choice[v] = t[k]
			}
			res.table[i][j] = b.eval(choice, o)
		}
	}
	low := res.lowOf
	up := res.upOf
	vlow := make([]*big.Rat, n)
	vup := make([]*big.Rat, n)
	for i := range res.maxChoices {
		l := low(i)
		for v := 0; v < n; v++ {
			if vlow[v] == nil || l[v].Cmp(vlow[v]) > 0 {
				vlow[v] = l[v]
			}
		}
	}
	for j := range res.minChoices {
		u := up(j)
		for v := 0; v < n; v++ {
			if vup[v] == nil || u[v].Cmp(vup[v]) < 0 {
				vup[v] = u[v]
			}
		}
	}
	for v := 0; v < n; v++ {
		if vlow[v].Cmp(vup[v]) != 0 {
			return nil, fmt.Errorf("no positional saddle at %d: maxmin %s minmax %s", v, vlow[v].RatString(), vup[v].RatString())
		}
	}
	res.value = vlow
	for i := range res.maxChoices {
		if eqVec(low(i), vlow) {
			res.nOptMax++
		}
	}
	for j := range res.minChoices {
		if eqVec(up(j), vup) {
			res.nOptMin++
		}
	}
	return res, nil
}

// lowOf is min over Min's choices of Max choice i's values (what that Max strategy guarantees).
func (r *bruteResult) lowOf(i int) []*big.Rat {
	n := len(r.table[i][0])
	out := make([]*big.Rat, n)
	for j := range r.minChoices {
		for v := 0; v < n; v++ {
			if out[v] == nil || r.table[i][j][v].Cmp(out[v]) < 0 {
				out[v] = r.table[i][j][v]
			}
		}
	}
	return out
}

// upOf is max over Max's choices of Min choice j's values.
func (r *bruteResult) upOf(j int) []*big.Rat {
	n := len(r.table[0][j])
	out := make([]*big.Rat, n)
	for i := range r.maxChoices {
		for v := 0; v < n; v++ {
			if out[v] == nil || r.table[i][j][v].Cmp(out[v]) > 0 {
				out[v] = r.table[i][j][v]
			}
		}
	}
	return out
}

func eqVec(a, b []*big.Rat) bool {
	for i := range a {
		if a[i].Cmp(b[i]) != 0 {
			return false
		}
	}
	return true
}

// choiceIndex maps a game.Strategy (edge indices) at verts to the brute force's choice indices; -1 if invalid.
func (b *bArena) choiceIndex(st game.Strategy, verts []int, choices [][]int) int {
	want := make([]int, len(verts))
	for k, v := range verts {
		want[k] = -1
		if v >= len(st) {
			return -1
		}
		for c, e := range b.out[v] {
			if e.gIdx == st[v] {
				want[k] = c
			}
		}
		if want[k] < 0 {
			return -1
		}
	}
	for i, c := range choices {
		same := true
		for k := range c {
			same = same && c[k] == want[k]
		}
		if same {
			return i
		}
	}
	return -1
}
