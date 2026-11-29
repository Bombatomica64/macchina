package game

// Qualitative objectives on the two-player view of an arena (Random vertices resolved by Options.RandomAs):
// linear-time attractors for reachability and safety, and Zielonka's recursive algorithm for parity, with Büchi
// and co-Büchi as parity with two priorities. All are classical; they are exact and produce positional winning
// strategies for both players.

// view is the two-player reading of an arena.
type view struct {
	a     *Arena
	owner []Owner // Max or Min
	preds [][]int // incoming edge indices
}

func newView(a *Arena, randomAs Owner) *view {
	w := &view{a: a, owner: make([]Owner, a.NumVertices()), preds: make([][]int, a.NumVertices())}
	for v := range w.owner {
		w.owner[v] = a.Owner(v)
		if w.owner[v] == Random {
			w.owner[v] = randomAs
		}
	}
	for e, ed := range a.edges {
		w.preds[ed.To] = append(w.preds[ed.To], e)
	}
	return w
}

func opponent(p Owner) Owner {
	if p == Max {
		return Min
	}
	return Max
}

// attractor returns the vertices of sub from which player p forces a visit to target (within sub), and p's
// attractor strategy there (an edge decreasing the attractor rank, recorded in strat at p's vertices outside
// target). Edges leaving sub are ignored. Linear in the size of sub.
func (w *view) attractor(sub, target []bool, p Owner, strat Strategy) []bool {
	attr, _ := w.attractorRanks(sub, target, p, strat)
	return attr
}

// attractorRanks is attractor that also returns each attracted vertex's rank: 0 on the target, otherwise one more
// than the successor that attracted it. p's strategy edge and every edge of an attracted opponent vertex (inside
// sub) lead to a strictly smaller rank (the queue is processed in nondecreasing rank order).
func (w *view) attractorRanks(sub, target []bool, p Owner, strat Strategy) ([]bool, []int) {
	n := len(sub)
	attr := make([]bool, n)
	rank := make([]int, n)
	count := make([]int, n)
	for v := 0; v < n; v++ {
		if !sub[v] {
			continue
		}
		for _, e := range w.a.out[v] {
			if sub[w.a.edges[e].To] {
				count[v]++
			}
		}
	}
	queue := make([]int, 0, n)
	for v := 0; v < n; v++ {
		if sub[v] && target[v] {
			attr[v] = true
			queue = append(queue, v)
		}
	}
	for len(queue) > 0 {
		x := queue[0]
		queue = queue[1:]
		for _, e := range w.preds[x] {
			u := w.a.edges[e].From
			if !sub[u] || attr[u] {
				continue
			}
			if w.owner[u] == p {
				attr[u], rank[u] = true, rank[x]+1
				if strat != nil {
					strat[u] = e
				}
				queue = append(queue, u)
			} else if count[u]--; count[u] == 0 {
				attr[u], rank[u] = true, rank[x]+1
				queue = append(queue, u)
			}
		}
	}
	return attr, rank
}

// stayIn sets strat at p's vertices of region to an edge staying in region (where one exists).
func (w *view) stayIn(region []bool, p Owner, strat Strategy) {
	for v, in := range region {
		if !in || w.owner[v] != p {
			continue
		}
		for _, e := range w.a.out[v] {
			if region[w.a.edges[e].To] {
				strat[v] = e
				break
			}
		}
	}
}

// fill completes a strategy with the first edge at the player's vertices where it does not choose yet.
func (w *view) fill(s Strategy, p Owner) {
	for v := range s {
		if w.owner[v] == p && s[v] < 0 {
			s[v] = w.a.out[v][0]
		}
	}
}

func setOf(n int, vs []int) []bool {
	s := make([]bool, n)
	for _, v := range vs {
		s[v] = true
	}
	return s
}

func all(n int) []bool {
	s := make([]bool, n)
	for i := range s {
		s[i] = true
	}
	return s
}

func not(s []bool) []bool {
	out := make([]bool, len(s))
	for i, x := range s {
		out[i] = !x
	}
	return out
}

func (w *view) solution(win []bool, smax, smin Strategy) *Solution {
	w.fill(smax, Max)
	w.fill(smin, Min)
	return &Solution{Values: values01(win), MaxStrategy: smax, MinStrategy: smin}
}

// solveQualitative solves reachability, safety, Büchi, co-Büchi or parity on the two-player reading of a (Random
// vertices resolved by opt.Chance) and attaches the certificate: parity_regions for the parity kinds, gain_bias
// of the mean-payoff encoding (its biases found by one feasibility LP per side) for reachability and safety.
func solveQualitative(a *Arena, obj Objective, opt Options) (*Solution, error) {
	b := a
	if !a.Deterministic() {
		b = a.twoPlayer(opt.Chance.owner())
	}
	w := newView(b, Min)
	n := b.NumVertices()
	smax, smin := newStrategy(n), newStrategy(n)
	var s *Solution
	// The gain_bias certificate of the mean-payoff encoding, in closed form from the attractor ranks (linear time;
	// the general LP route would cost two LPs over every vertex). With K the largest rank:
	//   reachability: h_lower = K - rank on the winning region, 0 elsewhere (each step Max's strategy or any Min
	//     move takes toward the target lowers the rank, paying for the reward 0); h_upper = 0.
	//   safety: h_lower = 0; h_upper = rank of Min's attractor to the unsafe set on the losing region (each step
	//     loses a reward 1 against the rank) and K on the winning region.
	hl, hu := zeroVec(n), zeroVec(n)
	switch obj.Kind {
	case Reachability:
		win, rank := w.attractorRanks(all(n), setOf(n, obj.Target), Max, smax)
		w.stayIn(not(win), Min, smin)
		s = w.solution(win, smax, smin)
		k := maxRank(win, rank)
		for v := range hl {
			if win[v] {
				hl[v].SetInt64(int64(k - rank[v]))
			}
		}
	case Safety:
		lose, rank := w.attractorRanks(all(n), not(setOf(n, obj.Target)), Min, smin)
		win := not(lose)
		w.stayIn(win, Max, smax)
		s = w.solution(win, smax, smin)
		k := maxRank(lose, rank)
		for v := range hu {
			if lose[v] {
				hu[v].SetInt64(int64(rank[v]))
			} else {
				hu[v].SetInt64(int64(k))
			}
		}
	default:
		strat := newStrategy(n)
		winMax, _ := w.zielonka(all(n), priorities(b, obj), strat)
		for v := range strat {
			if w.owner[v] == Max {
				smax[v] = strat[v]
			} else {
				smin[v] = strat[v]
			}
		}
		s = w.solution(winMax, smax, smin)
		s.Certificate = Certificate{Kind: CertParityRegions}
		return s, nil
	}
	s.Certificate = Certificate{Kind: CertGainBias, HLower: hl, HUpper: hu}
	return s, nil
}

func maxRank(in []bool, rank []int) int {
	k := 0
	for v, x := range in {
		if x {
			k = max(k, rank[v])
		}
	}
	return k
}

// priorities returns the priority function of a parity-type objective: the vertices' own for parity, 2 on the
// target and 1 elsewhere for Büchi, 0 on the target and 1 elsewhere for co-Büchi (largest priority seen infinitely
// often even: Max wins).
func priorities(a *Arena, obj Objective) []int {
	n := a.NumVertices()
	pr := make([]int, n)
	t := setOf(n, obj.Target)
	for v := range pr {
		switch obj.Kind {
		case Buchi:
			pr[v] = 1
			if t[v] {
				pr[v] = 2
			}
		case CoBuchi:
			pr[v] = 1
			if t[v] {
				pr[v] = 0
			}
		default:
			pr[v] = a.Vertex(v).Priority
		}
	}
	return pr
}

func playerOf(priority int) Owner {
	if priority%2 == 0 {
		return Max
	}
	return Min
}

// zielonka solves the parity game on sub (a trap for both players: every vertex keeps an edge in sub) and returns
// the winning regions of Max and Min. strat receives, at every vertex of sub won by its owner, an edge of that
// owner's winning strategy (staying in sub); at vertices lost by their owner it may hold any edge of the vertex.
//
// Strategy assembly, with p the player of the top priority, U its vertices, A = Attr_p(U):
//   - Min-side (opponent o) wins nothing in sub \ A: p wins sub, with the subgame's strategy on sub \ A, the
//     attractor strategy on A \ U, and any edge in sub on U.
//   - otherwise B = Attr_o(W_o'): o wins B (the subgame's strategy on W_o', which the second recursion does not
//     touch, the attractor strategy on B \ W_o') plus its part of the solution of sub \ B; p wins the rest of it.
func (w *view) zielonka(sub []bool, pr []int, strat Strategy) (winMax, winMin []bool) {
	n := len(sub)
	top := -1
	for v := 0; v < n; v++ {
		if sub[v] {
			top = max(top, pr[v])
		}
	}
	if top < 0 {
		return make([]bool, n), make([]bool, n)
	}
	p := playerOf(top)
	o := opponent(p)
	u := make([]bool, n)
	for v := 0; v < n; v++ {
		u[v] = sub[v] && pr[v] == top
	}
	A := w.attractor(sub, u, p, strat)
	for v := 0; v < n; v++ {
		if u[v] && w.owner[v] == p {
			strat[v] = w.edgeInto(v, sub)
		}
	}
	rest := make([]bool, n)
	for v := 0; v < n; v++ {
		rest[v] = sub[v] && !A[v]
	}
	wMax, wMin := w.zielonka(rest, pr, strat)
	wo := wMin
	if o == Max {
		wo = wMax
	}
	if !anyTrue(wo) {
		pw := make([]bool, n)
		copy(pw, sub)
		if p == Max {
			return pw, make([]bool, n)
		}
		return make([]bool, n), pw
	}
	B := w.attractor(sub, wo, o, strat)
	rest2 := make([]bool, n)
	for v := 0; v < n; v++ {
		rest2[v] = sub[v] && !B[v]
	}
	wMax2, wMin2 := w.zielonka(rest2, pr, strat)
	for v := 0; v < n; v++ {
		if B[v] {
			if o == Max {
				wMax2[v] = true
			} else {
				wMin2[v] = true
			}
		}
	}
	return wMax2, wMin2
}

// edgeInto returns an edge of v into region (one exists in a trap).
func (w *view) edgeInto(v int, region []bool) int {
	for _, e := range w.a.out[v] {
		if region[w.a.edges[e].To] {
			return e
		}
	}
	return w.a.out[v][0]
}

func anyTrue(s []bool) bool {
	for _, x := range s {
		if x {
			return true
		}
	}
	return false
}
