package kvasir

import "fmt"

// The qualitative settlement game (games-kvasir.md): can the controller make the System come to rest again and again,
// against every admissible environment?
//
// The objective is the controller's: visit a settled state infinitely often (GF Settled; a settled state with no step
// left loops on itself, so a run that ends at rest satisfies it) and, with Safe, never visit a state that breaks an
// invariant or a settled condition. What the environment may do is the Fairness:
//
//   - Adversarial: anything. The environment may starve a queue or fail a command for ever where the System lets it.
//   - BusFair: System.Check's liveness assumption. Every queued event is eventually delivered and every run takes its
//     next step (each a generalized Büchi obligation: infinitely often not pending, or answered); failures are
//     bounded by Faults (the arena built live). The environment wins a play that avoids rest for ever while meeting
//     every obligation (or that reaches a bad state).
//   - StrongFair: CheckWhole's assumption ("every outcome of a command taken in time"). Every environment edge out of
//     a state visited infinitely often is taken infinitely often (strong transition fairness). The environment's and
//     chance's vertices are then random vertices of a Markov decision process: the controller wins under strong
//     transition fairness exactly where it wins with probability 1 (games-kvasir.md, the reduction).
//
// All three are solved by attractors (linear time each; the outer loops at most the number of vertices): no LP is
// needed for a qualitative objective. The controller has positional winning strategies in all three (a Rabin
// condition for the first two, almost-sure Büchi in an MDP for the third), so a strategy is a choice per choice
// vertex.

// Fairness is what the environment is assumed to do (see above).
type Fairness uint8

const (
	// Adversarial: no assumption.
	Adversarial Fairness = iota
	// BusFair: System.Check's liveness assumption (the arena must be built live).
	BusFair
	// StrongFair: CheckWhole's assumption, strong transition fairness of every environment edge.
	StrongFair
)

func (f Fairness) String() string { return [...]string{"adversarial", "bus-fair", "strong-fair"}[f] }

// Settlement is the solved settlement game.
type Settlement struct {
	Fair Fairness
	Safe bool
	// Win[v]: the controller wins from v.
	Win []bool
	// Strategy[v] is, for a controller vertex v in Win, the index of its edge (Arena.Out[v]) the controller takes;
	// -1 elsewhere.
	Strategy []int
	// Cert proves the vertices outside Win lost (CheckSettlement checks it, and Strategy for Win).
	Cert LossCertificate
}

// LossCertificate proves the controller loses outside Win.
//
// Adversarial and BusFair: the environment's winning region in layers. Layer 0 is the bad states (with Safe). A layer
// j ≥ 1 has a core, where the environment keeps the play for ever away from rest while meeting every obligation, and an
// attractor part, from which it forces the play into the core or a lower layer; Rank orders the attractor part and
// ObRank, per obligation, the core (0 where the obligation is not pending; the environment brings each one down in
// turn). StrongFair: Removed[v] is the round of the fixpoint νY.μX that removed v (-1: a bad state), each round's
// removal checkable in one step.
type LossCertificate struct {
	Layer  []int
	Core   []bool
	Rank   []int
	ObRank [][]int // [obligation][vertex], BusFair only
	// Removed: StrongFair only.
	Removed []int
}

// preds are each vertex's incoming edges.
type pred struct{ from, k int }

func (a *Arena) preds() [][]pred {
	p := make([][]pred, len(a.V))
	for v, out := range a.Out {
		for k, e := range out {
			p[e.To] = append(p[e.To], pred{v, k})
		}
	}
	return p
}

// attractor is the set from which the player who owns the vertices where mine(v) holds forces, within the subgame
// in, reaching base or taking an edge good(v, k): each vertex's rank (0 for base, -1 outside). A vertex not mine
// joins when every one of its edges inside in is good or leads into the set. The ranks are the steps the player needs
// (it moves to a lower rank or along a good edge).
func (a *Arena) attractor(pr [][]pred, in, base []bool, good func(v, k int) bool, mine func(v int) bool) []int {
	n := len(a.V)
	rank := make([]int, n)
	cnt := make([]int, n)
	queue := make([]int, 0, n)
	for v := range n {
		rank[v] = -1
		if !in[v] {
			continue
		}
		if base[v] {
			rank[v] = 0
			queue = append(queue, v)
		}
	}
	for v := range n {
		if !in[v] || rank[v] == 0 {
			continue
		}
		anyGood, c, inside := false, 0, 0
		for k, e := range a.Out[v] {
			if !in[e.To] {
				continue
			}
			inside++
			if good != nil && good(v, k) {
				anyGood = true
			} else {
				c++
			}
		}
		cnt[v] = c
		if inside > 0 && (mine(v) && anyGood || !mine(v) && c == 0) {
			rank[v] = 1
			queue = append(queue, v)
		}
	}
	for h := 0; h < len(queue); h++ {
		u := queue[h]
		for _, p := range pr[u] {
			v := p.from
			if !in[v] || rank[v] >= 0 || good != nil && good(v, p.k) {
				continue
			}
			if mine(v) {
				rank[v] = rank[u] + 1
				queue = append(queue, v)
			} else if cnt[v]--; cnt[v] == 0 {
				rank[v] = rank[u] + 1
				queue = append(queue, v)
			}
		}
	}
	return rank
}

// SolveSettlement solves the settlement game on a (built live for BusFair).
func SolveSettlement(a *Arena, fair Fairness, safe bool) (*Settlement, error) {
	if fair == StrongFair {
		return solveStrong(a, safe), nil
	}
	return solveBuchi(a, fair == BusFair, safe), nil
}

func isCtrl(a *Arena) func(int) bool  { return func(v int) bool { return a.V[v].Owner == Max } }
func notCtrl(a *Arena) func(int) bool { return func(v int) bool { return a.V[v].Owner != Max } }

// solveBuchi: the controller's GF Settled (and safety) against an environment, Adversarial or BusFair (chance as the
// environment). The environment's winning region grows by layers: Attr_env(bad), then repeatedly the attractor of a
// core (envCore) found in what is left, until none is.
func solveBuchi(a *Arena, busFair bool, safe bool) *Settlement {
	n := len(a.V)
	pr := a.preds()
	sol := &Settlement{Fair: Adversarial, Safe: safe, Win: make([]bool, n), Strategy: make([]int, n)}
	if busFair {
		sol.Fair = BusFair
	}
	obs := 0
	if busFair {
		obs = len(a.Obligations)
	}
	cert := LossCertificate{Layer: make([]int, n), Core: make([]bool, n), Rank: make([]int, n)}
	if busFair {
		cert.ObRank = make([][]int, obs)
		for c := range obs {
			cert.ObRank[c] = make([]int, n)
		}
	}
	all := make([]bool, n)
	for v := range n {
		all[v] = true
		cert.Layer[v] = -1
		sol.Strategy[v] = -1
	}
	env := make([]bool, n) // the environment's winning region so far
	layer := 0
	addAttr := func(core []bool) {
		r := a.attractor(pr, all, orSets(env, core), nil, notCtrl(a))
		for v := range n {
			if r[v] >= 0 && !env[v] {
				env[v] = true
				cert.Layer[v] = layer
				cert.Core[v] = core[v]
				if !core[v] {
					cert.Rank[v] = r[v]
				}
			}
		}
		layer++
	}
	bad := make([]bool, n)
	if safe {
		for v := range n {
			bad[v] = a.V[v].Bad
		}
	}
	addAttr(bad) // layer 0: the bad states (core: bad, so trivially won) and their attractor
	for {
		g := notSet(env)
		core, strat, obRank := a.envCore(pr, g, obs)
		if core == nil {
			// the controller wins all of g, with strat
			for v := range n {
				if g[v] {
					sol.Win[v] = true
					sol.Strategy[v] = strat[v]
				}
			}
			break
		}
		for c := range obs {
			for v := range n {
				if core[v] {
					cert.ObRank[c][v] = obRank[c][v]
				}
			}
		}
		addAttr(core)
	}
	sol.Cert = cert
	return sol
}

// envCore finds, in the subgame g (an environment trap: the environment's vertices have every edge in g), a nonempty
// region where the environment keeps the play away from rest for ever while meeting each of the first obs
// obligations infinitely often, with the ranks that show it; nil when there is none, and then the controller's
// positional strategy winning all of g (to rest, or into a region where it keeps some obligation pending and
// unanswered for ever).
func (a *Arena) envCore(pr [][]pred, g []bool, obs int) (core []bool, strat []int, obRank [][]int) {
	n := len(a.V)
	strat = make([]int, n)
	for v := range strat {
		strat[v] = -1
	}
	settled := make([]bool, n)
	for v := range n {
		settled[v] = g[v] && a.V[v].Kind == StateVertex && a.V[v].Settled
	}
	ctrl := make([]bool, n) // the controller's region within g
	// setStrat records the controller's moves of an attractor: to a lower rank (or the base's own move, kept)
	setStrat := func(r []int, in []bool) {
		for v := range n {
			if r[v] <= 0 || a.V[v].Owner != Max || strat[v] >= 0 {
				continue
			}
			for k, e := range a.Out[v] {
				if in[e.To] && r[e.To] >= 0 && r[e.To] < r[v] {
					strat[v] = k
					break
				}
			}
		}
	}
	r := a.attractor(pr, g, settled, nil, isCtrl(a))
	for v := range n {
		ctrl[v] = r[v] >= 0
	}
	setStrat(r, g)
	for {
		h := andNot(g, ctrl)
		if isEmpty(h) {
			return nil, strat, nil
		}
		obRank = make([][]int, obs)
		grew := false
		for c := 0; c < obs && !grew; c++ {
			base := make([]bool, n)
			for v := range n {
				base[v] = h[v] && a.Pending[v]&(1<<c) == 0
			}
			good := func(v, k int) bool { return a.Out[v][k].Answers&(1<<c) != 0 }
			rc := a.attractor(pr, h, base, good, notCtrl(a))
			obRank[c] = rc
			b := make([]bool, n) // the controller keeps c pending and unanswered here for ever
			any := false
			for v := range n {
				if h[v] && rc[v] < 0 {
					b[v], any = true, true
				}
			}
			if !any {
				continue
			}
			// in b: the controller avoids c's answering edges and the environment's attractor
			for v := range n {
				if !b[v] || a.V[v].Owner != Max {
					continue
				}
				for k, e := range a.Out[v] {
					if (b[e.To] || ctrl[e.To]) && !good(v, k) {
						strat[v] = k
						break
					}
				}
			}
			r := a.attractor(pr, g, orSets(ctrl, b), nil, isCtrl(a))
			for v := range n {
				ctrl[v] = ctrl[v] || r[v] >= 0
			}
			setStrat(r, g)
			grew = true
		}
		if !grew {
			return h, nil, obRank
		}
	}
}

// solveStrong: almost-sure Büchi(Settled) (and safety) in the MDP where every vertex but the controller's is random:
// Win = νY. μX. Y ∩ [(Settled ∩ APre(Y)) ∪ PPre(Y, X)], APre(Y) = Max: some edge into Y, Random: every edge into Y;
// PPre(Y, X) = Max: some edge into X, Random: every edge into Y and some into X.
func solveStrong(a *Arena, safe bool) *Settlement {
	n := len(a.V)
	pr := a.preds()
	sol := &Settlement{Fair: StrongFair, Safe: safe, Win: make([]bool, n), Strategy: make([]int, n)}
	removed := make([]int, n)
	y := make([]bool, n)
	for v := range n {
		sol.Strategy[v] = -1
		y[v] = !(safe && a.V[v].Bad)
		if !y[v] {
			removed[v] = -1
		}
	}
	for round := 0; ; round++ {
		closed := make([]bool, n) // random vertices with every edge into Y
		in := make([]bool, n)
		base := make([]bool, n)
		for v := range n {
			if !y[v] {
				continue
			}
			closed[v] = true
			for _, e := range a.Out[v] {
				if !y[e.To] {
					closed[v] = false
					break
				}
			}
			in[v] = a.V[v].Owner == Max || closed[v]
			base[v] = in[v] && a.V[v].Owner != Max && a.V[v].Kind == StateVertex && a.V[v].Settled
		}
		r := a.attractor(pr, in, base, nil, func(int) bool { return true })
		same := true
		for v := range n {
			if y[v] && r[v] < 0 {
				y[v], same = false, false
				removed[v] = round
			}
		}
		if same {
			for v := range n {
				sol.Win[v] = y[v]
				if !y[v] || a.V[v].Owner != Max {
					continue
				}
				for k, e := range a.Out[v] {
					if r[e.To] >= 0 && r[e.To] < r[v] {
						sol.Strategy[v] = k
						break
					}
				}
			}
			break
		}
	}
	for v := range n {
		if sol.Win[v] {
			removed[v] = n + 1
		}
	}
	sol.Cert = LossCertificate{Removed: removed}
	return sol
}

func orSets(a, b []bool) []bool {
	out := make([]bool, len(a))
	for i := range a {
		out[i] = a[i] || b[i]
	}
	return out
}

func andNot(a, b []bool) []bool {
	out := make([]bool, len(a))
	for i := range a {
		out[i] = a[i] && !b[i]
	}
	return out
}

func notSet(a []bool) []bool {
	out := make([]bool, len(a))
	for i := range a {
		out[i] = !a[i]
	}
	return out
}

func isEmpty(a []bool) bool {
	for _, x := range a {
		if x {
			return false
		}
	}
	return true
}

// Wins says whether the controller wins from every initial state.
func (s *Settlement) Wins(a *Arena) bool {
	for _, v := range a.Init {
		if !s.Win[v] {
			return false
		}
	}
	return true
}

func (s *Settlement) String() string {
	w := 0
	for _, x := range s.Win {
		if x {
			w++
		}
	}
	return fmt.Sprintf("settlement (%s, safe %v): the controller wins %d of %d vertices", s.Fair, s.Safe, w, len(s.Win))
}
