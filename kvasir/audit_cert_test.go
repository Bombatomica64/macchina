package kvasir

// Audit (splp/audit-games): the certificate checkers against forged certificates. The existing tests plant one kind
// of mistake each (a winning bit flipped, a value moved by 1/7 or 1/9). These forge certificates that are internally
// consistent: the solver's own answer for a nearby arena (an edge moved or dropped, an owner, a settled or bad mark,
// a pending or answering bit, a target changed), checked against the original arena, plus random strategy and rank
// changes. The property is the checkers' contract: accepted ⇒ the claim is true (the winning region and values exact,
// the strategies achieving them), judged by brute force. They also serve as the kill suite of the mutation run
// (scripts in the audit report).

import (
	"math/big"
	"math/rand/v2"
	"os"
	"slices"
	"testing"
)

// nearArena is a copy of a with one random change.
func nearArena(r *rand.Rand, a *Arena) *Arena {
	b := *a
	b.V = slices.Clone(a.V)
	b.Pending = slices.Clone(a.Pending)
	b.Out = make([][]GameEdge, len(a.Out))
	for v := range a.Out {
		b.Out[v] = slices.Clone(a.Out[v])
	}
	v := r.IntN(len(b.V))
	switch r.IntN(7) {
	case 0:
		if b.V[v].Kind == StateVertex {
			b.V[v].Settled = !b.V[v].Settled
		}
	case 1:
		b.V[v].Bad = !b.V[v].Bad
	case 2:
		if len(b.Out[v]) > 1 {
			k := r.IntN(len(b.Out[v]))
			b.Out[v] = slices.Delete(b.Out[v], k, k+1)
		}
	case 3:
		b.Out[v][r.IntN(len(b.Out[v]))].To = r.IntN(len(b.V))
	case 4:
		if b.V[v].Owner == Max {
			b.V[v].Owner = Min
		} else {
			b.V[v].Owner = Max
		}
	case 5:
		if len(b.Obligations) > 0 {
			b.Pending[v] ^= 1 << r.IntN(len(b.Obligations))
		}
	case 6:
		if len(b.Obligations) > 0 {
			b.Out[v][r.IntN(len(b.Out[v]))].Answers ^= 1 << r.IntN(len(b.Obligations))
		}
	}
	return &b
}

// forged are settlements to check against a: nearby arenas' solutions, and the true one perturbed.
func forged(r *rand.Rand, a *Arena, sol *Settlement) []*Settlement {
	var out []*Settlement
	for range 12 {
		b := nearArena(r, a)
		s, _ := SolveSettlement(b, sol.Fair, sol.Safe)
		// the strategy must index a's edges
		for v := range s.Strategy {
			if s.Strategy[v] >= len(a.Out[v]) {
				s.Strategy[v] = len(a.Out[v]) - 1
			}
		}
		out = append(out, s)
	}
	n := len(a.V)
	for range 12 {
		s := *sol
		s.Win, s.Strategy = slices.Clone(sol.Win), slices.Clone(sol.Strategy)
		c := sol.Cert
		c.Layer, c.Core, c.Rank, c.Removed = slices.Clone(c.Layer), slices.Clone(c.Core), slices.Clone(c.Rank), slices.Clone(c.Removed)
		c.ObRank = slices.Clone(c.ObRank)
		for i := range c.ObRank {
			c.ObRank[i] = slices.Clone(c.ObRank[i])
		}
		v := r.IntN(n)
		switch r.IntN(5) {
		case 4: // claim v lost, in no layer (as the winning vertices are)
			if s.Win[v] {
				s.Win[v], s.Strategy[v] = false, -1
				if c.Layer != nil {
					c.Layer[v], c.Core[v], c.Rank[v] = -1, false, 1
				}
				if c.Removed != nil {
					c.Removed[v] = n + 1
				}
			}
		case 0: // flip v and make its certificate entry look right
			s.Win[v] = !s.Win[v]
			if s.Win[v] {
				if c.Layer != nil {
					c.Layer[v] = -1
				}
				if c.Removed != nil {
					c.Removed[v] = n + 1
				}
				s.Strategy[v] = r.IntN(len(a.Out[v]))
			} else {
				if c.Layer != nil {
					c.Layer[v], c.Core[v], c.Rank[v] = 1+r.IntN(2), r.IntN(2) == 0, 1+r.IntN(n)
					for i := range c.ObRank {
						c.ObRank[i][v] = 1 + r.IntN(n)
					}
				}
				if c.Removed != nil {
					c.Removed[v] = r.IntN(n)
				}
				s.Strategy[v] = -1
			}
		case 1: // another strategy edge
			if a.V[v].Owner == Max && s.Win[v] {
				s.Strategy[v] = r.IntN(len(a.Out[v]))
			}
		case 2: // ranks moved
			if c.Rank != nil {
				c.Rank[v] = r.IntN(n + 1)
			}
			for i := range c.ObRank {
				c.ObRank[i][v] = r.IntN(n + 1)
			}
			if c.Removed != nil && !s.Win[v] {
				c.Removed[v] = r.IntN(n+2) - 1
			}
		case 3: // layers and cores moved
			if c.Layer != nil && !s.Win[v] {
				c.Layer[v] = r.IntN(3)
				c.Core[v] = !c.Core[v]
			}
		}
		s.Cert = c
		out = append(out, &s)
	}
	return out
}

func TestAuditForgedSettlementCertificates(t *testing.T) {
	accepted, rejected := 0, 0
	for seed := range auditSeeds(2000) {
		r := rand.New(rand.NewPCG(seed, 31))
		a := randomArena(r)
		for _, fair := range []Fairness{Adversarial, BusFair, StrongFair} {
			for _, safe := range []bool{false, true} {
				sol, _ := SolveSettlement(a, fair, safe)
				truth := bruteForce(a, fair, safe)
				for _, s := range forged(r, a, sol) {
					if CheckSettlement(a, s) != nil {
						rejected++
						continue
					}
					accepted++
					if !slices.Equal(s.Win, truth) {
						t.Fatalf("seed %d %s safe %v: accepted a wrong winning region %v (truth %v)", seed, fair, safe, s.Win, truth)
					}
					sigma := make([]int, len(a.V))
					for v := range sigma {
						if a.V[v].Owner == Max && s.Win[v] {
							sigma[v] = s.Strategy[v]
						}
					}
					w := onePlayer(a, sigma, fair, safe)
					for v := range w {
						if s.Win[v] && !w[v] {
							t.Fatalf("seed %d %s safe %v: accepted a strategy that loses from %d", seed, fair, safe, v)
						}
					}
				}
			}
		}
	}
	t.Logf("%d forged settlements accepted (each true), %d rejected", accepted, rejected)
}

// nearQ is a copy of q with one random change, still well formed.
func nearQ(r *rand.Rand, q *QArena, chance bool) *QArena {
	b := *q
	b.Owner, b.Target = slices.Clone(q.Owner), slices.Clone(q.Target)
	b.Out = make([][]QEdge, len(q.Out))
	for v := range q.Out {
		b.Out[v] = slices.Clone(q.Out[v])
	}
	n := len(b.Owner)
	v := r.IntN(n)
	switch r.IntN(5) {
	case 0:
		if b.Owner[v] != Random {
			b.Owner[v] = 1 - b.Owner[v]
		}
	case 1:
		if len(b.Out[v]) > 1 && b.Owner[v] != Random {
			k := r.IntN(len(b.Out[v]))
			b.Out[v] = slices.Delete(b.Out[v], k, k+1)
		}
	case 2:
		to := r.IntN(n)
		if !slices.ContainsFunc(b.Out[v], func(e QEdge) bool { return e.To == to }) {
			b.Out[v][r.IntN(len(b.Out[v]))].To = to
		}
	case 3:
		if b.Target[v] || len(b.Out[v]) == 1 && b.Out[v][0].To == v {
			b.Target[v] = !b.Target[v]
		}
	case 4:
		k := r.IntN(len(b.Out[v]))
		b.Out[v][k].Weight = big.NewRat(int64(r.IntN(7)-3), 1)
	}
	return &b
}

// restrictMax keeps, at each Max vertex, σ's edge only.
func restrictMax(q *QArena, sigma map[int]int) *QArena {
	b := *q
	b.Out = slices.Clone(q.Out)
	for v := range q.Owner {
		if q.Owner[v] != Max {
			continue
		}
		i := slices.IndexFunc(q.Out[v], func(e QEdge) bool { return e.To == sigma[v] })
		if i >= 0 {
			b.Out[v] = q.Out[v][i : i+1]
		}
	}
	return &b
}

func cloneOutcome(o QuantOutcome) QuantOutcome {
	c := QuantOutcome{Values: map[int]*big.Rat{}, StrategyMax: map[int]int{}, StrategyMin: map[int]int{}}
	for k, v := range o.Values {
		c.Values[k] = new(big.Rat).Set(v)
	}
	for k, v := range o.StrategyMax {
		c.StrategyMax[k] = v
	}
	for k, v := range o.StrategyMin {
		c.StrategyMin[k] = v
	}
	return c
}

// forgedQ are outcomes to check against q: nearby arenas' exact answers, and the true one perturbed.
func forgedQ(r *rand.Rand, q *QArena, ref QuantOutcome, chance bool, solve func(*QArena) (QuantOutcome, error)) []QuantOutcome {
	var out []QuantOutcome
	for range 8 {
		if o, err := solve(nearQ(r, q, chance)); err == nil {
			out = append(out, o)
		}
	}
	n := len(q.Owner)
	vals := []*big.Rat{new(big.Rat), big.NewRat(1, 2), big.NewRat(1, 1), big.NewRat(1, 3), big.NewRat(-1, 1), big.NewRat(2, 1)}
	for range 8 {
		o := cloneOutcome(ref)
		v := r.IntN(n)
		switch r.IntN(4) {
		case 0:
			o.Values[v] = vals[r.IntN(len(vals))]
		case 1:
			e := q.Out[v][r.IntN(len(q.Out[v]))]
			if q.Owner[v] == Max {
				o.StrategyMax[v] = e.To
			} else if q.Owner[v] == Min {
				o.StrategyMin[v] = e.To
			}
		case 2: // a value and the strategy towards a successor with that value
			e := q.Out[v][r.IntN(len(q.Out[v]))]
			o.Values[v] = new(big.Rat).Set(ref.Values[e.To])
			if q.Owner[v] == Max {
				o.StrategyMax[v] = e.To
			} else if q.Owner[v] == Min {
				o.StrategyMin[v] = e.To
			}
		case 3: // every value raised to the largest
			top := new(big.Rat)
			for _, x := range ref.Values {
				if x.Cmp(top) > 0 {
					top = x
				}
			}
			for u := range n {
				if !q.Target[u] {
					o.Values[u] = top
				}
			}
		}
		out = append(out, o)
	}
	return out
}

func sameValues(n int, a, b map[int]*big.Rat) bool {
	for v := range n {
		if a[v] == nil || b[v] == nil || a[v].Cmp(b[v]) != 0 {
			return false
		}
	}
	return true
}

func TestAuditForgedReachCertificates(t *testing.T) {
	accepted, rejected := 0, 0
	for seed := range auditSeeds(1500) {
		r := rand.New(rand.NewPCG(seed, 37))
		q := randomQ(r, r.IntN(2) == 0, true)
		for v := range q.Target {
			if q.Target[v] {
				q.Out[v] = []QEdge{{To: v, Weight: new(big.Rat), Prob: q.Out[v][0].Prob}}
				if q.Owner[v] == Random {
					q.Out[v][0].Prob = big.NewRat(1, 1)
				}
			}
		}
		solve := func(b *QArena) (QuantOutcome, error) { return brute{}.StochasticReach(b.Conv(), targets(b)) }
		ref, _ := solve(q)
		for _, o := range forgedQ(r, q, ref, true, solve) {
			if CheckReach(q, o) != nil {
				rejected++
				continue
			}
			accepted++
			n := len(q.Owner)
			if !sameValues(n, o.Values, ref.Values) {
				t.Fatalf("seed %d: accepted wrong values %v (truth %v)", seed, o.Values, ref.Values)
			}
			g, _ := solve(restrictMax(q, o.StrategyMax))
			if !sameValues(n, g.Values, ref.Values) {
				t.Fatalf("seed %d: accepted a Max strategy guaranteeing %v, not %v", seed, g.Values, ref.Values)
			}
		}
	}
	t.Logf("%d forged reachability outcomes accepted (each true), %d rejected", accepted, rejected)
}

func TestAuditForgedMeanPayoffCertificates(t *testing.T) {
	accepted, rejected := 0, 0
	for seed := range auditSeeds(1500) {
		r := rand.New(rand.NewPCG(seed, 41))
		q := randomQ(r, false, false)
		solve := func(b *QArena) (QuantOutcome, error) { return brute{}.MeanPayoff(b.Conv()) }
		ref, _ := solve(q)
		for _, o := range forgedQ(r, q, ref, false, solve) {
			if CheckMeanPayoff(q, o) != nil {
				rejected++
				continue
			}
			accepted++
			n := len(q.Owner)
			if !sameValues(n, o.Values, ref.Values) {
				t.Fatalf("seed %d: accepted wrong values %v (truth %v)", seed, o.Values, ref.Values)
			}
			g, _ := solve(restrictMax(q, o.StrategyMax))
			if !sameValues(n, g.Values, ref.Values) {
				t.Fatalf("seed %d: accepted a Max strategy guaranteeing %v, not %v", seed, g.Values, ref.Values)
			}
		}
	}
	t.Logf("%d forged mean-payoff outcomes accepted (each true), %d rejected", accepted, rejected)
}

// auditSeeds is n, or a quarter of it with AUDIT_QUICK set (the mutation run).
func auditSeeds(n uint64) uint64 {
	if os.Getenv("AUDIT_QUICK") != "" {
		return n / 4
	}
	return n
}

// The Max vertex's lower bound (value ≤ its strategy's successor) is the only check that rejects these two forgeries
// (the random fuzzing above did not reach them in the mutation run): a correct value with a strategy that guarantees
// less, and a value raised above every successor's. Without it CheckReach accepts both.
func TestAuditReachMaxLowerBoundIsNeeded(t *testing.T) {
	half, quarter := big.NewRat(1, 2), big.NewRat(1, 4)
	q := qa([]Owner{Max, Random, Random, Min, Min}, map[int][]QEdge{
		0: {{To: 1}, {To: 2}},
		1: {{To: 3, Prob: half}, {To: 4, Prob: half}},
		2: {{To: 3, Prob: quarter}, {To: 4, Prob: big.NewRat(3, 4)}},
		3: {{To: 3}}, 4: {{To: 4}},
	})
	q.Target[3] = true
	ref, _ := brute{}.StochasticReach(q.Conv(), targets(q))
	if err := CheckReach(q, ref); err != nil || ref.Values[0].Cmp(half) != 0 {
		t.Fatalf("reference: %v %v", err, ref.Values)
	}
	weak := cloneOutcome(ref)
	weak.StrategyMax[0] = 2
	high := cloneOutcome(ref)
	high.Values[0] = big.NewRat(1, 1)
	for name, o := range map[string]QuantOutcome{"a strategy worth 1/4 with the value 1/2": weak, "the value 1 above both successors": high} {
		if err := CheckReach(q, o); err == nil {
			t.Errorf("%s accepted", name)
		}
	}
}
