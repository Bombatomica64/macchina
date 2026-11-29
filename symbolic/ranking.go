package symbolic

import (
	"fmt"
	"math/big"
	"slices"
)

// Ranking functions, by LP (no bilinear step: the invariant is fixed before, so each transition's premise is a
// fixed polyhedron and the affine Farkas lemma turns "f decreases on it" into linear constraints on f's coefficients
// and the multipliers together).
//
// lexRanking is the synthesis of Alias, Darte, Feautrier and Gonnord (SAS 2010): at each level one LP finds an affine
// f per location that is ≥ 0 before, and does not increase along, every transition still unranked, and decreases by
// δ_t ∈ [0, 1] along t, maximizing Σ δ_t. The transitions any such f can decrease strictly can all be decreased by
// one f (a sum of solutions, scaled), so the optimum has δ_t = 1 on exactly them: they get this level and leave. It
// stops when every transition is ranked (a lexicographic linear ranking function exists; Proven) or a level ranks
// none (none exists for this invariant; Unknown). Complete for lexicographic affine ranking functions over the
// rationals, at the given invariant.
//
// boundedRanking is one level with δ = 1 everywhere, f ≥ 0 before every transition into the target too, and f + 1 ≤
// Within at every initial state: then every execution reaches the target within Within events (Termination).

// lpb builds an LP over named unknowns: rows Σ coef·u ≤ b.
type lpb struct {
	n    int
	rows []map[int]*big.Rat
	b    []*big.Rat
	obj  map[int]*big.Rat
}

func (l *lpb) fresh(k int) int { s := l.n; l.n += k; return s }

func (l *lpb) le(r map[int]*big.Rat, b *big.Rat) { l.rows, l.b = append(l.rows, r), append(l.b, b) }

func (l *lpb) eq(r map[int]*big.Rat, b *big.Rat) {
	l.le(r, b)
	n := map[int]*big.Rat{}
	for k, v := range r {
		n[k] = new(big.Rat).Neg(v)
	}
	l.le(n, new(big.Rat).Neg(b))
}

func (l *lpb) nonneg(u int) { l.le(map[int]*big.Rat{u: big.NewRat(-1, 1)}, new(big.Rat)) }

func addTo(r map[int]*big.Rat, k int, v *big.Rat) {
	if v.Sign() == 0 {
		return
	}
	if r[k] == nil {
		r[k] = new(big.Rat)
	}
	r[k].Add(r[k], v)
}

func (l *lpb) lp() LP {
	p := LP{A: [][]*big.Rat{}, B: l.b, C: zeros(l.n)}
	if p.B == nil {
		p.B = []*big.Rat{}
	}
	for _, r := range l.rows {
		a := zeros(l.n)
		for k, v := range r {
			a[k].Set(v)
		}
		p.A = append(p.A, a)
	}
	for k, v := range l.obj {
		p.C[k].Set(v)
	}
	return p
}

// fvars are the unknowns of f at each location: n coefficients then the constant.
type fvars map[string]int

// farkas adds "∀z ∈ premise: g·z ≤ h" as ∃y ≥ 0: yᵀA = g, yᵀb ≤ h, where g and h are given as linear forms in the
// unknowns (g[j] a form for coordinate j; h a form plus a constant hc).
func (l *lpb) farkas(premise []row, g []map[int]*big.Rat, h map[int]*big.Rat, hc *big.Rat) {
	y := l.fresh(len(premise))
	for i := range premise {
		l.nonneg(y + i)
	}
	for j := range g {
		r := map[int]*big.Rat{}
		for i, p := range premise {
			addTo(r, y+i, p.a[j])
		}
		for k, v := range g[j] {
			addTo(r, k, new(big.Rat).Neg(v))
		}
		l.eq(r, new(big.Rat))
	}
	r := map[int]*big.Rat{}
	for i, p := range premise {
		addTo(r, y+i, p.b)
	}
	for k, v := range h {
		addTo(r, k, new(big.Rat).Neg(v))
	}
	l.le(r, hc)
}

// decrease adds f_to(update(z)) − f_from(z) ≤ −d (d an unknown, or the constant dc when d < 0) over premise.
func (l *lpb) decrease(premise []row, up affine, f fvars, from, to string, n int, d int, dc *big.Rat) {
	g := make([]map[int]*big.Rat, n)
	for j := range n {
		g[j] = map[int]*big.Rat{}
		// (Lᵀ λ_to)_j − λ_from_j
		for k := range n {
			addTo(g[j], f[to]+k, up.lin[k][j])
		}
		addTo(g[j], f[from]+j, big.NewRat(-1, 1))
	}
	// h = −d − λ_to·c − λ_to0 + λ_from0
	h := map[int]*big.Rat{}
	hc := new(big.Rat)
	if d >= 0 {
		addTo(h, d, big.NewRat(-1, 1))
	} else {
		hc.Neg(dc)
	}
	for k := range n {
		addTo(h, f[to]+k, new(big.Rat).Neg(up.c[k]))
	}
	addTo(h, f[to]+n, big.NewRat(-1, 1))
	addTo(h, f[from]+n, big.NewRat(1, 1))
	l.farkas(premise, g, h, hc)
}

// bounded adds f_from(z) ≥ 0 over premise: −λ·z ≤ λ0.
func (l *lpb) bounded(premise []row, f fvars, from string, n int) {
	g := make([]map[int]*big.Rat, n)
	for j := range n {
		g[j] = map[int]*big.Rat{f[from] + j: big.NewRat(-1, 1)}
	}
	l.farkas(premise, g, map[int]*big.Rat{f[from] + n: big.NewRat(1, 1)}, new(big.Rat))
}

func (l *lpb) newF(m *Model, n int, target []string) fvars {
	f := fvars{}
	for _, loc := range m.Locations {
		if !slices.Contains(target, loc) {
			f[loc] = l.fresh(n + 1)
		}
	}
	return f
}

func readF(x []*big.Rat, f fvars, sp space) map[string]RatExpr {
	out := map[string]RatExpr{}
	n := len(sp.names)
	for loc, at := range f {
		e := RatExpr{C: map[string]string{}, K: x[at+n].RatString()}
		for j := range n {
			if x[at+j].Sign() != 0 {
				e.C[sp.names[j]] = x[at+j].RatString()
			}
		}
		out[loc] = e
	}
	return out
}

// rankable are the transitions a ranking must cover, and those that can never be taken (dead, with their Farkas
// certificate).
func (p *prover) rankable(m *Model, sp space, inv Invariant, target []string, into bool, out map[string]Multipliers) ([]int, error) {
	var ts []int
	for ti, t := range m.Transitions {
		if slices.Contains(target, t.From) || slices.Contains(target, t.To) && !into {
			continue
		}
		ok, cert, err := p.feasible(m.preRows(sp, inv, t), len(sp.names))
		if err != nil {
			return nil, err
		}
		if !ok {
			out[fmt.Sprintf("dead/%d", ti)] = *cert
			continue
		}
		ts = append(ts, ti)
	}
	return ts, nil
}

// lexRanking synthesizes a lexicographic ranking function, or says why not.
func (p *prover) lexRanking(m *Model, sp space, inv Invariant, target []string, out map[string]Multipliers) (*Termination, string, error) {
	n := len(sp.names)
	rest, err := p.rankable(m, sp, inv, target, false, out)
	if err != nil {
		return nil, "", err
	}
	tm := &Termination{Target: target, Level: make([]int, len(m.Transitions))}
	for i := range tm.Level {
		tm.Level[i] = -1
	}
	for len(rest) > 0 {
		l := &lpb{obj: map[int]*big.Rat{}}
		f := l.newF(m, n, target)
		delta := map[int]int{}
		for _, ti := range rest {
			t := m.Transitions[ti]
			pre := m.preRows(sp, inv, t)
			d := l.fresh(1)
			delta[ti] = d
			l.nonneg(d)
			l.le(map[int]*big.Rat{d: big.NewRat(1, 1)}, big.NewRat(1, 1))
			l.obj[d] = big.NewRat(1, 1)
			l.decrease(pre, sp.update(t.Update), f, t.From, t.To, n, d, nil)
			l.bounded(pre, f, t.From, n)
		}
		res, err := p.lp.Solve(l.lp())
		if err != nil {
			return nil, "", err
		}
		if res.Status != Optimal {
			return nil, "", fmt.Errorf("symbolic: ranking LP is %s", res.Status) // f = 0, δ = 0 is always feasible
		}
		var ranked, left []int
		for _, ti := range rest {
			if res.X[delta[ti]].Cmp(big.NewRat(1, 1)) == 0 {
				ranked = append(ranked, ti)
				tm.Level[ti] = len(tm.Levels)
			} else {
				left = append(left, ti)
			}
		}
		if len(ranked) == 0 {
			var names []string
			for _, ti := range rest {
				t := m.Transitions[ti]
				names = append(names, fmt.Sprintf("%d %s:%s→%s", ti, t.Event, t.From, t.To))
			}
			return nil, fmt.Sprintf("no affine ranking function decreases any of the transitions %v at level %d (at this invariant)",
				names, len(tm.Levels)), nil
		}
		tm.Levels = append(tm.Levels, readF(res.X, f, sp))
		rest = left
	}
	return tm, "", nil
}

// boundedRanking synthesizes one ranking function proving every execution reaches target within `within` events.
func (p *prover) boundedRanking(m *Model, sp space, inv Invariant, target []string, within Expr, out map[string]Multipliers) (*Termination, string, error) {
	n := len(sp.names)
	ts, err := p.rankable(m, sp, inv, target, true, out)
	if err != nil {
		return nil, "", err
	}
	l := &lpb{}
	f := l.newF(m, n, target)
	tm := &Termination{Target: target, Level: make([]int, len(m.Transitions)), Within: &within}
	for i := range tm.Level {
		tm.Level[i] = -1
	}
	for _, ti := range ts {
		t := m.Transitions[ti]
		pre := m.preRows(sp, inv, t)
		tm.Level[ti] = 0
		if !slices.Contains(target, t.To) {
			l.decrease(pre, sp.update(t.Update), f, t.From, t.To, n, -1, big.NewRat(1, 1))
		}
		l.bounded(pre, f, t.From, n)
	}
	// f_loc(z) + 1 ≤ within over each initial state: (λ − w)·z ≤ w0 − λ0 − 1
	w := sp.rows(Constraint{E: within})[0] // w.a·z − w.b is within
	for _, in := range m.Init {
		if slices.Contains(target, in.Loc) {
			continue
		}
		premise := m.initRows(sp, in)
		y := l.fresh(len(premise))
		for i := range premise {
			l.nonneg(y + i)
		}
		for j := range n {
			r := map[int]*big.Rat{}
			for i, pr := range premise {
				addTo(r, y+i, pr.a[j])
			}
			addTo(r, f[in.Loc]+j, big.NewRat(-1, 1))
			l.eq(r, new(big.Rat).Neg(w.a[j])) // Σ yᵢ aᵢⱼ − λⱼ = −wⱼ
		}
		r := map[int]*big.Rat{}
		for i, pr := range premise {
			addTo(r, y+i, pr.b)
		}
		addTo(r, f[in.Loc]+n, big.NewRat(1, 1)) // yᵀb + λ0 ≤ −w.b − 1  (within's constant is −w.b)
		l.le(r, new(big.Rat).Sub(new(big.Rat).Neg(w.b), big.NewRat(1, 1)))
	}
	res, err := p.lp.Solve(l.lp())
	if err != nil {
		return nil, "", err
	}
	if res.Status != Optimal {
		return nil, fmt.Sprintf("no affine ranking function bounds the events by %s (at this invariant)", within), nil
	}
	tm.Levels = []map[string]RatExpr{readF(res.X, f, sp)}
	return tm, "", nil
}

// terminationObligations are the obligations of tm (as CheckCertificate derives them), for the prover to certify.
func (m *Model) terminationObligations(sp space, inv Invariant, tm *Termination) ([]obligation, string) {
	n := len(sp.names)
	in := func(l string) bool { return slices.Contains(tm.Target, l) }
	fRow := func(e RatExpr) row { // f + 0 ≤ 0 as a row: a·z ≤ −K
		a := zeros(n)
		for v, s := range e.C {
			a[sp.index[v]].SetString(s)
		}
		k := new(big.Rat)
		if e.K != "" {
			k.SetString(e.K)
		}
		return row{a: a, b: k.Neg(k)}
	}
	comb := func(x, y row, sy int64) row {
		r := row{a: zeros(n), b: new(big.Rat).Add(x.b, new(big.Rat).Mul(big.NewRat(sy, 1), y.b))}
		for i := range r.a {
			r.a[i].Add(x.a[i], new(big.Rat).Mul(big.NewRat(sy, 1), y.a[i]))
		}
		return r
	}
	var obs []obligation
	for ti, t := range m.Transitions {
		L := tm.Level[ti]
		if L < 0 {
			continue
		}
		pre := m.preRows(sp, inv, t)
		up := sp.update(t.Update)
		if in(t.To) {
			obs = append(obs, obligation{fmt.Sprintf("within/into/%d", ti), pre, fRow(tm.Levels[L][t.From]).neg()})
			continue
		}
		for j := 0; j <= L; j++ {
			from, to := fRow(tm.Levels[j][t.From]), fRow(tm.Levels[j][t.To])
			dec := comb(up.pre(to), from, -1)
			if j == L {
				dec.b.Sub(dec.b, big.NewRat(1, 1))
			}
			obs = append(obs, obligation{fmt.Sprintf("rank/%d/%d/dec", j, ti), pre, dec})
			if j == L {
				obs = append(obs, obligation{fmt.Sprintf("rank/%d/%d/bnd", j, ti), pre, from.neg()})
			}
		}
	}
	if tm.Within != nil {
		w := sp.rows(Constraint{E: *tm.Within})[0]
		for i, init := range m.Init {
			if in(init.Loc) {
				continue
			}
			g := comb(fRow(tm.Levels[0][init.Loc]), w, -1)
			g.b.Sub(g.b, big.NewRat(1, 1))
			obs = append(obs, obligation{fmt.Sprintf("within/init/%d", i), m.initRows(sp, init), g})
		}
	}
	// deadlock freedom outside the target
	for _, l := range m.Locations {
		if in(l) {
			continue
		}
		var guards [][]row
		free := false
		for _, t := range m.Transitions {
			if t.From == l {
				g := sp.allRows(t.Guard)
				free = free || len(g) == 0
				guards = append(guards, g)
			}
		}
		if free {
			continue
		}
		cases := 1
		for _, g := range guards {
			if cases *= len(g); cases > maxDeadlockCases {
				return nil, fmt.Sprintf("location %s: more than %d cases to show it is never stuck", l, maxDeadlockCases)
			}
		}
		base := append(sp.allRows(m.Assume), sp.allRows(inv.at(l))...)
		for ci := range cases {
			pre, rest := slices.Clone(base), ci
			for _, g := range guards {
				r := g[rest%len(g)].neg()
				rest /= len(g)
				r.b.Sub(r.b, big.NewRat(1, 1))
				pre = append(pre, r)
			}
			obs = append(obs, obligation{fmt.Sprintf("lock/%s/%d", l, ci), pre, falseRow(n)})
		}
	}
	return obs, ""
}
