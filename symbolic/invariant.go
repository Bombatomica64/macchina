package symbolic

import (
	"fmt"
	"math/big"
	"slices"
)

// Three ways to an invariant, kept apart:
//   - validation (validate): a given invariant is checked inductive, obligation by obligation, each by an LP whose
//     dual is the obligation's Farkas multipliers. Sound and, over the rationals, complete for that invariant.
//   - Karr's analysis (karr): every affine equality that holds at a location on every path of the control graph,
//     guards ignored (an over-approximation of the reachable states, so the equalities are true; exact linear
//     algebra, polynomial). General synthesis, but only of equalities.
//   - Houdini (houdini): from a finite set of candidate inequalities per location (templates with fixed
//     coefficients: the properties, the guards, Karr's equalities, bounds between variables, the caller's), the largest
//     inductive subset, by dropping any candidate one obligation refutes until none is. Each step is an LP; there is
//     no product of unknowns, so nothing bilinear is relaxed. Synthesis with unknown coefficients (c·x ≤ d for any c)
//     is bilinear and is not attempted: a property that needs an invariant outside the candidates returns Unknown.
//
// Whatever the route, the invariant is then validated and the certificate checked by CheckCertificate: the synthesis
// is never trusted.

func (inv Invariant) at(l string) []Constraint { return append(slices.Clone(inv.All), inv.At[l]...) }

// obligation is premise ⇒ goal, by key (CheckCertificate's keys).
type obligation struct {
	key     string
	premise []row
	goal    row
}

func (m *Model) preRows(sp space, inv Invariant, t Transition) []row {
	return append(append(sp.allRows(m.Assume), sp.allRows(inv.at(t.From))...), sp.allRows(t.Guard)...)
}

// inductiveObligations are the init and step obligations of inv.
func (m *Model) inductiveObligations(sp space, inv Invariant) []obligation {
	var obs []obligation
	for i, in := range m.Init {
		for k, g := range sp.allRows(inv.at(in.Loc)) {
			obs = append(obs, obligation{fmt.Sprintf("init/%d/%d", i, k), m.initRows(sp, in), g})
		}
	}
	for ti, t := range m.Transitions {
		f := sp.update(t.Update)
		pre := m.preRows(sp, inv, t)
		for k, g := range sp.allRows(inv.at(t.To)) {
			obs = append(obs, obligation{fmt.Sprintf("step/%d/%d", ti, k), pre, f.pre(g)})
		}
	}
	return obs
}

func (m *Model) propertyObligations(sp space, inv Invariant, p Property) []obligation {
	var obs []obligation
	for _, l := range m.Locations {
		if !p.at(l) {
			continue
		}
		pre := append(sp.allRows(m.Assume), sp.allRows(inv.at(l))...)
		for k, g := range sp.allRows(p.Must) {
			obs = append(obs, obligation{fmt.Sprintf("prop/%s/%s/%d", p.Name, l, k), pre, g})
		}
	}
	return obs
}

func (m *Model) determinismObligations(sp space, inv Invariant) []obligation {
	var obs []obligation
	n := len(sp.names)
	for ti, t := range m.Transitions {
		for ui := ti + 1; ui < len(m.Transitions); ui++ {
			u := m.Transitions[ui]
			if u.Event == t.Event && u.From == t.From {
				pre := append(m.preRows(sp, inv, t), sp.allRows(u.Guard)...)
				obs = append(obs, obligation{fmt.Sprintf("det/%d/%d", ti, ui), pre, falseRow(n)})
			}
		}
	}
	return obs
}

func falseRow(n int) row { return row{a: zeros(n), b: big.NewRat(-1, 1)} }

// discharge certifies every obligation into out; the first that fails is returned with its counterexample to
// induction.
func (p *prover) discharge(obs []obligation, out map[string]Multipliers) (*obligation, *cti, error) {
	for i := range obs {
		mu, c, err := p.implies(obs[i].premise, obs[i].goal)
		if err != nil {
			return nil, nil, err
		}
		if mu == nil {
			return &obs[i], c, nil
		}
		out[obs[i].key] = *mu
	}
	return nil, nil, nil
}

// subspace is an affine subspace: a point and a basis of directions in reduced row echelon form (pivot[i] the pivot
// column of basis[i]); point nil is the empty set.
type subspace struct {
	point []*big.Rat
	basis [][]*big.Rat
	pivot []int
}

// addDir adds a direction; it reports whether the subspace grew.
func (s *subspace) addDir(d []*big.Rat) bool {
	v := make([]*big.Rat, len(d))
	for i := range d {
		v[i] = new(big.Rat).Set(d[i])
	}
	for i, b := range s.basis {
		if c := v[s.pivot[i]]; c.Sign() != 0 {
			f := new(big.Rat).Set(c)
			for j := range v {
				v[j].Sub(v[j], new(big.Rat).Mul(f, b[j]))
			}
		}
	}
	p := slices.IndexFunc(v, func(x *big.Rat) bool { return x.Sign() != 0 })
	if p < 0 {
		return false
	}
	inv := new(big.Rat).Inv(v[p])
	for j := range v {
		v[j].Mul(v[j], inv)
	}
	for i, b := range s.basis {
		if c := b[p]; c.Sign() != 0 {
			f := new(big.Rat).Set(c)
			for j := range b {
				b[j].Sub(b[j], new(big.Rat).Mul(f, v[j]))
			}
			s.basis[i] = b
		}
	}
	s.basis, s.pivot = append(s.basis, v), append(s.pivot, p)
	return true
}

// join adds the affine subspace through q with directions dirs; it reports whether s grew.
func (s *subspace) join(q []*big.Rat, dirs [][]*big.Rat) bool {
	grew := false
	if s.point == nil {
		s.point, grew = q, true
	} else {
		d := make([]*big.Rat, len(q))
		for i := range q {
			d[i] = new(big.Rat).Sub(q[i], s.point[i])
		}
		grew = s.addDir(d) || grew
	}
	for _, d := range dirs {
		grew = s.addDir(d) || grew
	}
	return grew
}

func (f affine) apply(z []*big.Rat, withConst bool) []*big.Rat {
	out := zeros(len(z))
	for i := range out {
		for j, x := range z {
			if f.lin[i][j].Sign() != 0 && x.Sign() != 0 {
				out[i].Add(out[i], new(big.Rat).Mul(f.lin[i][j], x))
			}
		}
		if withConst {
			out[i].Add(out[i], f.c[i])
		}
	}
	return out
}

// equalities are the constraints a·z = a·point for every a orthogonal to the directions, scaled to integers.
func (s *subspace) equalities(sp space) []Constraint {
	n := len(sp.names)
	var out []Constraint
	isPivot := map[int]int{}
	for i, p := range s.pivot {
		isPivot[p] = i
	}
	for f := range n {
		if _, ok := isPivot[f]; ok {
			continue
		}
		a := zeros(n)
		a[f].SetInt64(1)
		for i, p := range s.pivot {
			a[p].Neg(s.basis[i][f])
		}
		out = append(out, ratEquality(sp, a, s.point))
	}
	return out
}

func ratEquality(sp space, a, point []*big.Rat) Constraint {
	lcm := big.NewInt(1)
	for _, x := range a {
		d := x.Denom()
		g := new(big.Int).GCD(nil, nil, lcm, d)
		lcm.Mul(lcm, new(big.Int).Quo(d, g))
	}
	e := K(0)
	beta := new(big.Rat)
	for i, x := range a {
		c := new(big.Rat).Mul(x, new(big.Rat).SetInt(lcm))
		if c.Sign() != 0 {
			e = e.Add(V(sp.names[i]).Times(c.Num().Int64()))
		}
		beta.Add(beta, new(big.Rat).Mul(c, point[i]))
	}
	// beta is an integer only if the subspace's integer points satisfy it; otherwise the location has no integer
	// point on the hull, and the candidate equality is false (Houdini drops it) or vacuous
	if !beta.IsInt() {
		return False()
	}
	return Eq(e, K(beta.Num().Int64()))
}

// karr is Karr's analysis: per location, the affine hull of the states reachable in the control graph with the
// guards ignored. A location left empty is unreachable even then.
func (m *Model) karr(sp space) map[string]*subspace {
	n := len(sp.names)
	hull := map[string]*subspace{}
	for _, l := range m.Locations {
		hull[l] = &subspace{}
	}
	for _, in := range m.Init {
		q := zeros(n)
		var dirs [][]*big.Rat
		for i, v := range m.Vars {
			q[sp.np+i].SetInt(in.Set[v].Const())
		}
		for j, p := range m.Params {
			d := zeros(n)
			d[j].SetInt64(1)
			for i, v := range m.Vars {
				d[sp.np+i].SetInt(in.Set[v].Coef(p))
			}
			dirs = append(dirs, d)
		}
		hull[in.Loc].join(q, dirs)
	}
	ups := make([]affine, len(m.Transitions))
	for i, t := range m.Transitions {
		ups[i] = sp.update(t.Update)
	}
	for changed := true; changed; {
		changed = false
		for i, t := range m.Transitions {
			src := hull[t.From]
			if src.point == nil {
				continue
			}
			var dirs [][]*big.Rat
			for _, d := range src.basis {
				dirs = append(dirs, ups[i].apply(d, false))
			}
			if hull[t.To].join(ups[i].apply(src.point, true), dirs) {
				changed = true
			}
		}
	}
	return hull
}

// candidates are the inequalities Houdini starts from at each location (equalities split in two).
func (m *Model) candidates(sp space, extra Invariant, auto bool) map[string][]Constraint {
	split := func(cs []Constraint) []Constraint {
		var out []Constraint
		for _, c := range cs {
			if c.Eq {
				out = append(out, Constraint{E: c.E}, Constraint{E: c.E.Times(-1)})
			} else {
				out = append(out, c)
			}
		}
		return out
	}
	cand := map[string][]Constraint{}
	add := func(l string, cs ...Constraint) {
		for _, c := range split(cs) {
			if !slices.ContainsFunc(cand[l], func(d Constraint) bool { return d.String() == c.String() }) {
				cand[l] = append(cand[l], c)
			}
		}
	}
	hull := m.karr(sp)
	for _, l := range m.Locations {
		add(l, extra.at(l)...)
		if hull[l].point == nil {
			add(l, False())
			continue
		}
		add(l, hull[l].equalities(sp)...)
		for _, p := range m.Properties {
			if p.at(l) {
				add(l, p.Must...)
			}
		}
		if !auto {
			continue
		}
		for _, t := range m.Transitions {
			add(l, t.Guard...)
			if t.To == l {
				add(l, postGuard(m, t)...)
			}
		}
		for _, v := range m.Vars {
			add(l, Ge(V(v), K(0)))
			for _, in := range m.Init {
				add(l, Le(V(v), in.Set[v]), Ge(V(v), in.Set[v]))
			}
			for _, w := range sp.names {
				if w != v {
					add(l, Le(V(v), V(w)), Ge(V(v), V(w)))
				}
			}
		}
	}
	return cand
}

// houdini is the largest subset of the candidates that is inductive (with Assume as a premise everywhere). samples
// are reachable states of concrete instances: a candidate one of them breaks is false and leaves at once, without an
// LP (it could never be part of an invariant). An obligation whose premise has not changed since it last held is not
// solved again.
func (p *prover) houdini(m *Model, sp space, cand map[string][]Constraint, samples []State) (Invariant, error) {
	cur := map[string][]Constraint{}
	for l, cs := range cand {
		for _, c := range cs {
			if !slices.ContainsFunc(samples, func(s State) bool {
				ok, err := c.holds(m.value(s))
				return s.Loc == l && (err != nil || !ok)
			}) {
				cur[l] = append(cur[l], c)
			}
		}
	}
	inv := func() Invariant { return Invariant{At: cur} }
	version := map[string]int{}
	type key struct {
		t int
		c string
	}
	held := map[key]int{} // the version of the source's candidates when the obligation last held, plus one
	ups := make([]affine, len(m.Transitions))
	for i, t := range m.Transitions {
		ups[i] = sp.update(t.Update)
	}
	drop := func(l string, keep []Constraint) {
		if len(keep) != len(cur[l]) {
			cur[l] = keep
			version[l]++
		}
	}
	for changed := true; changed; {
		changed = false
		for _, in := range m.Init {
			pre := m.initRows(sp, in)
			keep := cur[in.Loc][:0:0]
			for _, c := range cur[in.Loc] {
				if ok, err := p.impliesAll(pre, sp.rows(c)); err != nil {
					return Invariant{}, err
				} else if ok {
					keep = append(keep, c)
				}
			}
			if len(keep) != len(cur[in.Loc]) {
				changed = true
			}
			drop(in.Loc, keep)
		}
		for ti, t := range m.Transitions {
			pre := m.preRows(sp, inv(), t)
			if ok, _, err := p.feasible(pre, len(sp.names)); err != nil {
				return Invariant{}, err
			} else if !ok {
				continue // the transition can't be taken under the current candidates
			}
			keep := cur[t.To][:0:0]
			for _, c := range cur[t.To] {
				k := key{ti, c.String()}
				if held[k] == version[t.From]+1 {
					keep = append(keep, c)
					continue
				}
				var goals []row
				for _, r := range sp.rows(c) {
					goals = append(goals, ups[ti].pre(r))
				}
				if ok, err := p.impliesAll(pre, goals); err != nil {
					return Invariant{}, err
				} else if ok {
					keep = append(keep, c)
					held[k] = version[t.From] + 1
				}
			}
			if len(keep) != len(cur[t.To]) {
				changed = true
			}
			drop(t.To, keep)
		}
	}
	return inv(), nil
}

// samples are reachable states of the concrete instances, at most max for each, breadth-first.
func (m *Model) samples(instances []map[string]int64, max int) []State {
	mc, err := compileMachine(m)
	if err != nil {
		return nil
	}
	var out []State
	for _, params := range instances {
		init, err := m.Instance(params)
		if err != nil {
			continue
		}
		seen := map[string]bool{}
		queue := slices.Clone(init)
		for len(queue) > 0 && len(seen) < max {
			s := queue[0]
			queue = queue[1:]
			k := fmt.Sprint(s)
			if seen[k] {
				continue
			}
			seen[k] = true
			out = append(out, s)
			func() {
				defer func() { _ = recover() }() // an overflow or a nondeterministic state: stop there
				for _, e := range mc.events(s) {
					s2, _ := mc.step(s, e)
					queue = append(queue, s2)
				}
			}()
		}
	}
	return out
}

func (p *prover) impliesAll(pre []row, goals []row) (bool, error) {
	for _, g := range goals {
		mu, _, err := p.implies(pre, g)
		if err != nil || mu == nil {
			return false, err
		}
	}
	return true, nil
}

// postGuard are the constraints a transition's guard and update establish after it: a guard row whose variables the
// update only shifts by constants holds shifted (x ≥ 2 before x := x − 1 is x ≥ 1 after), and a variable set to an
// expression of the parameters equals it.
func postGuard(m *Model, t Transition) []Constraint {
	var out []Constraint
	shift := func(v string) (*big.Int, bool) { // v' = v + k
		e, ok := t.Update[v]
		if !ok {
			return new(big.Int), true
		}
		names := e.Names()
		if len(names) == 1 && names[0] == v && e.Coef(v).Cmp(big.NewInt(1)) == 0 {
			return e.Const(), true
		}
		return nil, false
	}
	for _, g := range t.Guard {
		post, ok := g.E, true
		for _, v := range g.E.Names() {
			k, isShift := shift(v)
			if !isShift {
				ok = false
				break
			}
			// g(z) ≤ 0 before, z = z' − k after: g's constant drops by coef·k
			post = post.Sub(Expr{c: map[string]*big.Int{}, k: new(big.Int).Mul(g.E.Coef(v), k)})
		}
		if ok {
			out = append(out, Constraint{E: post, Eq: g.Eq})
		}
	}
	for v, e := range t.Update {
		if !slices.ContainsFunc(e.Names(), func(n string) bool { return slices.Contains(m.Vars, n) }) {
			out = append(out, Eq(V(v), e))
		}
	}
	return out
}
