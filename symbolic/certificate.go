package symbolic

// The certificate checker. It is written apart from the prover on purpose: it shares the model's data types and
// math/big, nothing else (no solver, no obligation generator, no substitution of the prover's). From the model and the
// claimed invariant and ranking functions it derives every obligation the claim needs, by its own small helpers
// below, and checks each one's multipliers (Multipliers documents the three forms). A missing or wrong obligation
// rejects the whole certificate.

import (
	"fmt"
	"math/big"
	"slices"
)

// Certificate is a proof about one model (Model.Hash), checkable by CheckCertificate alone.
type Certificate struct {
	Model string `json:"model"`
	// Invariant holds in every reachable state (its init and step obligations).
	Invariant Invariant `json:"invariant"`
	// Properties are the names of the model's properties the invariant implies.
	Properties []string `json:"properties,omitempty"`
	// Deterministic: no two transitions on one event are ever enabled at once (the reducer never panics for that).
	Deterministic bool `json:"deterministic,omitempty"`
	// Termination, if set: every execution reaches Target (no infinite run avoids it, no state outside it is stuck).
	Termination *Termination `json:"termination,omitempty"`
	// Obligations are the multipliers of every obligation, by key (see CheckCertificate).
	Obligations map[string]Multipliers `json:"obligations"`
	// Witness, if set, is a parameter value satisfying Assume: the claims are about at least one instance (not
	// vacuous). CheckCertificate checks it; a certificate without one may be vacuous (Assumptions).
	Witness map[string]int64 `json:"witness,omitempty"`
}

// Invariant is a conjunction of constraints per location: All everywhere, and At[l] at l.
type Invariant struct {
	All []Constraint            `json:"all,omitempty"`
	At  map[string][]Constraint `json:"at,omitempty"`
}

// RatExpr is an affine expression with rational coefficients (a ranking function): Σ C[v]·v + K.
type RatExpr struct {
	C map[string]string `json:"c,omitempty"`
	K string            `json:"k"`
}

// Termination is a lexicographic ranking function: Levels[j][l] is its j-th component at location l (a location
// missing is 0). Each transition t between two locations outside Target has a level Level[t] = L ≥ 0: every component
// before L does not increase along t, component L decreases by at least 1 and is ≥ 0 before t. Level[t] = -1 for the
// other transitions, and for those whose guard can never hold (each with a "dead" obligation). With Within (one
// level), every execution reaches Target within Within events: f + 1 ≤ Within initially, and f ≥ 0 before every
// transition into Target.
type Termination struct {
	Target []string             `json:"target"`
	Levels []map[string]RatExpr `json:"levels"`
	Level  []int                `json:"level"`
	Within *Expr                `json:"within,omitempty"`
}

// maxDeadlockCases bounds the case split of the deadlock-freedom obligations (a location's guards negated).
const maxDeadlockCases = 4096

// ckRow is a·z ≤ b.
type ckRow struct {
	a []*big.Rat
	b *big.Rat
}

type ck struct {
	m     *Model
	names []string
	idx   map[string]int
}

func (c *ck) rowsOf(cs []Constraint) []ckRow {
	var out []ckRow
	for _, k := range cs {
		a := make([]*big.Rat, len(c.names))
		for i := range a {
			a[i] = new(big.Rat).SetInt(k.E.Coef(c.names[i]))
		}
		r := ckRow{a: a, b: new(big.Rat).SetInt(new(big.Int).Neg(k.E.Const()))}
		out = append(out, r)
		if k.Eq {
			n := ckRow{a: make([]*big.Rat, len(a)), b: new(big.Rat).Neg(r.b)}
			for i := range a {
				n.a[i] = new(big.Rat).Neg(a[i])
			}
			out = append(out, n)
		}
	}
	return out
}

func (c *ck) inv(inv Invariant, l string) []ckRow {
	return c.rowsOf(append(slices.Clone(inv.All), inv.At[l]...))
}

// after is r with each variable replaced by its update in t: r holds after t iff after(r) holds before.
func (c *ck) after(t Transition, r ckRow) ckRow {
	a := make([]*big.Rat, len(c.names))
	for i := range a {
		a[i] = new(big.Rat)
	}
	b := new(big.Rat).Set(r.b)
	for i, name := range c.names {
		if r.a[i].Sign() == 0 {
			continue
		}
		e, ok := t.Update[name]
		if !ok {
			a[i].Add(a[i], r.a[i])
			continue
		}
		for j, other := range c.names {
			a[j].Add(a[j], new(big.Rat).Mul(r.a[i], new(big.Rat).SetInt(e.Coef(other))))
		}
		b.Sub(b, new(big.Rat).Mul(r.a[i], new(big.Rat).SetInt(e.Const())))
	}
	return ckRow{a: a, b: b}
}

// ratRow is the row f(z) ≤ -k (f's constant moved right): f + k ≤ 0.
func (c *ck) rat(f RatExpr) (ckRow, error) {
	a := make([]*big.Rat, len(c.names))
	for i := range a {
		a[i] = new(big.Rat)
	}
	for v, s := range f.C {
		i, ok := c.idx[v]
		if !ok {
			return ckRow{}, fmt.Errorf("ranking names unknown %q", v)
		}
		x, err := parseRat(s)
		if err != nil {
			return ckRow{}, err
		}
		a[i] = x
	}
	k := new(big.Rat)
	if f.K != "" {
		var err error
		if k, err = parseRat(f.K); err != nil {
			return ckRow{}, err
		}
	}
	return ckRow{a: a, b: k.Neg(k)}, nil // f(z) = a·z − b
}

func ckLin(x, y ckRow, sx, sy int64) ckRow { // sx·x + sy·y, as rows' left sides and bounds
	r := ckRow{a: make([]*big.Rat, len(x.a)), b: new(big.Rat)}
	X, Y := new(big.Rat).SetInt64(sx), new(big.Rat).SetInt64(sy)
	for i := range x.a {
		r.a[i] = new(big.Rat).Add(new(big.Rat).Mul(X, x.a[i]), new(big.Rat).Mul(Y, y.a[i]))
	}
	r.b.Add(new(big.Rat).Mul(X, x.b), new(big.Rat).Mul(Y, y.b))
	return r
}

// maxRatLen bounds the length of a rational in a certificate: an untrusted certificate can't make the checker parse
// or multiply numbers of unbounded size (big.Rat.SetString also accepts exponents, "1e999999999", and computes them).
const maxRatLen = 1 << 16

// parseRat parses a certificate's rational strictly, in the form RatString writes: an optional minus, a decimal
// integer without leading zeros, and optionally "/" and a positive decimal denominator without leading zeros. No
// exponent, no decimal point, no base prefix ("010", "0x10", "0b1" are octal, hex and binary to big.Rat.SetString:
// rejected rather than read in another base than the one a reader sees).
func parseRat(s string) (*big.Rat, error) {
	if len(s) > maxRatLen {
		return nil, fmt.Errorf("rational of %d characters (at most %d)", len(s), maxRatLen)
	}
	num, den, frac := s, "", false
	for i := 0; i < len(s); i++ {
		if s[i] == '/' {
			num, den, frac = s[:i], s[i+1:], true
			break
		}
	}
	digits := func(d string, positive bool) bool {
		if d == "" || len(d) > 1 && d[0] == '0' || positive && d == "0" {
			return false
		}
		for i := 0; i < len(d); i++ {
			if d[i] < '0' || d[i] > '9' {
				return false
			}
		}
		return true
	}
	if len(num) > 0 && num[0] == '-' {
		num = num[1:]
	}
	if !digits(num, false) || frac && !digits(den, true) {
		return nil, fmt.Errorf("bad rational %q", s)
	}
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		return nil, fmt.Errorf("bad rational %q", s)
	}
	return r, nil
}

// check checks one obligation premise ⇒ goal against its multipliers.
func check(premise []ckRow, goal ckRow, m Multipliers, ok bool) error {
	if !ok {
		return fmt.Errorf("missing")
	}
	if len(m.Y) != len(premise) {
		return fmt.Errorf("%d multipliers for %d premises", len(m.Y), len(premise))
	}
	sum := make([]*big.Rat, len(goal.a))
	for i := range sum {
		sum[i] = new(big.Rat)
	}
	bound := new(big.Rat)
	for i, s := range m.Y {
		y, err := parseRat(s)
		if err != nil || y.Sign() < 0 {
			return fmt.Errorf("multiplier %q is not a rational ≥ 0", s)
		}
		for j := range sum {
			sum[j].Add(sum[j], new(big.Rat).Mul(y, premise[i].a[j]))
		}
		bound.Add(bound, new(big.Rat).Mul(y, premise[i].b))
	}
	if m.Vacuous {
		for _, s := range sum {
			if s.Sign() != 0 {
				return fmt.Errorf("vacuous: the combination is not 0")
			}
		}
		if bound.Sign() >= 0 {
			return fmt.Errorf("vacuous: the combined bound %s is not < 0", bound.RatString())
		}
		return nil
	}
	for j := range sum {
		if sum[j].Cmp(goal.a[j]) != 0 {
			return fmt.Errorf("the combination differs from the goal at %d", j)
		}
	}
	if m.Rounded {
		for _, g := range goal.a {
			if !g.IsInt() {
				return fmt.Errorf("rounded with a goal not integral")
			}
		}
		q, r := new(big.Int).DivMod(bound.Num(), bound.Denom(), new(big.Int))
		_ = r
		bound.SetInt(q)
	}
	if bound.Cmp(goal.b) > 0 {
		return fmt.Errorf("the combined bound %s exceeds %s", bound.RatString(), goal.b.RatString())
	}
	return nil
}

// CheckCertificate checks c is a proof of what it claims about m. The obligations, by key:
//   - init/i/k: initial state i (Assume, then each variable equal to its expression, in Vars order) implies row k of
//     the invariant at its location (rows: All then At[l], an equality as two rows, ≤ then ≥);
//   - step/t/k: Assume, the invariant at t's source and t's guard imply row k of the invariant at its target, after
//     t's update;
//   - prop/<name>/<loc>/k: Assume and the invariant at loc imply row k of the property, at each location it applies;
//   - det/t/u: two transitions on one event from one location: Assume, the invariant and both guards have no point;
//   - dead/t: Assume, the invariant at t's source and its guard have no point;
//   - rank/j/t/dec and rank/L/t/bnd: the ranking conditions of Termination;
//   - lock/<loc>/k: a location outside Target is never stuck: Assume, the invariant there and the negation of one row
//     of each outgoing guard (case k, in mixed radix over the transitions in order) have no point;
//   - within/init/i, within/into/t: the bound of Termination.Within.
func CheckCertificate(m *Model, c *Certificate) error {
	if err := m.Validate(); err != nil {
		return err
	}
	if c.Model != m.Hash() {
		return fmt.Errorf("symbolic: the certificate is about another model")
	}
	k := &ck{m: m, names: append(slices.Clone(m.Params), m.Vars...), idx: map[string]int{}}
	for i, n := range k.names {
		k.idx[n] = i
	}
	ob := func(key string, premise []ckRow, goal ckRow) error {
		mu, ok := c.Obligations[key]
		if err := check(premise, goal, mu, ok); err != nil {
			return fmt.Errorf("symbolic: obligation %s: %w", key, err)
		}
		return nil
	}
	for _, cs := range append([][]Constraint{c.Invariant.All}, mapsValues(c.Invariant.At)...) {
		for _, x := range cs {
			for _, v := range x.E.Names() {
				if _, ok := k.idx[v]; !ok {
					return fmt.Errorf("symbolic: the invariant names unknown %q", v)
				}
			}
		}
	}
	for l := range c.Invariant.At {
		if !slices.Contains(m.Locations, l) {
			return fmt.Errorf("symbolic: the invariant names unknown location %q", l)
		}
	}
	if c.Witness != nil {
		for v := range c.Witness {
			if !slices.Contains(m.Params, v) {
				return fmt.Errorf("symbolic: the witness names %q, not a parameter", v)
			}
		}
		if !m.assumeHolds(c.Witness) {
			return fmt.Errorf("symbolic: the witness %v does not satisfy Assume", c.Witness)
		}
	}
	assume := k.rowsOf(m.Assume)
	falseRow := ckRow{a: make([]*big.Rat, len(k.names)), b: big.NewRat(-1, 1)}
	for i := range falseRow.a {
		falseRow.a[i] = new(big.Rat)
	}
	pre := func(t Transition) []ckRow {
		return append(append(slices.Clone(assume), k.inv(c.Invariant, t.From)...), k.rowsOf(t.Guard)...)
	}
	initRows := func(in Init) []ckRow {
		p := slices.Clone(assume)
		for _, v := range m.Vars {
			p = append(p, k.rowsOf([]Constraint{Eq(V(v), in.Set[v])})...)
		}
		return p
	}
	// the invariant is inductive
	for i, in := range m.Init {
		for j, g := range k.inv(c.Invariant, in.Loc) {
			if err := ob(fmt.Sprintf("init/%d/%d", i, j), initRows(in), g); err != nil {
				return err
			}
		}
	}
	for ti, t := range m.Transitions {
		for j, g := range k.inv(c.Invariant, t.To) {
			if err := ob(fmt.Sprintf("step/%d/%d", ti, j), pre(t), k.after(t, g)); err != nil {
				return err
			}
		}
	}
	// it implies the properties claimed
	for _, name := range c.Properties {
		pi := slices.IndexFunc(m.Properties, func(p Property) bool { return p.Name == name })
		if pi < 0 {
			return fmt.Errorf("symbolic: no property %q", name)
		}
		p := m.Properties[pi]
		for _, l := range m.Locations {
			if !p.at(l) {
				continue
			}
			for j, g := range k.rowsOf(p.Must) {
				if err := ob(fmt.Sprintf("prop/%s/%s/%d", name, l, j), append(slices.Clone(assume), k.inv(c.Invariant, l)...), g); err != nil {
					return err
				}
			}
		}
	}
	if c.Deterministic {
		for ti, t := range m.Transitions {
			for ui := ti + 1; ui < len(m.Transitions); ui++ {
				u := m.Transitions[ui]
				if u.Event == t.Event && u.From == t.From {
					if err := ob(fmt.Sprintf("det/%d/%d", ti, ui), append(pre(t), k.rowsOf(u.Guard)...), falseRow); err != nil {
						return err
					}
				}
			}
		}
	}
	if c.Termination != nil {
		if err := k.termination(c, ob, pre, initRows, assume, falseRow); err != nil {
			return err
		}
	}
	return nil
}

func mapsValues(m map[string][]Constraint) [][]Constraint {
	var out [][]Constraint
	for _, v := range m {
		out = append(out, v)
	}
	return out
}

func (k *ck) termination(c *Certificate, ob func(string, []ckRow, ckRow) error, pre func(Transition) []ckRow,
	initRows func(Init) []ckRow, assume []ckRow, falseRow ckRow) error {
	m, tm := k.m, c.Termination
	in := func(l string) bool { return slices.Contains(tm.Target, l) }
	if len(tm.Level) != len(m.Transitions) {
		return fmt.Errorf("symbolic: %d levels for %d transitions", len(tm.Level), len(m.Transitions))
	}
	if tm.Within != nil && len(tm.Levels) != 1 {
		return fmt.Errorf("symbolic: a bound needs a ranking function of one level")
	}
	f := func(j int, l string) (ckRow, error) { return k.rat(tm.Levels[j][l]) }
	for ti, t := range m.Transitions {
		L := tm.Level[ti]
		between := !in(t.From) && !in(t.To)
		into := !in(t.From) && in(t.To)
		if L < 0 {
			if between || into && tm.Within != nil {
				if err := ob(fmt.Sprintf("dead/%d", ti), pre(t), falseRow); err != nil {
					return err
				}
			}
			continue
		}
		if L >= len(tm.Levels) || !(between || into && tm.Within != nil) {
			return fmt.Errorf("symbolic: transition %d has level %d", ti, L)
		}
		if into { // only the bound: f ≥ 0 before it
			from, err := f(L, t.From)
			if err != nil {
				return err
			}
			if err := ob(fmt.Sprintf("within/into/%d", ti), pre(t), ckLin(from, from, -1, 0)); err != nil {
				return err
			}
			continue
		}
		for j := 0; j <= L; j++ {
			from, err := f(j, t.From)
			if err != nil {
				return err
			}
			to, err := f(j, t.To)
			if err != nil {
				return err
			}
			// f_to(update(z)) − f_from(z) ≤ 0, or ≤ −1 at its level: rows' a·z − b is f
			dec := ckLin(k.after(t, to), from, 1, -1)
			if j == L {
				dec.b.Sub(dec.b, big.NewRat(1, 1))
			}
			if err := ob(fmt.Sprintf("rank/%d/%d/dec", j, ti), pre(t), dec); err != nil {
				return err
			}
			if j == L {
				if err := ob(fmt.Sprintf("rank/%d/%d/bnd", j, ti), pre(t), ckLin(from, from, -1, 0)); err != nil {
					return err
				}
			}
		}
	}
	if tm.Within != nil {
		w := k.rowsOf([]Constraint{{E: *tm.Within}})[0] // w.a·z − w.b is Within
		for i, init := range m.Init {
			if in(init.Loc) {
				continue
			}
			fl, err := f(0, init.Loc)
			if err != nil {
				return err
			}
			g := ckLin(fl, w, 1, -1) // f − Within ≤ −1
			g.b.Sub(g.b, big.NewRat(1, 1))
			if err := ob(fmt.Sprintf("within/init/%d", i), initRows(init), g); err != nil {
				return err
			}
		}
	}
	// no location outside Target is stuck
	for _, l := range m.Locations {
		if in(l) {
			continue
		}
		var guards [][]ckRow
		free := false
		for _, t := range m.Transitions {
			if t.From == l {
				g := k.rowsOf(t.Guard)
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
				return fmt.Errorf("symbolic: location %s has more than %d cases", l, maxDeadlockCases)
			}
		}
		base := append(slices.Clone(assume), k.inv(c.Invariant, l)...)
		for ci := range cases {
			p, rest := slices.Clone(base), ci
			for _, g := range guards {
				r := g[rest%len(g)]
				rest /= len(g)
				// ¬(a·z ≤ b) over the integers, a and b integral: −a·z ≤ −b − 1
				nr := ckLin(r, r, -1, 0)
				nr.b.Sub(nr.b, big.NewRat(1, 1))
				p = append(p, nr)
			}
			if err := ob(fmt.Sprintf("lock/%s/%d", l, ci), p, falseRow); err != nil {
				return err
			}
		}
	}
	return nil
}
