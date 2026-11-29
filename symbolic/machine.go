package symbolic

import (
	"fmt"
	"math"
	"math/big"
	"slices"

	"github.com/Bombatomica64/macchina"
)

// State is a state of a model's reducer: its location and Z, the parameters then the variables (Model.Params, then
// Model.Vars, in order). The parameters ride in the state so that traces carry the instance they ran on.
type State struct {
	Loc string  `json:"loc"`
	Z   []int64 `json:"z"`
}

// Event is an event of a model's reducer: a transition's event name.
type Event string

// Out is a model's output.
type Out = macchina.Output[any]

// lin is an affine form over Z with int64 coefficients: Σ coef[k]·z[idx[k]] + k.
type lin struct {
	idx  []int
	coef []int64
	k    int64
}

type mtrans struct {
	event    string
	from, to int
	guard    []lin // each ≤ 0, eqs expanded
	eqs      []lin // each = 0
	upd      []int // the variables updated, by index in Z
	updE     []lin
	outs     []Out
}

// machine is a compiled model: the reducer the model is.
type machine struct {
	m      *Model
	sp     space
	locs   map[string]int
	byFrom [][]int // transitions by source location
	trans  []mtrans
}

func toLin(sp space, e Expr) (lin, error) {
	var l lin
	if !e.Const().IsInt64() {
		return l, fmt.Errorf("symbolic: constant %s does not fit int64", e.Const())
	}
	l.k = e.Const().Int64()
	for _, v := range e.Names() {
		c := e.Coef(v)
		if !c.IsInt64() {
			return l, fmt.Errorf("symbolic: coefficient %s does not fit int64", c)
		}
		l.idx = append(l.idx, sp.index[v])
		l.coef = append(l.coef, c.Int64())
	}
	return l, nil
}

func compileMachine(m *Model) (*machine, error) {
	if err := m.Validate(); err != nil {
		return nil, err
	}
	mc := &machine{m: m, sp: m.space(), locs: map[string]int{}, byFrom: make([][]int, len(m.Locations))}
	for i, l := range m.Locations {
		mc.locs[l] = i
	}
	for i, t := range m.Transitions {
		mt := mtrans{event: t.Event, from: mc.locs[t.From], to: mc.locs[t.To]}
		for _, c := range t.Guard {
			l, err := toLin(mc.sp, c.E)
			if err != nil {
				return nil, err
			}
			if c.Eq {
				mt.eqs = append(mt.eqs, l)
			} else {
				mt.guard = append(mt.guard, l)
			}
		}
		for _, v := range m.Vars { // in order, so the update is deterministic
			e, ok := t.Update[v]
			if !ok {
				continue
			}
			l, err := toLin(mc.sp, e)
			if err != nil {
				return nil, err
			}
			mt.upd, mt.updE = append(mt.upd, mc.sp.index[v]), append(mt.updE, l)
		}
		for _, o := range t.Outputs {
			mt.outs = append(mt.outs, Out{Kind: o.Kind, Name: o.Name})
		}
		for _, lab := range t.Emits {
			mt.outs = append(mt.outs, macchina.Fact[any](lab, nil))
		}
		mc.trans = append(mc.trans, mt)
		mc.byFrom[mt.from] = append(mc.byFrom[mt.from], i)
	}
	return mc, nil
}

// ErrOverflow is the panic value of a step whose arithmetic leaves int64: the proofs are about the integers, so the
// reducer never wraps around silently.
var ErrOverflow = fmt.Errorf("symbolic: int64 overflow")

func mulAdd(acc, c, x int64) int64 {
	p := new(big.Int).Mul(big.NewInt(c), big.NewInt(x))
	p.Add(p, big.NewInt(acc))
	if !p.IsInt64() {
		panic(ErrOverflow)
	}
	return p.Int64()
}

func (l lin) eval(z []int64) int64 {
	r := l.k
	for i, j := range l.idx {
		c, x := l.coef[i], z[j]
		// fast path: no overflow possible when both are small
		if c > -1<<31 && c < 1<<31 && x > -1<<31 && x < 1<<31 && r > math.MinInt64/2 && r < math.MaxInt64/2 {
			r += c * x
			continue
		}
		r = mulAdd(r, c, x)
	}
	return r
}

func (t *mtrans) enabled(z []int64) bool {
	for _, g := range t.guard {
		if g.eval(z) > 0 {
			return false
		}
	}
	for _, g := range t.eqs {
		if g.eval(z) != 0 {
			return false
		}
	}
	return true
}

// enabledOn is the transition taken on ev in s, or -1; it panics if two are (the model is not deterministic).
func (mc *machine) enabledOn(s State, ev string) int {
	l, ok := mc.locs[s.Loc]
	if !ok {
		panic(fmt.Sprintf("symbolic: %s: unknown location %q", mc.m.Name, s.Loc))
	}
	found := -1
	for _, i := range mc.byFrom[l] {
		t := &mc.trans[i]
		if t.event == ev && t.enabled(s.Z) {
			if found >= 0 {
				panic(fmt.Sprintf("symbolic: %s: transitions %d and %d both enabled on %q in %v", mc.m.Name, found, i, ev, s))
			}
			found = i
		}
	}
	return found
}

func (mc *machine) step(s State, e Event) (State, []Out) {
	if len(s.Z) != len(mc.sp.names) {
		panic(fmt.Sprintf("symbolic: %s: state has %d values, want %d", mc.m.Name, len(s.Z), len(mc.sp.names)))
	}
	i := mc.enabledOn(s, string(e))
	if i < 0 {
		return s, nil
	}
	t := &mc.trans[i]
	z := slices.Clone(s.Z)
	for k, j := range t.upd {
		z[j] = t.updE[k].eval(s.Z) // from the old state
	}
	return State{Loc: mc.m.Locations[t.to], Z: z}, slices.Clone(t.outs)
}

// events are the events with an enabled transition in s, in the model's order, each once.
func (mc *machine) events(s State) []Event {
	var evs []Event
	for _, i := range mc.byFrom[mc.locs[s.Loc]] {
		t := &mc.trans[i]
		if t.enabled(s.Z) && !slices.Contains(evs, Event(t.event)) {
			evs = append(evs, Event(t.event))
		}
	}
	return evs
}

// Machine is the model's reducer: what runs in production, what traces are replayed through, and what macchina
// explores. It panics on a model that does not validate (Validate first), on two transitions enabled at once and on
// int64 overflow (ErrOverflow).
func (m *Model) Machine() macchina.StepFunc[State, Event, Out] {
	mc, err := compileMachine(m)
	if err != nil {
		panic(err)
	}
	return mc.step
}

// Instance is the initial states of the model for concrete parameter values; an error if they don't satisfy Assume.
func (m *Model) Instance(params map[string]int64) ([]State, error) {
	if err := m.Validate(); err != nil {
		return nil, err
	}
	sp := m.space()
	for _, p := range m.Params {
		if _, ok := params[p]; !ok {
			return nil, fmt.Errorf("symbolic: %s: no value for parameter %q", m.Name, p)
		}
	}
	val := func(v string) (*big.Int, bool) {
		x, ok := params[v]
		return big.NewInt(x), ok
	}
	for _, c := range m.Assume {
		ok, err := c.holds(val)
		if err != nil {
			return nil, err
		}
		if !ok {
			return nil, fmt.Errorf("symbolic: %s: parameters %v break the assumption %s", m.Name, params, c)
		}
	}
	var out []State
	for _, in := range m.Init {
		z := make([]int64, len(sp.names))
		for i, p := range m.Params {
			z[i] = params[p]
		}
		for i, v := range m.Vars {
			x, err := in.Set[v].eval(val)
			if err != nil {
				return nil, err
			}
			if !x.IsInt64() {
				return nil, ErrOverflow
			}
			z[sp.np+i] = x.Int64()
		}
		out = append(out, State{Loc: in.Loc, Z: z})
	}
	return out, nil
}

// value reads a variable or parameter of s.
func (m *Model) value(s State) func(string) (*big.Int, bool) {
	sp := m.space()
	return func(v string) (*big.Int, bool) {
		i, ok := sp.index[v]
		if !ok || i >= len(s.Z) {
			return nil, false
		}
		return big.NewInt(s.Z[i]), true
	}
}

// Holds evaluates property p in the concrete state s: nil when it holds.
func (m *Model) Holds(p Property, s State) error {
	if !p.at(s.Loc) {
		return nil
	}
	for _, c := range p.Must {
		ok, err := c.holds(m.value(s))
		if err != nil {
			return err
		}
		if !ok {
			return fmt.Errorf("%s fails: %s at %s %v", p.Name, c, s.Loc, s.Z)
		}
	}
	return nil
}

// Spec is the model's macchina specification for concrete parameter values: its reducer, its initial states, the
// events enabled in each state, its terminal and quiescent locations, its fairness (Answers) and its properties as
// invariants. macchina.Explore checks that instance exhaustively.
func (m *Model) Spec(params map[string]int64) (macchina.Spec[State, Event, Out], error) {
	init, err := m.Instance(params)
	if err != nil {
		return macchina.Spec[State, Event, Out]{}, err
	}
	mc, err := compileMachine(m)
	if err != nil {
		return macchina.Spec[State, Event, Out]{}, err
	}
	var invs []macchina.Invariant[State]
	for _, p := range m.Properties {
		invs = append(invs, macchina.Invariant[State]{Name: p.Name, Check: func(s State) error { return m.Holds(p, s) }})
	}
	return macchina.Spec[State, Event, Out]{
		Machine:    macchina.StepFunc[State, Event, Out](mc.step),
		Initial:    init,
		Events:     mc.events,
		Terminal:   func(s State) bool { return slices.Contains(m.Terminal, s.Loc) },
		Quiescent:  func(s State) bool { return slices.Contains(m.Quiescent, s.Loc) },
		Invariants: invs,
		Answers:    m.Answers,
		Phase:      func(s State) string { return s.Loc },
	}, nil
}
