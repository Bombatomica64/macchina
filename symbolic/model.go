package symbolic

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math/big"
	"slices"

	"github.com/Bombatomica64/macchina"
)

// Model is a state machine in the affine DSL: a finite set of control locations and a vector of integer variables.
// Parameters are integer constants fixed per instance (a budget, a cap, MaxAttempts): every check proves its
// properties for every parameter value that satisfies Assume, at once.
//
// A transition is taken on its event when the machine is at From and its Guard holds: the variables in Update get
// their new values (all computed from the old state), the others keep theirs, and the machine moves to To, emitting
// Outputs. Two transitions on one event from one location must have disjoint guards (the reducer is deterministic;
// Verify proves it, and the reducer panics if it ever finds both enabled). An event no transition takes in a state
// leaves it unchanged and emits nothing.
type Model struct {
	Name string `json:"name"`
	// Params are the constants of an instance; Vars the state's integer variables. Names are unique across both.
	Params []string `json:"params,omitempty"`
	Vars   []string `json:"vars,omitempty"`
	// Assume constrains the parameters (e.g. MaxAttempts ≥ 1); it may name parameters only.
	Assume    []Constraint `json:"assume,omitempty"`
	Locations []string     `json:"locations"`
	// Init are the initial states, each a location and every variable's value as an expression of the parameters.
	Init        []Init       `json:"init"`
	Transitions []Transition `json:"transitions"`
	// Terminal locations are finished: no transition leaves them (so they self-loop, as macchina requires).
	// Quiescent ones are resting: it is fine if nothing happens next.
	Terminal  []string `json:"terminal,omitempty"`
	Quiescent []string `json:"quiescent,omitempty"`
	// Answers declares fairness as macchina.Spec.Answers: command name → the events that answer it.
	Answers map[string][]string `json:"answers,omitempty"`
	// Properties must hold in every reachable state.
	Properties []Property `json:"properties,omitempty"`
}

// Init is an initial state: its location, and each variable's value as an affine expression of the parameters.
type Init struct {
	Loc string          `json:"loc"`
	Set map[string]Expr `json:"set"`
}

// Transition is a guarded affine update.
type Transition struct {
	Event string       `json:"event"`
	From  string       `json:"from"`
	To    string       `json:"to"`
	Guard []Constraint `json:"guard,omitempty"`
	// Update gives the variables that change their new value, an affine expression of the old state.
	Update map[string]Expr `json:"update,omitempty"`
	// Outputs are emitted in order, then a fact per label of Emits.
	Outputs []Output `json:"outputs,omitempty"`
	// Emits are labels a later stage takes (Compose); Input, the label this transition consumes from the stage
	// before (a delivery). Both are for composition.
	Emits []string `json:"emits,omitempty"`
	Input string   `json:"input,omitempty"`
}

// Output is an output the reducer emits on a transition.
type Output struct {
	Kind macchina.Kind `json:"kind"`
	Name string        `json:"name"`
}

// Property is a safety property: at every reachable state at one of the locations At (every location when empty),
// all of Must hold.
type Property struct {
	Name string       `json:"name"`
	At   []string     `json:"at,omitempty"`
	Must []Constraint `json:"must"`
}

// Hash identifies the model's content (its canonical JSON): a certificate names the model it is about.
func (m *Model) Hash() string {
	b, err := json.Marshal(m)
	if err != nil {
		panic(err)
	}
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

// Validate checks the model is well formed.
func (m *Model) Validate() error {
	names := map[string]string{}
	for _, p := range m.Params {
		if names[p] != "" {
			return fmt.Errorf("symbolic: %s: %q declared twice", m.Name, p)
		}
		names[p] = "param"
	}
	for _, v := range m.Vars {
		if names[v] != "" {
			return fmt.Errorf("symbolic: %s: %q declared twice", m.Name, v)
		}
		names[v] = "var"
	}
	locs := map[string]bool{}
	for _, l := range m.Locations {
		if locs[l] {
			return fmt.Errorf("symbolic: %s: location %q declared twice", m.Name, l)
		}
		locs[l] = true
	}
	known := func(e Expr, what string, onlyParams bool) error {
		for _, v := range e.Names() {
			switch names[v] {
			case "":
				return fmt.Errorf("symbolic: %s: %s names unknown %q", m.Name, what, v)
			case "var":
				if onlyParams {
					return fmt.Errorf("symbolic: %s: %s may name parameters only, names %q", m.Name, what, v)
				}
			}
		}
		return nil
	}
	isLoc := func(l, what string) error {
		if !locs[l] {
			return fmt.Errorf("symbolic: %s: %s: unknown location %q", m.Name, what, l)
		}
		return nil
	}
	for _, c := range m.Assume {
		if err := known(c.E, "Assume", true); err != nil {
			return err
		}
	}
	if len(m.Init) == 0 {
		return fmt.Errorf("symbolic: %s: no initial state", m.Name)
	}
	for i, in := range m.Init {
		if err := isLoc(in.Loc, fmt.Sprintf("Init[%d]", i)); err != nil {
			return err
		}
		for _, v := range m.Vars {
			e, ok := in.Set[v]
			if !ok {
				return fmt.Errorf("symbolic: %s: Init[%d] does not set %q", m.Name, i, v)
			}
			if err := known(e, fmt.Sprintf("Init[%d].%s", i, v), true); err != nil {
				return err
			}
		}
		for v := range in.Set {
			if names[v] != "var" {
				return fmt.Errorf("symbolic: %s: Init[%d] sets %q, not a variable", m.Name, i, v)
			}
		}
	}
	terminal := map[string]bool{}
	for _, l := range m.Terminal {
		if err := isLoc(l, "Terminal"); err != nil {
			return err
		}
		terminal[l] = true
	}
	for _, l := range m.Quiescent {
		if err := isLoc(l, "Quiescent"); err != nil {
			return err
		}
	}
	for i, t := range m.Transitions {
		what := fmt.Sprintf("transition %d (%s)", i, t.Event)
		if t.Event == "" {
			return fmt.Errorf("symbolic: %s: %s has no event", m.Name, what)
		}
		if err := isLoc(t.From, what); err != nil {
			return err
		}
		if err := isLoc(t.To, what); err != nil {
			return err
		}
		if terminal[t.From] {
			return fmt.Errorf("symbolic: %s: %s leaves the terminal location %q", m.Name, what, t.From)
		}
		for _, c := range t.Guard {
			if err := known(c.E, what+" guard", false); err != nil {
				return err
			}
		}
		for v, e := range t.Update {
			if names[v] != "var" {
				return fmt.Errorf("symbolic: %s: %s updates %q, not a variable", m.Name, what, v)
			}
			if err := known(e, what+" update", false); err != nil {
				return err
			}
		}
	}
	for _, p := range m.Properties {
		for _, l := range p.At {
			if err := isLoc(l, "property "+p.Name); err != nil {
				return err
			}
		}
		for _, c := range p.Must {
			if err := known(c.E, "property "+p.Name, false); err != nil {
				return err
			}
		}
	}
	return nil
}

// space is the model's variables as one vector z: the parameters, then the variables.
type space struct {
	names []string
	index map[string]int
	np    int
}

func (m *Model) space() space {
	s := space{names: append(slices.Clone(m.Params), m.Vars...), index: map[string]int{}, np: len(m.Params)}
	for i, n := range s.names {
		s.index[n] = i
	}
	return s
}

// row is a·z ≤ b over a space.
type row struct {
	a []*big.Rat
	b *big.Rat
}

func zeros(n int) []*big.Rat {
	v := make([]*big.Rat, n)
	for i := range v {
		v[i] = new(big.Rat)
	}
	return v
}

// rows are c as rows a·z ≤ b (an equality as two).
func (s space) rows(c Constraint) []row {
	a := zeros(len(s.names))
	for _, v := range c.E.Names() {
		a[s.index[v]].SetInt(c.E.Coef(v))
	}
	r := row{a: a, b: new(big.Rat).SetInt(new(big.Int).Neg(c.E.Const()))}
	if !c.Eq {
		return []row{r}
	}
	return []row{r, r.neg()}
}

func (s space) allRows(cs []Constraint) []row {
	var out []row
	for _, c := range cs {
		out = append(out, s.rows(c)...)
	}
	return out
}

// neg is −a·z ≤ −b.
func (r row) neg() row {
	a := make([]*big.Rat, len(r.a))
	for i, x := range r.a {
		a[i] = new(big.Rat).Neg(x)
	}
	return row{a: a, b: new(big.Rat).Neg(r.b)}
}

// affine is a map z ↦ L z + c (an update; the parameters and unlisted variables map to themselves).
type affine struct {
	lin [][]*big.Rat // lin[i] is the row of new z_i
	c   []*big.Rat
}

func (s space) update(u map[string]Expr) affine {
	n := len(s.names)
	f := affine{lin: make([][]*big.Rat, n), c: zeros(n)}
	for i, name := range s.names {
		f.lin[i] = zeros(n)
		e, ok := u[name]
		if !ok {
			f.lin[i][i].SetInt64(1)
			continue
		}
		for _, v := range e.Names() {
			f.lin[i][s.index[v]].SetInt(e.Coef(v))
		}
		f.c[i].SetInt(e.Const())
	}
	return f
}

// pre is r after f: the row a·f(z) ≤ b, that is (aL)·z ≤ b − a·c.
func (f affine) pre(r row) row {
	n := len(r.a)
	a := zeros(n)
	b := new(big.Rat).Set(r.b)
	for i, ai := range r.a {
		if ai.Sign() == 0 {
			continue
		}
		for j := range n {
			if f.lin[i][j].Sign() != 0 {
				a[j].Add(a[j], new(big.Rat).Mul(ai, f.lin[i][j]))
			}
		}
		b.Sub(b, new(big.Rat).Mul(ai, f.c[i]))
	}
	return row{a: a, b: b}
}

// initRows are the rows of an initial state: Assume, then each variable equal to its expression.
func (m *Model) initRows(s space, in Init) []row {
	rows := s.allRows(m.Assume)
	for _, v := range m.Vars {
		rows = append(rows, s.rows(Eq(V(v), in.Set[v]))...)
	}
	return rows
}

func (m *Model) has(list []string, l string) bool { return slices.Contains(list, l) }

// at says whether property p applies at location l.
func (p Property) at(l string) bool { return len(p.At) == 0 || slices.Contains(p.At, l) }
