// Package symbolic is a typed affine DSL for state machines whose state is a finite control location and a vector
// of integers (counters, retry budgets, queue lengths), from which the executable reducer is derived, and a symbolic
// checker that proves properties of it for every value of its parameters: what exhaustive exploration, which needs
// concrete values, cannot do. docs/symbolic.md has the guarantees, the supported subset and the soundness argument.
//
// The model is the source of truth: Model.Machine is the reducer that runs (and that macchina.Explore explores), and
// the checker reasons about the same transitions. There is no second copy of the business logic.
//
// Every check returns exactly one of Proven (with a Certificate that CheckCertificate, a small checker written apart
// from the prover, validates), Disproven (with a counterexample replayed through Model.Machine by macchina.Replay),
// Unknown (with the reason) or Vacuous (no parameter value satisfies Assume: CheckVacuity checks why).
package symbolic

import (
	"encoding/json"
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"
)

// Expr is an affine expression with integer coefficients over named integer variables: Σ c_v·v + k. Expressions are
// immutable values; the methods return new ones.
type Expr struct {
	c map[string]*big.Int
	k *big.Int
}

// V is the variable (or parameter) name.
func V(name string) Expr { return Expr{c: map[string]*big.Int{name: big.NewInt(1)}, k: new(big.Int)} }

// K is the constant k.
func K(k int64) Expr { return Expr{c: map[string]*big.Int{}, k: big.NewInt(k)} }

func (e Expr) norm() Expr {
	if e.k == nil {
		e.k = new(big.Int)
	}
	if e.c == nil {
		e.c = map[string]*big.Int{}
	}
	return e
}

func (e Expr) clone() Expr {
	e = e.norm()
	c := make(map[string]*big.Int, len(e.c))
	for v, x := range e.c {
		c[v] = new(big.Int).Set(x)
	}
	return Expr{c: c, k: new(big.Int).Set(e.k)}
}

// Add is e + f.
func (e Expr) Add(f Expr) Expr { return e.axpy(1, f) }

// Sub is e − f.
func (e Expr) Sub(f Expr) Expr { return e.axpy(-1, f) }

// Plus is e + k.
func (e Expr) Plus(k int64) Expr { return e.Add(K(k)) }

// Times is k·e.
func (e Expr) Times(k int64) Expr { return K(0).axpy(k, e) }

func (e Expr) axpy(a int64, f Expr) Expr {
	r := e.clone()
	f = f.norm()
	ab := big.NewInt(a)
	for v, x := range f.c {
		if r.c[v] == nil {
			r.c[v] = new(big.Int)
		}
		r.c[v].Add(r.c[v], new(big.Int).Mul(ab, x))
		if r.c[v].Sign() == 0 {
			delete(r.c, v)
		}
	}
	r.k.Add(r.k, new(big.Int).Mul(ab, f.k))
	return r
}

// Coef is the coefficient of v.
func (e Expr) Coef(v string) *big.Int {
	if x := e.norm().c[v]; x != nil {
		return new(big.Int).Set(x)
	}
	return new(big.Int)
}

// Const is the constant term.
func (e Expr) Const() *big.Int { return new(big.Int).Set(e.norm().k) }

// Names are the variables with a nonzero coefficient, sorted.
func (e Expr) Names() []string { return slices.Sorted(maps.Keys(e.norm().c)) }

func (e Expr) String() string {
	e = e.norm()
	var b strings.Builder
	for _, v := range e.Names() {
		x := e.c[v]
		switch {
		case b.Len() == 0 && x.Cmp(big.NewInt(1)) == 0:
		case b.Len() == 0 && x.Cmp(big.NewInt(-1)) == 0:
			b.WriteString("-")
		case b.Len() == 0:
			fmt.Fprintf(&b, "%s·", x)
		case x.Cmp(big.NewInt(1)) == 0:
			b.WriteString(" + ")
		case x.Cmp(big.NewInt(-1)) == 0:
			b.WriteString(" - ")
		case x.Sign() < 0:
			fmt.Fprintf(&b, " - %s·", new(big.Int).Neg(x))
		default:
			fmt.Fprintf(&b, " + %s·", x)
		}
		b.WriteString(v)
	}
	switch {
	case b.Len() == 0:
		b.WriteString(e.k.String())
	case e.k.Sign() > 0:
		fmt.Fprintf(&b, " + %s", e.k)
	case e.k.Sign() < 0:
		fmt.Fprintf(&b, " - %s", new(big.Int).Neg(e.k))
	}
	return b.String()
}

type exprJSON struct {
	C map[string]*big.Int `json:"c,omitempty"`
	K *big.Int            `json:"k"`
}

// MarshalJSON encodes {"c": {var: coef}, "k": const} (keys sorted, so the encoding is canonical).
func (e Expr) MarshalJSON() ([]byte, error) {
	e = e.norm()
	return json.Marshal(exprJSON{C: e.c, K: e.k})
}

// UnmarshalJSON decodes MarshalJSON's form.
func (e *Expr) UnmarshalJSON(b []byte) error {
	var j exprJSON
	if err := json.Unmarshal(b, &j); err != nil {
		return err
	}
	for v, x := range j.C {
		if x == nil { // {"x": null}: no coefficient at all, not 0 (an untrusted certificate must not panic)
			return fmt.Errorf("symbolic: expression: coefficient of %q is null", v)
		}
	}
	*e = Expr{c: j.C, k: j.K}.norm()
	for v, x := range e.c {
		if x.Sign() == 0 {
			delete(e.c, v)
		}
	}
	return nil
}

// Constraint is an affine constraint E ≤ 0, or E = 0 when Eq. Every variable is an integer, so a strict inequality
// a < b is a ≤ b − 1 (Lt), exactly.
type Constraint struct {
	E  Expr `json:"e"`
	Eq bool `json:"eq,omitempty"`
}

// Le is a ≤ b.
func Le(a, b Expr) Constraint { return Constraint{E: a.Sub(b)} }

// Ge is a ≥ b.
func Ge(a, b Expr) Constraint { return Le(b, a) }

// Lt is a < b, that is a ≤ b − 1 (integers).
func Lt(a, b Expr) Constraint { return Le(a, b.Plus(-1)) }

// Gt is a > b.
func Gt(a, b Expr) Constraint { return Lt(b, a) }

// Eq is a = b.
func Eq(a, b Expr) Constraint { return Constraint{E: a.Sub(b), Eq: true} }

// False is a constraint no state satisfies (0 ≤ −1): a property "this location is unreachable" is False there.
func False() Constraint { return Constraint{E: K(1)} }

func (c Constraint) String() string {
	op := "<="
	if c.Eq {
		op = "="
	}
	// move the constant to the right
	k := c.E.Const()
	lhs := c.E.Sub(Expr{c: map[string]*big.Int{}, k: k})
	return fmt.Sprintf("%s %s %s", lhs, op, new(big.Int).Neg(k))
}

// holds evaluates c at the integer point val (a variable missing from val is an error).
func (c Constraint) holds(val func(string) (*big.Int, bool)) (bool, error) {
	v, err := c.E.eval(val)
	if err != nil {
		return false, err
	}
	if c.Eq {
		return v.Sign() == 0, nil
	}
	return v.Sign() <= 0, nil
}

func (e Expr) eval(val func(string) (*big.Int, bool)) (*big.Int, error) {
	e = e.norm()
	r := new(big.Int).Set(e.k)
	for v, x := range e.c {
		y, ok := val(v)
		if !ok {
			return nil, fmt.Errorf("symbolic: unknown variable %q", v)
		}
		r.Add(r, new(big.Int).Mul(x, y))
	}
	return r, nil
}
