package lp

import (
	"errors"
	"fmt"
	"math/big"
	"regexp"
)

// ErrUnsupported is matched (errors.Is) by every UnsupportedError: an input outside the model, or a part of the
// paper's algorithm this package does not implement. Inputs are never silently coerced.
var ErrUnsupported = errors.New("unsupported")

// UnsupportedError says what is outside the model and why.
type UnsupportedError struct{ Reason string }

func (e *UnsupportedError) Error() string { return "unsupported: " + e.Reason }

// Is makes errors.Is(err, ErrUnsupported) true.
func (e *UnsupportedError) Is(target error) bool { return target == ErrUnsupported }

// Unsupported returns an UnsupportedError with the formatted reason.
func Unsupported(format string, args ...any) error {
	return &UnsupportedError{Reason: fmt.Sprintf(format, args...)}
}

var ratSyntax = regexp.MustCompile(`^-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?$`)

// ParseRat reads an exact rational in the shared fixture syntax: "-3", "7/2", "0". The denominator is positive and
// the fraction reduced; decimals, exponents, "+" signs, "-0" and unreduced fractions are rejected, not coerced.
func ParseRat(s string) (*big.Rat, error) {
	if !ratSyntax.MatchString(s) || s == "-0" {
		return nil, Unsupported("%q is not an exact rational of the form -p/q", s)
	}
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		return nil, Unsupported("%q is not an exact rational", s)
	}
	if r.RatString() != s {
		return nil, Unsupported("%q is not reduced (write %q)", s, r.RatString())
	}
	return r, nil
}

// FormatRat writes r in the fixture syntax ("7/2", "-3").
func FormatRat(r *big.Rat) string { return r.RatString() }

// R is a shorthand for an exact rational from a fixture string; it panics on bad syntax (tests and literals only).
func R(s string) *big.Rat {
	r, err := ParseRat(s)
	if err != nil {
		panic(err)
	}
	return r
}

// Stats is the instrumentation of one solve: exact rational operations, simplex pivots, side-oracle calls and the
// largest bit length (numerator bits + denominator bits of the reduced fraction) of any counted intermediate.
type Stats struct {
	RatOps      int64 `json:"rat_ops"`
	Pivots      int64 `json:"pivots"`
	OracleCalls int64 `json:"oracle_calls"`
	MaxBits     int   `json:"max_bits"`
}

// Add accumulates o into s.
func (s *Stats) Add(o Stats) {
	s.RatOps += o.RatOps
	s.Pivots += o.Pivots
	s.OracleCalls += o.OracleCalls
	s.MaxBits = max(s.MaxBits, o.MaxBits)
}

// BitLen is the size measure used by Stats.MaxBits.
func BitLen(r *big.Rat) int { return r.Num().BitLen() + r.Denom().BitLen() }

// arith performs counted exact arithmetic. A nil Stats counts nothing.
type arith struct{ st *Stats }

func (a arith) note(z *big.Rat) *big.Rat {
	if a.st != nil {
		a.st.RatOps++
		if b := BitLen(z); b > a.st.MaxBits {
			a.st.MaxBits = b
		}
	}
	return z
}

func (a arith) add(x, y *big.Rat) *big.Rat { return a.note(new(big.Rat).Add(x, y)) }
func (a arith) sub(x, y *big.Rat) *big.Rat { return a.note(new(big.Rat).Sub(x, y)) }
func (a arith) mul(x, y *big.Rat) *big.Rat { return a.note(new(big.Rat).Mul(x, y)) }
func (a arith) quo(x, y *big.Rat) *big.Rat { return a.note(new(big.Rat).Quo(x, y)) }

// mulSub returns x - y*z.
func (a arith) mulSub(x, y, z *big.Rat) *big.Rat {
	if y.Sign() == 0 || z.Sign() == 0 {
		return x
	}
	return a.sub(x, a.mul(y, z))
}

func zero() *big.Rat          { return new(big.Rat) }
func one() *big.Rat           { return big.NewRat(1, 1) }
func ri(n int64) *big.Rat     { return big.NewRat(n, 1) }
func neg(x *big.Rat) *big.Rat { return new(big.Rat).Neg(x) }

func zeros(n int) []*big.Rat {
	v := make([]*big.Rat, n)
	for i := range v {
		v[i] = zero()
	}
	return v
}

func cloneVec(v []*big.Rat) []*big.Rat {
	out := make([]*big.Rat, len(v))
	for i, x := range v {
		out[i] = new(big.Rat).Set(x)
	}
	return out
}

func cloneMat(m [][]*big.Rat) [][]*big.Rat {
	out := make([][]*big.Rat, len(m))
	for i, row := range m {
		out[i] = cloneVec(row)
	}
	return out
}

func (a arith) dot(x, y []*big.Rat) *big.Rat {
	s := zero()
	for i := range x {
		if x[i].Sign() != 0 && y[i].Sign() != 0 {
			s = a.add(s, a.mul(x[i], y[i]))
		}
	}
	return s
}
