package game

import (
	"errors"
	"fmt"
	"math/big"

	"github.com/Bombatomica64/macchina/lp"
)

// Owner says who moves at a vertex.
type Owner uint8

const (
	// Max is the controller: the player whose strategy is synthesized. Only decisions the model explicitly
	// declares controllable belong to Max (see docs/games.md).
	Max Owner = iota
	// Min is the environment: everything the system does not choose (host facts, bus deliveries, failures).
	Min
	// Random is chance: the successor is drawn with the exact probabilities on the outgoing edges.
	Random
)

func (o Owner) String() string {
	switch o {
	case Max:
		return "max"
	case Min:
		return "min"
	case Random:
		return "random"
	}
	return fmt.Sprintf("owner(%d)", uint8(o))
}

// ParseOwner reads "max", "min" or "random".
func ParseOwner(s string) (Owner, error) {
	switch s {
	case "max":
		return Max, nil
	case "min":
		return Min, nil
	case "random":
		return Random, nil
	}
	return 0, lp.Unsupported("owner %q is not max, min or random", s)
}

// Vertex is a position of the arena.
type Vertex struct {
	Owner    Owner
	Priority int
	// ID is the vertex's identifier in fixtures (defaults to its index).
	ID    int
	Label string
}

// Edge is a move. Weight is the reward Max collects (nil means 0). Prob is set exactly on the edges out of Random
// vertices; the probabilities out of a Random vertex are positive and sum to exactly 1.
type Edge struct {
	From, To int
	Weight   *big.Rat
	Prob     *big.Rat
	Label    string
}

// Arena is an explicit finite game graph. Build it with AddVertex and AddEdge/AddRandomEdge, then Validate (the
// solvers validate too). It is polynomial-size only in itself: for a Macchina model the explicit arena is the
// explored state graph, exponential in the Go model (docs/games.md).
type Arena struct {
	vertices []Vertex
	edges    []Edge
	out      [][]int
	err      error
}

// New returns an empty arena.
func New() *Arena { return &Arena{} }

// AddVertex adds a vertex and returns its index (also its default ID).
func (a *Arena) AddVertex(owner Owner, label string) int {
	v := len(a.vertices)
	a.vertices = append(a.vertices, Vertex{Owner: owner, ID: v, Label: label})
	a.out = append(a.out, nil)
	return v
}

// SetPriority sets v's parity priority (nonnegative).
func (a *Arena) SetPriority(v, p int) {
	if !a.has(v) {
		a.fail(fmt.Errorf("SetPriority: no vertex %d", v))
		return
	}
	if p < 0 {
		a.fail(fmt.Errorf("SetPriority: vertex %d: negative priority %d", v, p))
		return
	}
	a.vertices[v].Priority = p
}

// SetID sets the fixture identifier of v.
func (a *Arena) SetID(v, id int) {
	if a.has(v) {
		a.vertices[v].ID = id
	}
}

func (a *Arena) has(v int) bool { return v >= 0 && v < len(a.vertices) }

func (a *Arena) fail(err error) {
	if a.err == nil {
		a.err = err
	}
}

func ratOr0(w *big.Rat) *big.Rat {
	if w == nil {
		return new(big.Rat)
	}
	return new(big.Rat).Set(w)
}

// AddEdge adds a move from a Max or Min vertex and returns its index.
func (a *Arena) AddEdge(from, to int, weight *big.Rat, label string) int {
	if !a.has(from) || !a.has(to) {
		a.fail(fmt.Errorf("AddEdge %d->%d: no such vertex", from, to))
		return -1
	}
	if a.vertices[from].Owner == Random {
		a.fail(fmt.Errorf("AddEdge %d->%d: vertex %d is random, use AddRandomEdge", from, to, from))
		return -1
	}
	return a.add(Edge{From: from, To: to, Weight: ratOr0(weight), Label: label})
}

// AddRandomEdge adds an outcome of a Random vertex with its exact probability and returns its index.
func (a *Arena) AddRandomEdge(from, to int, weight, prob *big.Rat, label string) int {
	if !a.has(from) || !a.has(to) {
		a.fail(fmt.Errorf("AddRandomEdge %d->%d: no such vertex", from, to))
		return -1
	}
	if a.vertices[from].Owner != Random {
		a.fail(fmt.Errorf("AddRandomEdge %d->%d: vertex %d is not random", from, to, from))
		return -1
	}
	if prob == nil {
		a.fail(fmt.Errorf("AddRandomEdge %d->%d: missing probability", from, to))
		return -1
	}
	return a.add(Edge{From: from, To: to, Weight: ratOr0(weight), Prob: new(big.Rat).Set(prob), Label: label})
}

func (a *Arena) add(e Edge) int {
	i := len(a.edges)
	a.edges = append(a.edges, e)
	a.out[e.From] = append(a.out[e.From], i)
	return i
}

// ErrInvalid is wrapped by every arena validation error.
var ErrInvalid = errors.New("invalid arena")

// Validate checks that the arena is a game: at least one vertex, every vertex has an outgoing edge, Random
// vertices' probabilities are positive and sum to exactly 1, other edges carry no probability, IDs are distinct.
// Errors match both ErrInvalid and lp.ErrUnsupported (the input is outside the model).
func (a *Arena) Validate() error {
	bad := func(format string, args ...any) error {
		return fmt.Errorf("%w: %w", ErrInvalid, lp.Unsupported(format, args...))
	}
	if a.err != nil {
		return bad("%v", a.err)
	}
	if len(a.vertices) == 0 {
		return bad("the arena has no vertex")
	}
	ids := map[int]bool{}
	for v, vx := range a.vertices {
		if ids[vx.ID] {
			return bad("duplicate vertex id %d", vx.ID)
		}
		ids[vx.ID] = true
		if vx.Owner > Random {
			return bad("vertex %d has owner %d", v, vx.Owner)
		}
		if len(a.out[v]) == 0 {
			return bad("vertex %d (%s) has no outgoing edge", vx.ID, vx.Label)
		}
		if vx.Owner == Random {
			sum := new(big.Rat)
			for _, e := range a.out[v] {
				p := a.edges[e].Prob
				if p == nil || p.Sign() <= 0 {
					return bad("random vertex %d: edge %d has probability %v, want > 0", vx.ID, e, p)
				}
				sum.Add(sum, p)
			}
			if sum.Cmp(big.NewRat(1, 1)) != 0 {
				return bad("random vertex %d: probabilities sum to %s, want exactly 1", vx.ID, sum.RatString())
			}
		} else {
			for _, e := range a.out[v] {
				if a.edges[e].Prob != nil {
					return bad("%s vertex %d: edge %d carries a probability", vx.Owner, vx.ID, e)
				}
			}
		}
	}
	return nil
}

// NumVertices is the number of vertices.
func (a *Arena) NumVertices() int { return len(a.vertices) }

// NumEdges is the number of edges.
func (a *Arena) NumEdges() int { return len(a.edges) }

// Vertex returns vertex v.
func (a *Arena) Vertex(v int) Vertex { return a.vertices[v] }

// Edge returns edge e.
func (a *Arena) Edge(e int) Edge { return a.edges[e] }

// Out returns the indices of v's outgoing edges (do not modify).
func (a *Arena) Out(v int) []int { return a.out[v] }

// Owner returns v's owner.
func (a *Arena) Owner(v int) Owner { return a.vertices[v].Owner }

// Deterministic reports whether the arena has no Random vertex.
func (a *Arena) Deterministic() bool {
	for _, v := range a.vertices {
		if v.Owner == Random {
			return false
		}
	}
	return true
}

// Strategy is a positional strategy: for each vertex, the index of the chosen outgoing edge, or -1 where the
// strategy does not choose (other players' vertices). Strategies of Max and Min are kept separately.
type Strategy []int

// Succ returns the successor chosen at v, or -1.
func (s Strategy) Succ(a *Arena, v int) int {
	if v < 0 || v >= len(s) || s[v] < 0 {
		return -1
	}
	return a.edges[s[v]].To
}

// validStrategy checks that s chooses an outgoing edge at every vertex owned by o (and nothing elsewhere is
// required).
func (a *Arena) validStrategy(s Strategy, o Owner) error {
	if len(s) != len(a.vertices) {
		return fmt.Errorf("%s strategy has %d entries, want %d", o, len(s), len(a.vertices))
	}
	for v, vx := range a.vertices {
		if vx.Owner != o {
			continue
		}
		e := s[v]
		if e < 0 || e >= len(a.edges) || a.edges[e].From != v {
			return fmt.Errorf("%s strategy: vertex %d chooses edge %d, not one of its own", o, vx.ID, e)
		}
	}
	return nil
}

func newStrategy(n int) Strategy {
	s := make(Strategy, n)
	for i := range s {
		s[i] = -1
	}
	return s
}

// firstEdges is the strategy choosing the first edge at every vertex owned by o.
func (a *Arena) firstEdges(o Owner) Strategy {
	s := newStrategy(len(a.vertices))
	for v, vx := range a.vertices {
		if vx.Owner == o {
			s[v] = a.out[v][0]
		}
	}
	return s
}
