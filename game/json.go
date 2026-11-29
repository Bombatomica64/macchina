package game

import (
	"encoding/json"
	"fmt"
	"math/big"
	"strconv"

	"github.com/Bombatomica64/macchina/lp"
)

// Fixture I/O in the shared format (spec/CONVENTIONS.md):
//
//	{"kind":"game", "objective":"meanpayoff"|..., "lambda":"9/10"?, "target":[ids]?,
//	 "vertices":[{"id":0,"owner":"max"|"min"|"random","priority":k?}],
//	 "edges":[{"from":u,"to":v,"weight":"w","prob":"p"?}], "expect":{...}?}
//
// Outcome: {"values":{id:"r"}, "strategy_max":{id:succ}, "strategy_min":{id:succ}, "certificate":{...}}.

type vertexJSON struct {
	ID       int     `json:"id"`
	Owner    string  `json:"owner"`
	Priority *int    `json:"priority,omitempty"`
	Weight   *string `json:"weight,omitempty"`
}

type edgeJSON struct {
	From   int     `json:"from"`
	To     int     `json:"to"`
	Weight string  `json:"weight"`
	Prob   *string `json:"prob,omitempty"`
}

type gameJSON struct {
	Kind      string          `json:"kind"`
	Name      string          `json:"name,omitempty"`
	Objective string          `json:"objective"`
	Lambda    *string         `json:"lambda,omitempty"`
	Target    []int           `json:"target,omitempty"`
	Vertices  []vertexJSON    `json:"vertices"`
	Edges     []edgeJSON      `json:"edges"`
	Expect    json.RawMessage `json:"expect,omitempty"`
}

// ParseGame reads a game fixture and returns the arena, the objective and the raw "expect" member. Malformed or
// out-of-model input is an lp.ErrUnsupported error.
func ParseGame(data []byte) (*Arena, Objective, json.RawMessage, error) {
	var gj gameJSON
	if err := json.Unmarshal(data, &gj); err != nil {
		return nil, Objective{}, nil, lp.Unsupported("malformed game fixture: %v", err)
	}
	if gj.Kind != "game" {
		return nil, Objective{}, nil, lp.Unsupported("fixture kind %q is not \"game\"", gj.Kind)
	}
	a := New()
	index := map[int]int{}
	for _, v := range gj.Vertices {
		o, err := ParseOwner(v.Owner)
		if err != nil {
			return nil, Objective{}, nil, err
		}
		if _, dup := index[v.ID]; dup {
			return nil, Objective{}, nil, lp.Unsupported("duplicate vertex id %d", v.ID)
		}
		if v.Weight != nil {
			return nil, Objective{}, nil, lp.Unsupported("vertex %d: vertex weights are not part of the model (put them on edges)", v.ID)
		}
		i := a.AddVertex(o, strconv.Itoa(v.ID))
		a.SetID(i, v.ID)
		if v.Priority != nil {
			a.SetPriority(i, *v.Priority)
		}
		index[v.ID] = i
	}
	for k, e := range gj.Edges {
		from, ok1 := index[e.From]
		to, ok2 := index[e.To]
		if !ok1 || !ok2 {
			return nil, Objective{}, nil, lp.Unsupported("edge %d: %d->%d names an unknown vertex", k, e.From, e.To)
		}
		w, err := lp.ParseRat(e.Weight)
		if err != nil {
			return nil, Objective{}, nil, fmt.Errorf("edge %d weight: %w", k, err)
		}
		if e.Prob != nil {
			p, err := lp.ParseRat(*e.Prob)
			if err != nil {
				return nil, Objective{}, nil, fmt.Errorf("edge %d prob: %w", k, err)
			}
			a.AddRandomEdge(from, to, w, p, "")
		} else {
			a.AddEdge(from, to, w, "")
		}
	}
	if err := a.Validate(); err != nil {
		return nil, Objective{}, nil, err
	}
	obj := Objective{Kind: Kind(gj.Objective)}
	for _, t := range gj.Target {
		i, ok := index[t]
		if !ok {
			return nil, Objective{}, nil, lp.Unsupported("target %d is not a vertex", t)
		}
		obj.Target = append(obj.Target, i)
	}
	if gj.Lambda != nil {
		l, err := lp.ParseRat(*gj.Lambda)
		if err != nil {
			return nil, Objective{}, nil, fmt.Errorf("lambda: %w", err)
		}
		obj.Lambda = l
	}
	return a, obj, gj.Expect, nil
}

type certJSON struct {
	Kind   string   `json:"kind"`
	HLower []string `json:"h_lower,omitempty"`
	HUpper []string `json:"h_upper,omitempty"`
	Levels []int    `json:"levels,omitempty"` // almost_sure_buchi, one per vertex in arena order
	Ranks  []int    `json:"ranks,omitempty"`
}

type solutionJSON struct {
	Values      map[string]string `json:"values"`
	StrategyMax map[string]int    `json:"strategy_max"`
	StrategyMin map[string]int    `json:"strategy_min"`
	Certificate certJSON          `json:"certificate"`
}

func fmtRats(v []*big.Rat) []string {
	out := make([]string, len(v))
	for i, x := range v {
		out[i] = x.RatString()
	}
	return out
}

// SolutionJSON writes s in the shared outcome format (vertex ids, successor ids).
func SolutionJSON(a *Arena, s *Solution) ([]byte, error) {
	sj := solutionJSON{Values: map[string]string{}, StrategyMax: map[string]int{}, StrategyMin: map[string]int{},
		Certificate: certJSON{Kind: s.Certificate.Kind, HLower: fmtRats(s.Certificate.HLower), HUpper: fmtRats(s.Certificate.HUpper),
			Levels: s.Certificate.Level, Ranks: s.Certificate.Rank}}
	for v := 0; v < a.NumVertices(); v++ {
		id := strconv.Itoa(a.Vertex(v).ID)
		sj.Values[id] = s.Values[v].RatString()
		switch a.Owner(v) {
		case Max:
			sj.StrategyMax[id] = a.Vertex(a.Edge(s.MaxStrategy[v]).To).ID
		case Min:
			sj.StrategyMin[id] = a.Vertex(a.Edge(s.MinStrategy[v]).To).ID
		}
	}
	return json.Marshal(sj)
}

// ParseSolution reads an outcome in the shared format for arena a and objective obj (to check certificates
// produced elsewhere, e.g. the expected ones in fixtures or the Rust implementation's). Strategies name successors;
// the first edge to that successor is taken (fixtures have no parallel edges). An entry for an unknown vertex, for
// a vertex of the other owner, or naming a non-successor is an error, also where the move is forced; entries may
// be omitted only at forced vertices and at those the objective's encoding makes absorbing. The Solution reads
// Random vertices probabilistically (Chance zero), as fixtures do; Check it against the question.
func ParseSolution(a *Arena, obj Objective, data []byte) (*Solution, error) {
	var sj solutionJSON
	if err := json.Unmarshal(data, &sj); err != nil {
		return nil, lp.Unsupported("malformed outcome: %v", err)
	}
	index := map[int]int{}
	for v := 0; v < a.NumVertices(); v++ {
		index[a.Vertex(v).ID] = v
	}
	s := &Solution{Objective: obj, Values: make([]*big.Rat, a.NumVertices()),
		MaxStrategy: newStrategy(a.NumVertices()), MinStrategy: newStrategy(a.NumVertices()),
		Certificate: Certificate{Kind: sj.Certificate.Kind, Level: sj.Certificate.Levels, Rank: sj.Certificate.Ranks}}
	for id, x := range sj.Values {
		n, err := strconv.Atoi(id)
		if err != nil {
			return nil, lp.Unsupported("value key %q is not a vertex id", id)
		}
		v, ok := index[n]
		if !ok {
			return nil, lp.Unsupported("value for unknown vertex %d", n)
		}
		if s.Values[v], err = lp.ParseRat(x); err != nil {
			return nil, err
		}
	}
	absorbing := map[int]bool{}
	if obj.Kind == Reachability || obj.Kind == StochasticReach || obj.Kind == Safety {
		t := setOf(a.NumVertices(), obj.Target)
		for v := range t {
			absorbing[v] = t[v] != (obj.Kind == Safety)
		}
	}
	setStrategy := func(m map[string]int, st Strategy, o Owner) error {
		for v := 0; v < a.NumVertices(); v++ {
			if a.Owner(v) == o && (len(a.Out(v)) == 1 || absorbing[v]) {
				st[v] = a.Out(v)[0] // a forced move, or a vertex the objective's encoding makes absorbing: may be omitted
			}
		}
		for key, succ := range m {
			n, err := strconv.Atoi(key)
			v, ok := index[n]
			if err != nil || !ok {
				return lp.Unsupported("%s strategy names unknown vertex %q", o, key)
			}
			if a.Owner(v) != o {
				return lp.Unsupported("%s strategy has an entry for vertex %d, owned by %s", o, n, a.Owner(v))
			}
			found := false
			for _, e := range a.Out(v) {
				if a.Vertex(a.Edge(e).To).ID == succ {
					st[v], found = e, true
					break
				}
			}
			if !found {
				return lp.Unsupported("%s strategy at vertex %d names %d, not a successor", o, n, succ)
			}
		}
		return nil
	}
	if err := setStrategy(sj.StrategyMax, s.MaxStrategy, Max); err != nil {
		return nil, err
	}
	if err := setStrategy(sj.StrategyMin, s.MinStrategy, Min); err != nil {
		return nil, err
	}
	var err error
	for _, h := range []struct {
		in  []string
		out *[]*big.Rat
	}{{sj.Certificate.HLower, &s.Certificate.HLower}, {sj.Certificate.HUpper, &s.Certificate.HUpper}} {
		for _, x := range h.in {
			r, perr := lp.ParseRat(x)
			if perr != nil {
				return nil, perr
			}
			*h.out = append(*h.out, r)
		}
	}
	return s, err
}
