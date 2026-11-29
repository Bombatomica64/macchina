package game

import (
	"encoding/json"
	"fmt"
	"math/big"

	"github.com/Bombatomica64/macchina/lp"
)

// Tropical linear feasibility (paper Corollary 12, via the mean-payoff game of Akian, Gaubert and Guterman):
//
//	max_j (A_rj + x_j) <= max_j (B_rj + x_j)   for every row r,   entries rational or -inf (nil).
//
// The game: a Min vertex per coordinate i, a Max vertex per row r; i -> r when A_ri is finite, with weight
// -A_ri; r -> j when B_rj is finite, with weight B_rj; a vertex without moves gets a self-loop of weight 0 (Min) or
// -1 (Max). Coordinates of nonnegative value are exactly those finite in some solution. With Max's optimal
// strategy fixed, x_i = min(0, least weight of a walk from i to a coordinate vertex) (Bellman-Ford) solves the
// system on them; every other coordinate is -inf, certified by Min's optimal strategy (every cycle reachable from
// it under that strategy has negative weight).

// TropicalProblem is a tropical system; nil entries are -inf.
type TropicalProblem struct {
	Name string
	A, B [][]*big.Rat
}

// TropicalResult is a maximum-support solution: X is finite (non-nil) exactly where some solution is finite.
// Feasible means finite everywhere. Certificates[i], for each -inf coordinate i, maps coordinates to rows: a Min
// positional strategy under which every cycle reachable from i has negative weight.
type TropicalResult struct {
	Feasible     bool
	X            []*big.Rat
	Certificates map[int]map[int]int
	// GameValues are the AGG game's values, coordinates first, then rows.
	GameValues []*big.Rat
}

func (p *TropicalProblem) dims() (int, int, error) {
	m := len(p.A)
	if m == 0 || len(p.B) != m {
		return 0, 0, lp.Unsupported("tropical system needs m >= 1 rows in both A and B")
	}
	n := len(p.A[0])
	for r := 0; r < m; r++ {
		if len(p.A[r]) != n || len(p.B[r]) != n {
			return 0, 0, lp.Unsupported("tropical row %d does not have n=%d entries", r, n)
		}
	}
	if n == 0 {
		return 0, 0, lp.Unsupported("tropical system needs n >= 1 coordinates")
	}
	return m, n, nil
}

// SolveTropical computes a maximum-support solution with certificates.
func SolveTropical(p *TropicalProblem, opt Options) (*TropicalResult, error) {
	m, n, err := p.dims()
	if err != nil {
		return nil, err
	}
	a := New()
	for i := 0; i < n; i++ {
		a.AddVertex(Min, fmt.Sprintf("x%d", i))
	}
	for r := 0; r < m; r++ {
		a.AddVertex(Max, fmt.Sprintf("row%d", r))
	}
	edgeRow := map[int]int{} // edge -> row, for coordinate edges
	for i := 0; i < n; i++ {
		for r := 0; r < m; r++ {
			if p.A[r][i] != nil {
				edgeRow[a.AddEdge(i, n+r, new(big.Rat).Neg(p.A[r][i]), "")] = r
			}
		}
		if len(a.Out(i)) == 0 {
			a.AddEdge(i, i, nil, "dead end")
		}
	}
	for r := 0; r < m; r++ {
		for j := 0; j < n; j++ {
			if p.B[r][j] != nil {
				a.AddEdge(n+r, j, p.B[r][j], "")
			}
		}
		if len(a.Out(n+r)) == 0 {
			a.AddEdge(n+r, n+r, big.NewRat(-1, 1), "dead end")
		}
	}
	s, err := Solve(a, Objective{Kind: MeanPayoff}, opt)
	if err != nil {
		return nil, err
	}
	res := &TropicalResult{X: make([]*big.Rat, n), Certificates: map[int]map[int]int{}, GameValues: s.Values}
	// least walk weights to coordinate vertices with Max fixed, at most 0 (the empty walk)
	d := make([]*big.Rat, n)
	for i := 0; i < n; i++ {
		if s.Values[i].Sign() >= 0 {
			d[i] = new(big.Rat)
		}
	}
	for round := 0; round <= n+m; round++ {
		changed := false
		for i := 0; i < n; i++ {
			if d[i] == nil {
				continue
			}
			for _, e := range a.Out(i) {
				r, ok := edgeRow[e]
				if !ok {
					continue
				}
				f := a.Edge(s.MaxStrategy[n+r])
				j := f.To
				if j >= n || d[j] == nil {
					return nil, fmt.Errorf("game: tropical walk leaves the nonnegative region at row %d", r)
				}
				w := new(big.Rat).Add(a.Edge(e).Weight, f.Weight)
				w.Add(w, d[j])
				if w.Cmp(d[i]) < 0 {
					d[i], changed = w, true
				}
			}
		}
		if !changed {
			break
		}
		if round == n+m {
			return nil, fmt.Errorf("game: negative cycle reachable from a nonnegative coordinate")
		}
	}
	res.Feasible = true
	tau := map[int]int{}
	for i := 0; i < n; i++ {
		if r, ok := edgeRow[s.MinStrategy[i]]; ok && d[i] == nil {
			tau[i] = r
		}
	}
	for i := 0; i < n; i++ {
		res.X[i] = d[i]
		if d[i] == nil {
			res.Feasible = false
			res.Certificates[i] = tau
		}
	}
	if err := CheckTropical(p, res); err != nil {
		return nil, fmt.Errorf("game: internal error, tropical result fails its check: %w", err)
	}
	return res, nil
}

// CheckTropical verifies r by evaluation and graph search only: every row holds at X (-inf entries and empty
// maxima handled), Feasible matches X, and for every -inf coordinate i the certificate's Min strategy leaves no
// cycle of nonnegative weight reachable from i (rows with no finite right-hand entry are allowed dead ends).
func CheckTropical(p *TropicalProblem, r *TropicalResult) error {
	m, n, err := p.dims()
	if err != nil {
		return err
	}
	if len(r.X) != n {
		return fmt.Errorf("x has %d entries, want %d", len(r.X), n)
	}
	tmax := func(M [][]*big.Rat, row int) *big.Rat {
		var best *big.Rat
		for j := 0; j < n; j++ {
			if M[row][j] == nil || r.X[j] == nil {
				continue
			}
			s := new(big.Rat).Add(M[row][j], r.X[j])
			if best == nil || s.Cmp(best) > 0 {
				best = s
			}
		}
		return best
	}
	allFinite := true
	for row := 0; row < m; row++ {
		l, rr := tmax(p.A, row), tmax(p.B, row)
		if l != nil && (rr == nil || l.Cmp(rr) > 0) {
			return fmt.Errorf("row %d violated", row)
		}
	}
	for i := 0; i < n; i++ {
		if r.X[i] != nil {
			continue
		}
		allFinite = false
		tau := r.Certificates[i]
		// vertices: coordinates 0..n-1, rows n..n+m-1; longest paths by Floyd-Warshall (max-plus)
		N := n + m
		W := make([][]*big.Rat, N)
		for k := range W {
			W[k] = make([]*big.Rat, N)
		}
		reached := make([]bool, N)
		reached[i] = true
		stack := []int{i}
		for len(stack) > 0 {
			u := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			var next [][2]any
			if u < n {
				row, ok := tau[u]
				if !ok || row < 0 || row >= m || p.A[row][u] == nil {
					return fmt.Errorf("certificate %d: no finite row chosen at coordinate %d", i, u)
				}
				next = append(next, [2]any{n + row, new(big.Rat).Neg(p.A[row][u])})
			} else {
				for j := 0; j < n; j++ {
					if p.B[u-n][j] != nil {
						next = append(next, [2]any{j, p.B[u-n][j]})
					}
				}
			}
			for _, nx := range next {
				y, w := nx[0].(int), nx[1].(*big.Rat)
				if W[u][y] == nil || w.Cmp(W[u][y]) > 0 {
					W[u][y] = w
				}
				if !reached[y] {
					reached[y] = true
					stack = append(stack, y)
				}
			}
		}
		for k := 0; k < N; k++ {
			for a := 0; a < N; a++ {
				for b := 0; b < N; b++ {
					if W[a][k] != nil && W[k][b] != nil {
						s := new(big.Rat).Add(W[a][k], W[k][b])
						if W[a][b] == nil || s.Cmp(W[a][b]) > 0 {
							W[a][b] = s
						}
					}
				}
			}
		}
		for k := 0; k < N; k++ {
			if reached[k] && W[k][k] != nil && W[k][k].Sign() >= 0 {
				return fmt.Errorf("certificate %d: a cycle of nonnegative weight through vertex %d", i, k)
			}
		}
	}
	if r.Feasible != allFinite {
		return fmt.Errorf("feasible=%v but x finite everywhere=%v", r.Feasible, allFinite)
	}
	return nil
}

type tropicalJSON struct {
	Kind   string          `json:"kind"`
	Name   string          `json:"name"`
	M      int             `json:"m"`
	N      int             `json:"n"`
	A      [][]string      `json:"A"`
	B      [][]string      `json:"B"`
	Expect json.RawMessage `json:"expect,omitempty"`
}

func parseTropEntry(s string) (*big.Rat, error) {
	if s == "-inf" {
		return nil, nil
	}
	return lp.ParseRat(s)
}

// ParseTropical reads {"kind":"tropical","m","n","A","B"} ("-inf" allowed) and returns the raw "expect" member.
func ParseTropical(data []byte) (*TropicalProblem, json.RawMessage, error) {
	var tj tropicalJSON
	if err := json.Unmarshal(data, &tj); err != nil {
		return nil, nil, lp.Unsupported("malformed tropical fixture: %v", err)
	}
	if tj.Kind != "tropical" {
		return nil, nil, lp.Unsupported("fixture kind %q is not \"tropical\"", tj.Kind)
	}
	p := &TropicalProblem{Name: tj.Name}
	for _, src := range []struct {
		in  [][]string
		out *[][]*big.Rat
	}{{tj.A, &p.A}, {tj.B, &p.B}} {
		for r, row := range src.in {
			var out []*big.Rat
			for j, s := range row {
				x, err := parseTropEntry(s)
				if err != nil {
					return nil, nil, fmt.Errorf("entry [%d][%d]: %w", r, j, err)
				}
				out = append(out, x)
			}
			*src.out = append(*src.out, out)
		}
	}
	m, n, err := p.dims()
	if err != nil {
		return nil, nil, err
	}
	if m != tj.M || n != tj.N {
		return nil, nil, lp.Unsupported("declared m=%d n=%d disagree with the matrices (%d x %d)", tj.M, tj.N, m, n)
	}
	return p, tj.Expect, nil
}

// MarshalJSON writes the result in the shared format {"status","x","certificates"}.
func (r *TropicalResult) MarshalJSON() ([]byte, error) {
	x := make([]string, len(r.X))
	for i, v := range r.X {
		if v == nil {
			x[i] = "-inf"
		} else {
			x[i] = v.RatString()
		}
	}
	status := "infeasible"
	if r.Feasible {
		status = "feasible"
	}
	certs := map[string]map[string]int{}
	for i, t := range r.Certificates {
		c := map[string]int{}
		for k, row := range t {
			c[fmt.Sprint(k)] = row
		}
		certs[fmt.Sprint(i)] = c
	}
	return json.Marshal(map[string]any{"status": status, "x": x, "certificates": certs})
}
