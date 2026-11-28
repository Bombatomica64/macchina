package audit

import (
	"encoding/json"
	"fmt"
	"math/big"
	"math/rand"
	"testing"

	"github.com/Bombatomica64/macchina/game"
)

// tropMax is max_j (M_rj + x_j) over finite terms, nil when empty.
func tropMax(row []*big.Rat, x []*big.Rat) *big.Rat {
	var best *big.Rat
	for j := range row {
		if row[j] == nil || x[j] == nil {
			continue
		}
		v := new(big.Rat).Add(row[j], x[j])
		if best == nil || v.Cmp(best) > 0 {
			best = v
		}
	}
	return best
}

func TestTropicalDifferential(t *testing.T) {
	rng := rand.New(rand.NewSource(77))
	N := scale(60, 600)
	entry := func() *big.Rat {
		if rng.Intn(3) == 0 {
			return nil
		}
		return big.NewRat(int64(rng.Intn(7)-3), int64(1+rng.Intn(2)))
	}
	var jobs []pyJob
	want := map[string][]bool{}
	solved := 0
	for k := 0; k < N; k++ {
		m, n := 1+rng.Intn(3), 1+rng.Intn(3)
		p := &game.TropicalProblem{A: make([][]*big.Rat, m), B: make([][]*big.Rat, m)}
		js := map[string]any{"kind": "tropical", "m": m, "n": n}
		var As, Bs [][]string
		for r := 0; r < m; r++ {
			p.A[r], p.B[r] = make([]*big.Rat, n), make([]*big.Rat, n)
			var ar, br []string
			for j := 0; j < n; j++ {
				p.A[r][j], p.B[r][j] = entry(), entry()
				ar, br = append(ar, tropStr(p.A[r][j])), append(br, tropStr(p.B[r][j]))
			}
			As, Bs = append(As, ar), append(Bs, br)
		}
		js["A"], js["B"] = As, Bs
		res, err := game.SolveTropical(p, game.Options{})
		if err != nil {
			t.Errorf("tropical #%d: %v\n%s", k, err, mustJSON(js))
			continue
		}
		solved++
		for r := 0; r < m; r++ { // independent evaluation
			l, rr := tropMax(p.A[r], res.X), tropMax(p.B[r], res.X)
			if l != nil && (rr == nil || l.Cmp(rr) > 0) {
				t.Errorf("tropical #%d: row %d violated by x=%v", k, r, res.X)
			}
		}
		fin := make([]bool, n)
		for i := range fin {
			fin[i] = res.X[i] != nil
		}
		out, _ := json.Marshal(res)
		var outM map[string]any
		_ = json.Unmarshal(out, &outM)
		id := fmt.Sprint(k)
		jobs = append(jobs, pyJob{"id": "chk|" + id, "op": "check", "inst": js, "out": outM},
			pyJob{"id": "ref|" + id, "op": "tropical_solve", "A": As, "B": Bs})
		want["ref|"+id] = fin
	}
	res := runPy(t, jobs)
	checked, compared := 0, 0
	for _, j := range jobs {
		if res == nil {
			break
		}
		id := j["id"].(string)
		r := res[id]
		if id[:3] == "chk" {
			checked++
			if !r.OK {
				t.Errorf("%s: Python checker rejects: %v %s", id, r.Errors, r.Exception)
			}
			continue
		}
		compared++
		if !r.OK {
			t.Errorf("%s: refsolve failed: %s", id, r.Exception)
		} else if fmt.Sprint(r.Finite) != fmt.Sprint(want[id]) {
			t.Errorf("%s: finite support refsolve %v, Go %v", id, r.Finite, want[id])
		}
	}
	t.Logf("tropical: instances=%d solved=%d pyCheck=%d refsolve=%d", N, solved, checked, compared)
}

func tropStr(x *big.Rat) string {
	if x == nil {
		return "-inf"
	}
	return x.RatString()
}
