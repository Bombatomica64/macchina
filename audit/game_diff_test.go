package audit

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"math/rand"
	"os"
	"sort"
	"testing"
	"time"

	"github.com/Bombatomica64/macchina/game"
	"github.com/Bombatomica64/macchina/lp"
)

// genArena draws an arena with 3..maxN vertices, out-degree 1..3 (no parallel edges), weights in -2..2 (ties),
// priorities 0..4, Random vertices when stochastic (one outcome of probability 2^-100 when tinyProb).
func genArena(rng *rand.Rand, maxN int, stochastic, tinyProb bool) *bArena {
	n := 3 + rng.Intn(maxN-2)
	b := &bArena{owner: make([]game.Owner, n), prio: make([]int, n), out: make([][]bEdge, n)}
	for v := 0; v < n; v++ {
		switch k := rng.Intn(6); {
		case stochastic && k < 2:
			b.owner[v] = game.Random
		case k%2 == 0:
			b.owner[v] = game.Max
		default:
			b.owner[v] = game.Min
		}
		b.prio[v] = rng.Intn(5)
		deg := 1 + rng.Intn(3)
		perm := rng.Perm(n)[:deg]
		for _, to := range perm {
			b.out[v] = append(b.out[v], bEdge{to: to, w: big.NewRat(int64(rng.Intn(5)-2), 1)})
		}
		if b.owner[v] == game.Random {
			rest := big.NewRat(1, 1)
			start := 0
			if tinyProb && deg >= 2 {
				tiny := new(big.Rat).Inv(pow2(100))
				b.out[v][0].p = tiny
				rest.Sub(rest, tiny)
				start = 1
			}
			ws := make([]int64, deg)
			var tot int64
			for k := start; k < deg; k++ {
				ws[k] = int64(1 + rng.Intn(4))
				tot += ws[k]
			}
			for k := start; k < deg; k++ {
				b.out[v][k].p = new(big.Rat).Mul(rest, big.NewRat(ws[k], tot))
			}
		}
	}
	return b
}

// gameConfig is one family of the game sweep.
type gameConfig struct {
	name       string
	kind       game.Kind
	lambda     *big.Rat
	stochastic bool
	tinyProb   bool
	chance     game.Chance
	resolve    int // brute force's reading of Random vertices: 0 probabilistic, 1 Min, 2 Max
	target     bool
	// slowHalving: the Halving method needs minutes per arena (or gives up), run only under AUDIT_HEAVY=1.
	slowHalving bool
}

func gameConfigs() []gameConfig {
	l2, l3, l5 := big.NewRat(1, 2), big.NewRat(999, 1000), big.NewRat(99999, 100000)
	return []gameConfig{
		{name: "disc-1/2", kind: game.Discounted, lambda: l2},
		{name: "disc-999/1000", kind: game.Discounted, lambda: l3, slowHalving: true},
		{name: "disc-99999/100000", kind: game.Discounted, lambda: l5, slowHalving: true},
		{name: "disc-1/2-stoch-tiny", kind: game.Discounted, lambda: l2, stochastic: true, tinyProb: true},
		{name: "disc-999/1000-stoch", kind: game.Discounted, lambda: l3, stochastic: true, slowHalving: true},
		{name: "disc-99999/100000-stoch-tiny", kind: game.Discounted, lambda: l5, stochastic: true, tinyProb: true, slowHalving: true},
		{name: "meanpayoff", kind: game.MeanPayoff},
		{name: "meanpayoff-stoch", kind: game.MeanPayoff, stochastic: true},
		{name: "meanpayoff-stoch-tiny", kind: game.MeanPayoff, stochastic: true, tinyProb: true, slowHalving: true},
		{name: "reach", kind: game.Reachability, target: true},
		{name: "safety", kind: game.Safety, target: true},
		{name: "reach-adversarial", kind: game.Reachability, target: true, stochastic: true, chance: game.Adversarial, resolve: 1},
		{name: "safety-cooperative", kind: game.Safety, target: true, stochastic: true, chance: game.Cooperative, resolve: 2},
		{name: "reach-prob", kind: game.Reachability, target: true, stochastic: true},
		{name: "safety-prob-tiny", kind: game.Safety, target: true, stochastic: true, tinyProb: true},
		{name: "stochreach", kind: game.StochasticReach, target: true, stochastic: true},
		{name: "stochreach-tiny", kind: game.StochasticReach, target: true, stochastic: true, tinyProb: true},
		{name: "buchi", kind: game.Buchi, target: true},
		{name: "cobuchi", kind: game.CoBuchi, target: true},
		{name: "parity", kind: game.Parity},
		{name: "buchi-adversarial", kind: game.Buchi, target: true, stochastic: true, chance: game.Adversarial, resolve: 1},
		{name: "parity-cooperative", kind: game.Parity, stochastic: true, chance: game.Cooperative, resolve: 2},
		{name: "parity-adversarial", kind: game.Parity, stochastic: true, chance: game.Adversarial, resolve: 1},
	}
}

func gameInstJSON(b *bArena, o bObjective) map[string]any {
	var vs []map[string]any
	var es []map[string]any
	for v, ow := range b.owner {
		vs = append(vs, map[string]any{"id": v, "owner": ow.String(), "priority": b.prio[v]})
		for _, e := range b.out[v] {
			m := map[string]any{"from": v, "to": e.to, "weight": e.w.RatString()}
			if e.p != nil {
				m["prob"] = e.p.RatString()
			}
			es = append(es, m)
		}
	}
	g := map[string]any{"kind": "game", "objective": string(o.kind), "vertices": vs, "edges": es}
	if o.lambda != nil {
		g["lambda"] = o.lambda.RatString()
	}
	if o.target != nil {
		t := []int{}
		for v := range b.owner {
			if o.target[v] {
				t = append(t, v)
			}
		}
		g["target"] = t
	}
	return g
}

// gameTally counts what was actually run per config and method.
type gameTally struct{ arenas, solved, unsupported, overBudget, stratChecked, pyChecked, refCompared int }

// solveBudget bounds one game.Solve call in the sweep (AUDIT_SOLVE_BUDGET overrides, e.g. "120s").
var solveBudget = func() time.Duration {
	if d, err := time.ParseDuration(os.Getenv("AUDIT_SOLVE_BUDGET")); err == nil {
		return d
	}
	return 30 * time.Second
}()

var errBudget = errors.New("solve budget exceeded")

// solveWithin runs game.Solve with a wall-clock budget; past it the call is abandoned (its goroutine keeps
// running until the test binary exits) and errBudget is returned.
func solveWithin(a *game.Arena, obj game.Objective, opt game.Options, d time.Duration) (*game.Solution, error, time.Duration) {
	type res struct {
		s   *game.Solution
		err error
	}
	ch := make(chan res, 1)
	t0 := time.Now()
	go func() {
		s, err := game.Solve(a, obj, opt)
		ch <- res{s, err}
	}()
	select {
	case r := <-ch:
		return r.s, r.err, time.Since(t0)
	case <-time.After(d):
		return nil, errBudget, d
	}
}

func TestGameDifferential(t *testing.T) {
	rng := rand.New(rand.NewSource(1128))
	per := scale(8, 80)
	tally := map[string]*gameTally{}
	var jobs []pyJob
	refWant := map[string][]*big.Rat{}
	for _, cfg := range gameConfigs() {
		for i := 0; i < per; i++ {
			var b *bArena
			for {
				b = genArena(rng, 7, cfg.stochastic, cfg.tinyProb)
				if b.pairs(cfg.resolve) <= 1500 {
					break
				}
			}
			o := bObjective{kind: cfg.kind, lambda: cfg.lambda}
			gobj := game.Objective{Kind: cfg.kind, Lambda: cfg.lambda}
			if cfg.target {
				o.target = map[int]bool{}
				for v := range b.owner {
					if rng.Intn(3) == 0 {
						o.target[v] = true
						gobj.Target = append(gobj.Target, v)
					}
				}
			}
			a := b.toGame()
			want, err := b.brute(o, cfg.resolve)
			if err != nil {
				t.Errorf("%s #%d: brute force: %v", cfg.name, i, err)
				continue
			}
			for _, m := range []game.Method{game.StrategyIteration, game.Halving} {
				key := cfg.name + "/" + m.String()
				if m == game.Halving && cfg.slowHalving && !heavy() {
					continue // TestAuditFindingHalvingNearOneDiscount: a minute or more per arena
				}
				tl := tally[key]
				if tl == nil {
					tl = &gameTally{}
					tally[key] = tl
				}
				tl.arenas++
				if os.Getenv("AUDIT_TRACE") == "1" {
					fmt.Fprintf(os.Stderr, "TRACE %s #%d %s\n", key, i, mustJSON(gameInstJSON(b, o)))
				}
				s, err, took := solveWithin(a, gobj, game.Options{Method: m, Chance: cfg.chance}, solveBudget)
				if took > 5*time.Second {
					t.Logf("SLOW %s #%d: %v", key, i, took)
				}
				if errors.Is(err, errBudget) {
					tl.overBudget++ // a performance finding, not a wrong answer (TestAuditFindingHalvingNearOneDiscount)
					t.Logf("%s #%d: Solve did not return within %v (abandoned)\n%s", key, i, solveBudget, mustJSON(gameInstJSON(b, o)))
					continue
				}
				if errors.Is(err, lp.ErrUnsupported) {
					t.Logf("%s #%d: unsupported: %v", key, i, err)
					tl.unsupported++
					continue
				}
				if err != nil {
					t.Errorf("%s #%d: Solve: %v\n%s", key, i, err, mustJSON(gameInstJSON(b, o)))
					continue
				}
				tl.solved++
				if !eqVec(s.Values, want.value) {
					t.Errorf("%s #%d: values %v, brute force %v\n%s", key, i, ratStrs(s.Values), ratStrs(want.value), mustJSON(gameInstJSON(b, o)))
					continue
				}
				iMax := b.choiceIndex(s.MaxStrategy, want.maxVerts, want.maxChoices)
				iMin := b.choiceIndex(s.MinStrategy, want.minVerts, want.minChoices)
				if iMax < 0 || iMin < 0 {
					t.Errorf("%s #%d: returned strategies are not positional choices at every vertex (max %v, min %v)", key, i, s.MaxStrategy, s.MinStrategy)
					continue
				}
				if l := want.lowOf(iMax); !eqVec(l, want.value) {
					t.Errorf("%s #%d: Max's strategy guarantees only %v, value %v\n%s", key, i, ratStrs(l), ratStrs(want.value), mustJSON(gameInstJSON(b, o)))
				}
				if u := want.upOf(iMin); !eqVec(u, want.value) {
					t.Errorf("%s #%d: Min's strategy concedes %v, value %v\n%s", key, i, ratStrs(u), ratStrs(want.value), mustJSON(gameInstJSON(b, o)))
				}
				tl.stratChecked++
				if cfg.resolve == 0 && cfg.kind != game.Buchi && cfg.kind != game.CoBuchi {
					out, err := game.SolutionJSON(a, s)
					if err != nil {
						t.Fatal(err)
					}
					var outM map[string]any
					if err := json.Unmarshal(out, &outM); err != nil {
						t.Fatal(err)
					}
					jobs = append(jobs, pyJob{"id": fmt.Sprintf("chk|%s|%d", key, i), "op": "check", "inst": gameInstJSON(b, o), "out": outM})
				}
			}
			if cfg.resolve == 0 && cfg.kind != game.Buchi && cfg.kind != game.CoBuchi && b.n() <= 5 && b.pairs(0) <= 200 {
				id := fmt.Sprintf("ref|%s|%d", cfg.name, i)
				jobs = append(jobs, pyJob{"id": id, "op": "game_solve", "g": gameInstJSON(b, o)})
				refWant[id] = want.value
			}
		}
	}
	res := runPy(t, jobs)
	for _, j := range jobs {
		if res == nil {
			break
		}
		id := j["id"].(string)
		r := res[id]
		var kind, key string
		var i int
		fmt.Sscanf(id, "%3s", &kind)
		parts := splitBar(id)
		key, i = parts[1], atoi(parts[2])
		if kind == "chk" {
			tally[key].pyChecked++
			if !r.OK {
				t.Errorf("%s #%d: Python checker rejects the exported solution: %v %s\n%s", key, i, r.Errors, r.Exception, mustJSON(j))
			}
			continue
		}
		tally[key+"/"+game.StrategyIteration.String()].refCompared++
		if !r.OK {
			t.Errorf("%s #%d: refsolve failed: %s", key, i, r.Exception)
			continue
		}
		if fmt.Sprint(r.Values) != fmt.Sprint(ratStrs(refWant[id])) {
			t.Errorf("%s #%d: refsolve values %v, brute force %v", key, i, r.Values, ratStrs(refWant[id]))
		}
	}
	keys := make([]string, 0, len(tally))
	for k := range tally {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		v := tally[k]
		t.Logf("game %-48s arenas=%d solved=%d unsupported=%d overBudget=%d strategiesChecked=%d pyCheck=%d refsolve=%d", k, v.arenas, v.solved, v.unsupported, v.overBudget, v.stratChecked, v.pyChecked, v.refCompared)
	}
}

func splitBar(s string) []string {
	var out []string
	cur := ""
	for _, c := range s {
		if c == '|' {
			out = append(out, cur)
			cur = ""
			continue
		}
		cur += string(c)
	}
	return append(out, cur)
}

func atoi(s string) int {
	var i int
	fmt.Sscan(s, &i)
	return i
}

func mustJSON(x any) string {
	b, _ := json.Marshal(x)
	return string(b)
}
