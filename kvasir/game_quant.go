package kvasir

import (
	"cmp"
	"errors"
	"fmt"
	"math"
	"math/big"
	"slices"
	"time"
)

// Quantitative questions (games-kvasir.md): the minimum probability that the work succeeds under an assumed fault
// distribution (a stochastic reachability game), and the worst-case long-run retry overhead (a mean-payoff game). Their
// values are rationals that no attractor computes: these are where the linear-programming solvers are needed (package
// game, the shared conventions), and the arena goes to them in the conventions' form. The answers are checked here
// by a simpler certificate checker (CheckReach, CheckMeanPayoff), as the qualitative ones are.

// ConvVertex, ConvEdge and ConvArena are an arena in the shared conventions' form.
type ConvVertex struct {
	ID       int    `json:"id"`
	Owner    string `json:"owner"`
	Priority *int   `json:"priority,omitempty"`
}

// ConvEdge is an edge in the conventions' form: weight and probability exact rationals.
type ConvEdge struct {
	From   int    `json:"from"`
	To     int    `json:"to"`
	Weight string `json:"weight"`
	Prob   string `json:"prob,omitempty"`
}

// ConvArena is {"kind":"game", ...}.
type ConvArena struct {
	Kind     string       `json:"kind"`
	Vertices []ConvVertex `json:"vertices"`
	Edges    []ConvEdge   `json:"edges"`
}

// QuantOutcome is a solver's answer in the conventions' form: a value per vertex and positional strategies (the
// successor each player takes).
type QuantOutcome struct {
	Values      map[int]*big.Rat
	StrategyMax map[int]int
	StrategyMin map[int]int
}

// QuantSolver solves the quantitative games (package game's solvers through an adapter, or a reference).
type QuantSolver interface {
	// StochasticReach: Max maximises, Min minimises the probability of reaching target.
	StochasticReach(a ConvArena, target []int) (QuantOutcome, error)
	// MeanPayoff: Max maximises the liminf average edge weight.
	MeanPayoff(a ConvArena) (QuantOutcome, error)
}

// QArena is a quantitative game: a plain arena (no fairness) with owners, weights and probabilities, every parallel
// edge merged (a player's: the best weight for it; chance's: the probabilities summed, the weight their average).
type QArena struct {
	Owner  []Owner
	Out    [][]QEdge
	Init   []int
	Target []bool
	// edgeOf maps (vertex, successor) back to the arena edge indices merged into it
	edgeOf []map[int][]int
}

// QEdge is an edge of a QArena.
type QEdge struct {
	To     int
	Weight *big.Rat
	Prob   *big.Rat
}

// quant merges an arena's parallel edges, with weight(v, k) the weight of edge k out of v and owner overriding the
// owners where it returns ok.
func (a *Arena) quant(weight func(v, k int) *big.Rat, owner func(v int) Owner) *QArena {
	n := len(a.V)
	q := &QArena{Owner: make([]Owner, n), Out: make([][]QEdge, n), Init: slices.Clone(a.Init), Target: make([]bool, n),
		edgeOf: make([]map[int][]int, n)}
	for v := range n {
		q.Owner[v] = owner(v)
		q.edgeOf[v] = map[int][]int{}
		for k, e := range a.Out[v] {
			w := new(big.Rat)
			if weight != nil {
				w = weight(v, k)
			}
			i := slices.IndexFunc(q.Out[v], func(x QEdge) bool { return x.To == e.To })
			q.edgeOf[v][e.To] = append(q.edgeOf[v][e.To], k)
			if i < 0 {
				qe := QEdge{To: e.To, Weight: w}
				if q.Owner[v] == Random {
					qe.Prob = new(big.Rat).Set(e.Prob)
					qe.Weight = new(big.Rat).Mul(w, e.Prob) // weighted sum, divided below
				}
				q.Out[v] = append(q.Out[v], qe)
				continue
			}
			x := &q.Out[v][i]
			switch q.Owner[v] {
			case Random:
				x.Prob = new(big.Rat).Add(x.Prob, e.Prob)
				x.Weight = new(big.Rat).Add(x.Weight, new(big.Rat).Mul(w, e.Prob))
			case Max:
				if w.Cmp(x.Weight) > 0 {
					x.Weight = w
				}
			case Min:
				if w.Cmp(x.Weight) < 0 {
					x.Weight = w
				}
			}
		}
		if q.Owner[v] == Random {
			for i := range q.Out[v] {
				x := &q.Out[v][i]
				x.Weight = new(big.Rat).Quo(x.Weight, x.Prob)
			}
		}
	}
	return q
}

// Conv is q in the conventions' form.
func (q *QArena) Conv() ConvArena {
	c := ConvArena{Kind: "game"}
	for v := range q.Owner {
		c.Vertices = append(c.Vertices, ConvVertex{ID: v, Owner: q.Owner[v].String()})
		for _, e := range q.Out[v] {
			ce := ConvEdge{From: v, To: e.To, Weight: e.Weight.RatString()}
			if e.Prob != nil {
				ce.Prob = e.Prob.RatString()
			}
			c.Edges = append(c.Edges, ce)
		}
	}
	return c
}

// QuantAnswer is a quantitative question's answer.
type QuantAnswer struct {
	Question string
	// Values per vertex; Value the worst over the initial states (the guarantee from every initial world).
	Values []*big.Rat
	Value  *big.Rat
	// StrategyMax and StrategyMin: the successor each takes (-1: not theirs).
	StrategyMax, StrategyMin []int
	// Policy: the controller's strategy as an observation-based policy, when it is one (PolicySource "strategy"),
	// else the best one enumerated ("enumerated", Value then its value), with PolicyValue its guarantee.
	Policy       Policy
	PolicySource string
	PolicyValue  *big.Rat
	// Assumptions are the probabilities the answer rests on (stated, never inferred).
	Assumptions []string
	Vertices    int
	Edges       int
	Solve       time.Duration
	Check       time.Duration
	Enumerate   time.Duration
}

// SuccessProbability is the probability the controller guarantees that the System comes to rest in a state where
// success holds (and the outside is done), against every scheduling, crash and outcome the assumptions leave to the
// environment, chance following Game.Probabilities.
func SuccessProbability[W any](a *GameArena[W], success func(W) bool, opt QuantOptions) (*QuantAnswer, error) {
	target := make([]bool, len(a.V))
	for v, x := range a.V {
		target[v] = x.Kind == StateVertex && x.Settled && len(a.Events[x.State]) == 0 && success(a.States[x.State].World)
	}
	owner := func(v int) Owner { return a.V[v].Owner }
	q := a.Arena.quant(nil, owner)
	q.Target = target
	opt.among(q)
	for v := range target {
		if target[v] {
			q.Out[v] = []QEdge{{To: v, Weight: new(big.Rat)}}
		}
	}
	ans := &QuantAnswer{Question: "the guaranteed probability of success", Assumptions: a.Assumptions}
	solve := func(q *QArena) (QuantOutcome, error) {
		var t []int
		for v, x := range q.Target {
			if x {
				t = append(t, v)
			}
		}
		return opt.Solver.StochasticReach(q.Conv(), t)
	}
	check := func(q *QArena, o QuantOutcome) error { return CheckReach(q, o) }
	return a.quantAnswer(ans, q, solve, check, opt.MaxPolicies)
}

// RetryOverhead is the worst-case long-run cost per step that the controller guarantees, cost the price of each of
// the System's steps (Redeliveries: a delivery of an event that failed before). The System runs again from an initial
// world each time it ends at rest (a new cycle), so the long run is over cycles; chance is the environment here (the
// worst case).
func RetryOverhead[W any](a *GameArena[W], cost func(from SysState[W], e SysEvent, to SysState[W]) int64,
	opt QuantOptions) (*QuantAnswer, error) {
	weight := func(v, k int) *big.Rat {
		e := a.Out[v][k]
		if e.Event < 0 {
			return new(big.Rat)
		}
		st := a.V[v].State
		return big.NewRat(-cost(a.States[st], a.Events[st][e.Event], a.States[a.V[e.To].State]), 1)
	}
	owner := func(v int) Owner {
		if a.V[v].Owner == Random {
			return Min
		}
		return a.V[v].Owner
	}
	q := a.Arena.quant(weight, owner)
	// a cycle that ended starts again: through a hub (the environment's: it picks the next initial world)
	hub := len(q.Owner)
	q.Owner = append(q.Owner, Min)
	q.Target = append(q.Target, false)
	q.edgeOf = append(q.edgeOf, map[int][]int{})
	var restart []QEdge
	for _, i := range a.Init {
		restart = append(restart, QEdge{To: i, Weight: new(big.Rat)})
	}
	q.Out = append(q.Out, restart)
	for v, x := range a.V {
		if x.Kind == StateVertex && len(a.Events[x.State]) == 0 {
			q.Out[v] = []QEdge{{To: hub, Weight: new(big.Rat)}}
			q.edgeOf[v] = map[int][]int{}
		}
	}
	ans := &QuantAnswer{Question: "the worst-case long-run retries per step (negated: Max maximises)"}
	opt.among(q)
	solve := func(q *QArena) (QuantOutcome, error) { return opt.Solver.MeanPayoff(q.Conv()) }
	check := func(q *QArena, o QuantOutcome) error { return CheckMeanPayoff(q, o) }
	return a.quantAnswer(ans, q, solve, check, opt.MaxPolicies)
}

// Redeliveries is a cost: 1 for a delivery of an event that failed before (a retry the bus makes), 0 otherwise.
func Redeliveries[W any](sys *System[W]) func(SysState[W], SysEvent, SysState[W]) int64 {
	return func(s SysState[W], e SysEvent, _ SysState[W]) int64 {
		if e.Kind != "deliver" {
			return 0
		}
		q := s.Queues[sys.member(e.Member).qname()]
		if e.Index < len(q) && q[e.Index].Fails > 0 {
			return 1
		}
		return 0
	}
}

// quantAnswer solves q, checks the certificate, and turns the strategy into a policy (enumerating the
// observation-based ones when it isn't one).
func (a *GameArena[W]) quantAnswer(ans *QuantAnswer, q *QArena, solve func(*QArena) (QuantOutcome, error),
	check func(*QArena, QuantOutcome) error, maxPolicies int) (*QuantAnswer, error) {
	n := len(q.Owner)
	ans.Vertices = n
	for _, out := range q.Out {
		ans.Edges += len(out)
	}
	t0 := time.Now()
	o, err := solve(q)
	if err != nil {
		return nil, err
	}
	ans.Solve = time.Since(t0)
	t1 := time.Now()
	if err := check(q, o); err != nil {
		return nil, fmt.Errorf("kvasir: the solver's quantitative certificate fails its check: %w", err)
	}
	ans.Check = time.Since(t1)
	ans.Values = make([]*big.Rat, n)
	ans.StrategyMax, ans.StrategyMin = make([]int, n), make([]int, n)
	for v := range n {
		ans.Values[v] = o.Values[v]
		ans.StrategyMax[v], ans.StrategyMin[v] = -1, -1
		if s, ok := o.StrategyMax[v]; ok && q.Owner[v] == Max {
			ans.StrategyMax[v] = s
		}
		if s, ok := o.StrategyMin[v]; ok && q.Owner[v] == Min {
			ans.StrategyMin[v] = s
		}
	}
	ans.Value = worst(q, ans.Values)
	t2 := time.Now()
	defer func() { ans.Enumerate = time.Since(t2) }()
	if p, ok := a.quantUniform(q, ans.StrategyMax); ok {
		ans.Policy, ans.PolicySource, ans.PolicyValue = p, "strategy", ans.Value
		return ans, nil
	}
	keys, all := a.keys()
	// each key's admissible alternatives: those every vertex of the key still offers (QuantOptions.Among prunes)
	alts := map[PolicyKey][]string{}
	for _, k := range keys {
		alts[k] = all[k]
	}
	for v, x := range a.V {
		if x.Kind != ChoiceVertex || q.Owner[v] != Max {
			continue
		}
		alts[x.Key] = slices.DeleteFunc(slices.Clone(alts[x.Key]), func(alt string) bool {
			to := a.Out[v][slices.Index(x.Alts, alt)].To
			return !slices.ContainsFunc(q.Out[v], func(e QEdge) bool { return e.To == to })
		})
	}
	limit := cmp.Or(maxPolicies, 4096)
	total := 1
	for _, k := range keys {
		if len(alts[k]) == 0 {
			return ans, nil // no policy keeps the guarantee at every vertex of this key
		}
		if total *= len(alts[k]); total > limit {
			ans.PolicySource = fmt.Sprintf("none: the strategy needs information the observations don't carry, and more than %d policies", limit)
			return ans, nil
		}
	}
	idx := make([]int, len(keys))
	for {
		p := Policy{}
		for i, k := range keys {
			p[k] = alts[k][idx[i]]
		}
		r, ok := a.restrictQ(q, p)
		if !ok {
			goto next
		}
		{
			o, err := solve(r)
			if err != nil {
				return nil, err
			}
			if err := check(r, o); err != nil {
				return nil, fmt.Errorf("kvasir: a policy's quantitative certificate fails its check: %w", err)
			}
			vals := make([]*big.Rat, n)
			for v := range n {
				vals[v] = o.Values[v]
			}
			if w := worst(r, vals); ans.PolicyValue == nil || w.Cmp(ans.PolicyValue) > 0 {
				ans.Policy, ans.PolicySource, ans.PolicyValue = p, "enumerated", w
			}
		}
	next:
		i := 0
		for ; i < len(keys); i++ {
			if idx[i]++; idx[i] < len(alts[keys[i]]) {
				break
			}
			idx[i] = 0
		}
		if i == len(keys) {
			return ans, nil
		}
	}
}

func worst(q *QArena, vals []*big.Rat) *big.Rat {
	var w *big.Rat
	for _, v := range q.Init {
		if w == nil || vals[v].Cmp(w) < 0 {
			w = vals[v]
		}
	}
	return w
}

// altOf is the alternative a choice vertex's successor stands for.
func (a *GameArena[W]) altOf(q *QArena, v, succ int) (string, bool) {
	ks := q.edgeOf[v][succ]
	if len(ks) == 0 {
		return "", false
	}
	return a.V[v].Alts[ks[0]], true
}

// quantUniform: the strategy as a policy, when it chooses alike at every choice vertex of one key reachable under it.
func (a *GameArena[W]) quantUniform(q *QArena, sigma []int) (Policy, bool) {
	keys, alts := a.keys()
	p := Policy{}
	for _, k := range keys {
		p[k] = alts[k][0]
	}
	seen := make([]bool, len(q.Owner))
	stack := slices.Clone(q.Init)
	for _, v := range stack {
		seen[v] = true
	}
	chosen := map[PolicyKey]string{}
	for len(stack) > 0 {
		v := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		out := q.Out[v]
		if v < len(a.V) && a.V[v].Kind == ChoiceVertex && q.Owner[v] == Max {
			alt, ok := a.altOf(q, v, sigma[v])
			if !ok {
				return nil, false
			}
			if c, ok := chosen[a.V[v].Key]; ok && c != alt {
				return nil, false
			}
			chosen[a.V[v].Key] = alt
			out = []QEdge{{To: sigma[v]}}
		}
		for _, e := range out {
			if !seen[e.To] {
				seen[e.To] = true
				stack = append(stack, e.To)
			}
		}
	}
	for k, alt := range chosen {
		p[k] = alt
	}
	return p, true
}

// restrictQ keeps, at each choice vertex, the policy's alternative's successor; not ok when an alternative is one the
// arena no longer offers (QuantOptions.Among).
func (a *GameArena[W]) restrictQ(q *QArena, p Policy) (*QArena, bool) {
	r := *q
	r.Out = slices.Clone(q.Out)
	for v, x := range a.V {
		if x.Kind != ChoiceVertex || q.Owner[v] != Max {
			continue
		}
		to := a.Out[v][slices.Index(x.Alts, p[x.Key])].To
		i := slices.IndexFunc(q.Out[v], func(e QEdge) bool { return e.To == to })
		if i < 0 {
			return nil, false
		}
		r.Out[v] = q.Out[v][i : i+1]
	}
	return &r, true
}

// QuantOptions are a quantitative question's solver and limits.
type QuantOptions struct {
	Solver QuantSolver
	// MaxPolicies bounds the observation-based policies enumerated when the strategy isn't one (default 4096).
	MaxPolicies int
	// Among, if set, a settlement game solved on the same arena (not live): the controller keeps to the moves that
	// stay in its winning region, so the quantity is optimised among the policies that keep the qualitative guarantee
	// (consistency first, then the probability). In an arena without cycles but at rest that is exactly those
	// policies; with cycles staying in the region is necessary, not sufficient: check the policy (CheckPolicy).
	Among *Settlement
}

// among prunes q's controller edges that leave Among's winning region (from inside it).
func (opt QuantOptions) among(q *QArena) {
	sol := opt.Among
	if sol == nil {
		return
	}
	for v := range sol.Win {
		if q.Owner[v] != Max || !sol.Win[v] {
			continue
		}
		var keep []QEdge
		for _, e := range q.Out[v] {
			if sol.Win[e.To] {
				keep = append(keep, e)
			}
		}
		q.Out[v] = keep
	}
}

// CheckReach checks a stochastic reachability outcome without solving anything: the values are a super-solution of
// the reachability equations with Min's strategy fixed (so Max gets no more against it: the least fixed point is
// below), and a sub-solution with Max's strategy fixed from which, wherever the value is positive, the target is
// reached with positive probability whatever Min does (so Max gets at least the values: a bounded submartingale that
// can't stay positive away from the target).
func CheckReach(q *QArena, o QuantOutcome) error {
	n := len(q.Owner)
	one, zero := big.NewRat(1, 1), new(big.Rat)
	val := func(v int) *big.Rat { return o.Values[v] }
	for v := range n {
		x := val(v)
		if x == nil || x.Cmp(zero) < 0 || x.Cmp(one) > 0 {
			return fmt.Errorf("vertex %d: value %v not in [0, 1]", v, x)
		}
		if q.Target[v] {
			if x.Cmp(one) != 0 {
				return fmt.Errorf("target %d: value %s", v, x.RatString())
			}
			continue
		}
		succ := func(m map[int]int) (int, error) {
			s, ok := m[v]
			if !ok || !slices.ContainsFunc(q.Out[v], func(e QEdge) bool { return e.To == s }) {
				return 0, fmt.Errorf("vertex %d: no strategy edge", v)
			}
			return s, nil
		}
		switch q.Owner[v] {
		case Max:
			s, err := succ(o.StrategyMax)
			if err != nil {
				return err
			}
			for _, e := range q.Out[v] { // upper: ≥ every successor
				if x.Cmp(val(e.To)) < 0 {
					return fmt.Errorf("max vertex %d: below a successor", v)
				}
			}
			if x.Cmp(val(s)) > 0 { // lower: ≤ its strategy's
				return fmt.Errorf("max vertex %d: above its strategy's successor", v)
			}
		case Min:
			s, err := succ(o.StrategyMin)
			if err != nil {
				return err
			}
			for _, e := range q.Out[v] {
				if x.Cmp(val(e.To)) > 0 {
					return fmt.Errorf("min vertex %d: above a successor", v)
				}
			}
			if x.Cmp(val(s)) < 0 {
				return fmt.Errorf("min vertex %d: below its strategy's successor", v)
			}
		case Random:
			sum, p := new(big.Rat), new(big.Rat)
			for _, e := range q.Out[v] {
				sum.Add(sum, new(big.Rat).Mul(e.Prob, val(e.To)))
				p.Add(p, e.Prob)
			}
			if p.Cmp(one) != 0 || sum.Cmp(x) != 0 {
				return fmt.Errorf("random vertex %d: value %s, expectation %s", v, x.RatString(), sum.RatString())
			}
		}
	}
	// progress: every positive vertex is in the positive attractor of the target (Max by its strategy, chance by
	// some edge, Min by every edge)
	in := make([]bool, n)
	for v := range n {
		in[v] = q.Target[v]
	}
	for changed := true; changed; {
		changed = false
		for v := range n {
			if in[v] {
				continue
			}
			ok := false
			switch q.Owner[v] {
			case Max:
				ok = in[o.StrategyMax[v]]
			case Random:
				ok = slices.ContainsFunc(q.Out[v], func(e QEdge) bool { return in[e.To] })
			case Min:
				ok = !slices.ContainsFunc(q.Out[v], func(e QEdge) bool { return !in[e.To] })
			}
			if ok {
				in[v], changed = true, true
			}
		}
	}
	for v := range n {
		if val(v).Sign() > 0 && !in[v] {
			return fmt.Errorf("vertex %d: value %s but Min can keep the play from the target", v, val(v).RatString())
		}
	}
	return nil
}

// CheckMeanPayoff checks a mean-payoff outcome on an arena without chance: with Max's strategy fixed, the least mean
// of a cycle Min can reach from v is at least v's value; with Min's fixed, the greatest Max can reach is at most it
// (Karp's minimum mean cycle, exact).
func CheckMeanPayoff(q *QArena, o QuantOutcome) error {
	n := len(q.Owner)
	for v := range n {
		if q.Owner[v] == Random {
			return errors.New("mean payoff with chance: not checked here")
		}
		for _, e := range q.Out[v] {
			if !e.Weight.IsInt() || !e.Weight.Num().IsInt64() || new(big.Int).Abs(e.Weight.Num()).Cmp(big.NewInt(1<<40)) > 0 {
				return errors.New("mean payoff: the checker takes integer weights below 2^40")
			}
		}
		if o.Values[v] == nil {
			return fmt.Errorf("vertex %d: no value", v)
		}
	}
	fixed := func(owner Owner, strat map[int]int) ([][]QEdge, error) {
		g := make([][]QEdge, n)
		for v := range n {
			if q.Owner[v] != owner {
				g[v] = q.Out[v]
				continue
			}
			s, ok := strat[v]
			i := slices.IndexFunc(q.Out[v], func(e QEdge) bool { return e.To == s })
			if !ok || i < 0 {
				return nil, fmt.Errorf("vertex %d: no strategy edge", v)
			}
			g[v] = q.Out[v][i : i+1]
		}
		return g, nil
	}
	gMax, err := fixed(Max, o.StrategyMax)
	if err != nil {
		return err
	}
	gMin, err := fixed(Min, o.StrategyMin)
	if err != nil {
		return err
	}
	low := reachableMeanCycle(gMax, false) // Min's best against σ
	high := reachableMeanCycle(gMin, true) // Max's best against τ
	for v := range n {
		if low[v].Cmp(o.Values[v]) < 0 {
			return fmt.Errorf("vertex %d: against Max's strategy Min reaches mean %s below the value %s", v, low[v].RatString(), o.Values[v].RatString())
		}
		if high[v].Cmp(o.Values[v]) > 0 {
			return fmt.Errorf("vertex %d: against Min's strategy Max reaches mean %s above the value %s", v, high[v].RatString(), o.Values[v].RatString())
		}
	}
	return nil
}

// reachableMeanCycle is, per vertex, the least (greatest, with most) mean weight of a cycle reachable from it.
func reachableMeanCycle(g [][]QEdge, most bool) []*big.Rat {
	n := len(g)
	next := func(v int) []GameEdge {
		out := make([]GameEdge, len(g[v]))
		for k, e := range g[v] {
			out[k] = GameEdge{To: e.To}
		}
		return out
	}
	comps := components(n, func(int) bool { return true }, next)
	comp := make([]int, n)
	for i, c := range comps {
		for _, v := range c {
			comp[v] = i
		}
	}
	better := func(a, b *big.Rat) bool { // a better than b for the one choosing
		if b == nil {
			return a != nil
		}
		return a != nil && (most && a.Cmp(b) > 0 || !most && a.Cmp(b) < 0)
	}
	best := make([]*big.Rat, len(comps))
	for i, c := range comps {
		best[i] = karp(g, c, comp, i, most)
	}
	// components come out in topological order (sources first): propagate from the sinks
	for i := len(comps) - 1; i >= 0; i-- {
		for _, v := range comps[i] {
			for _, e := range g[v] {
				if j := comp[e.To]; j != i && better(best[j], best[i]) {
					best[i] = best[j]
				}
			}
		}
	}
	out := make([]*big.Rat, n)
	for v := range n {
		out[v] = best[comp[v]]
	}
	return out
}

// karp is the minimum (maximum) mean cycle of the component c (nil when it has no cycle), weights integers.
func karp(g [][]QEdge, c []int, comp []int, id int, most bool) *big.Rat {
	k := len(c)
	idx := make(map[int]int, k)
	for i, v := range c {
		idx[v] = i
	}
	cyclic := k > 1
	for _, v := range c {
		for _, e := range g[v] {
			cyclic = cyclic || e.To == v
		}
	}
	if !cyclic {
		return nil
	}
	sign := int64(1)
	if most {
		sign = -1
	}
	type arc struct {
		to int
		w  int64
	}
	arcs := make([][]arc, k)
	for i, v := range c {
		for _, e := range g[v] {
			if comp[e.To] == id {
				arcs[i] = append(arcs[i], arc{idx[e.To], sign * e.Weight.Num().Int64()})
			}
		}
	}
	const none = math.MaxInt64
	// d[j*k+i]: least weight of a walk of j edges from c[0] to c[i]
	d := make([]int64, (k+1)*k)
	for i := range d {
		d[i] = none
	}
	d[0] = 0
	for j := 1; j <= k; j++ {
		prev, cur := d[(j-1)*k:j*k], d[j*k:(j+1)*k]
		for i := range k {
			if prev[i] == none {
				continue
			}
			for _, a := range arcs[i] {
				if w := prev[i] + a.w; w < cur[a.to] {
					cur[a.to] = w
				}
			}
		}
	}
	// min over i of max over j of (d[k][i] − d[j][i]) / (k − j), compared as fractions without allocating
	bn, bd := int64(0), int64(0) // the best so far (bd 0: none)
	for i := range k {
		if d[k*k+i] == none {
			continue
		}
		wn, wd := int64(0), int64(0)
		for j := range k {
			if d[j*k+i] == none {
				continue
			}
			mn, md := d[k*k+i]-d[j*k+i], int64(k-j)
			if wd == 0 || cmpFrac(mn, md, wn, wd) > 0 {
				wn, wd = mn, md
			}
		}
		if bd == 0 || cmpFrac(wn, wd, bn, bd) < 0 {
			bn, bd = wn, wd
		}
	}
	best := big.NewRat(bn, bd)
	return best.Mul(best, big.NewRat(sign, 1))
}

// Under is the arena with each choice vertex keeping only p's alternative: the questions asked of one policy.
func (a *GameArena[W]) Under(p Policy) (*GameArena[W], error) {
	r, err := a.Restrict(p)
	if err != nil {
		return nil, err
	}
	b := *a
	b.Arena = *r
	return &b, nil
}

// cmpFrac compares a/b with c/d (b, d > 0).
func cmpFrac(a, b, c, d int64) int {
	const lim = 1 << 31
	if a > -lim && a < lim && c > -lim && c < lim && b < lim && d < lim {
		return cmp.Compare(a*d, c*b)
	}
	return new(big.Int).Mul(big.NewInt(a), big.NewInt(d)).Cmp(new(big.Int).Mul(big.NewInt(c), big.NewInt(b)))
}

func ratOne() *big.Rat          { return big.NewRat(1, 1) }
func ratFrac(a, b int) *big.Rat { return big.NewRat(int64(a), int64(b)) }
