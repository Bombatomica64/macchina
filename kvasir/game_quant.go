package kvasir

import (
	"cmp"
	"errors"
	"fmt"
	"maps"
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
	if a.stops {
		return nil, errStageArena
	}
	target := make([]bool, len(a.V))
	for v, x := range a.V {
		target[v] = x.Kind == StateVertex && x.Settled && len(a.Events[x.State]) == 0 && success(a.States[x.State].World)
	}
	owner := func(v int) Owner { return a.V[v].Owner }
	q := a.Arena.quant(nil, owner)
	q.Target = target
	if err := opt.among(&a.Arena, q); err != nil {
		return nil, err
	}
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
	return a.quantAnswer(ans, q, solve, check, opt)
}

// RetryOverhead is the worst-case long-run cost per System step that the controller guarantees, cost the price of
// each of the System's steps (Redeliveries: a delivery of an event that failed before). The System runs again from an
// initial world each time it ends at rest (a new cycle), so the long run is over cycles; chance is the environment here
// (the worst case).
//
// The mean is per System step, not per arena edge: in the arena a step into a choice or chance vertex is two edges
// (into the vertex, then the alternative or outcome), and a restart is no step. So the game it solves has every step
// as exactly two edges (a plain step through a vertex of its own, the environment's, with one edge; the second half
// carrying twice the step's cost), and a restart as none: each step into a state at rest with nothing left (the end of
// a cycle) goes to a hub, the environment's, whose edges are the first halves of the initial states' steps (it picks
// the next initial world and its first step: both the environment's). The mean per edge is then the mean per step. An
// initial world with no step is left out of the restart (a cycle through it would add no step and no cost); with no
// step from any initial world the cost per step is undefined, an error.
func RetryOverhead[W any](a *GameArena[W], cost func(from SysState[W], e SysEvent, to SysState[W]) int64,
	opt QuantOptions) (*QuantAnswer, error) {
	if a.stops {
		return nil, errStageArena
	}
	n := len(a.V)
	ended := func(v int) bool { x := a.V[v]; return x.Kind == StateVertex && len(a.Events[x.State]) == 0 }
	q := &QArena{Owner: make([]Owner, n), Out: make([][]QEdge, n), Init: slices.Clone(a.Init), Target: make([]bool, n),
		edgeOf: make([]map[int][]int, n)}
	for v := range n {
		q.Owner[v] = a.V[v].Owner
		if q.Owner[v] == Random {
			q.Owner[v] = Min
		}
		q.edgeOf[v] = map[int][]int{}
	}
	vertex := func() int {
		q.Owner = append(q.Owner, Min)
		q.Out = append(q.Out, nil)
		q.Target = append(q.Target, false)
		q.edgeOf = append(q.edgeOf, map[int][]int{})
		return len(q.Owner) - 1
	}
	hub := vertex()
	// add is an edge v → to of weight w standing for arena edge k (-1: none), parallel edges merged for v's owner
	add := func(v, k, to int, w *big.Rat) {
		if k >= 0 {
			q.edgeOf[v][to] = append(q.edgeOf[v][to], k)
		}
		i := slices.IndexFunc(q.Out[v], func(e QEdge) bool { return e.To == to })
		if i < 0 {
			q.Out[v] = append(q.Out[v], QEdge{To: to, Weight: w})
			return
		}
		if x := &q.Out[v][i]; q.Owner[v] == Max && w.Cmp(x.Weight) > 0 || q.Owner[v] == Min && w.Cmp(x.Weight) < 0 {
			x.Weight = w
		}
	}
	// second is the doubled, negated cost of the step arena edge k out of v is, and where it leads
	second := func(v, k int) (int, *big.Rat) {
		e := a.Out[v][k]
		st := a.V[v].State
		c := cost(a.States[st], a.Events[st][e.Event], a.States[a.V[e.To].State])
		to := e.To
		if ended(to) {
			to = hub
		}
		return to, big.NewRat(-2*c, 1)
	}
	mid := map[[2]int]int{} // a plain step's middle vertex, per state vertex and successor
	for v := range n {
		if ended(v) {
			q.Out[v] = []QEdge{{To: hub, Weight: new(big.Rat)}}
			continue
		}
		for k, e := range a.Out[v] {
			switch {
			case e.Event == -2: // into a choice or chance vertex: the step's first half
				add(v, k, e.To, new(big.Rat))
			case a.V[v].Kind == StateVertex: // a plain step: both halves
				to, w := second(v, k)
				m, ok := mid[[2]int{v, to}]
				if !ok {
					m = vertex()
					mid[[2]int{v, to}] = m
				}
				add(v, k, m, new(big.Rat))
				add(m, -1, to, w)
			default: // out of a choice or chance vertex: the step's second half
				to, w := second(v, k)
				add(v, k, to, w)
			}
		}
	}
	for _, i := range a.Init {
		if ended(i) {
			continue
		}
		for _, e := range q.Out[i] {
			add(hub, -1, e.To, e.Weight)
		}
	}
	if len(q.Out[hub]) == 0 {
		return nil, fmt.Errorf("kvasir: %s: no initial world takes a step: the cost per step is undefined", a.sys.Name)
	}
	if err := opt.among(&a.Arena, q); err != nil {
		return nil, err
	}
	ans := &QuantAnswer{Question: "the worst-case long-run retries per System step (negated: Max maximises)"}
	solve := func(q *QArena) (QuantOutcome, error) { return opt.Solver.MeanPayoff(q.Conv()) }
	check := func(q *QArena, o QuantOutcome) error { return CheckMeanPayoff(q, o) }
	return a.quantAnswer(ans, q, solve, check, opt)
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

// quantAnswer solves q, checks the certificate, and turns the strategy into a policy (enumerating the pure
// observation-based ones when it isn't one). With QuantOptions.Among, a policy is returned only if it keeps the
// qualitative guarantee (CheckPolicy).
func (a *GameArena[W]) quantAnswer(ans *QuantAnswer, q *QArena, solve func(*QArena) (QuantOutcome, error),
	check func(*QArena, QuantOutcome) error, opt QuantOptions) (*QuantAnswer, error) {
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
	// keeps: the policy keeps Among's qualitative guarantee (staying in its winning region is not enough with cycles)
	keeps := func(p Policy) (bool, error) {
		if opt.Among == nil {
			return true, nil
		}
		r, err := a.Restrict(p)
		if err != nil {
			return false, err
		}
		sol, err := SolveSettlement(r, opt.Among.Fair, opt.Among.Safe)
		if err != nil {
			return false, err
		}
		if err := CheckSettlement(r, sol); err != nil {
			return false, err
		}
		return sol.Wins(r), nil
	}
	if p, ok := a.quantUniform(q, ans.StrategyMax); ok {
		kept, err := keeps(p)
		if err != nil {
			return nil, err
		}
		if kept {
			ans.Policy, ans.PolicySource, ans.PolicyValue = p, "strategy", ans.Value
			return ans, nil
		}
	}
	limit := cmp.Or(opt.MaxPolicies, 4096)
	tried := 0
	complete := a.reachablePolicies(q, limit, func(p Policy, r *QArena) error {
		tried++
		kept, err := keeps(p)
		if err != nil || !kept {
			return err
		}
		o, err := solve(r)
		if err != nil {
			return err
		}
		if err := check(r, o); err != nil {
			return fmt.Errorf("kvasir: a policy's quantitative certificate fails its check: %w", err)
		}
		vals := make([]*big.Rat, n)
		for v := range n {
			vals[v] = o.Values[v]
		}
		if w := worst(r, vals); ans.PolicyValue == nil || w.Cmp(ans.PolicyValue) > 0 {
			ans.Policy, ans.PolicySource, ans.PolicyValue = p, "enumerated", w
		}
		if ans.PolicyValue.Cmp(ans.Value) == 0 {
			return errOptimal // the strategy's value bounds every policy's: none does better
		}
		return nil
	})
	if errors.Is(complete.err, errOptimal) {
		ans.PolicySource = fmt.Sprintf("enumerated (%d tried; it achieves the strategy's value, which bounds every policy's)", tried)
		return ans, nil
	}
	if complete.err != nil {
		return nil, complete.err
	}
	if !complete.all {
		if ans.Policy != nil {
			ans.PolicySource = fmt.Sprintf("enumerated, not all: the best of the first %d (MaxPolicies)", tried)
		} else {
			ans.PolicySource = fmt.Sprintf("none: the strategy needs information the observations don't carry, and more than %d policies (MaxPolicies)", limit)
		}
		return ans, nil
	}
	if ans.Policy == nil {
		ans.PolicySource = "none: no pure memoryless observation-based policy"
		if opt.Among != nil {
			ans.PolicySource += " keeps the qualitative guarantee"
		}
	}
	return ans, nil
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

// errOptimal stops the enumeration at a policy that achieves the strategy's value.
var errOptimal = errors.New("optimal")

// enumeration is how reachablePolicies ended: every policy visited (all), or an error from visit.
type enumeration struct {
	all bool
	err error
}

// reachablePolicies visits every pure observation-based policy that differs where it matters: it branches on a key
// only when the play under the choices made so far reaches a vertex of it, and then only on the alternatives that
// vertex still offers (QuantOptions.Among), so policies that agree on every vertex they reach are visited once
// (a key the play never reaches is given its first offered alternative). Each is visited with restrictQ's arena. At
// most limit are visited.
func (a *GameArena[W]) reachablePolicies(q *QArena, limit int, visit func(Policy, *QArena) error) enumeration {
	keys, all := a.keys()
	visited := 0
	var walk func(p Policy) enumeration
	walk = func(p Policy) enumeration {
		// the first choice vertex the play reaches whose key p doesn't decide yet
		seen := make([]bool, len(q.Owner))
		stack := slices.Clone(q.Init)
		for _, v := range stack {
			seen[v] = true
		}
		for len(stack) > 0 {
			v := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			out := q.Out[v]
			if v < len(a.V) && a.V[v].Kind == ChoiceVertex && q.Owner[v] == Max {
				x := a.V[v]
				alt, ok := p[x.Key]
				if !ok {
					for _, alt := range x.Alts {
						if a.qEdge(q, v, alt) < 0 {
							continue
						}
						p[x.Key] = alt
						res := walk(p)
						delete(p, x.Key)
						if !res.all {
							return res
						}
					}
					return enumeration{all: true}
				}
				i := a.qEdge(q, v, alt)
				if i < 0 {
					return enumeration{all: true} // decided elsewhere, not offered here: no such policy
				}
				out = out[i : i+1]
			}
			for _, e := range out {
				if !seen[e.To] {
					seen[e.To] = true
					stack = append(stack, e.To)
				}
			}
		}
		if visited >= limit {
			return enumeration{}
		}
		visited++
		full := maps.Clone(p)
		for _, k := range keys {
			if _, ok := full[k]; !ok {
				full[k] = all[k][0]
				for v, x := range a.V { // an alternative some vertex of the key offers, if any does
					if x.Kind == ChoiceVertex && x.Key == k && q.Owner[v] == Max {
						if i := slices.IndexFunc(x.Alts, func(alt string) bool { return a.qEdge(q, v, alt) >= 0 }); i >= 0 {
							full[k] = x.Alts[i]
							break
						}
					}
				}
			}
		}
		r, ok := a.restrictQ(q, full)
		if !ok {
			return enumeration{err: fmt.Errorf("kvasir: a policy the enumeration built is not one the arena offers (a bug)")}
		}
		if err := visit(full, r); err != nil {
			return enumeration{err: err}
		}
		return enumeration{all: true}
	}
	return walk(Policy{})
}

// qEdge is the index in q.Out[v] of the edge that alternative alt of the choice vertex v became; -1 when q no longer
// offers it (QuantOptions.Among).
func (a *GameArena[W]) qEdge(q *QArena, v int, alt string) int {
	k := slices.Index(a.V[v].Alts, alt)
	if k < 0 {
		return -1
	}
	return slices.IndexFunc(q.Out[v], func(e QEdge) bool { return slices.Contains(q.edgeOf[v][e.To], k) })
}

// restrictQ keeps, at each choice vertex the play reaches under p, the edge of p's alternative: the questions asked of
// the policy from the initial states. Not ok when a vertex p reaches no longer offers p's alternative
// (QuantOptions.Among: the policy leaves the winning region there). A vertex p never reaches keeps its edges: what is
// chosen there is never played, so it neither excludes the policy nor changes its value from the initial states.
func (a *GameArena[W]) restrictQ(q *QArena, p Policy) (*QArena, bool) {
	r := *q
	r.Out = slices.Clone(q.Out)
	seen := make([]bool, len(q.Owner))
	stack := slices.Clone(q.Init)
	for _, v := range stack {
		seen[v] = true
	}
	for len(stack) > 0 {
		v := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if v < len(a.V) && a.V[v].Kind == ChoiceVertex && q.Owner[v] == Max {
			i := a.qEdge(q, v, p[a.V[v].Key])
			if i < 0 {
				return nil, false
			}
			r.Out[v] = q.Out[v][i : i+1]
		}
		for _, e := range r.Out[v] {
			if !seen[e.To] {
				seen[e.To] = true
				stack = append(stack, e.To)
			}
		}
	}
	return &r, true
}

// QuantOptions are a quantitative question's solver and limits.
type QuantOptions struct {
	Solver QuantSolver
	// MaxPolicies bounds the observation-based policies enumerated when the strategy isn't one (default 4096).
	MaxPolicies int
	// Among, if set, a settlement game solved on the same arena: the controller keeps to the moves that stay in its
	// winning region, and a policy is returned only if it keeps the qualitative guarantee (CheckPolicy against Among's
	// question), so the policy's value is optimised among the pure policies that keep it (consistency first, then the
	// quantity). In an arena without cycles but at rest, staying in the region is keeping the guarantee, and the
	// strategy's Value is the best a strategy keeping it achieves; with cycles staying in the region is necessary, not
	// sufficient, and Value is an upper bound (a strategy that stays in the region may still lose the settlement).
	Among *Settlement
}

// among prunes q's controller edges that leave Among's winning region (from inside it), each judged by the arena edge
// it stands for (edgeOf: q may route it elsewhere).
func (opt QuantOptions) among(a *Arena, q *QArena) error {
	sol := opt.Among
	if sol == nil {
		return nil
	}
	if len(sol.Win) != len(a.V) {
		return fmt.Errorf("kvasir: QuantOptions.Among is a settlement of another arena (%d vertices, this one %d)", len(sol.Win), len(a.V))
	}
	for v := range sol.Win {
		if q.Owner[v] != Max || !sol.Win[v] {
			continue
		}
		var keep []QEdge
		for _, e := range q.Out[v] {
			if slices.ContainsFunc(q.edgeOf[v][e.To], func(k int) bool { return sol.Win[a.Out[v][k].To] }) {
				keep = append(keep, e)
			}
		}
		q.Out[v] = keep
	}
	return nil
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
