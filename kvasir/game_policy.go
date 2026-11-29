package kvasir

import (
	"bytes"
	"cmp"
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"slices"
	"strings"
	"time"

	"github.com/Bombatomica64/macchina"
)

// From a strategy to a policy production can run, and from a loss to a trace the reducers replay.
//
// The solver's strategy chooses per choice vertex, and a vertex is a whole state of the System: other consumers'
// queues, the world beyond the load. Production chooses per PolicyKey (consumer, point, what the reducer put in obs).
// So a strategy is a policy only when it chooses alike at every vertex of one key that the play can reach; then that
// policy wins too (it agrees with the strategy wherever the play goes). When it is not, the perfect-information
// controller wins with knowledge production doesn't have, and the memoryless observation-based policies are
// enumerated, each checked as a game of the environment alone (finding one is NP-hard in general: imperfect
// information):
//
//   - the pure ones (one alternative per key: the product of each key's alternatives, bounded by
//     SettleQuestion.MaxPolicies). For Adversarial and BusFair this is exact for memoryless policies, randomized ones
//     included: the controller must win every play, and the plays of a randomized policy include those of the pure
//     policy that always picks one alternative of each key's support.
//   - under StrongFair (almost-sure), also the randomized ones (RandomPolicy: a host that picks among a support of
//     alternatives per key at random, with any positive probabilities): a randomized policy can win where every pure
//     one loses (a choice that must be retried with another alternative, the observation not telling which). Only the
//     supports matter (the chain's qualitative behaviour depends on its edges, not their probabilities), so the
//     enumeration of supports (each key's non-empty subsets) is exact for memoryless policies.
//
// Neither covers policies with memory (a host that remembers its earlier answers); "no policy" means no memoryless
// observation-based policy (SettleAnswer.PolicySource says which were tried).

// SettleQuestion is a settlement question.
type SettleQuestion struct {
	Fair Fairness
	Safe bool
	// MaxPolicies bounds the observation-based policies enumerated when the strategy isn't one (default 4096).
	MaxPolicies int
}

// SettleAnswer is the answer, with its evidence and its cost.
type SettleAnswer[W any] struct {
	Arena *GameArena[W]
	Sol   *Settlement
	// Wins: the perfect-information controller wins from every initial state.
	Wins bool
	// Policy is a pure memoryless observation-based policy that wins (nil when none was found); Randomized a
	// randomized one (StrongFair only, when no pure one wins). PolicySource says how it was found: "strategy" (the
	// solver's strategy, uniform on what it reaches), "enumerated", "best effort" (past MaxPolicies, the strategy read
	// as a policy, checked), "randomized"; or, when none was found, "" (the controller loses) or "none: " and which
	// policies were tried (all of a class, or not all past MaxPolicies).
	Policy       Policy
	Randomized   RandomPolicy
	PolicySource string
	// PoliciesTried counts the policies (and randomized supports) enumerated.
	PoliciesTried int
	// Counter is, when no winning policy was found, the environment's play against a pure policy (CounterAgainst), a
	// trace stepped through the System's reducers and replayed through macchina.Replay.
	Counter        *Counterexample[W]
	CounterAgainst Policy
	// Cost.
	Build, Solve, Check, Enumerate time.Duration
	Vertices, Edges                int
}

// Counterexample is a play the environment wins: the steps from an initial world, the loop from LoopFrom (the steps
// from LoopFrom on repeat for ever; -1: the play ends in a bad state), and its JSON-lines trace (macchina.Recorder),
// which Replay re-runs through the reducers.
type Counterexample[W any] struct {
	Initial  SysState[W]
	Steps    []SysEvent
	States   []SysState[W]
	LoopFrom int
	Why      string
	Trace    []byte
}

func (c *Counterexample[W]) String() string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s\n", c.Why)
	for i, e := range c.Steps {
		if i == c.LoopFrom {
			b.WriteString("  -- loop starts here --\n")
		}
		fmt.Fprintf(&b, "  %d. %s", i+1, e.EventName())
		if e.Name != "" && e.Kind != "env" {
			fmt.Fprintf(&b, " (%s)", e.Name)
		}
		b.WriteString("\n")
	}
	if c.LoopFrom >= 0 {
		b.WriteString("  -- back to the start of the loop, for ever --\n")
	}
	return b.String()
}

// Settle answers q on g: the arena, the game solved, the certificate checked, a policy, or the environment's play.
func Settle[W any](g Game[W], q SettleQuestion) (*SettleAnswer[W], error) {
	t0 := time.Now()
	a, err := BuildArena(g, q.Fair == BusFair)
	if err != nil {
		return nil, err
	}
	return settleOn(a, q, g.Sys.Name, time.Since(t0))
}

// settleOn is Settle on an arena built already (build: the time it took): a System's (Settle), or a stage's with its
// stop copy (SettleStage).
func settleOn[W any](a *GameArena[W], q SettleQuestion, name string, build time.Duration) (*SettleAnswer[W], error) {
	ans := &SettleAnswer[W]{Arena: a, Build: build, Vertices: len(a.V)}
	for _, out := range a.Out {
		ans.Edges += len(out)
	}
	t1 := time.Now()
	sol, err := SolveSettlement(&a.Arena, q.Fair, q.Safe)
	if err != nil {
		return nil, err
	}
	ans.Sol, ans.Solve = sol, time.Since(t1)
	t2 := time.Now()
	if err := CheckSettlement(&a.Arena, sol); err != nil {
		return nil, fmt.Errorf("kvasir: %s: the solver's certificate fails its check: %w", name, err)
	}
	ans.Check = time.Since(t2)
	ans.Wins = sol.Wins(&a.Arena)
	t3 := time.Now()
	defer func() { ans.Enumerate = time.Since(t3) }()
	best := a.strategyPolicy(sol)
	if ans.Wins {
		if p, ok := a.uniform(sol); ok {
			if err := a.CheckPolicy(p, q); err != nil {
				return nil, fmt.Errorf("kvasir: %s: the strategy's policy fails its check: %w", name, err)
			}
			ans.Policy, ans.PolicySource = p, "strategy"
			return ans, nil
		}
		p, tried, err := a.enumerate(q)
		ans.PoliciesTried = tried
		if p != nil {
			ans.Policy, ans.PolicySource = p, "enumerated"
			return ans, nil
		}
		if err != nil && !errors.Is(err, errNotAllTried) {
			return nil, err
		}
		var why []string
		if err != nil {
			// not all tried: the strategy's best effort may still win
			if a.CheckPolicy(best, q) == nil {
				ans.Policy, ans.PolicySource = best, "best effort"
				return ans, nil
			}
			why = append(why, err.Error()+"; the strategy read as a policy loses")
		} else {
			why = append(why, fmt.Sprintf("no pure memoryless observation-based policy wins (all %d tried)", tried))
		}
		if q.Fair == StrongFair {
			rp, rtried, err := a.enumerateRandomized(q)
			ans.PoliciesTried += rtried
			if rp != nil {
				ans.Randomized, ans.PolicySource = rp, "randomized"
				return ans, nil
			}
			if err != nil && !errors.Is(err, errNotAllTried) {
				return nil, err
			}
			if err != nil {
				why = append(why, err.Error())
			} else {
				why = append(why, fmt.Sprintf("no randomized one either (all %d supports tried)", rtried))
			}
		} else if err == nil {
			why = append(why, "randomizing does not help: the controller must win every play")
		}
		why = append(why, "a policy with memory, or one that observes more, might")
		ans.PolicySource = "none: " + strings.Join(why, "; ") // the counterexample below is against the best effort
	}
	c, err := a.Counter(best, q)
	if err != nil {
		return nil, err
	}
	ans.Counter, ans.CounterAgainst = c, best
	return ans, nil
}

// keys are the policy keys of the arena's choice vertices, each with its alternatives, sorted.
func (a *GameArena[W]) keys() ([]PolicyKey, map[PolicyKey][]string) {
	alts := map[PolicyKey][]string{}
	for _, v := range a.V {
		if v.Kind == ChoiceVertex {
			alts[v.Key] = v.Alts
		}
	}
	keys := slices.SortedFunc(mapKeys(alts), func(x, y PolicyKey) int { return strings.Compare(x.String(), y.String()) })
	return keys, alts
}

// strategyPolicy is a policy read off the strategy: at each key, the alternative of the first winning vertex with it
// (the first alternative where none wins).
func (a *GameArena[W]) strategyPolicy(sol *Settlement) Policy {
	p := Policy{}
	keys, alts := a.keys()
	for _, k := range keys {
		p[k] = alts[k][0]
	}
	set := map[PolicyKey]bool{}
	for v, x := range a.V {
		if x.Kind == ChoiceVertex && sol.Win[v] && !set[x.Key] {
			p[x.Key], set[x.Key] = x.Alts[sol.Strategy[v]], true
		}
	}
	return p
}

// uniform is the strategy as a policy, when it chooses alike at every choice vertex of one key reachable from the
// initial states under it.
func (a *GameArena[W]) uniform(sol *Settlement) (Policy, bool) {
	p := a.strategyPolicy(sol)
	chosen := map[PolicyKey]string{}
	seen := make([]bool, len(a.V))
	stack := slices.Clone(a.Init)
	for _, v := range stack {
		seen[v] = true
	}
	for len(stack) > 0 {
		v := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		out := a.Out[v]
		if x := a.V[v]; x.Kind == ChoiceVertex {
			alt := x.Alts[sol.Strategy[v]]
			if c, ok := chosen[x.Key]; ok && c != alt {
				return nil, false
			}
			chosen[x.Key] = alt
			out = out[sol.Strategy[v] : sol.Strategy[v]+1]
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

// Restrict is the arena with each choice vertex keeping only the policy's alternative: the environment's game against
// that policy. A key the policy lacks, or an alternative not the vertex's, is an error.
func (a *Arena) Restrict(p Policy) (*Arena, error) {
	r := *a
	r.Out = slices.Clone(a.Out)
	for v, x := range a.V {
		if x.Kind != ChoiceVertex {
			continue
		}
		alt, ok := p[x.Key]
		if !ok {
			return nil, fmt.Errorf("kvasir: the policy has no choice for %s", x.Key)
		}
		i := slices.Index(x.Alts, alt)
		if i < 0 {
			return nil, fmt.Errorf("kvasir: the policy's choice %q for %s is not one of %q", alt, x.Key, x.Alts)
		}
		r.Out[v] = a.Out[v][i : i+1]
	}
	return &r, nil
}

// CheckPolicy checks that p wins q from every initial state: the environment's game against p solved and certified.
func (a *GameArena[W]) CheckPolicy(p Policy, q SettleQuestion) error {
	r, err := a.Restrict(p)
	if err != nil {
		return err
	}
	sol, err := SolveSettlement(r, q.Fair, q.Safe)
	if err != nil {
		return err
	}
	if err := CheckSettlement(r, sol); err != nil {
		return err
	}
	if !sol.Wins(r) {
		return fmt.Errorf("kvasir: the policy loses from an initial state")
	}
	return nil
}

// errNotAllTried: the policies were not all enumerated (MaxPolicies).
var errNotAllTried = errors.New("not all tried")

// enumerate tries every pure observation-based policy, in the order of the keys' alternatives.
func (a *GameArena[W]) enumerate(q SettleQuestion) (Policy, int, error) {
	keys, alts := a.keys()
	limit := cmp.Or(q.MaxPolicies, 4096)
	total := 1
	for _, k := range keys {
		total *= len(alts[k])
		if total > limit {
			return nil, 0, fmt.Errorf("%w: more than %d pure observation-based policies (MaxPolicies)", errNotAllTried, limit)
		}
	}
	idx := make([]int, len(keys))
	for tried := 1; ; tried++ {
		p := Policy{}
		for i, k := range keys {
			p[k] = alts[k][idx[i]]
		}
		r, err := a.Restrict(p)
		if err != nil {
			return nil, tried, err
		}
		sol, err := SolveSettlement(r, q.Fair, q.Safe)
		if err != nil {
			return nil, tried, err
		}
		if sol.Wins(r) {
			if err := CheckSettlement(r, sol); err != nil {
				return nil, tried, err
			}
			return p, tried, nil
		}
		i := 0
		for ; i < len(keys); i++ {
			if idx[i]++; idx[i] < len(alts[keys[i]]) {
				break
			}
			idx[i] = 0
		}
		if i == len(keys) {
			return nil, tried, nil
		}
	}
}

// RandomPolicy is a randomized memoryless observation-based controller: for each key, the support its host picks
// among at random (with any positive probabilities, the same distribution every time: only the support matters for
// StrongFair, the almost-sure question it answers).
type RandomPolicy map[PolicyKey][]string

// Support is the alternatives a host picks among, at random, for the choice point o asked by consumer: an error as
// for Policy.Answer.
func (p RandomPolicy) Support(consumer string, o Out) ([]string, error) {
	point, arg, ok := ChoicePoint(o)
	if !ok {
		return nil, fmt.Errorf("kvasir: %s is not a choice point", o.Name)
	}
	k := policyKey(consumer, point, arg)
	alts, ok := p[k]
	if !ok || len(alts) == 0 {
		return nil, fmt.Errorf("kvasir: the randomized policy has no support for %s", k)
	}
	for _, alt := range alts {
		if !slices.Contains(arg.Alts, alt) {
			return nil, fmt.Errorf("kvasir: the randomized policy's choice %q for %s is not one of %q", alt, k, arg.Alts)
		}
	}
	return slices.Clone(alts), nil
}

// restrictRandomized is the arena with each choice vertex keeping p's support and owned by who picks among it: chance
// under StrongFair (any positive probabilities: only the edges matter), the environment otherwise (Adversarial and
// BusFair ask for every play, so a random pick is as good as the environment's).
func (a *Arena) restrictRandomized(p RandomPolicy, fair Fairness) (*Arena, error) {
	r := *a
	r.Out = slices.Clone(a.Out)
	r.V = slices.Clone(a.V)
	for v, x := range a.V {
		if x.Kind != ChoiceVertex {
			continue
		}
		alts, ok := p[x.Key]
		if !ok || len(alts) == 0 {
			return nil, fmt.Errorf("kvasir: the randomized policy has no support for %s", x.Key)
		}
		var out []GameEdge
		for _, alt := range alts {
			i := slices.Index(x.Alts, alt)
			if i < 0 {
				return nil, fmt.Errorf("kvasir: the randomized policy's choice %q for %s is not one of %q", alt, x.Key, x.Alts)
			}
			e := a.Out[v][i]
			if fair == StrongFair {
				e.Prob = big.NewRat(1, int64(len(alts)))
			}
			out = append(out, e)
		}
		r.Out[v] = out
		r.V[v].Owner = Min
		if fair == StrongFair {
			r.V[v].Owner = Random
		}
	}
	return &r, nil
}

// CheckRandomized checks that the randomized policy p wins q from every initial state: under StrongFair with
// probability 1 (its choice vertices chance), otherwise on every play (its choice vertices the environment's); the
// game solved and certified.
func (a *GameArena[W]) CheckRandomized(p RandomPolicy, q SettleQuestion) error {
	wins, err := a.randomizedWins(p, q)
	if err == nil && !wins {
		err = fmt.Errorf("kvasir: the randomized policy loses from an initial state")
	}
	return err
}

// randomizedWins solves and certifies the game against p; an error is a malformed policy or a failed certificate.
func (a *GameArena[W]) randomizedWins(p RandomPolicy, q SettleQuestion) (bool, error) {
	r, err := a.restrictRandomized(p, q.Fair)
	if err != nil {
		return false, err
	}
	sol, err := SolveSettlement(r, q.Fair, q.Safe)
	if err != nil {
		return false, err
	}
	if err := CheckSettlement(r, sol); err != nil {
		return false, err
	}
	return sol.Wins(r), nil
}

// enumerateRandomized tries every randomized observation-based policy (a non-empty support per key), smallest
// supports first in each key's order.
func (a *GameArena[W]) enumerateRandomized(q SettleQuestion) (RandomPolicy, int, error) {
	keys, alts := a.keys()
	limit := cmp.Or(q.MaxPolicies, 4096)
	total := 1
	subsets := make([][][]string, len(keys))
	for i, k := range keys {
		if len(alts[k]) > 16 {
			return nil, 0, fmt.Errorf("randomized ones %w: %s has %d alternatives", errNotAllTried, k, len(alts[k]))
		}
		for m := 1; m < 1<<len(alts[k]); m++ {
			var sub []string
			for j, alt := range alts[k] {
				if m&(1<<j) != 0 {
					sub = append(sub, alt)
				}
			}
			subsets[i] = append(subsets[i], sub)
		}
		slices.SortStableFunc(subsets[i], func(x, y []string) int { return len(x) - len(y) })
		if total *= len(subsets[i]); total > limit {
			return nil, 0, fmt.Errorf("randomized ones %w: more than %d supports (MaxPolicies)", errNotAllTried, limit)
		}
	}
	idx := make([]int, len(keys))
	for tried := 1; ; tried++ {
		p := RandomPolicy{}
		for i, k := range keys {
			p[k] = subsets[i][idx[i]]
		}
		wins, err := a.randomizedWins(p, q)
		if err != nil {
			return nil, tried, err
		}
		if wins {
			return p, tried, nil
		}
		i := 0
		for ; i < len(keys); i++ {
			if idx[i]++; idx[i] < len(subsets[i]) {
				break
			}
			idx[i] = 0
		}
		if i == len(keys) {
			return nil, tried, nil
		}
	}
}

// Counter is the environment's winning play against p from an initial state p loses: a path to a bad state, or a
// lasso whose loop avoids rest (Adversarial), avoids rest and meets every obligation (BusFair), or stays where rest
// can't be reached (StrongFair). nil when p wins.
func (a *GameArena[W]) Counter(p Policy, q SettleQuestion) (*Counterexample[W], error) {
	r, err := a.Restrict(p)
	if err != nil {
		return nil, err
	}
	n := len(r.V)
	next := func(v int) []GameEdge { return r.Out[v] }
	settled := func(v int) bool { return r.V[v].Kind == StateVertex && r.V[v].Settled }
	// breadth-first from the initial vertices: the shortest prefixes
	prev := make([]int, n)
	prevK := make([]int, n)
	for i := range prev {
		prev[i] = -2
	}
	var order []int
	for _, v := range r.Init {
		if prev[v] == -2 {
			prev[v] = -1
			order = append(order, v)
		}
	}
	for h := 0; h < len(order); h++ {
		v := order[h]
		for k, e := range next(v) {
			if prev[e.To] == -2 {
				prev[e.To], prevK[e.To] = v, k
				order = append(order, e.To)
			}
		}
	}
	reach := func(v int) bool { return prev[v] != -2 }
	prefix := func(v int) []hop { // the shortest path's edges to v
		var path []hop
		for ; prev[v] >= 0; v = prev[v] {
			path = append(path, hop{prev[v], prevK[v]})
		}
		slices.Reverse(path)
		return path
	}
	root := func(v int) int {
		for ; prev[v] >= 0; v = prev[v] {
		}
		return v
	}
	if q.Safe {
		for _, v := range order {
			if r.V[v].Bad {
				return a.counterOf(r, root(v), prefix(v), nil, "a bad state (an invariant or a settled condition broken)")
			}
		}
	}
	// the candidate loops: strongly connected sets avoiding rest (StrongFair: from which rest can't be reached)
	in := func(v int) bool { return reach(v) && !settled(v) }
	if q.Fair == StrongFair {
		can := make([]bool, n)
		back := make([][]int, n)
		var stack []int
		for _, v := range order {
			for _, e := range next(v) {
				back[e.To] = append(back[e.To], v)
			}
			if settled(v) {
				can[v] = true
				stack = append(stack, v)
			}
		}
		for len(stack) > 0 {
			v := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			for _, u := range back[v] {
				if !can[u] {
					can[u] = true
					stack = append(stack, u)
				}
			}
		}
		in = func(v int) bool { return reach(v) && !can[v] }
	}
	all := uint64(1)<<len(r.Obligations) - 1
	var bestComp []int
	bestAt := n + 1
	for _, comp := range components(n, in, next) {
		member := map[int]bool{}
		for _, v := range comp {
			member[v] = true
		}
		cyclic, met := len(comp) > 1, uint64(0)
		for _, v := range comp {
			met |= ^r.Pending[v]
			for _, e := range next(v) {
				if member[e.To] {
					cyclic = cyclic || e.To == v
					met |= e.Answers
				}
			}
		}
		if !cyclic || q.Fair == BusFair && met&all != all {
			continue
		}
		if q.Fair == StrongFair { // a bottom one: every edge stays
			bottom := true
			for _, v := range comp {
				for _, e := range next(v) {
					bottom = bottom && member[e.To]
				}
			}
			if !bottom {
				continue
			}
		}
		at := slices.IndexFunc(order, func(v int) bool { return member[v] })
		if at < bestAt {
			bestAt, bestComp = at, comp
		}
	}
	if bestComp == nil {
		return nil, nil
	}
	entry := order[bestAt]
	member := map[int]bool{}
	for _, v := range bestComp {
		member[v] = true
	}
	// a cycle from entry within the component meeting every obligation pending at entry (BusFair), or any
	need := uint64(0)
	if q.Fair == BusFair {
		need = all & r.Pending[entry]
	}
	// seek is a shortest path within the component from `from` whose last edge satisfies target
	seek := func(from int, target func(e GameEdge) bool) []hop {
		pv := map[int]hop{}
		queue := []int{from}
		visited := map[int]bool{from: true}
		for h := 0; h < len(queue); h++ {
			v := queue[h]
			for k, e := range next(v) {
				if !member[e.To] {
					continue
				}
				if target(e) {
					path := []hop{{v, k}}
					for w := v; w != from; w = pv[w].from {
						path = append(path, pv[w])
					}
					slices.Reverse(path)
					return path
				}
				if !visited[e.To] {
					visited[e.To] = true
					pv[e.To] = hop{v, k}
					queue = append(queue, e.To)
				}
			}
		}
		return nil
	}
	var cycle []hop
	cur := entry
	for need != 0 {
		seg := seek(cur, func(e GameEdge) bool { return (e.Answers|^r.Pending[e.To])&need != 0 })
		if seg == nil {
			return nil, fmt.Errorf("kvasir: no fair cycle in a component found fair")
		}
		last := seg[len(seg)-1]
		e := r.Out[last.from][last.k]
		need &^= e.Answers | ^r.Pending[e.To]
		cycle, cur = append(cycle, seg...), e.To
	}
	if cur != entry || len(cycle) == 0 {
		cycle = append(cycle, seek(cur, func(e GameEdge) bool { return e.To == entry })...)
	}
	why := map[Fairness]string{
		Adversarial: "the environment keeps the play away from rest for ever",
		BusFair:     "the environment keeps the play away from rest for ever, every non-empty queue served (some event of it delivered) and every run stepped: fair per queue, so an event may wait for ever behind others of its queue",
		StrongFair:  "the play reaches states from which rest can't be reached, and loops among them",
	}[q.Fair]
	return a.counterOf(r, root(entry), prefix(entry), cycle, why)
}

// hop is an edge of an arena: the k-th out of from.
type hop struct{ from, k int }

// counterOf renders a path of edges from the initial vertex start (and a loop back to its end) as the System's steps,
// stepped through the reducers, recorded and replayed.
func (a *GameArena[W]) counterOf(r *Arena, start int, prefix, cycle []hop, why string) (*Counterexample[W], error) {
	c := &Counterexample[W]{LoopFrom: -1, Why: why}
	st := r.V[start].State
	if a.parent[st] != -1 {
		return nil, fmt.Errorf("kvasir: a counterexample not starting at an initial state")
	}
	c.Initial = SysState[W]{World: a.sys.Initial[a.via[st]]}
	for i, h := range append(slices.Clone(prefix), cycle...) {
		if i == len(prefix) {
			c.LoopFrom = len(c.Steps)
		}
		e := r.Out[h.from][h.k]
		if e.Event < 0 {
			continue
		}
		c.Steps = append(c.Steps, a.Events[r.V[h.from].State][e.Event])
		c.States = append(c.States, a.States[r.V[e.To].State])
	}
	if c.LoopFrom == len(c.Steps) && len(cycle) == 0 {
		c.LoopFrom = -1
	}
	if err := c.record(a.sys); err != nil {
		return nil, err
	}
	return c, nil
}

// record steps the trace again through the System's reducers (Recorder), checks it reaches the arena's states, and
// replays the record (macchina.Replay): the counterexample is the code's own path.
func (c *Counterexample[W]) record(sys *System[W]) error {
	m := macchina.StepFunc[SysState[W], SysEvent, Out](func(s SysState[W], e SysEvent) (SysState[W], []Out) {
		return sys.move(s, e), nil
	})
	var buf bytes.Buffer
	rec := macchina.NewRecorder[SysState[W], SysEvent, Out](m, &buf)
	s := c.Initial
	at := time.Unix(0, 0).UTC()
	for i, e := range c.Steps {
		s2, _, err := rec.Step(at.Add(time.Duration(i)*time.Second), s, e)
		if err != nil {
			return err
		}
		if worldKey(s2) != worldKey(c.States[i]) {
			return fmt.Errorf("kvasir: the counterexample's step %d (%s) does not reach the arena's state", i+1, e.EventName())
		}
		s = s2
	}
	c.Trace = buf.Bytes()
	recs, err := macchina.ReadTrace(bytes.NewReader(c.Trace))
	if err != nil {
		return err
	}
	end, err := macchina.Replay[SysState[W], SysEvent, Out](m, c.Initial, recs, macchina.ReplayOptions[SysState[W], SysEvent]{})
	if err != nil {
		return fmt.Errorf("kvasir: the counterexample does not replay: %w", err)
	}
	if b1, b2 := mustJSONOf(end), mustJSONOf(s); !bytes.Equal(b1, b2) {
		return fmt.Errorf("kvasir: the counterexample replays to another state")
	}
	return nil
}

func mustJSONOf(v any) []byte {
	b, _ := json.Marshal(v)
	return b
}
