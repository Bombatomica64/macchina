package symbolic

import (
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"
	"time"
)

// Two stages, A before B, as kvasir's compositional proof cuts a system (compose.go, GUIDE.md "Stages"): A's
// transitions emit labels (Transition.Emits, kvasir's Shows); B's transitions with an Input take them from a queue,
// one at a time, in any order (kvasir's bus for events without data: a multiset of identical events is a count). The
// stages are acyclic (A takes nothing from B) and B's state changes only by B's transitions and the labels it takes.
//
// Compose builds the whole: the product of the two, the queue of each label a counter q.<label>. It is an ordinary
// model, so its reducer runs and macchina explores it on concrete parameters.
//
// AssumeGuarantee proves properties of the whole without the product, assume-guarantee style:
//  1. A's contract: an affine constraint G over sent.<label> (how many of each label A has emitted, a counter added to
//     A mechanically) and the parameters, proven an invariant of A (A with its counters: withSent);
//  2. B's properties, proven on B fed by an environment that may emit any multiset of labels some transition of A
//     emits, whenever G still holds after it (withEnv);
//  3. joint properties of the whole, implied by A's invariant and B's invariant together (the same parameters and the
//     same sent counters), checked by an LP per pair of locations.
//
// Soundness (docs/symbolic.md): every run of the whole projects to a run of A with its counters (B's steps are
// stutters there) and to a run of B's side (each A step is an environment step, enabled because G holds in A's
// reachable states, including the one after the step). So every reachable state of the whole has an A part reachable
// in A and a B part reachable in B's side, with the same sent counters, and the invariants of both hold at once.
//
// What it gives up against kvasir's Interface: G sees how many labels A emitted, not their order nor A's state at rest
// (the Parikh image of A's label language, over-approximated by a polyhedron). That is enough for B's safety
// properties (an over-approximation of B's inputs keeps every reachable state); it is not used for B's ends at rest
// nor "comes to rest", which need the order and A's rest: those are not claimed (and a property B proves only thanks
// to the order of A's labels comes back Unknown, never Proven). A counterexample on B's side may be spurious (the
// environment emits label counts A can't): it is never reported; Disproven comes only from the whole, replayed.

// Sent is the name of the counter of the labels A has emitted.
func Sent(label string) string { return "sent." + label }

// Queue is the name of the counter of the labels emitted and not yet taken.
func Queue(label string) string { return "q." + label }

func labelsTaken(b *Model) []string {
	var out []string
	for _, t := range b.Transitions {
		if t.Input != "" && !slices.Contains(out, t.Input) {
			out = append(out, t.Input)
		}
	}
	slices.Sort(out)
	return out
}

func emitted(t Transition, labels []string) map[string]int64 {
	e := map[string]int64{}
	for _, l := range t.Emits {
		if slices.Contains(labels, l) {
			e[l]++
		}
	}
	return e
}

func checkStages(a, b *Model) error {
	if err := a.Validate(); err != nil {
		return err
	}
	if err := b.Validate(); err != nil {
		return err
	}
	for _, t := range a.Transitions {
		if t.Input != "" {
			return fmt.Errorf("symbolic: stage %s takes %q: the first stage takes nothing (the stages are acyclic)", a.Name, t.Input)
		}
	}
	for _, v := range b.Vars {
		if slices.Contains(a.Vars, v) || slices.Contains(a.Params, v) {
			return fmt.Errorf("symbolic: %q is in both stages", v)
		}
	}
	for _, v := range a.Vars {
		if slices.Contains(b.Params, v) {
			return fmt.Errorf("symbolic: %q is in both stages", v)
		}
	}
	for _, l := range labelsTaken(b) {
		for _, n := range []string{Sent(l), Queue(l)} {
			if slices.Contains(a.Vars, n) || slices.Contains(b.Vars, n) || slices.Contains(a.Params, n) || slices.Contains(b.Params, n) {
				return fmt.Errorf("symbolic: %q is reserved for the label %q", n, l)
			}
		}
	}
	for _, t := range b.Transitions {
		for _, n := range labelsTaken(b) {
			if _, ok := t.Update[Queue(n)]; ok {
				return fmt.Errorf("symbolic: stage %s updates %s", b.Name, Queue(n))
			}
		}
	}
	return nil
}

func union(a, b []string) []string {
	out := slices.Clone(a)
	for _, x := range b {
		if !slices.Contains(out, x) {
			out = append(out, x)
		}
	}
	return out
}

// withSent is A with a counter sent.<label> for each label B takes, counting A's emissions; G its property "contract".
func withSent(a, b *Model, contract []Constraint) *Model {
	labels := labelsTaken(b)
	s := *a
	s.Name = a.Name + " (with its emissions counted)"
	s.Vars = slices.Clone(a.Vars)
	s.Init = nil
	s.Transitions = nil
	for _, l := range labels {
		s.Vars = append(s.Vars, Sent(l))
	}
	for _, in := range a.Init {
		set := maps.Clone(in.Set)
		for _, l := range labels {
			set[Sent(l)] = K(0)
		}
		s.Init = append(s.Init, Init{Loc: in.Loc, Set: set})
	}
	for _, t := range a.Transitions {
		t.Update = maps.Clone(t.Update)
		if t.Update == nil {
			t.Update = map[string]Expr{}
		}
		for l, k := range emitted(t, labels) {
			t.Update[Sent(l)] = V(Sent(l)).Plus(k)
		}
		s.Transitions = append(s.Transitions, t)
	}
	s.Properties = append(slices.Clone(a.Properties), Property{Name: "contract", Must: contract})
	return &s
}

// withEnv is B fed by A's contract: counters sent.<label> and q.<label>, and at every location an environment
// transition per distinct multiset of labels an A transition emits, enabled when the contract holds after it.
func withEnv(a, b *Model, contract []Constraint) *Model {
	labels := labelsTaken(b)
	s := *b
	s.Name = b.Name + " (fed by the contract of " + a.Name + ")"
	s.Params = union(b.Params, a.Params)
	s.Assume = append(slices.Clone(b.Assume), a.Assume...)
	s.Vars = slices.Clone(b.Vars)
	for _, l := range labels {
		s.Vars = append(s.Vars, Sent(l), Queue(l))
	}
	s.Init = nil
	for _, in := range b.Init {
		set := maps.Clone(in.Set)
		for _, l := range labels {
			set[Sent(l)], set[Queue(l)] = K(0), K(0)
		}
		s.Init = append(s.Init, Init{Loc: in.Loc, Set: set})
	}
	s.Transitions = nil
	var multisets []map[string]int64
	for _, t := range a.Transitions {
		e := emitted(t, labels)
		if len(e) > 0 && !slices.ContainsFunc(multisets, func(m map[string]int64) bool { return maps.Equal(m, e) }) {
			multisets = append(multisets, e)
		}
	}
	for _, t := range b.Transitions {
		if t.Input != "" {
			t.Guard = append(slices.Clone(t.Guard), Ge(V(Queue(t.Input)), K(1)))
			t.Update = maps.Clone(t.Update)
			if t.Update == nil {
				t.Update = map[string]Expr{}
			}
			t.Update[Queue(t.Input)] = V(Queue(t.Input)).Plus(-1)
		}
		s.Transitions = append(s.Transitions, t)
	}
	for _, l := range b.Locations {
		for _, e := range multisets {
			var names []string
			up := map[string]Expr{}
			var guard []Constraint
			for _, lab := range slices.Sorted(maps.Keys(e)) {
				names = append(names, fmt.Sprintf("%s×%d", lab, e[lab]))
				up[Sent(lab)] = V(Sent(lab)).Plus(e[lab])
				up[Queue(lab)] = V(Queue(lab)).Plus(e[lab])
			}
			for _, c := range contract { // G(sent + e)
				g := c.E // sent.lab := sent.lab + k adds coef·k to the constant
				for lab, k := range e {
					g = g.Add(Expr{c: map[string]*big.Int{}, k: new(big.Int).Mul(c.E.Coef(Sent(lab)), big.NewInt(k))})
				}
				guard = append(guard, Constraint{E: g, Eq: c.Eq})
			}
			s.Transitions = append(s.Transitions, Transition{Event: "env:" + strings.Join(names, ","), From: l, To: l,
				Guard: guard, Update: up})
		}
	}
	// B's transitions taking a label not in the multisets never fire; the terminal locations still self-loop: the
	// environment's transitions leave a terminal location only to itself
	s.Terminal = nil
	s.Quiescent = union(b.Quiescent, b.Terminal)
	return &s
}

// Compose is the whole: the product of A and B, each label's queue a counter (and its emissions counted, so the
// contract can be checked on it). A location is "la|lb". Its terminal and quiescent locations (DefaultTarget) are
// the pairs of goal locations, whatever is queued: the whole's target is a set of locations, not kvasir's rest
// (nothing queued nor running), and Terminates' ClaimTargetReachable on it says nothing about the queues draining.
func Compose(a, b *Model) (*Model, error) {
	if err := checkStages(a, b); err != nil {
		return nil, err
	}
	labels := labelsTaken(b)
	loc := func(x, y string) string { return x + "|" + y }
	w := &Model{Name: a.Name + " ; " + b.Name, Params: union(a.Params, b.Params), Assume: append(slices.Clone(a.Assume), b.Assume...)}
	w.Vars = append(slices.Clone(a.Vars), b.Vars...)
	for _, l := range labels {
		w.Vars = append(w.Vars, Sent(l), Queue(l))
	}
	for _, x := range a.Locations {
		for _, y := range b.Locations {
			w.Locations = append(w.Locations, loc(x, y))
			goalA := slices.Contains(a.Terminal, x) || slices.Contains(a.Quiescent, x)
			goalB := slices.Contains(b.Terminal, y) || slices.Contains(b.Quiescent, y)
			switch {
			case slices.Contains(a.Terminal, x) && slices.Contains(b.Terminal, y) && len(labels) == 0:
				w.Terminal = append(w.Terminal, loc(x, y))
			case goalA && goalB:
				w.Quiescent = append(w.Quiescent, loc(x, y))
			}
		}
	}
	for _, ia := range a.Init {
		for _, ib := range b.Init {
			set := maps.Clone(ia.Set)
			maps.Copy(set, ib.Set)
			for _, l := range labels {
				set[Sent(l)], set[Queue(l)] = K(0), K(0)
			}
			w.Init = append(w.Init, Init{Loc: loc(ia.Loc, ib.Loc), Set: set})
		}
	}
	for _, t := range a.Transitions {
		up := maps.Clone(t.Update)
		if up == nil {
			up = map[string]Expr{}
		}
		for l, k := range emitted(t, labels) {
			up[Sent(l)] = V(Sent(l)).Plus(k)
			up[Queue(l)] = V(Queue(l)).Plus(k)
		}
		for _, y := range b.Locations {
			w.Transitions = append(w.Transitions, Transition{Event: "a:" + t.Event, From: loc(t.From, y), To: loc(t.To, y),
				Guard: t.Guard, Update: up, Outputs: t.Outputs})
		}
	}
	for _, t := range b.Transitions {
		g, up := t.Guard, t.Update
		if t.Input != "" {
			g = append(slices.Clone(g), Ge(V(Queue(t.Input)), K(1)))
			up = maps.Clone(up)
			if up == nil {
				up = map[string]Expr{}
			}
			up[Queue(t.Input)] = V(Queue(t.Input)).Plus(-1)
		}
		for _, x := range a.Locations {
			w.Transitions = append(w.Transitions, Transition{Event: "b:" + t.Event, From: loc(x, t.From), To: loc(x, t.To),
				Guard: g, Update: up, Outputs: t.Outputs, Emits: t.Emits})
		}
	}
	lift := func(p Property, side int, prefix string) Property {
		q := Property{Name: prefix + p.Name, Must: p.Must}
		if len(p.At) == 0 {
			return q
		}
		q.At = []string{}
		for _, x := range a.Locations {
			for _, y := range b.Locations {
				if side == 0 && slices.Contains(p.At, x) || side == 1 && slices.Contains(p.At, y) {
					q.At = append(q.At, loc(x, y))
				}
			}
		}
		return q
	}
	for _, p := range a.Properties {
		w.Properties = append(w.Properties, lift(p, 0, "a: "))
	}
	for _, p := range b.Properties {
		w.Properties = append(w.Properties, lift(p, 1, "b: "))
	}
	w.Answers = maps.Clone(a.Answers)
	if w.Answers == nil {
		w.Answers = map[string][]string{}
	}
	for c, evs := range a.Answers {
		w.Answers[c] = nil
		for _, e := range evs {
			w.Answers[c] = append(w.Answers[c], "a:"+e)
		}
	}
	for c, evs := range b.Answers {
		for _, e := range evs {
			w.Answers[c] = append(w.Answers[c], "b:"+e)
		}
	}
	return w, w.Validate()
}

// AGCertificate is an assume-guarantee proof, checkable by CheckAG: A's certificate (its contract among its
// properties), B's side's, and the joint obligations.
type AGCertificate struct {
	Contract    []Constraint           `json:"contract"`
	A           *Certificate           `json:"a"`
	B           *Certificate           `json:"b"`
	Joint       []string               `json:"joint,omitempty"`
	Obligations map[string]Multipliers `json:"obligations,omitempty"`
}

// AGReport is the outcome of AssumeGuarantee: the contract's verdict, B's properties', the joint properties', each
// side's report, and the certificate of what is Proven.
type AGReport struct {
	Verdicts    []Verdict      `json:"verdicts"`
	A, B        *Report        `json:"-"`
	Certificate *AGCertificate `json:"certificate,omitempty"`
	Elapsed     time.Duration  `json:"elapsed"`
}

// Verdict returns the verdict of a claim.
func (r *AGReport) Verdict(claim string) (Verdict, bool) {
	i := slices.IndexFunc(r.Verdicts, func(v Verdict) bool { return v.Claim == claim })
	if i < 0 {
		return Verdict{}, false
	}
	return r.Verdicts[i], true
}

// AGOptions configure AssumeGuarantee: each side's Options, and the instances on which the whole is searched for a
// counterexample when a proof fails.
type AGOptions struct {
	A, B      Options
	Instances []map[string]int64
	MaxStates int
}

// ClaimContract is the claim that A guarantees its contract.
const ClaimContract = "contract"

// AssumeGuarantee proves A's properties and its contract on A, B's properties on B fed by the contract, and the
// joint properties (over both stages' variables, the parameters and the sent counters; At names the whole's
// locations "la|lb") from both invariants. A property not proven is searched for a counterexample on the whole
// (Compose), never on B's side.
func AssumeGuarantee(a, b *Model, contract []Constraint, joint []Property, opt AGOptions) (*AGReport, error) {
	start := time.Now()
	if err := checkStages(a, b); err != nil {
		return nil, err
	}
	for _, c := range contract {
		for _, v := range c.E.Names() {
			if !slices.Contains(a.Params, v) && !strings.HasPrefix(v, "sent.") {
				return nil, fmt.Errorf("symbolic: the contract may name A's parameters and the sent counters, names %q", v)
			}
		}
	}
	as, bs := withSent(a, b, contract), withEnv(a, b, contract)
	ra, err := Check(as, opt.A)
	if err != nil {
		return nil, err
	}
	rb, err := Check(bs, opt.B)
	if err != nil {
		return nil, err
	}
	whole, err := Compose(a, b)
	if err != nil {
		return nil, err
	}
	rep := &AGReport{A: ra, B: rb}
	contractOK := false
	for _, v := range ra.Verdicts {
		if v.Claim == ClaimProperty("contract") {
			v.Claim = ClaimContract
			contractOK = v.Status == Proven
		} else {
			v.Claim = "a: " + v.Claim
		}
		rep.Verdicts = append(rep.Verdicts, v)
	}
	for _, v := range rb.Verdicts {
		v.Claim = "b: " + v.Claim
		if v.Status == Proven && !contractOK {
			v.Status, v.Reason = Unknown, "proven on B fed by the contract, which is not proven"
		}
		if v.Status == Disproven { // B's side over-approximates: its counterexamples may be spurious
			v.Status, v.Reason, v.Counterexample = Unknown, "a counterexample of B fed by the contract only, maybe spurious", nil
		}
		rep.Verdicts = append(rep.Verdicts, v)
	}
	cert := &AGCertificate{Contract: contract, A: ra.Certificate, B: rb.Certificate, Obligations: map[string]Multipliers{}}
	p := &prover{lp: cmpSolver(opt.A.Solver)}
	for _, jp := range joint {
		v := Verdict{Claim: "joint: " + jp.Name}
		if rb.Assumptions != nil && rb.Assumptions.Farkas != nil { // the whole's Assume is B's side's
			v.Status, v.Reason = Vacuous, vacuousWhy
		} else if ra.Certificate == nil || rb.Certificate == nil || !contractOK {
			v.Reason = "a side has no certificate"
		} else {
			obs, err := jointObligations(whole, as, bs, ra.Certificate.Invariant, rb.Certificate.Invariant, jp)
			if err != nil {
				return nil, err
			}
			bad, why, err := p.discharge(obs, cert.Obligations)
			if err != nil {
				return nil, err
			}
			if bad != nil {
				v.Reason = fmt.Sprintf("the two invariants don't imply it: obligation %s fails at %s", bad.key, why)
			} else {
				v.Status = Proven
				if rb.Assumptions != nil && rb.Assumptions.Conditional {
					v.Conditional, v.Reason = true, conditionalWhy(rb.Assumptions.Searched)
				}
				cert.Joint = append(cert.Joint, jp.Name)
			}
		}
		rep.Verdicts = append(rep.Verdicts, v)
	}
	// what is not proven: search the whole
	wc, err := newChecker(whole, Options{Instances: opt.Instances, MaxStates: opt.MaxStates})
	if err != nil {
		return nil, err
	}
	for i := range rep.Verdicts {
		v := &rep.Verdicts[i]
		if v.Status != Unknown {
			continue
		}
		var p Property
		switch {
		case strings.HasPrefix(v.Claim, "b: property: "):
			p = liftedProperty(whole, "b: "+strings.TrimPrefix(v.Claim, "b: property: "))
		case strings.HasPrefix(v.Claim, "joint: "):
			jp := joint[slices.IndexFunc(joint, func(j Property) bool { return "joint: "+j.Name == v.Claim })]
			p = jp
		default:
			continue
		}
		if p.Name == "" {
			continue
		}
		w := *whole
		w.Properties = []Property{p}
		wc.m = &w
		cx, err := wc.refuteSafety(p)
		if err != nil {
			return nil, err
		}
		if cx != nil {
			v.Status, v.Counterexample, v.Reason = Disproven, cx, "a counterexample on the whole (Compose), replayed through its reducer"
		}
	}
	keep := false
	for _, v := range rep.Verdicts {
		keep = keep || v.Status == Proven
	}
	if keep {
		if err := CheckAG(a, b, cert, joint); err != nil {
			for i := range rep.Verdicts {
				if rep.Verdicts[i].Status == Proven {
					rep.Verdicts[i].Status, rep.Verdicts[i].Reason = Unknown, "the certificate was rejected: "+err.Error()
				}
			}
		} else {
			rep.Certificate = cert
		}
	}
	rep.Elapsed = time.Since(start)
	return rep, nil
}

func cmpSolver(s LPSolver) LPSolver {
	if s == nil {
		return Simplex{}
	}
	return s
}

func liftedProperty(w *Model, name string) Property {
	for _, p := range w.Properties {
		if p.Name == name {
			return p
		}
	}
	return Property{}
}

// jointObligations: at each location la|lb of the whole where jp applies, Assume (both), A's invariant at la and B's
// side's at lb imply each row of jp. The rows are over the whole's variables (A's, B's, the counters).
func jointObligations(whole, as, bs *Model, ia, ib Invariant, jp Property) ([]obligation, error) {
	sp := whole.space()
	for _, c := range jp.Must {
		for _, v := range c.E.Names() {
			if _, ok := sp.index[v]; !ok {
				return nil, fmt.Errorf("symbolic: joint property %s names unknown %q", jp.Name, v)
			}
		}
	}
	var obs []obligation
	for _, x := range as.Locations {
		for _, y := range bs.Locations {
			l := x + "|" + y
			if !jp.at(l) {
				continue
			}
			pre := append(append(sp.allRows(whole.Assume), sp.allRows(ia.at(x))...), sp.allRows(ib.at(y))...)
			for k, g := range sp.allRows(jp.Must) {
				obs = append(obs, obligation{fmt.Sprintf("joint/%s/%s/%d", jp.Name, l, k), pre, g})
			}
		}
	}
	return obs, nil
}

// CheckAG checks an assume-guarantee certificate: A's side's certificate against A with its counters (and the
// contract among its properties), B's side's against B fed by the contract, and the joint obligations of the joint
// properties it claims (joint gives their definitions) from both invariants. It trusts withSent, withEnv and Compose
// (the construction of the three models, short and documented in docs/symbolic.md); everything else is the
// certificate checker's.
func CheckAG(a, b *Model, c *AGCertificate, joint []Property) error {
	if err := checkStages(a, b); err != nil {
		return err
	}
	as, bs := withSent(a, b, c.Contract), withEnv(a, b, c.Contract)
	if c.A == nil || c.B == nil {
		return fmt.Errorf("symbolic: a side has no certificate")
	}
	if err := CheckCertificate(as, c.A); err != nil {
		return fmt.Errorf("A: %w", err)
	}
	if !slices.Contains(c.A.Properties, "contract") {
		return fmt.Errorf("symbolic: A's certificate does not prove the contract")
	}
	if err := CheckCertificate(bs, c.B); err != nil {
		return fmt.Errorf("B: %w", err)
	}
	whole, err := Compose(a, b)
	if err != nil {
		return err
	}
	k := &ck{m: whole, names: append(slices.Clone(whole.Params), whole.Vars...), idx: map[string]int{}}
	for i, n := range k.names {
		k.idx[n] = i
	}
	for _, name := range c.Joint {
		i := slices.IndexFunc(joint, func(p Property) bool { return p.Name == name })
		if i < 0 {
			return fmt.Errorf("symbolic: no joint property %q", name)
		}
		jp := joint[i]
		for _, x := range a.Locations {
			for _, y := range b.Locations {
				l := x + "|" + y
				if !jp.at(l) {
					continue
				}
				pre := append(append(k.rowsOf(whole.Assume), k.inv(c.A.Invariant, x)...), k.inv(c.B.Invariant, y)...)
				for j, g := range k.rowsOf(jp.Must) {
					key := fmt.Sprintf("joint/%s/%s/%d", name, l, j)
					mu, ok := c.Obligations[key]
					if err := check(pre, g, mu, ok); err != nil {
						return fmt.Errorf("symbolic: obligation %s: %w", key, err)
					}
				}
			}
		}
	}
	return nil
}
