package symbolic

import (
	"bytes"
	"cmp"
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"math/big"
	"slices"
	"strings"
	"time"

	"github.com/Bombatomica64/macchina"
)

// Status is a check's outcome.
type Status int

const (
	// Unknown: neither proven nor disproven; Verdict.Reason says why. Never read it as "holds".
	Unknown Status = iota
	// Proven for every parameter value satisfying Assume, with a certificate CheckCertificate accepts.
	Proven
	// Disproven on a concrete instance, with a counterexample replayed through Model.Machine.
	Disproven
)

func (s Status) String() string { return [...]string{"unknown", "proven", "disproven"}[s] }

// MarshalText encodes the status by name.
func (s Status) MarshalText() ([]byte, error) { return []byte(s.String()), nil }

// Counterexample is a run of the model's reducer on concrete parameters that breaks a claim. Trace.LoopFrom ≥ 0 for
// a run that repeats for ever (a lasso). It has been replayed through Model.Machine (macchina.Replay) and the claim's
// failure checked again on the replayed states.
type Counterexample struct {
	Params map[string]int64                  `json:"params"`
	Trace  macchina.Trace[State, Event, Out] `json:"trace"`
	// Fair: for a lasso, every command requested along the loop is answered in it (macchina's fairness): a run the
	// host's fairness does not exclude.
	Fair bool `json:"fair,omitempty"`
}

// Verdict is the outcome of one claim.
type Verdict struct {
	Claim          string          `json:"claim"`
	Status         Status          `json:"status"`
	Reason         string          `json:"reason,omitempty"`
	Counterexample *Counterexample `json:"counterexample,omitempty"`
}

// Report is the outcome of a check: a verdict per claim, and the certificate of every claim Proven.
type Report struct {
	Model       string        `json:"model"`
	Verdicts    []Verdict     `json:"verdicts"`
	Certificate *Certificate  `json:"certificate,omitempty"`
	LPs         int           `json:"lps"`
	Elapsed     time.Duration `json:"elapsed"`
}

// Verdict returns the verdict of a claim.
func (r *Report) Verdict(claim string) (Verdict, bool) {
	i := slices.IndexFunc(r.Verdicts, func(v Verdict) bool { return v.Claim == claim })
	if i < 0 {
		return Verdict{}, false
	}
	return r.Verdicts[i], true
}

func (r *Report) String() string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s (%d LPs, %s)\n", r.Model, r.LPs, r.Elapsed.Round(time.Millisecond))
	for _, v := range r.Verdicts {
		fmt.Fprintf(&b, "  %-40s %s", v.Claim, v.Status)
		if v.Reason != "" {
			fmt.Fprintf(&b, ": %s", v.Reason)
		}
		b.WriteString("\n")
		if v.Counterexample != nil {
			fmt.Fprintf(&b, "    on %v:\n%s", v.Counterexample.Params, v.Counterexample.Trace)
		}
	}
	return b.String()
}

// Options configure a check.
type Options struct {
	// Solver solves the LPs (default Simplex).
	Solver LPSolver
	// Invariant, if set, is validated as given (no synthesis). Otherwise one is synthesized (Karr, then Houdini over
	// the candidates).
	Invariant *Invariant
	// Candidates are extra candidate inequalities for Houdini.
	Candidates Invariant
	// NoAutoCandidates leaves out the generated candidates (guards, bounds between variables), keeping the
	// properties, Karr's equalities and Candidates.
	NoAutoCandidates bool
	// Instances are the concrete parameter values searched for counterexamples when a proof fails (default: every
	// combination of 0..3 satisfying Assume, at most 64).
	Instances []map[string]int64
	// MaxStates bounds each instance's exploration (default 20,000).
	MaxStates int
}

// Claim names.
const (
	ClaimDeterministic = "deterministic"
	// ClaimTerminates: every execution, whatever the order of events (no fairness assumed), reaches the target: no
	// infinite run avoids it and no state outside it is stuck.
	ClaimTerminates = "every execution reaches the target"
	// ClaimFairTerminates: every fair execution (macchina's fairness: every requested command is eventually answered)
	// reaches the target. Implied by ClaimTerminates; the converse fails (a timer storm while a command is pending).
	ClaimFairTerminates = "every fair execution reaches the target"
	// ClaimCanSettle: from every reachable state the target can still be reached (AG EF target: CheckWhole's "comes
	// to rest"). Implied by ClaimTerminates; weaker than both.
	ClaimCanSettle = "the target stays reachable (AG EF)"
)

const disprovenWhy = "a counterexample on concrete parameters, replayed through the reducer"

// ClaimProperty names the claim of a property.
func ClaimProperty(name string) string { return "property: " + name }

// ClaimWithin names the claim of a bound on the events.
func ClaimWithin(e Expr) string {
	return "every execution reaches the target within " + e.String() + " events"
}

type checker struct {
	m   *Model
	opt Options
	sp  space
	p   *prover
	inv Invariant
	obs map[string]Multipliers
}

func newChecker(m *Model, opt Options) (*checker, error) {
	if err := m.Validate(); err != nil {
		return nil, err
	}
	if opt.Solver == nil {
		opt.Solver = Simplex{}
	}
	if opt.MaxStates == 0 {
		opt.MaxStates = 20_000
	}
	return &checker{m: m, opt: opt, sp: m.space(), p: &prover{lp: opt.Solver}, obs: map[string]Multipliers{}}, nil
}

// invariant validates the given invariant, or synthesizes one; its init and step obligations are certified.
func (c *checker) invariant() (string, error) {
	if c.opt.Invariant != nil {
		c.inv = *c.opt.Invariant
	} else {
		inv, err := c.p.houdini(c.m, c.sp, c.m.candidates(c.sp, c.opt.Candidates, !c.opt.NoAutoCandidates),
			c.m.samples(c.instances(), 500))
		if err != nil {
			return "", err
		}
		c.inv = inv
	}
	bad, why, err := c.p.discharge(c.m.inductiveObligations(c.sp, c.inv), c.obs)
	if err != nil {
		return "", err
	}
	if bad != nil {
		return fmt.Sprintf("the invariant is not inductive: obligation %s fails at %s", bad.key, why), nil
	}
	return "", nil
}

// Check proves or refutes each of the model's properties and its determinism.
func Check(m *Model, opt Options) (*Report, error) {
	start := time.Now()
	c, err := newChecker(m, opt)
	if err != nil {
		return nil, err
	}
	rep := &Report{Model: m.Name}
	notInductive, err := c.invariant()
	if err != nil {
		return nil, err
	}
	cert := &Certificate{Model: m.Hash(), Invariant: c.inv, Obligations: c.obs}
	for _, p := range m.Properties {
		v := Verdict{Claim: ClaimProperty(p.Name)}
		if notInductive != "" {
			v.Reason = notInductive
		} else if bad, why, err := c.p.discharge(m.propertyObligations(c.sp, c.inv, p), c.obs); err != nil {
			return nil, err
		} else if bad != nil {
			v.Reason = fmt.Sprintf("the invariant does not imply it: obligation %s fails at %s", bad.key, why)
		} else {
			v.Status = Proven
			cert.Properties = append(cert.Properties, p.Name)
		}
		if v.Status != Proven {
			if cx, err := c.refuteSafety(p); err != nil {
				return nil, err
			} else if cx != nil {
				v.Status, v.Counterexample, v.Reason = Disproven, cx, disprovenWhy
			}
		}
		rep.Verdicts = append(rep.Verdicts, v)
	}
	det := Verdict{Claim: ClaimDeterministic}
	if notInductive != "" {
		det.Reason = notInductive
	} else if bad, why, err := c.p.discharge(m.determinismObligations(c.sp, c.inv), c.obs); err != nil {
		return nil, err
	} else if bad != nil {
		det.Reason = fmt.Sprintf("obligation %s fails at %s", bad.key, why)
	} else {
		det.Status = Proven
		cert.Deterministic = true
	}
	if det.Status != Proven {
		if cx, err := c.refuteDeterminism(); err != nil {
			return nil, err
		} else if cx != nil {
			det.Status, det.Counterexample, det.Reason = Disproven, cx, disprovenWhy
		}
	}
	rep.Verdicts = append(rep.Verdicts, det)
	return c.finish(rep, cert, start)
}

// finish checks the certificate with the independent checker; a certificate it rejects turns every Proven into
// Unknown (it never should: that would be a bug of the prover).
func (c *checker) finish(rep *Report, cert *Certificate, start time.Time) (*Report, error) {
	rep.LPs = c.p.calls
	if cert != nil && (len(cert.Properties) > 0 || cert.Deterministic || cert.Termination != nil) {
		if err := CheckCertificate(c.m, cert); err != nil {
			for i := range rep.Verdicts {
				if rep.Verdicts[i].Status == Proven {
					rep.Verdicts[i].Status = Unknown
					rep.Verdicts[i].Reason = "the certificate was rejected: " + err.Error()
				}
			}
			cert = nil
		}
		rep.Certificate = cert
	}
	rep.Elapsed = time.Since(start)
	return rep, nil
}

// DefaultTarget is the terminal and quiescent locations.
func (m *Model) DefaultTarget() []string { return append(slices.Clone(m.Terminal), m.Quiescent...) }

// Terminates proves or refutes that executions reach target (nil: DefaultTarget), in the three senses
// ClaimTerminates, ClaimFairTerminates and ClaimCanSettle, which it keeps apart.
func Terminates(m *Model, target []string, opt Options) (*Report, error) {
	start := time.Now()
	c, err := newChecker(m, opt)
	if err != nil {
		return nil, err
	}
	if target == nil {
		target = m.DefaultTarget()
	}
	rep := &Report{Model: m.Name}
	all := Verdict{Claim: ClaimTerminates}
	fair := Verdict{Claim: ClaimFairTerminates}
	settle := Verdict{Claim: ClaimCanSettle}
	var cert *Certificate
	notInductive, err := c.invariant()
	if err != nil {
		return nil, err
	}
	if notInductive != "" {
		all.Reason = notInductive
	} else {
		tm, why, err := c.p.lexRanking(m, c.sp, c.inv, target, c.obs)
		if err != nil {
			return nil, err
		}
		if tm != nil {
			why, err = c.certifyTermination(tm)
			if err != nil {
				return nil, err
			}
			if why == "" {
				cert = &Certificate{Model: m.Hash(), Invariant: c.inv, Termination: tm, Obligations: c.obs}
			}
		}
		all.Reason = why
	}
	if cert != nil {
		all.Status = Proven
		fair.Status, fair.Reason = Proven, "implied by: "+ClaimTerminates
		settle.Status, settle.Reason = Proven, "implied by: "+ClaimTerminates
	} else {
		if err := c.refuteTermination(target, &all, &fair, &settle); err != nil {
			return nil, err
		}
	}
	rep.Verdicts = []Verdict{all, fair, settle}
	return c.finish(rep, cert, start)
}

// Within proves or refutes that every execution reaches target (nil: DefaultTarget) within `bound` events, bound an
// affine expression of the parameters.
func Within(m *Model, target []string, bound Expr, opt Options) (*Report, error) {
	start := time.Now()
	c, err := newChecker(m, opt)
	if err != nil {
		return nil, err
	}
	if target == nil {
		target = m.DefaultTarget()
	}
	for _, v := range bound.Names() {
		if !slices.Contains(m.Params, v) {
			return nil, fmt.Errorf("symbolic: the bound may name parameters only, names %q", v)
		}
	}
	rep := &Report{Model: m.Name}
	v := Verdict{Claim: ClaimWithin(bound)}
	var cert *Certificate
	notInductive, err := c.invariant()
	if err != nil {
		return nil, err
	}
	if notInductive != "" {
		v.Reason = notInductive
	} else {
		tm, why, err := c.p.boundedRanking(m, c.sp, c.inv, target, bound, c.obs)
		if err != nil {
			return nil, err
		}
		if tm != nil {
			if why, err = c.certifyTermination(tm); err != nil {
				return nil, err
			}
			if why == "" {
				cert = &Certificate{Model: m.Hash(), Invariant: c.inv, Termination: tm, Obligations: c.obs}
			}
		}
		v.Reason = why
	}
	if cert != nil {
		v.Status, v.Reason = Proven, ""
	} else if cx, err := c.refuteWithin(target, bound); err != nil {
		return nil, err
	} else if cx != nil {
		v.Status, v.Counterexample, v.Reason = Disproven, cx, disprovenWhy
	}
	rep.Verdicts = []Verdict{v}
	return c.finish(rep, cert, start)
}

func (c *checker) certifyTermination(tm *Termination) (string, error) {
	obs, why := c.m.terminationObligations(c.sp, c.inv, tm)
	if why != "" {
		return why, nil
	}
	bad, cx, err := c.p.discharge(obs, c.obs)
	if err != nil {
		return "", err
	}
	if bad != nil {
		return fmt.Sprintf("obligation %s fails at %s", bad.key, cx), nil
	}
	return "", nil
}

// instances are the concrete parameter values to search: Options.Instances, or every combination of 0..6
// satisfying Assume, the smallest sums first, at most 100.
func (c *checker) instances() []map[string]int64 {
	if c.opt.Instances != nil {
		return c.opt.Instances
	}
	var all []map[string]int64
	var rec func(i int, cur map[string]int64)
	rec = func(i int, cur map[string]int64) {
		if len(all) >= 5000 {
			return
		}
		if i == len(c.m.Params) {
			if _, err := c.m.Instance(cur); err == nil {
				all = append(all, maps.Clone(cur))
			}
			return
		}
		for v := range int64(7) {
			cur[c.m.Params[i]] = v
			rec(i+1, cur)
		}
	}
	rec(0, map[string]int64{})
	sum := func(p map[string]int64) int64 {
		s := int64(0)
		for _, v := range p {
			s += v
		}
		return s
	}
	slices.SortStableFunc(all, func(a, b map[string]int64) int { return cmp.Compare(sum(a), sum(b)) })
	return all[:min(len(all), 100)]
}

// replay replays a trace through the model's reducer (recorded by macchina.Recorder, replayed by macchina.Replay)
// and returns the states it went through, from the initial one.
func (c *checker) replay(tr macchina.Trace[State, Event, Out]) ([]State, error) {
	var buf bytes.Buffer
	mach := c.m.Machine()
	rec := macchina.NewRecorder[State, Event, Out](mach, &buf)
	s := tr.Initial
	for i, st := range tr.Steps {
		s2, out, err := rec.Step(time.Time{}, s, st.Event)
		if err != nil {
			return nil, err
		}
		if !jsonEq(s2, st.State) || !jsonEq(out, st.Outputs) {
			return nil, fmt.Errorf("symbolic: step %d of the trace is not the reducer's", i+1)
		}
		s = s2
	}
	recs, err := macchina.ReadTrace(&buf)
	if err != nil {
		return nil, err
	}
	states := []State{tr.Initial}
	_, err = macchina.Replay[State, Event, Out](mach, tr.Initial, recs, macchina.ReplayOptions[State, Event]{
		Observe: func(_ State, _ Event, after State) { states = append(states, after) },
	})
	if err != nil {
		return nil, err
	}
	if len(states) != len(tr.Steps)+1 {
		return nil, errors.New("symbolic: the replay is short")
	}
	return states, nil
}

func jsonEq(a, b any) bool {
	x, _ := json.Marshal(a)
	y, _ := json.Marshal(b)
	if string(x) == "null" {
		x = []byte("[]")
	}
	if string(y) == "null" {
		y = []byte("[]")
	}
	return bytes.Equal(x, y)
}

// explore explores an instance with macchina, the spec adjusted by adj.
func (c *checker) explore(params map[string]int64, adj func(*macchina.Spec[State, Event, Out]), o macchina.Options) (*macchina.Report[State, Event, Out], error) {
	spec, err := c.m.Spec(params)
	if err != nil {
		return nil, err
	}
	if adj != nil {
		adj(&spec)
	}
	o.MaxStates = cmp.Or(o.MaxStates, c.opt.MaxStates)
	o.Walks = -1
	return exploreSafely(spec, o), nil
}

// exploreSafely is macchina.Explore, nil when the reducer panics (two transitions enabled at once, an overflow): the
// instance then tells nothing, and the claim stays as the proof left it.
func exploreSafely(spec macchina.Spec[State, Event, Out], o macchina.Options) (rep *macchina.Report[State, Event, Out]) {
	defer func() {
		if recover() != nil {
			rep = &macchina.Report[State, Event, Out]{}
		}
	}()
	return macchina.Explore(spec, o)
}

func (c *checker) refuteSafety(p Property) (*Counterexample, error) {
	for _, params := range c.instances() {
		rep, err := c.explore(params, nil, macchina.Options{SkipLiveness: true, AllowUnanswered: true})
		if err != nil {
			return nil, err
		}
		v, ok := rep.Violation("invariant:" + p.Name)
		if !ok {
			continue
		}
		states, err := c.replay(v.Trace)
		if err != nil {
			return nil, err
		}
		if c.m.Holds(p, states[len(states)-1]) == nil {
			return nil, fmt.Errorf("symbolic: the replayed counterexample of %s does not break it", p.Name)
		}
		return &Counterexample{Params: params, Trace: v.Trace}, nil
	}
	return nil, nil
}

func (c *checker) refuteDeterminism() (*Counterexample, error) {
	mc, err := compileMachine(c.m)
	if err != nil {
		return nil, err
	}
	both := func(s State) error {
		for _, i := range mc.byFrom[mc.locs[s.Loc]] {
			for _, j := range mc.byFrom[mc.locs[s.Loc]] {
				if i < j && mc.trans[i].event == mc.trans[j].event && mc.trans[i].enabled(s.Z) && mc.trans[j].enabled(s.Z) {
					return fmt.Errorf("transitions %d and %d both enabled on %q", i, j, mc.trans[i].event)
				}
			}
		}
		return nil
	}
	for _, params := range c.instances() {
		// stepping a state where two transitions are enabled panics: check before, and don't expand such states
		rep, err := c.explore(params, func(s *macchina.Spec[State, Event, Out]) {
			s.Invariants = []macchina.Invariant[State]{{Name: "deterministic", Check: both}}
			ev := s.Events
			s.Events = func(st State) []Event {
				if both(st) != nil {
					return nil
				}
				return ev(st)
			}
			s.Quiescent = func(State) bool { return true }
		}, macchina.Options{SkipLiveness: true, AllowUnanswered: true})
		if err != nil {
			return nil, err
		}
		if v, ok := rep.Violation("invariant:deterministic"); ok {
			states, err := c.replay(v.Trace)
			if err != nil {
				return nil, err
			}
			if both(states[len(states)-1]) == nil {
				return nil, errors.New("symbolic: the replayed counterexample is deterministic")
			}
			return &Counterexample{Params: params, Trace: v.Trace}, nil
		}
	}
	return nil, nil
}

// fairLasso says whether a lasso is fair: no command tracked by Answers stays pending for ever on its loop, which
// happens when the loop never answers it and it is pending at the loop's start or requested in the loop.
func (c *checker) fairLasso(tr macchina.Trace[State, Event, Out]) bool {
	pend := map[string]int{}
	answers := map[string][]string{}
	for cmd, evs := range c.m.Answers {
		for _, e := range evs {
			answers[e] = append(answers[e], cmd)
		}
	}
	step := func(st macchina.TraceStep[State, Event, Out]) {
		for _, cmd := range answers[string(st.Event)] {
			if pend[cmd] > 0 {
				pend[cmd]--
			}
		}
		for _, o := range st.Outputs {
			if _, ok := c.m.Answers[o.Name]; ok && o.Kind == macchina.KindCommand {
				pend[o.Name]++
			}
		}
	}
	for _, st := range tr.Steps[:tr.LoopFrom] {
		step(st)
	}
	loop := tr.Steps[tr.LoopFrom:]
	for cmd := range c.m.Answers {
		answered, requested := false, false
		for _, st := range loop {
			answered = answered || slices.Contains(answers[string(st.Event)], cmd)
			for _, o := range st.Outputs {
				requested = requested || o.Kind == macchina.KindCommand && o.Name == cmd
			}
		}
		if !answered && (pend[cmd] > 0 || requested) {
			return false
		}
	}
	return true
}

// checkLasso checks a replayed lasso: it loops, and avoids the target.
func (c *checker) checkLasso(tr macchina.Trace[State, Event, Out], target []string) error {
	states, err := c.replay(tr)
	if err != nil {
		return err
	}
	if tr.LoopFrom < 0 || !jsonEq(states[tr.LoopFrom], states[len(states)-1]) {
		return errors.New("symbolic: the counterexample does not loop")
	}
	for _, s := range states[tr.LoopFrom:] {
		if slices.Contains(target, s.Loc) {
			return errors.New("symbolic: the loop visits the target")
		}
	}
	return nil
}

// checkStuck checks a replayed run ends outside the target with no event enabled.
func (c *checker) checkStuck(tr macchina.Trace[State, Event, Out], target []string) error {
	states, err := c.replay(tr)
	if err != nil {
		return err
	}
	mc, err := compileMachine(c.m)
	if err != nil {
		return err
	}
	last := states[len(states)-1]
	if slices.Contains(target, last.Loc) || len(mc.events(last)) > 0 {
		return errors.New("symbolic: the counterexample is not stuck outside the target")
	}
	return nil
}

func targetSpec(target []string) func(*macchina.Spec[State, Event, Out]) {
	return func(s *macchina.Spec[State, Event, Out]) {
		s.Terminal = nil
		s.Quiescent = func(st State) bool { return slices.Contains(target, st.Loc) }
		s.Invariants = nil
	}
}

func (c *checker) refuteTermination(target []string, all, fair, settle *Verdict) error {
	for _, params := range c.instances() {
		if all.Status == Disproven && fair.Status == Disproven && settle.Status == Disproven {
			return nil
		}
		// fair cycles avoiding the target and stuck states: macchina's livelock and deadlock checks
		rep, err := c.explore(params, targetSpec(target), macchina.Options{AllowUnanswered: true})
		if err != nil {
			return err
		}
		if v, ok := rep.Violation(macchina.CheckDeadlock); ok {
			if err := c.checkStuck(v.Trace, target); err != nil {
				return err
			}
			cx := &Counterexample{Params: params, Trace: v.Trace}
			for _, w := range []*Verdict{all, fair, settle} {
				if w.Status != Disproven {
					w.Status, w.Counterexample = Disproven, cx
				}
			}
			continue
		}
		if v, ok := rep.Violation(macchina.CheckLivelock); ok && fair.Status != Disproven {
			if err := c.checkLasso(v.Trace, target); err != nil {
				return err
			}
			if !c.fairLasso(v.Trace) {
				return errors.New("symbolic: macchina's livelock is not fair by the model's Answers")
			}
			cx := &Counterexample{Params: params, Trace: v.Trace, Fair: true}
			fair.Status, fair.Counterexample = Disproven, cx
			if all.Status != Disproven {
				all.Status, all.Counterexample = Disproven, cx
			}
		}
		if all.Status != Disproven {
			// any cycle avoiding the target: macchina's budget check, the target as its terminal states
			brep, err := c.explore(params, func(s *macchina.Spec[State, Event, Out]) {
				targetSpec(target)(s)
				s.Terminal = func(st State) bool { return slices.Contains(target, st.Loc) }
			}, macchina.Options{SkipLiveness: true, AllowUnanswered: true, Budget: c.opt.MaxStates + 1})
			if err != nil {
				return err
			}
			if v, ok := brep.Violation(macchina.CheckBudget); ok && v.Trace.LoopFrom >= 0 {
				if err := c.checkLasso(v.Trace, target); err != nil {
					return err
				}
				all.Status, all.Counterexample = Disproven, &Counterexample{Params: params, Trace: v.Trace, Fair: c.fairLasso(v.Trace)}
			}
		}
		if settle.Status != Disproven {
			cx, err := c.refuteSettle(params, target)
			if err != nil {
				return err
			}
			if cx != nil {
				settle.Status, settle.Counterexample = Disproven, cx
			}
		}
	}
	for _, v := range []*Verdict{all, fair, settle} {
		switch {
		case v.Status == Disproven:
			v.Reason = disprovenWhy
		case v.Reason == "":
			v.Reason = "no symbolic proof (see " + ClaimTerminates + ")"
		}
		if v.Status == Unknown {
			v.Reason += fmt.Sprintf("; no counterexample on the %d instances searched", len(c.instances()))
		}
	}
	return nil
}

// refuteSettle looks for a reachable state from which the target can't be reached, on a complete exploration of the
// instance, and confirms it by exploring again from that state alone (macchina: complete, the target never met).
func (c *checker) refuteSettle(params map[string]int64, target []string) (*Counterexample, error) {
	init, err := c.m.Instance(params)
	if err != nil {
		return nil, err
	}
	mc, err := compileMachine(c.m)
	if err != nil {
		return nil, err
	}
	type node struct {
		s      State
		parent int
		ev     Event
		out    []Out
		succ   []int
	}
	key := func(s State) string { b, _ := json.Marshal(s); return string(b) }
	idx := map[string]int{}
	var nodes []node
	for _, s := range init {
		if _, ok := idx[key(s)]; !ok {
			idx[key(s)] = len(nodes)
			nodes = append(nodes, node{s: s, parent: -1})
		}
	}
	panicked := false
	step := func(s State, e Event) (s2 State, out []Out) {
		defer func() {
			if recover() != nil {
				panicked = true
			}
		}()
		return mc.step(s, e)
	}
	for i := 0; i < len(nodes); i++ {
		if len(nodes) > c.opt.MaxStates || panicked {
			return nil, nil // incomplete: no claim
		}
		for _, e := range mc.events(nodes[i].s) {
			s2, out := step(nodes[i].s, e)
			j, ok := idx[key(s2)]
			if !ok {
				j = len(nodes)
				idx[key(s2)] = j
				nodes = append(nodes, node{s: s2, parent: i, ev: e, out: out})
			}
			nodes[i].succ = append(nodes[i].succ, j)
		}
	}
	// backward reachability of the target
	can := make([]bool, len(nodes))
	for i, n := range nodes {
		can[i] = slices.Contains(target, n.s.Loc)
	}
	for changed := true; changed; {
		changed = false
		for i, n := range nodes {
			if !can[i] && slices.ContainsFunc(n.succ, func(j int) bool { return can[j] }) {
				can[i], changed = true, true
			}
		}
	}
	bad := slices.Index(can, false)
	if bad < 0 {
		return nil, nil
	}
	tr := macchina.Trace[State, Event, Out]{LoopFrom: -1, Steps: []macchina.TraceStep[State, Event, Out]{}}
	for i := bad; nodes[i].parent >= 0; i = nodes[i].parent {
		tr.Steps = append(tr.Steps, macchina.TraceStep[State, Event, Out]{Event: nodes[i].ev, Outputs: nodes[i].out, State: nodes[i].s})
		tr.Initial = nodes[nodes[i].parent].s
	}
	slices.Reverse(tr.Steps)
	if len(tr.Steps) == 0 {
		tr.Initial = nodes[bad].s
	}
	states, err := c.replay(tr)
	if err != nil {
		return nil, err
	}
	// confirm: from the state reached, macchina explores completely and never meets the target
	spec, err := c.m.Spec(params)
	if err != nil {
		return nil, err
	}
	spec.Initial = []State{states[len(states)-1]}
	spec.Invariants = []macchina.Invariant[State]{{Name: "outside the target", Check: func(s State) error {
		if slices.Contains(target, s.Loc) {
			return errors.New("the target")
		}
		return nil
	}}}
	conf := exploreSafely(spec, macchina.Options{MaxStates: c.opt.MaxStates, Walks: -1, SkipLiveness: true, AllowUnanswered: true})
	if !conf.Complete {
		return nil, nil
	}
	if _, met := conf.Violation("invariant:outside the target"); met {
		return nil, errors.New("symbolic: the target is reachable from the state found")
	}
	return &Counterexample{Params: params, Trace: tr}, nil
}

func (c *checker) refuteWithin(target []string, bound Expr) (*Counterexample, error) {
	for _, params := range c.instances() {
		b, err := bound.eval(func(v string) (*big.Int, bool) { x, ok := params[v]; return big.NewInt(x), ok })
		if err != nil {
			return nil, err
		}
		if !b.IsInt64() || b.Int64() < 0 || b.Int64() > int64(c.opt.MaxStates) {
			continue
		}
		budget := int(b.Int64())
		if budget == 0 {
			// every initial state must be in the target already
			init, _ := c.m.Instance(params)
			for _, s := range init {
				if !slices.Contains(target, s.Loc) {
					return &Counterexample{Params: params, Trace: macchina.Trace[State, Event, Out]{Initial: s, LoopFrom: -1}}, nil
				}
			}
			continue
		}
		rep, err := c.explore(params, func(s *macchina.Spec[State, Event, Out]) {
			targetSpec(target)(s)
			in := func(st State) bool { return slices.Contains(target, st.Loc) }
			s.Terminal = in
			ev := s.Events // an execution is judged at its first visit to the target: don't go past it
			s.Events = func(st State) []Event {
				if in(st) {
					return nil
				}
				return ev(st)
			}
		}, macchina.Options{SkipLiveness: true, AllowUnanswered: true, Budget: budget})
		if err != nil {
			return nil, err
		}
		v, ok := rep.Violation(macchina.CheckBudget)
		if !ok {
			if v, ok := rep.Violation(macchina.CheckDeadlock); ok {
				if err := c.checkStuck(v.Trace, target); err != nil {
					return nil, err
				}
				return &Counterexample{Params: params, Trace: v.Trace}, nil
			}
			continue
		}
		states, err := c.replay(v.Trace)
		if err != nil {
			return nil, err
		}
		if v.Trace.LoopFrom < 0 && len(v.Trace.Steps) < budget {
			return nil, errors.New("symbolic: the budget counterexample is short")
		}
		for _, s := range states {
			if slices.Contains(target, s.Loc) {
				return nil, errors.New("symbolic: the budget counterexample meets the target")
			}
		}
		return &Counterexample{Params: params, Trace: v.Trace}, nil
	}
	return nil, nil
}
