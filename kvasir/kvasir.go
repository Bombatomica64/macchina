// Package kvasir is an event-driven system as a proven state machine [Kvasir, the wisest, who could answer any question]:
// each consumer's control is a pure reducer (macchina) that its handler runs, so what is checked is what runs
// (GUIDE.md).
//
// A consumer's run is one handled event. Its reducer takes the delivery (the event's type and the abstract data its
// decisions need) and answers with outputs: commands for its host to execute (I/O: a read, a write, a publish) and
// facts. The host executes the commands in order and feeds each one's result back as a fact event; the run ends when
// no command is left. A fact named "fail" makes the run fail (its event is NAKed) once its commands are done; a
// command the host can't execute ends the run at once, failed.
//
// The same reducer drives three things:
//   - production: Handle, called by the consumer's handler;
//   - the proof: Check explores every run of the reducer from every initial state, over every answer each command
//     may come back with (Consumer.Answers, and always an error), and checks that every run ends, within Budget
//     steps, and the consumer's invariants hold in every state;
//   - the map: Edges is, per event type the consumer takes, the event types its runs may publish, read off the same
//     exploration, so a map of the system drawn from it is the machine that runs.
//
// Observe records the runs Handle drives; a consumer's tests use it to fail when an edge of the map never ran.
package kvasir

import (
	"cmp"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"reflect"
	"slices"
	"strings"
	"sync"

	"github.com/Bombatomica64/macchina"
)

// Out is a reducer's output.
type Out = macchina.Output[any]

// In is what a reducer takes: the delivery that starts a run, or the fact answering its oldest command.
type In struct {
	// Name is Deliver, or the name of the fact (one of Answers' names for the command, or Error).
	Name string `json:"name"`
	// Type is the delivered event's type (Deliver only).
	Type string `json:"type,omitempty"`
	// Data is the delivery's abstract data, or the fact's result.
	Data any `json:"data,omitempty"`
}

// Names of the ins and outs kvasir itself knows.
const (
	// Deliver is the In that starts a run: the event, delivered.
	Deliver = "deliver"
	// Error is the fact of a command the host couldn't execute: the run ends, failed.
	Error = "error"
	// Published is the fact of a publish command done.
	Published = "published"
	// FailFact is the fact that fails the run once its commands are done.
	FailFact = "fail"
	// WaitFact is the fact that NAKs the event without counting a delivery once the run's commands are done: a wait
	// for a lock another run holds, not a failure.
	WaitFact = "wait"
	// PublishPrefix starts a publish command's name: "publish:" + the event type.
	PublishPrefix = "publish:"
)

// EventName names the In for the explorer: "deliver:<type>" or the fact's name.
func (i In) EventName() string {
	if i.Name == Deliver {
		return Deliver + ":" + i.Type
	}
	return i.Name
}

// Delivery is the In of an event of type typ with the abstract data the reducer decides on.
func Delivery(typ string, data any) In { return In{Name: Deliver, Type: typ, Data: data} }

// Fact is an In answering a command.
func Fact(name string, data any) In { return In{Name: name, Data: data} }

// Do is a command.
func Do(name string, arg any) Out { return macchina.Command[any](name, arg) }

// PublishArg is a publish command's argument: the event's id and data. Data nil is the host's own (a handler's,
// the run's counters).
type PublishArg struct {
	ID   string `json:"id"`
	Data any    `json:"data,omitempty"`
}

// Publish is the command that publishes an event of type typ.
func Publish(typ, id string, data any) Out {
	return Do(PublishPrefix+typ, PublishArg{ID: id, Data: data})
}

// Fail is the fact that fails the run, with why.
func Fail(why string) Out { return macchina.Fact[any](FailFact, why) }

// Wait is the fact that NAKs the event as a wait, not a failure, with why.
func Wait(why string) Out { return macchina.Fact[any](WaitFact, why) }

// Decide records a decision, for the run's notes and the traces.
func Decide(name string, why any) Out { return macchina.Decision[any](name, why) }

// PublishType is the event type of a publish command, if o is one.
func PublishType(o Out) (string, bool) {
	if o.Kind != macchina.KindCommand {
		return "", false
	}
	return strings.CutPrefix(o.Name, PublishPrefix)
}

// Consumer is a consumer's reducer and what its proof needs.
type Consumer[S any] struct {
	// Name is the bus consumer's (several consumers may share one reducer).
	Name string
	// Takes are the event types it takes: DeadType for every consumer's dead events, DeadOf(name) for name's alone
	// (delivered as that type).
	Takes   []string
	Machine macchina.Machine[S, In, Out]
	// Initial are the states a run may start from: what the handler's load can return, abstracted.
	Initial []S
	// Deliveries are the deliveries possible in a state: each type of Takes, with each abstract data.
	Deliveries func(S) []In
	// Answers are the facts a command may come back with in a state, Error aside (always possible). A publish
	// command's answer is Published, and needs no entry.
	Answers func(S, Out) []In
	// Invariants hold in every state of every run.
	Invariants []macchina.Invariant[S]
	// Ends hold at the end of every run: what a run of each kind must have done. Write them from what the consumer
	// is for (the chain, its rules, its comment), not from what its code happens to do: a proof of the code as it is
	// proves its bugs too.
	Ends []macchina.Invariant[Ending[S]]
	// Bugs are the invariants and ends known to fail today, by name, with what is wrong: Check reports each with its
	// shortest counterexample in Report.Bugs instead of failing, and fails when one holds again (the fix removes it).
	Bugs map[string]string
	// Budget bounds a run's steps (default 64).
	Budget int
	// MaxStates bounds the exploration (default 20,000): a run that grows without end fails fast.
	MaxStates int
	// Abstract maps a fact the code answered to the one the proof explores (e.g. a count to "some"); nil: the fact
	// as it is. A consumer's tests can fail when a fact the code answered in them, abstracted, is not one the proof
	// explored (Report.Answers): the proof would not cover what the code does. s is the run's state when the fact
	// comes, for a fact the reducer reads against it (files against a cutoff the delivery set). It must keep apart
	// any two facts the reducer, in that state, treats differently.
	Abstract func(s S, in In) In
}

// Run is a run in progress, as the explorer sees it: the reducer's state, the commands not executed yet, what it
// published and how it ended.
type Run[S any] struct {
	S         S        `json:"s"`
	Type      string   `json:"type,omitempty"` // the delivered event's type; "" before the delivery
	Queue     []Out    `json:"queue,omitempty"`
	Published []string `json:"published,omitempty"`
	Failed    bool     `json:"failed,omitempty"`
	Waited    bool     `json:"waited,omitempty"`  // failed by a wait fact: the delivery isn't counted
	Errored   bool     `json:"errored,omitempty"` // a command the host couldn't execute ended it
	Err       string   `json:"err,omitempty"`     // that command's error
	Fails     []string `json:"fails,omitempty"`   // the fail facts, why
	Ended     bool     `json:"ended,omitempty"`
}

// reported is what the run's error says (Handle's error): the failing command's error, then the fail facts.
func (r Run[S]) reported() []string {
	if r.Errored {
		return append([]string{r.Err}, r.Fails...)
	}
	return r.Fails
}

// Ending is a run as it ended, for Consumer.Ends.
type Ending[S any] struct {
	S         S
	Type      string   // the delivered event's type
	Published []string // the types published, sorted
	Failed    bool     // a fail or wait fact, or an error: the event is NAKed
	Waited    bool     // a wait fact: the NAK counts no delivery
	Errored   bool     // a command the host couldn't execute ended the run
	Reported  []string // what the run's error says (Handle's error), one entry per cause
}

// step feeds in to the reducer and the outputs to the run, as Handle does.
func (c *Consumer[S]) step(r Run[S], in In) (Run[S], []Out) {
	r.Queue = slices.Clone(r.Queue)
	r.Published = slices.Clone(r.Published)
	if in.Name == Deliver {
		r.Type = in.Type
	} else {
		head := r.Queue[0]
		r.Queue = r.Queue[1:]
		if in.Name == Error {
			r.Failed, r.Errored, r.Ended, r.Queue = true, true, true, nil
			r.Err = Error
			if in.Data != nil {
				r.Err = fmt.Sprint(in.Data)
			}
			return r, nil
		}
		if t, ok := PublishType(head); ok && !slices.Contains(r.Published, t) {
			r.Published = append(r.Published, t)
			slices.Sort(r.Published)
		}
	}
	s, out := c.Machine.Step(r.S, in)
	r.S = s
	for _, o := range out {
		switch {
		case o.Kind == macchina.KindCommand:
			r.Queue = append(r.Queue, o)
		case o.Kind == macchina.KindFact && o.Name == FailFact:
			r.Failed = true
			r.Fails = append(slices.Clone(r.Fails), fmt.Sprint(o.Payload))
		case o.Kind == macchina.KindFact && o.Name == WaitFact:
			r.Failed, r.Waited = true, true
			r.Fails = append(slices.Clone(r.Fails), fmt.Sprint(o.Payload))
		}
	}
	r.Ended = len(r.Queue) == 0
	return r, out
}

// events are the ins possible in a run: the deliveries before one, then the answers of the oldest command.
func (c *Consumer[S]) events(r Run[S]) []In {
	switch {
	case r.Ended:
		return nil
	case r.Type == "":
		return c.Deliveries(r.S)
	}
	head := r.Queue[0]
	ins := []In{Fact(Error, nil)}
	if _, ok := PublishType(head); ok {
		return append(ins, Fact(Published, nil))
	}
	if c.Answers != nil {
		ins = append(ins, c.Answers(r.S, head)...)
	}
	return ins
}

// Report is what Check found: the runs explored and the map's edges.
type Report struct {
	States int
	// Edges are, per type taken, the types published by some run; a type taken whose runs publish nothing has an
	// empty list.
	Edges map[string][]string
	// Bugs are the known bugs (Consumer.Bugs) found again, each with its counterexample.
	Bugs []string
	// Answers are the answers the proof explored, by AnswerKey.
	Answers map[string]bool
	// Consumer is the consumer's Name, its runs' in Observe (a lane's reducer is both markets').
	Consumer string
}

// AnswerKey names in, the next in of run r (the delivery, or the answer to its oldest command), abstracted in r's
// state: what Report.Answers and RunRecord.Answers hold.
func (c *Consumer[S]) AnswerKey(r Run[S], in In) string {
	h := head(r)
	switch in.Name {
	case Deliver:
		return Deliver + ":" + in.Type
	case Error:
		return h + " → " + Error
	}
	if c.Abstract != nil {
		in = c.Abstract(r.S, in)
	}
	return h + " → " + string(mustJSON(In{Name: in.Name, Data: in.Data}))
}

// head is the command a run's next in answers ("" before the delivery).
func head[S any](r Run[S]) string {
	if r.Type == "" || len(r.Queue) == 0 {
		return ""
	}
	return r.Queue[0].Name
}

// Check explores every run of c and returns its edges, or every violation found.
func (c *Consumer[S]) Check() (Report, error) {
	if c.Name == "" || c.Machine == nil || len(c.Initial) == 0 || c.Deliveries == nil {
		return Report{}, fmt.Errorf("kvasir: consumer %q: needs a Name, a Machine, Initial and Deliveries", c.Name)
	}
	if slices.Contains(c.Takes, DeadType) && slices.ContainsFunc(c.Takes, func(t string) bool {
		return strings.HasPrefix(t, DeadType+".")
	}) {
		return Report{}, fmt.Errorf("kvasir: consumer %q: takes %s and a consumer's own (%s): the first is all of them",
			c.Name, DeadType, DeadOf("<name>"))
	}
	budget := c.Budget
	if budget == 0 {
		budget = 64
	}
	edges := map[string]map[string]bool{}
	var mu sync.Mutex
	invs := []macchina.Invariant[Run[S]]{{Name: "delivered types are taken", Check: func(r Run[S]) error {
		if r.Type != "" && !slices.Contains(c.Takes, r.Type) {
			return fmt.Errorf("delivered %s, which %s doesn't take", r.Type, c.Name)
		}
		if r.Type != "" {
			mu.Lock()
			if edges[r.Type] == nil {
				edges[r.Type] = map[string]bool{}
			}
			for _, p := range r.Published {
				edges[r.Type][p] = true
			}
			mu.Unlock()
		}
		return nil
	}}}
	for _, inv := range c.Invariants {
		invs = append(invs, macchina.Invariant[Run[S]]{Name: inv.Name, Check: func(r Run[S]) error { return inv.Check(r.S) }})
	}
	for _, end := range c.Ends {
		invs = append(invs, macchina.Invariant[Run[S]]{Name: "end: " + end.Name, Check: func(r Run[S]) error {
			if !r.Ended {
				return nil
			}
			return end.Check(Ending[S]{S: r.S, Type: r.Type, Published: r.Published, Failed: r.Failed,
				Waited: r.Waited, Errored: r.Errored, Reported: r.reported()})
		}})
	}
	initial := make([]Run[S], len(c.Initial))
	for i, s := range c.Initial {
		initial[i] = Run[S]{S: s}
	}
	answers := map[string]bool{}
	rep := macchina.Explore(macchina.Spec[Run[S], In, Out]{
		Machine: macchina.StepFunc[Run[S], In, Out](c.step),
		Initial: initial,
		Events: func(r Run[S]) []In {
			ins := c.events(r)
			mu.Lock()
			for _, in := range ins {
				answers[c.AnswerKey(r, in)] = true
			}
			mu.Unlock()
			return ins
		},
		Terminal:   func(r Run[S]) bool { return r.Ended },
		Invariants: invs,
		EventName:  In.EventName,
	}, macchina.Options{Budget: budget, MaxStates: cmp.Or(c.MaxStates, 20_000), Walks: -1})
	var err error
	found := map[string]bool{}
	var bugs []string
	for _, v := range rep.Violations {
		name, _ := strings.CutPrefix(v.Check, "invariant:")
		name, _ = strings.CutPrefix(name, "end: ")
		if why, ok := c.Bugs[name]; ok {
			found[name] = true
			bugs = append(bugs, fmt.Sprintf("%s: %s: %s\n%s", c.Name, name, why, v))
			continue
		}
		err = errors.Join(err, errors.New(v.String()))
	}
	for name := range c.Bugs {
		if !found[name] {
			err = errors.Join(err, fmt.Errorf("the known bug %q no longer shows: remove it from Bugs", name))
		}
	}
	if !rep.Complete {
		err = errors.Join(err, fmt.Errorf("the runs were not all explored (%d states)", rep.States))
	}
	if err != nil {
		return Report{}, fmt.Errorf("kvasir: %s: %w", c.Name, err)
	}
	out := Report{States: rep.States, Edges: map[string][]string{}, Bugs: bugs, Answers: answers, Consumer: c.Name}
	for _, t := range c.Takes {
		if _, ok := edges[t]; !ok {
			return Report{}, fmt.Errorf("kvasir: %s: no run delivers %s, which it takes", c.Name, t)
		}
		out.Edges[t] = sortedKeys(edges[t])
	}
	return out, nil
}

// Host executes a run's commands.
type Host struct {
	// Publish publishes an event (the handler's c.publish).
	Publish func(ctx context.Context, typ, id string, data any) error
	// Do executes any other command and returns its fact; an error ends the run, failed.
	Do func(ctx context.Context, cmd Out) (In, error)
	// Decided is told each decision, for the run's notes; nil: dropped. The fail facts are Handle's error.
	Decided func(o Out)
}

// Handle drives one run of c: s is the loaded state, in the delivery. It returns the run's error: a command's, as
// the host returned it, or a *Failed of the fail facts (with the command's error that cut the run, if one did).
func Handle[S any](ctx context.Context, c *Consumer[S], s S, in In, h Host) error {
	r := Run[S]{S: s}
	var keys []string
	defer func() { done(c, r, keys) }()
	for next := &in; next != nil; {
		before := r
		keys = append(keys, c.AnswerKey(r, *next))
		var out []Out
		r, out = c.step(r, *next)
		observe(c, before, *next, r, out)
		for _, o := range out {
			if o.Kind == macchina.KindDecision && h.Decided != nil {
				h.Decided(o)
			}
		}
		if r.Ended {
			break
		}
		cmd := r.Queue[0]
		var fact In
		var err error
		if t, ok := PublishType(cmd); ok {
			arg, _ := cmd.Payload.(PublishArg)
			err = h.Publish(ctx, t, arg.ID, arg.Data)
			fact = Fact(Published, nil)
		} else {
			fact, err = h.Do(ctx, cmd)
		}
		if err != nil {
			fin := r
			keys = append(keys, c.AnswerKey(r, Fact(Error, nil)))
			r, _ = c.step(r, Fact(Error, err.Error()))
			observe(c, fin, Fact(Error, err.Error()), r, nil)
			if len(r.Fails) > 0 {
				return &Failed{Why: r.reported(), Err: err}
			}
			return err
		}
		next = &fact
	}
	if why := r.reported(); len(why) > 0 {
		return &Failed{Why: why, Wait: r.Waited}
	}
	return nil
}

// Failed is Handle's error for a run its reducer failed (fail or wait facts): all its commands done, or Err, the
// command's error that ended it, first in Why. Wait: a wait fact came, the host's error is a wait.
type Failed struct {
	Why  []string
	Wait bool
	Err  error
}

func (f *Failed) Error() string { return strings.Join(f.Why, "; ") }

func (f *Failed) Unwrap() error { return f.Err }

// RunRecord is a run Handle drove, for Observe.
type RunRecord struct {
	Consumer  string
	Type      string
	Published []string
	Failed    bool
	// Answers are the run's answers, by AnswerKey: each must be one the proof explored.
	Answers []string
}

var (
	obsMu    sync.Mutex
	observer func(RunRecord)
	impure   []string
)

// Observe has every run Handle drives from now on told to f, and each of its steps stepped again from a copy of
// its state: a reducer that answers differently (it reads a clock, a global, its input changed) is recorded, for
// Impure. nil stops. For tests.
func Observe(f func(RunRecord)) {
	obsMu.Lock()
	defer obsMu.Unlock()
	observer = f
}

// Impure are the steps that stepped again answered differently, since the first Observe.
func Impure() []string {
	obsMu.Lock()
	defer obsMu.Unlock()
	return slices.Clone(impure)
}

func observe[S any](c *Consumer[S], before Run[S], in In, after Run[S], out []Out) {
	obsMu.Lock()
	on := observer != nil
	obsMu.Unlock()
	if !on {
		return
	}
	again := before
	if b, err := json.Marshal(before); err == nil {
		var cp Run[S]
		if json.Unmarshal(b, &cp) == nil && reflect.DeepEqual(cp, before) {
			again = cp
		}
	}
	got, gout := c.step(again, in)
	if !jsonEqual(got, after) || !jsonEqual(gout, out) {
		obsMu.Lock()
		impure = append(impure, fmt.Sprintf("%s: %s in %s: %s then %s", c.Name, in.EventName(), mustJSON(before),
			mustJSON(out), mustJSON(gout)))
		obsMu.Unlock()
	}
}

func done[S any](c *Consumer[S], r Run[S], answers []string) {
	obsMu.Lock()
	f := observer
	obsMu.Unlock()
	if f != nil {
		f(RunRecord{Consumer: c.Name, Type: r.Type, Published: slices.Clone(r.Published), Failed: r.Failed,
			Answers: answers})
	}
}

func jsonEqual(a, b any) bool { return string(mustJSON(a)) == string(mustJSON(b)) }

func mustJSON(v any) []byte {
	b, err := json.Marshal(v)
	if err != nil {
		return []byte(fmt.Sprintf("%#v", v))
	}
	return b
}

func sortedKeys(m map[string]bool) []string {
	out := make([]string, 0, len(m))
	for k := range m {
		out = append(out, k)
	}
	slices.Sort(out)
	return out
}
