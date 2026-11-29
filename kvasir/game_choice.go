package kvasir

import (
	"encoding/json"
	"fmt"
	"slices"
	"strings"

	"github.com/Bombatomica64/macchina"
)

// Controllability: which decisions the production system really makes (games-kvasir.md).
//
// A reducer is deterministic: from its state and its input it computes its outputs, so it exposes no choice of its
// own. Everything else a System explores is the environment's: which queued event is delivered next, how each command
// comes out (Effect's outcomes, failures included), a crash, the outside's events (Env). A game needs the controller's
// choices to be said, and said apart from all of those, so a model declares each one as a choice point: a command
// Choose(point, obs, alts...) that its reducer asks where the code consults a policy (retry or compensate, which
// worker, which recovery). Its answer is the fact named by the chosen alternative and nothing else: no world change, no
// failure. In production the host answers it from a Policy (the strategy a game synthesised, or one written by hand),
// looked up by what the reducer put in obs: obs is the whole of what the decision may depend on, the controller's
// observation. A policy that depends on anything else (another consumer's queue, the world beyond what the load read)
// is not one production can run.
//
// For every existing checker a choice is a command like any other, its alternatives its outcomes: CheckWhole,
// System.Check and the second checker explore every alternative, as they explore every outcome, so they answer for
// every policy at once (the controller demonic). Nothing in them changes.

// ChoosePrefix starts a choice point's command name: "choose:" + the point.
const ChoosePrefix = "choose:"

// ChoiceArg is a choice point's argument: the controller's observation and the alternatives, in order.
type ChoiceArg struct {
	Obs  any      `json:"obs,omitempty"`
	Alts []string `json:"alts"`
}

// Choose is the command that asks the controller to choose among alts at point, having seen obs (the decision may
// depend on obs and on nothing else). alts must be distinct and not empty; none may be Error, FailFact or WaitFact
// (a failure is the environment's, never a choice).
func Choose(point string, obs any, alts ...string) Out {
	return Do(ChoosePrefix+point, ChoiceArg{Obs: obs, Alts: slices.Clone(alts)})
}

// ChoicePoint is o's point and argument when o is a choice point.
func ChoicePoint(o Out) (string, ChoiceArg, bool) {
	if o.Kind != macchina.KindCommand {
		return "", ChoiceArg{}, false
	}
	p, ok := strings.CutPrefix(o.Name, ChoosePrefix)
	if !ok {
		return "", ChoiceArg{}, false
	}
	arg, _ := o.Payload.(ChoiceArg)
	return p, arg, true
}

// validChoice says what is wrong with a choice point's alternatives ("" when nothing).
func validChoice(point string, arg ChoiceArg) string {
	if len(arg.Alts) == 0 {
		return fmt.Sprintf("choice point %q has no alternative", point)
	}
	for i, a := range arg.Alts {
		if a == Error || a == FailFact || a == WaitFact || a == Published || a == Deliver || a == "" {
			return fmt.Sprintf("choice point %q: alternative %q is not a choice (a failure or the bus's own fact is the environment's)", point, a)
		}
		if slices.Contains(arg.Alts[:i], a) {
			return fmt.Sprintf("choice point %q: alternative %q twice", point, a)
		}
	}
	return ""
}

// ChoiceOutcomes are a choice point's outcomes for a member's Effect: one fact per alternative, in order, the world
// unchanged. nil when o is not a choice point. An Effect starts with
//
//	if outs := kvasir.ChoiceOutcomes(w, o); outs != nil { return outs }
func ChoiceOutcomes[W any](w W, o Out) []Outcome[W] {
	_, arg, ok := ChoicePoint(o)
	if !ok {
		return nil
	}
	outs := make([]Outcome[W], len(arg.Alts))
	for i, a := range arg.Alts {
		outs[i] = Outcome[W]{Fact: Fact(a, nil), World: w}
	}
	return outs
}

// ChoiceAnswers are a choice point's answers for a Consumer's Answers (layer 1): its alternatives. nil when o is not
// a choice point.
func ChoiceAnswers(o Out) []In {
	_, arg, ok := ChoicePoint(o)
	if !ok {
		return nil
	}
	ins := make([]In, len(arg.Alts))
	for i, a := range arg.Alts {
		ins[i] = Fact(a, nil)
	}
	return ins
}

// PolicyKey is what a decision may depend on: the consumer (its queue: the pods of one consumer run one policy), the
// choice point, and the observation (its JSON).
type PolicyKey struct {
	Consumer string `json:"consumer"`
	Point    string `json:"point"`
	Obs      string `json:"obs"`
}

func (k PolicyKey) String() string { return k.Consumer + "/" + k.Point + "@" + k.Obs }

// Policy is a controller: the alternative chosen for each key. It is what a host is configured with.
type Policy map[PolicyKey]string

// policyKey is the key of a choice point asked by consumer.
func policyKey(consumer, point string, arg ChoiceArg) PolicyKey {
	b, err := json.Marshal(arg.Obs)
	if err != nil {
		panic(fmt.Sprintf("kvasir: choice point %q: observation not JSON: %v", point, err))
	}
	return PolicyKey{Consumer: consumer, Point: point, Obs: string(b)}
}

// Answer is the fact a host answers the choice point o with, asked by consumer: the policy's alternative. An error
// when o is not a choice point, the policy has no entry for it, or its entry is not one of o's alternatives (a
// policy synthesised for another model).
func (p Policy) Answer(consumer string, o Out) (In, error) {
	point, arg, ok := ChoicePoint(o)
	if !ok {
		return In{}, fmt.Errorf("kvasir: %s is not a choice point", o.Name)
	}
	k := policyKey(consumer, point, arg)
	alt, ok := p[k]
	if !ok {
		return In{}, fmt.Errorf("kvasir: the policy has no choice for %s", k)
	}
	if !slices.Contains(arg.Alts, alt) {
		return In{}, fmt.Errorf("kvasir: the policy's choice %q for %s is not one of %q", alt, k, arg.Alts)
	}
	return Fact(alt, nil), nil
}

// MarshalJSON writes the policy as a list sorted by key, for a configuration file.
func (p Policy) MarshalJSON() ([]byte, error) {
	type entry struct {
		PolicyKey
		Choose string `json:"choose"`
	}
	keys := make([]PolicyKey, 0, len(p))
	for k := range p {
		keys = append(keys, k)
	}
	slices.SortFunc(keys, func(a, b PolicyKey) int { return strings.Compare(a.String(), b.String()) })
	out := make([]entry, len(keys))
	for i, k := range keys {
		out[i] = entry{k, p[k]}
	}
	return json.Marshal(out)
}

// UnmarshalJSON reads what MarshalJSON writes.
func (p *Policy) UnmarshalJSON(b []byte) error {
	var in []struct {
		PolicyKey
		Choose string `json:"choose"`
	}
	if err := json.Unmarshal(b, &in); err != nil {
		return err
	}
	*p = Policy{}
	for _, e := range in {
		(*p)[e.PolicyKey] = e.Choose
	}
	return nil
}
