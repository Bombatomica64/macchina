package kvasir

import (
	"bytes"
	"fmt"
	"slices"
	"strings"
)

// orderedMax bounds the runs and events of one step whose orders are tried (2^n worlds).
const orderedMax = 10

// orders is EveryOrder's check of a step of the outside's, or a crash's (ev: the crash alone): the runs it cuts short
// and the events it carries, done from ev's world in every order, leave one world, and a stage's audiences are told
// the same. The queues are no part of it: a queue has no order (canonical).
func (sys *System[W]) orders(s *SysState[W], ev *EnvEvent[W]) {
	type act struct {
		name string
		do   func(*SysState[W])
	}
	var acts []act
	if ev.Crash {
		for _, mb := range sys.Members {
			r := s.Running[mb.name]
			if r == nil || mb.end == nil && r.Msg.Fails+1 < sys.maxDeliver() { // it leaves the world as it is, and publishes nothing
				continue
			}
			acts = append(acts, act{"the crash of " + mb.name, func(one *SysState[W]) {
				one.Running = map[string]*running{mb.name: r}
				sys.finish(one, mb.name, Ended{Failed: true, Crashed: true})
			}})
		}
	}
	msgs := ev.More
	if ev.Msg.Type != "" {
		msgs = append([]Msg{ev.Msg}, msgs...)
	}
	for _, m := range msgs {
		acts = append(acts, act{m.Type + " " + m.ID, func(one *SysState[W]) { sys.publish(one, m) }})
	}
	if len(acts) < 2 {
		return
	}
	if len(acts) > orderedMax {
		panic(fmt.Sprintf("kvasir: %s: %d runs and events in one step, more than EveryOrder tries (%d)", sys.Name, len(acts),
			orderedMax))
	}
	// after[set]: what the acts of set leave, done in every order, each once
	type left struct {
		w    W
		told []string // what the audiences were told, whatever the order
		how  []string
	}
	after := make([]map[string]left, 1<<len(acts))
	after[0] = map[string]left{"": {w: ev.World}}
	for set := 1; set < len(after); set++ {
		after[set] = map[string]left{}
		for i, a := range acts {
			if set&(1<<i) == 0 {
				continue
			}
			for _, from := range after[set&^(1<<i)] {
				var out []sent[W]
				one := SysState[W]{World: from.w, Queues: map[string][]queued{}, sent: &out}
				a.do(&one)
				to := left{w: one.World, told: slices.Clone(from.told), how: append(slices.Clone(from.how), a.name)}
				if sys.told != nil {
					for _, p := range out {
						to.told = append(to.told, string(sys.told(p.before, p.msg)))
					}
					slices.Sort(to.told)
				}
				key := appendState(nil, to.w)
				for _, t := range to.told {
					key = append(append(key, 0), t...)
				}
				if _, ok := after[set][string(key)]; !ok {
					after[set][string(key)] = to
				}
			}
		}
	}
	all := after[len(after)-1]
	if len(all) == 1 {
		return
	}
	var keys []string
	for k := range all {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	a, b := keys[0], keys[1]
	k := 0
	for k < min(len(a), len(b)) && a[k] == b[k] {
		k++
	}
	cut := func(s string) string { return s[max(0, k-60):min(len(s), k+60)] }
	panic(fmt.Sprintf("kvasir: %s: one step's events leave %d different worlds by their order: [%s] %q, [%s] %q", sys.Name,
		len(all), strings.Join(all[a].how, ", "), cut(a), strings.Join(all[b].how, ", "), cut(b)))
}

// tellings is what the stage's audiences are told of m, published in before: what a label has of it.
func (st *stage[W]) tellings(before W, m Msg) []byte {
	var b bytes.Buffer
	for i, a := range st.audiences() {
		if a.Shows == nil {
			continue
		}
		if t, ok := a.Shows(before, m); ok {
			fmt.Fprintf(&b, "%d:%s;", i, appendOf(nil, &t))
		}
	}
	return b.Bytes()
}
