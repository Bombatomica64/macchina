package kvasir

import (
	"bytes"
	"encoding/json"
)

// checkKey is System.Check's identity of a state, for macchina's explorer, which keeps every state's key: the state's
// JSON, except that each queue is written as its runs of equal events, each event once with how many times it is
// there. The bus drops no duplicate and a queue is canonical (its events sorted, moveIn), so a queue may hold the same
// event hundreds of times (a run that publishes, then waits and is redelivered, publishes again each time): written
// whole, the key grows with every copy, and the states of a long exploration with it.
//
// Two states have the same key exactly when they have the same JSON, the identity System.Check always had: the key is
// written from the JSON of the world, of the runs, of the crashes and faults and of each queued event, which the
// state's JSON determines; and from the key the state's JSON is written again (each run expanded). A run is the
// longest stretch of events with the same JSON: events are first grouped by their bytes (appendOf, never coarser than
// the JSON, a type's own marshaler included: the same bytes are the same JSON), then two groups next to each other with the same JSON are one run (the
// bytes may be finer, an interface's dynamic type: 1 as an int and as a float64).
func checkKey[W any](s SysState[W]) string {
	k := keyForm[W]{World: s.World, Running: s.Running, Crashes: s.Crashes, Faults: s.Faults, Lost: s.Lost, Sent: s.Sent}
	if s.Queues != nil {
		k.Queues = make(map[string][]keyRun, len(s.Queues))
		var qb queueBytes
		for name, q := range s.Queues {
			var runs []keyRun
			if q != nil { // null apart from [], as the JSON writes them
				runs = []keyRun{}
			}
			for i := range q {
				if i > 0 && qb.compare(q, i) == 0 {
					runs[len(runs)-1].N++
					continue
				}
				js, err := json.Marshal(q[i])
				if err != nil {
					return "" // json.Marshal of the state fails too, and System.Check took its key as ""
				}
				if len(runs) > 0 && bytes.Equal(runs[len(runs)-1].Event, js) {
					runs[len(runs)-1].N++
					continue
				}
				runs = append(runs, keyRun{Event: js, N: 1})
			}
			k.Queues[name] = runs
		}
	}
	b, _ := json.Marshal(k) // "" where json.Marshal of the state fails, as before
	return string(b)
}

// keyForm is SysState with each queue as its runs (checkKey): the same fields, written the same way.
type keyForm[W any] struct {
	World   W                   `json:"world"`
	Queues  map[string][]keyRun `json:"queues,omitempty"`
	Running map[string]*running `json:"running,omitempty"`
	Crashes int                 `json:"crashes,omitempty"`
	Faults  int                 `json:"faults,omitempty"`
	Lost    int                 `json:"lost,omitempty"`
	Sent    []string            `json:"sent,omitempty"`
}

// keyRun is a run of a queue's events with the same JSON: that JSON, and how many.
type keyRun struct {
	Event json.RawMessage `json:"e"`
	N     int             `json:"n"`
}
