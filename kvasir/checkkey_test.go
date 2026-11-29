package kvasir

import (
	"encoding/json"
	"strings"
	"testing"
)

// checkKey is the JSON's identity: on the states of the random systems' explorations and on states made to tell the
// two apart (an event with data 1 as an int and as a float64, whose bytes differ and JSON doesn't; a nil and an empty
// queue; runs out of order), the JSON determines the key and the key the JSON.
func TestCheckKeyIsTheJSONIdentity(t *testing.T) {
	keyOf, jsonOf := map[string]string{}, map[string]string{}
	add := func(s SysState[rworld]) {
		b, err := json.Marshal(s)
		if err != nil {
			t.Fatal(err)
		}
		js, k := string(b), checkKey(s)
		if prev, ok := keyOf[js]; ok && prev != k {
			t.Fatalf("one JSON, two keys:\n%s\n%s\n%s", js, prev, k)
		}
		if prev, ok := jsonOf[k]; ok && prev != js {
			t.Fatalf("one key, two JSONs:\n%s\n%s\n%s", k, prev, js)
		}
		keyOf[js], jsonOf[k] = k, js
	}
	for seed := range seeds {
		for _, live := range []bool{false, true} {
			sys := rsystem(seed)
			sys.live = live
			var frontier []SysState[rworld]
			seen := map[string]bool{}
			push := func(s SysState[rworld]) {
				if b, _ := json.Marshal(s); !seen[string(b)] {
					seen[string(b)] = true
					frontier = append(frontier, s)
				}
			}
			for _, w := range sys.Initial {
				push(SysState[rworld]{World: w})
			}
			for n := 0; n < len(frontier) && n < 500; n++ { // breadth-first, each state once
				s := frontier[n]
				add(s)
				for _, e := range sys.events(s) {
					push(sys.move(s, e))
				}
			}
		}
	}
	m := func(data any, fails int) queued {
		return queued{Msg: Msg{Type: "t1", ID: "x", Data: data}, Fails: fails}
	}
	for _, q := range [][]queued{
		{m(1, 0), m(1.0, 0)}, {m(1.0, 0), m(1, 0)}, {m(1, 0), m(1, 0)}, {m(1, 0)}, {m(1, 0), m(1.0, 0), m(1, 0)},
		{m(1, 0), m(2, 0), m(1, 0)}, {m(1, 0), m(1, 0), m(2, 0)}, {m(2, 0), m(1, 0), m(1, 0)}, {m(1, 0), m(1, 1)},
		{m(map[string]any{"a": 1}, 0), m(map[string]any{"a": 1.0}, 0)}, {m(map[string]any{"a": 1}, 0)}, {m(nil, 0)},
		{}, nil,
	} {
		add(SysState[rworld]{Queues: map[string][]queued{"m0": q}})
		add(SysState[rworld]{Queues: map[string][]queued{"m0": q, "m1": {m(1, 0)}}})
	}
	add(SysState[rworld]{Queues: map[string][]queued{}})
	add(SysState[rworld]{})
	if len(keyOf) < 50*int(seeds) { // fewer seeds with the race detector

		t.Fatalf("only %d states compared", len(keyOf))
	}
}

// The key of a queue holding one event a thousand times is about the event's size, not a thousand times it.
func TestCheckKeyWritesARunOnce(t *testing.T) {
	q := make([]queued, 1000)
	for i := range q {
		q[i] = queued{Msg: Msg{Type: "t3", ID: "m1:0"}}
	}
	s := SysState[rworld]{Queues: map[string][]queued{"m0": q}}
	b, _ := json.Marshal(s)
	k := checkKey(s)
	if len(k) > 200 || !strings.Contains(k, `"n":1000`) {
		t.Errorf("key of %d bytes (the JSON is %d): %s", len(k), len(b), k)
	}
}
