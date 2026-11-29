package kvasir

import (
	"encoding/json"
	"testing"
)

// Audit (PR #42): every field JSON writes is in checkKey: states that differ in one field each have distinct keys, and
// states with equal JSON have equal keys.
func TestAuditCheckKeySeparatesEveryField(t *testing.T) {
	ev := func(id string, fails int) queued { return queued{Msg: Msg{Type: "t", ID: id}, Fails: fails} }
	base := func() SysState[rworld] {
		return SysState[rworld]{Queues: map[string][]queued{"m": {ev("a", 0), ev("a", 0)}}}
	}
	variants := map[string]func(*SysState[rworld]){
		"base":          func(*SysState[rworld]) {},
		"world":         func(s *SysState[rworld]) { s.World.V[2] = 1 },
		"crashes":       func(s *SysState[rworld]) { s.Crashes = 1 },
		"faults":        func(s *SysState[rworld]) { s.Faults = 1 },
		"running":       func(s *SysState[rworld]) { s.Running = map[string]*running{"m": {Msg: ev("a", 0), Run: 1}} },
		"running run":   func(s *SysState[rworld]) { s.Running = map[string]*running{"m": {Msg: ev("a", 0), Run: 2}} },
		"three copies":  func(s *SysState[rworld]) { s.Queues["m"] = append(s.Queues["m"], ev("a", 0)) },
		"one copy":      func(s *SysState[rworld]) { s.Queues["m"] = s.Queues["m"][:1] },
		"fails":         func(s *SysState[rworld]) { s.Queues["m"][1].Fails = 1 },
		"other id":      func(s *SysState[rworld]) { s.Queues["m"][1].Msg.ID = "c" },
		"order":         func(s *SysState[rworld]) { s.Queues["m"] = []queued{ev("b", 0), ev("a", 0)} },
		"order2":        func(s *SysState[rworld]) { s.Queues["m"] = []queued{ev("a", 0), ev("b", 0)} },
		"empty queue":   func(s *SysState[rworld]) { s.Queues["m"] = []queued{} },
		"nil queue":     func(s *SysState[rworld]) { s.Queues["m"] = nil },
		"second queue":  func(s *SysState[rworld]) { s.Queues["n"] = []queued{ev("a", 0)} },
		"queue renamed": func(s *SysState[rworld]) { s.Queues = map[string][]queued{"n": s.Queues["m"]} },
		"no queues":     func(s *SysState[rworld]) { s.Queues = nil },
	}
	byKey := map[string]string{}
	for name, f := range variants {
		s := base()
		f(&s)
		js, _ := json.Marshal(s)
		k := checkKey(s)
		if other, ok := byKey[k]; ok {
			t.Errorf("%s and %s: one key %s (JSON %s)", name, other, k, js)
		}
		byKey[k] = name
	}
	// equal JSON, equal key: a nil Queues map and an empty one, both omitted
	if checkKey(SysState[rworld]{}) != checkKey(SysState[rworld]{Queues: map[string][]queued{}}) {
		t.Errorf("nil and empty Queues: two keys for one JSON")
	}
}
