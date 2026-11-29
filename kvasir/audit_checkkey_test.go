package kvasir

// Audit (PR #42): checkKey's run detection trusts appendOf bytes ("never coarser than the JSON"). appendOf reflects over
// exported fields and ignores json.Marshaler / encoding.TextMarshaler, so a payload whose JSON comes from a custom
// marshaler over unexported fields (math/big.Int, net/netip.Addr, a decimal type) has the same bytes for every value:
// checkKey then folds distinct events into one run and merges states whose JSON differs. main keyed System.Check by
// json.Marshal, so this is new in the PR.

import (
	"encoding/json"
	"math/big"
	"net/netip"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

func auditQ(data any) queued { return queued{Msg: Msg{Type: "x", ID: "a", Data: data}} }

// Two states with different JSON must get different keys.
func TestAuditCheckKeyCustomMarshalerData(t *testing.T) {
	for name, pair := range map[string][2]any{
		"big.Int":    {big.NewInt(1), big.NewInt(2)},
		"netip.Addr": {netip.MustParseAddr("10.0.0.1"), netip.MustParseAddr("10.0.0.2")},
		"marshaler":  {auditOpaque{1}, auditOpaque{2}},
	} {
		s1 := SysState[rworld]{Queues: map[string][]queued{"m": {auditQ(pair[0]), auditQ(pair[0])}}}
		s2 := SysState[rworld]{Queues: map[string][]queued{"m": {auditQ(pair[0]), auditQ(pair[1])}}}
		j1, _ := json.Marshal(s1)
		j2, _ := json.Marshal(s2)
		if string(j1) == string(j2) {
			t.Fatalf("%s: test setup: same JSON", name)
		}
		if checkKey(s1) == checkKey(s2) {
			t.Errorf("%s: two JSONs, one key %s\n  %s\n  %s", name, checkKey(s1), j1, j2)
		}
	}
}

// auditOpaque is a payload whose JSON is written by a marshaler over an unexported field.
type auditOpaque struct{ v int }

func (o auditOpaque) MarshalJSON() ([]byte, error) { return json.Marshal(o.v) }

type auditWorld struct {
	Seen string `json:"seen"`
	Env  int    `json:"env"`
}

// The merge changes System.Check's verdict: the outside publishes either (1, 1) or (1, 2) as *big.Int data in the same
// world; a member records each delivery. "seen 1,2" is reachable (the second publish, delivered in order), and
// System.Check on main reports it; with checkKey the (1, 2) state is merged into the (1, 1) one and never expanded.
func TestAuditCheckMissesAViolationThroughTheMerge(t *testing.T) {
	type run struct{ data string }
	rec := Member[auditWorld]{
		name:   "rec",
		takes:  []string{"x"},
		start:  func(_ auditWorld, m Msg) any { return run{m.Data.(*big.Int).String()} },
		step:   func(r any, _ In) (any, []Out) { return r, nil },
		queue:  func(any) []Out { return nil },
		ended:  func(any) (bool, bool, bool) { return true, false, false },
		effect: func(auditWorld, any, Out) []Outcome[auditWorld] { return nil },
		end: func(w auditWorld, r any, _ Ended) auditWorld {
			if w.Seen != "" {
				w.Seen += ","
			}
			w.Seen += r.(run).data
			return w
		},
	}
	sys := &System[auditWorld]{
		Name:     "audit",
		Members:  []Member[auditWorld]{rec},
		Initial:  []auditWorld{{}},
		Reliable: true,
		Crashes:  -1,
		Env: func(w auditWorld) []EnvEvent[auditWorld] {
			if w.Env != 0 {
				return nil
			}
			after := auditWorld{Env: 1}
			return []EnvEvent[auditWorld]{
				{Msg: auditQ(big.NewInt(1)).Msg, More: []Msg{auditQ(big.NewInt(1)).Msg}, World: after},
				{Msg: auditQ(big.NewInt(1)).Msg, More: []Msg{auditQ(big.NewInt(2)).Msg}, World: after},
			}
		},
		Invariants: []macchina.Invariant[auditWorld]{{Name: "never 1 then 2", Check: func(w auditWorld) error {
			if strings.HasPrefix(w.Seen, "1,2") {
				return errAudit
			}
			return nil
		}}},
	}
	rep, err := sys.Check()
	t.Logf("states %d, err %v", rep.States, err)
	if err == nil || !strings.Contains(err.Error(), "never 1 then 2") {
		t.Errorf("BUG: System.Check misses the reachable violation \"never 1 then 2\" (states %d, err %v)", rep.States, err)
	}
}

var errAudit = errorString("seen 1 then 2")

type errorString string

func (e errorString) Error() string { return string(e) }
