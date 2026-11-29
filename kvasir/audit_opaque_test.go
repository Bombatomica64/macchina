package kvasir

import (
	"math/big"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// Audit (PR #42/#44/#46): values whose content the state encoder (fingerprint.go) cannot see. The encoder writes a
// struct's exported fields only and ignores MarshalJSON, so a *big.Int (all its fields unexported) is written as
// nothing: big.NewInt(1) and big.NewInt(2) have the same bytes, while their JSON ("1", "2") differs. The same holds
// for big.Rat, decimal types, netip.Addr, and any struct whose content is unexported.
//
// pack (packed.go) and checkKey (checkkey.go) merge runs of queued events by those bytes, and pack hands back the
// run's first event for every one: a queue [1, 2] comes back as [1, 1]. These systems show the effect on CheckWhole,
// System.Check and BuildArena. On origin/main (System.Check, CheckWhole) and origin/splp/integration (BuildArena) they
// pass: the explorers expand the state actually reached.

// auditW is the audit world: what the member's runs added up, and how many ran.
type auditW struct {
	Env int
	Sum int
	N   int
}

// secret is an event payload whose content is unexported (JSON and the encoder both skip it).
type secret struct{ v int }

func opaqueValue(d any) int {
	switch x := d.(type) {
	case *big.Int:
		return int(x.Int64())
	case secret:
		return x.v
	}
	panic("audit: unexpected data")
}

// opaqueSys: from the initial world, each env event publishes its pair of events in one step (Msg and More); the
// member m takes them, one run each, adding its value to Sum. Settled: "sum is not 3" fails when 1 and 2 both ran.
func opaqueSys(pairs ...[2]any) *System[auditW] {
	sys := &System[auditW]{Name: "audit opaque"}
	sys.Initial = []auditW{{Env: 1}}
	sys.Env = func(w auditW) []EnvEvent[auditW] {
		if w.Env == 0 {
			return nil
		}
		var evs []EnvEvent[auditW]
		for _, p := range pairs {
			n := w
			n.Env = 0
			evs = append(evs, EnvEvent[auditW]{Msg: Msg{Type: "t", ID: "x", Data: p[0]}, World: n,
				More: []Msg{{Type: "t", ID: "x", Data: p[1]}}})
		}
		return evs
	}
	sys.Members = []Member[auditW]{{
		name:  "m",
		takes: []string{"t"},
		start: func(w auditW, m Msg) any { return opaqueValue(m.Data) },
		step:  func(run any, in In) (any, []Out) { return run, nil },
		queue: func(run any) []Out { return nil },
		ended: func(run any) (bool, bool, bool) { return true, false, false },
		end: func(w auditW, run any, e Ended) auditW {
			w.Sum += run.(int)
			w.N++
			return w
		},
	}}
	sys.Settled = []macchina.Invariant[auditW]{{Name: "sum is not 3", Check: func(w auditW) error {
		if w.Sum == 3 {
			return errString("1 and 2 both ran")
		}
		return nil
	}}}
	sys.Crashes = -1
	sys.Reliable = true
	return sys
}

type errString string

func (e errString) Error() string { return string(e) }

// CheckWhole: one path publishes 1 and 2; delivering both reaches Sum 3, a settled violation.
func TestAudit3CheckWholeOpaqueBigInt(t *testing.T) {
	rep, err := CheckWhole(Whole{Workers: 1}, opaqueSys([2]any{big.NewInt(1), big.NewInt(2)}))
	if !strings.Contains(strings.Join(rep.Broken, ","), "sum is not 3") {
		t.Errorf("CheckWhole missed the violation (1 then 2 delivered): broken %v, states %d, err %v", rep.Broken, rep.States, err)
	}
}

// The same with a payload whose content is an unexported field (JSON can't see it either).
func TestAudit3CheckWholeOpaqueUnexported(t *testing.T) {
	rep, err := CheckWhole(Whole{Workers: 1}, opaqueSys([2]any{secret{1}, secret{2}}))
	if !strings.Contains(strings.Join(rep.Broken, ","), "sum is not 3") {
		t.Errorf("CheckWhole missed the violation (1 then 2 delivered): broken %v, states %d, err %v", rep.Broken, rep.States, err)
	}
}

// System.Check keys states by their JSON on main: the queue [1, 1] (env 0) and [1, 2] (env 1) are two states, and
// delivering 1 and 2 breaks "sum is not 3". checkKey merges their runs by the encoder's bytes: one key.
func TestAudit3SystemCheckOpaqueBigInt(t *testing.T) {
	sys := opaqueSys([2]any{big.NewInt(1), big.NewInt(1)}, [2]any{big.NewInt(1), big.NewInt(2)})
	rep, err := sys.Check()
	if err == nil || !strings.Contains(err.Error(), "sum is not 3") {
		t.Errorf("System.Check missed the violation: %d states, err %v", rep.States, err)
	}
	t.Logf("System.Check: %d states", rep.States)
}

// Context, not a regression of these PRs: on main already, CheckWhole's fingerprint (and the arena's byte key on
// splp/integration) take [1, 1] (env 0) and [1, 2] (env 1) for one state, the first reached. Logged, not asserted.
func TestAudit3FingerprintOpaqueBaseline(t *testing.T) {
	rep, err := CheckWhole(Whole{Workers: 1}, opaqueSys([2]any{big.NewInt(1), big.NewInt(1)}, [2]any{big.NewInt(1), big.NewInt(2)}))
	t.Logf("CheckWhole, both pairs: broken %v, states %d, err %v (System.Check on main finds \"sum is not 3\")", rep.Broken, rep.States, err)
}
