package kvasir

// Audit (splp/audit-games): "without choice points the game is the existing checks", on hand-built systems with
// crashes, redelivery and dead letters, interruptions, faults bounded or not, an idle crash (owner-only queues: the
// shared-queue difference is audit_bus_test.go's).

import (
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

type gw struct {
	Sent  bool `json:"sent,omitempty"`
	Done  bool `json:"done,omitempty"`
	Count int  `json:"count,omitempty"`
}

// caller: w takes job and calls; the call's outcomes are given. A failed run fails (redelivered up to MaxDeliver,
// then dead). With redeadJob, d takes the dead event and publishes the job again (a loop through failures).
func caller(outs func(gw) []Outcome[gw], redeadJob bool, tweak func(*System[gw])) *System[gw] {
	w := Join(consumerOf("w", []string{"job"}, func(_ nothing, in In) []Out {
		switch in.Name {
		case Deliver:
			return []Out{Do("call", nil)}
		case Error:
			return []Out{Fail("call failed")}
		}
		return nil
	}, "ok"), func(_ gw, m Msg) (nothing, In) { return nothing{}, Delivery(m.Type, nil) },
		func(w gw, _ nothing, o Out) []Outcome[gw] { return outs(w) })
	members := []Member[gw]{w}
	if redeadJob {
		members = append(members, Join(consumerOf("d", []string{DeadOf("w")}, func(_ nothing, in In) []Out {
			if in.Name == Deliver {
				return []Out{Publish("job", "job:again", nil)}
			}
			return nil
		}), func(_ gw, m Msg) (nothing, In) { return nothing{}, Delivery(DeadOf("w"), nil) },
			func(gw, nothing, Out) []Outcome[gw] { return nil }))
	}
	sys := &System[gw]{
		Name: "caller", Members: members, Initial: []gw{{}},
		Env: func(w gw) []EnvEvent[gw] {
			if w.Sent {
				return nil
			}
			n := w
			n.Sent = true
			return []EnvEvent[gw]{{Msg: Msg{Type: "job", ID: "job:1"}, World: n}}
		},
	}
	if tweak != nil {
		tweak(sys)
	}
	return sys
}

func TestAuditNoChoicesAgreeOnHandBuiltSystems(t *testing.T) {
	ok := func(w gw) Outcome[gw] { n := w; n.Done = true; return Outcome[gw]{Fact: Fact("ok", nil), World: n} }
	errOut := func(w gw) Outcome[gw] { return Outcome[gw]{Fact: Fact(Error, nil), World: w} }
	interrupted := func(w gw) Outcome[gw] { return Outcome[gw]{Fact: Fact(Error, Interrupted), World: w} }
	cases := []struct {
		name string
		sys  *System[gw]
	}{
		{"ok or error", caller(func(w gw) []Outcome[gw] { return []Outcome[gw]{ok(w), errOut(w)} }, false, nil)},
		{"dead letter republished", caller(func(w gw) []Outcome[gw] { return []Outcome[gw]{ok(w), errOut(w)} }, true, nil)},
		{"dead letter republished, 3 faults", caller(func(w gw) []Outcome[gw] { return []Outcome[gw]{ok(w), errOut(w)} }, true,
			func(s *System[gw]) { s.Faults, s.MaxDeliver = 3, 3 })},
		{"interrupted", caller(func(w gw) []Outcome[gw] { return []Outcome[gw]{ok(w), interrupted(w)} }, false, nil)},
		{"only interrupted", caller(func(w gw) []Outcome[gw] { return []Outcome[gw]{interrupted(w)} }, false, nil)},
		{"bounded faults, two crashes", caller(func(w gw) []Outcome[gw] { return []Outcome[gw]{ok(w), errOut(w)} }, true,
			func(s *System[gw]) { s.BoundFaults, s.Crashes = true, 2 })},
		{"idle crash, reliable", caller(func(w gw) []Outcome[gw] { return []Outcome[gw]{ok(w), errOut(w)} }, true,
			func(s *System[gw]) { s.IdleCrash, s.Reliable = true, true })},
		{"lock and one waiter", nil},
		{"y waits for x", nil},
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			var whole WholeReport
			var cerr error
			var strong, bus bool
			switch c.name {
			case "lock and one waiter":
				whole, strong, bus, cerr = agree(t, sharedWaiter(false))
			case "y waits for x":
				whole, strong, bus, cerr = agree(t, starver())
			default:
				whole, strong, bus, cerr = agree(t, c.sys)
			}
			rest := !slices_contains(whole.Broken, "comes to rest")
			livelock := cerr != nil && strings.Contains(cerr.Error(), macchina.CheckLivelock+":")
			if cerr != nil && strings.Contains(cerr.Error(), "not all explored") {
				t.Fatalf("System.Check incomplete: %v", cerr)
			}
			if strong != rest {
				t.Errorf("strong-fair game %v, CheckWhole comes to rest %v", strong, rest)
			}
			if bus == livelock {
				t.Errorf("bus-fair game %v, System.Check livelock %v (%v)", bus, livelock, cerr)
			}
			t.Logf("rest %v, livelock %v", rest, livelock)
		})
	}
}

func slices_contains(xs []string, x string) bool {
	for _, y := range xs {
		if y == x {
			return true
		}
	}
	return false
}

// agree runs CheckWhole, System.Check and the two games (no Safe) on sys.
func agree[W any](t *testing.T, sys *System[W]) (WholeReport, bool, bool, error) {
	t.Helper()
	rep, _ := CheckWhole(Whole{Workers: 1}, sys)
	_, cerr := sys.Check()
	sf, err := Settle(Game[W]{Sys: sys}, SettleQuestion{Fair: StrongFair})
	if err != nil {
		t.Fatal(err)
	}
	bf, err := Settle(Game[W]{Sys: sys}, SettleQuestion{Fair: BusFair})
	if err != nil {
		t.Fatal(err)
	}
	if !bf.Wins && (bf.Counter == nil || bf.Counter.LoopFrom < 0) {
		t.Fatalf("bus-fair loss without a loop")
	}
	return rep, sf.Wins, bf.Wins, cerr
}

// CONFIRMED, pre-existing in System.Check (inherited by BusFair): a failure the command can't avoid (its only
// outcome is an error: "forced, not the outside's", eventsIn lets it past Faults) is still counted in SysState.Faults
// by move. A poison job that always fails, sent to dead and republished by a dead-letter consumer, is a livelock (no
// outside failure is needed for it, the System Reliable: CheckWhole and the strong-fair game see that rest can't be reached), but in the
// liveness exploration every round adds one to Faults, so the states never repeat: System.Check reports "not all
// explored" instead of the livelock, and BuildArena(live) passes MaxStates, so the bus-fair game has no answer.
func TestAuditForcedFailureLoopNeverCompletes(t *testing.T) {
	poison := func(max int) *System[gw] {
		return caller(func(w gw) []Outcome[gw] { return []Outcome[gw]{{Fact: Fact(Error, nil), World: w}} }, true,
			func(s *System[gw]) { s.MaxStates, s.Reliable = max, true })
	}
	rep, _ := CheckWhole(Whole{Workers: 1}, poison(0))
	if !slices_contains(rep.Broken, "comes to rest") {
		t.Fatalf("CheckWhole: %v", rep.Broken)
	}
	sf, err := Settle(Game[gw]{Sys: poison(0)}, SettleQuestion{Fair: StrongFair})
	if err != nil || sf.Wins {
		t.Fatalf("strong-fair: %v", err)
	}
	// fixed by #39 (a failure the command can't avoid is not counted in Faults): the livelock is reported
	_, cerr := poison(3000).Check()
	if cerr == nil || !strings.Contains(cerr.Error(), macchina.CheckLivelock) {
		t.Fatalf("System.Check: %v", cerr)
	}
	t.Logf("System.Check: %v", cerr)
	// and the bus-fair game, which counts faults as System.Check does, now has an answer: lost (the livelock)
	bf, err := Settle(Game[gw]{Sys: poison(0), MaxStates: 3000}, SettleQuestion{Fair: BusFair})
	if err != nil || bf.Wins {
		t.Fatalf("bus-fair: wins %v, %v", bf.Wins, err)
	}
	a, err := BuildArena(Game[gw]{Sys: poison(0), MaxStates: 3000}, true)
	_ = a
	t.Logf("bus-fair game: %v", err)
}
