package kvasir

import (
	"testing"

	"github.com/Bombatomica64/macchina"
)

// The two deliveries commute, so each member can still be waiting for
// its answer while the other one starts. Sending the first answer changes
// the world and therefore the possible results of the other command.
func TestLocalQueriesAcrossRuns(t *testing.T) {
	type world struct {
		Sent int
		Done int
	}
	var envCalls, effectCalls int
	sys := System[world]{Initial: []world{{}}, Crashes: -1, Reliable: true}
	sys.Env = func(w world) []EnvEvent[world] {
		envCalls++
		if w.Sent != 0 {
			return nil
		}
		w.Sent = 1
		return []EnvEvent[world]{{World: w, Msg: Msg{Type: "work"}}}
	}
	for _, name := range []string{"a", "b"} {
		c := &Consumer[int]{Name: name, Takes: []string{"work"}, Initial: []int{0},
			Machine: macchina.StepFunc[int, In, Out](func(s int, in In) (int, []Out) {
				if in.Name == Deliver {
					return s, []Out{Do("finish", nil)}
				}
				return s, nil
			})}
		sys.Members = append(sys.Members, Join(c, func(w world, m Msg) (int, In) { return 0, Delivery(m.Type, nil) },
			func(w world, _ int, _ Out) []Outcome[world] {
				effectCalls++
				w.Done++
				return []Outcome[world]{{World: w, Fact: Fact("done", nil)}}
			}))
	}
	rep, err := CheckWhole(Whole{Workers: 1}, &sys)
	if err != nil || !rep.Complete || rep.States != 10 || rep.Edges != 13 {
		t.Fatalf("%+v %v", rep, err)
	}
	if rep.EnvReused == 0 || rep.AnswersReused != rep.EffectsReused || envCalls+rep.EnvReused != 10 || effectCalls+rep.EffectsReused != 6 {
		t.Fatalf("env calls %d, effect calls %d, report %+v", envCalls, effectCalls, rep)
	}
}

// Equal encodings select the same slot. A hidden difference must miss.
// Also try a panic while replacing a slot: it must not install a result.
func TestLocalQueriesCollision(t *testing.T) {
	type world struct {
		Hidden int `json:"-"`
	}
	sys := System[world]{Env: func(w world) []EnvEvent[world] {
		if w.Hidden < 0 {
			panic("invalid")
		}
		return []EnvEvent[world]{{World: w}}
	}}
	var q localQueries[world]
	enc := &deltaEncoder[world]{e: newSysEncoder[world]()}
	var x expansion[world]
	for _, n := range []int{1, 2, -1, -1, 2, 1} {
		s := SysState[world]{World: world{n}}
		enc.begin(&s)
		_, env, err := expandState(&sys, &s, &x, &q, enc)
		if (err != nil) != (n < 0) || err == nil && (len(env) != 1 || env[0].World.Hidden != n) {
			t.Fatalf("world %d: %v %v", n, env, err)
		}
	}
}

// A fault that is disabled at the first visit must still be offered
// when another path reaches the same local configuration with budget.
// Distinct answers and a replacement run must not alias each other.
func TestLocalQueriesBudgetAndAnswers(t *testing.T) {
	calls := 0
	c := &Consumer[int]{Name: "worker", Machine: macchina.StepFunc[int, In, Out](func(s int, in In) (int, []Out) {
		calls++
		return s + in.Data.(int), nil
	})}
	mb := JoinEnd(c, nil, func(w, s int, _ Out) []Outcome[int] {
		n := 2
		if s == 10 {
			n = 5
		}
		outs := make([]Outcome[int], n)
		for i := range outs {
			name := "ok"
			if i == 0 {
				name = "fault"
			}
			outs[i] = Outcome[int]{World: w, Fact: Fact(name, i)}
		}
		return outs
	}, func(w, s int, _ Ended) int { return w + s })
	sys := System[int]{Members: []Member[int]{mb}, Crashes: -1, BoundFaults: true, Faults: 1, Fault: func(in In) bool { return in.Name == "fault" }}
	enc := &deltaEncoder[int]{e: newSysEncoder[int]()}
	var q localQueries[int]
	var x expansion[int]
	for _, value := range []int{2, 10, 3} {
		r := &running{Run: Run[int]{S: value, Queue: []Out{Do("finish", nil)}}}
		for _, spent := range []int{1, 0, 1} {
			s := SysState[int]{World: 20, Running: map[string]*running{"worker": r}, Faults: spent}
			enc.begin(&s)
			es, env, err := expandState(&sys, &s, &x, &q, enc)
			n := 2
			if value == 10 {
				n = 5
			}
			if err != nil || len(es) != n-spent {
				t.Fatalf("budget %d: %v %v", spent, es, err)
			}
			for _, e := range es {
				var dst workState[int]
				sys.moveTo(&dst, &s, e, env, &x, nil)
				if dst.s.World != 20+value+e.Index || spent == 1 && e.Index == 0 {
					t.Fatalf("unexpected answer %v at %d: %+v", e, spent, dst.s)
				}
			}
		}
	}
	if x.answerHits != 4 || x.effectHits != 4 || calls != 17 {
		t.Fatalf("answer hits %d effect hits %d calls %d", x.answerHits, x.effectHits, calls)
	}
}

func TestFusedLocalWorldAudit(t *testing.T) {
	c := &Consumer[int]{Name: "worker", Takes: []string{"job"}, Initial: []int{0}, Machine: macchina.StepFunc[int, In, Out](func(s int, in In) (int, []Out) {
		if in.Name == Deliver {
			return s, []Out{Do("finish", nil)}
		}
		return s, nil
	})}
	m := Join(c, func(_ int, m Msg) (int, In) { return 0, Delivery(m.Type, nil) }, func(w, s int, _ Out) []Outcome[int] { return []Outcome[int]{{World: w, Fact: Fact("done", nil)}} })
	for _, audit := range []bool{false, true} {
		sys := System[int]{Initial: []int{0}, Members: []Member[int]{m}, Reliable: true, Crashes: -1,
			Env: func(w int) []EnvEvent[int] {
				if w != 0 {
					return nil
				}
				return []EnvEvent[int]{{World: 1, Msg: Msg{Type: "job"}}}
			},
			Fused: &Fused[int]{Same: func(a, b int) bool { return true }, With: func(dst, src int) int { return dst }, Moves: func(EnvEvent[int]) bool { return false }, Audit: audit}}
		rep, err := CheckWhole(Whole{Workers: 1}, &sys)
		if err != nil || !rep.Complete || rep.RunSteps != 2 || (rep.EnvReused > 0) == audit {
			t.Fatalf("audit %v: %+v %v", audit, rep, err)
		}
	}
}
