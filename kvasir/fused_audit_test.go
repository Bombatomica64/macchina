package kvasir

import (
	"errors"
	"slices"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// Attempts to break the fused runs, the outside first and the forgetting (fused.go): each a small stage, explored with
// them and without. The member's part is X, the outside's U (its place) and Y.

type aworld struct {
	X int `json:"x,omitempty"`
	U int `json:"u,omitempty"`
	Y int `json:"y,omitempty"`
}

// fmemberOf runs, on each type, its commands: each a function of the world ("" first: it fails).
func fmemberOf(progs map[string][]Out, do map[string]func(aworld) aworld) Member[aworld] {
	var takes []string
	for t := range progs {
		takes = append(takes, t)
	}
	slices.Sort(takes)
	c := &Consumer[int]{Name: "m", Takes: takes, Initial: []int{0},
		Machine: macchina.StepFunc[int, In, Out](func(n int, in In) (int, []Out) {
			if in.Name == Deliver {
				return n, progs[in.Type]
			}
			return n, nil
		})}
	return Join(c, func(_ aworld, m Msg) (int, In) { return 0, Delivery(m.Type, nil) },
		func(w aworld, _ int, o Out) []Outcome[aworld] {
			return []Outcome[aworld]{{Fact: Fact("done", nil), World: do[o.Name](w)}}
		})
}

func afused() *Fused[aworld] {
	return &Fused[aworld]{Same: func(a, b aworld) bool { return a.X == b.X },
		With:  func(dst, src aworld) aworld { dst.X = src.X; return dst },
		Moves: func(EnvEvent[aworld]) bool { return false }}
}

func set(x int) func(aworld) aworld { return func(w aworld) aworld { w.X = x; return w } }

// compare explores st with f and without, and says how they differ ("": they don't).
func fcompare(t *testing.T, st Stage[aworld], f *Fused[aworld]) string {
	t.Helper()
	plain, fused := *st.Sys, *st.Sys
	plain.Fused, fused.Fused = nil, f
	a, b := st, st
	a.Sys, b.Sys = &plain, &fused
	full, fi, ferr := CheckStageTo(Whole{Workers: 2}, a)
	red, ri, rerr := CheckStageTo(Whole{Workers: 2}, b)
	t.Logf("whole %d states, broken %q; fused %d states, broken %q", full.States, full.Broken, red.States, red.Broken)
	if err := sameVerdict(full, red, ferr, rerr); err != nil {
		return err.Error()
	}
	for i := range fi {
		if err := sameLanguage(fi[i], ri[i]); err != nil {
			return err.Error()
		}
	}
	return ""
}

// line is an outside that goes through evs in order.
func fline(evs ...func(aworld) EnvEvent[aworld]) func(aworld) []EnvEvent[aworld] {
	return func(w aworld) []EnvEvent[aworld] {
		if w.U >= len(evs) {
			return nil
		}
		n := w
		n.U++
		e := evs[w.U](n)
		e.Input = true
		return []EnvEvent[aworld]{e}
	}
}

func fsends(typ string) func(aworld) EnvEvent[aworld] {
	return func(n aworld) EnvEvent[aworld] { return EnvEvent[aworld]{World: n, More: []Msg{{Type: typ, ID: typ}}} }
}

func silent(n aworld) EnvEvent[aworld] { return EnvEvent[aworld]{World: n} }

func stageOf(m Member[aworld], env func(aworld) []EnvEvent[aworld]) Stage[aworld] {
	return Stage[aworld]{Sys: &System[aworld]{Name: "a", Members: []Member[aworld]{m}, Initial: []aworld{{}}, Env: env,
		Crashes: -1, Reliable: true}, Obs: func(w aworld) aworld { return w }}
}

func fexpect(t *testing.T, diff string) {
	t.Helper()
	if diff == "" {
		t.Error("no difference: not a counterexample")
	}
	t.Log(diff)
}

// 1. The outside first, and an invariant that reads both parts: what the postponed run goes through before the event is
// never seen.
func TestAuditInvariantOfBothParts(t *testing.T) {
	st := stageOf(fmemberOf(map[string][]Out{"go": {Do("one", nil)}}, map[string]func(aworld) aworld{"one": set(1)}),
		fline(fsends("go"), silent))
	st.Sys.Invariants = []macchina.Invariant[aworld]{{Name: "x waits for u", Check: func(w aworld) error {
		if w.X == 1 && w.U == 1 {
			return errors.New("it didn't")
		}
		return nil
	}}}
	f := afused()
	f.OutsideFirst = true
	fexpect(t, fcompare(t, st, f))
	f.Audit = true
	if d := fcompare(t, st, f); !strings.Contains(d, "true, [\"") && d != "" {
		t.Errorf("with Audit: %s", d)
	}
}

// 2. A run's label that reads the outside's part (Shows reads the world before): fused alone, no cut but the runs.
func labelOfBothParts() Stage[aworld] {
	st := stageOf(fmemberOf(map[string][]Out{"go": {Publish("told", "first", nil), Publish("told", "second", nil)}}, nil),
		fline(fsends("go"), silent))
	st.Shows = func(before aworld, m Msg) (Msg, bool) { return m, m.Type == "told" && before.U == 2 }
	return st
}

func TestAuditRunLabelOfTheOutsidesPart(t *testing.T) {
	st := labelOfBothParts()
	// the second alone is shown only where the outside's step comes between the two
	fexpect(t, fcompare(t, st, afused()))
	f := afused()
	f.Audit = true
	if d := fcompare(t, st, f); !strings.Contains(d, "true, [\"") && d != "" {
		t.Errorf("with Audit: %s", d)
	}
}

// 3. Moves wrong only inside the runs: the event changes X where the run has it at 1, which no kept state has.
func TestAuditMovesWrongInsideRuns(t *testing.T) {
	st := stageOf(fmemberOf(map[string][]Out{"go": {Do("one", nil), Do("copy", nil), Do("zero", nil)}},
		map[string]func(aworld) aworld{"one": set(1), "zero": set(0), "copy": func(w aworld) aworld { return w }}),
		fline(fsends("go"), func(n aworld) EnvEvent[aworld] {
			if n.X == 1 {
				n.X = 7
			}
			return EnvEvent[aworld]{World: n}
		}))
	st.Sys.Invariants = []macchina.Invariant[aworld]{{Name: "x is never 7", Check: func(w aworld) error {
		if w.X == 7 {
			return errors.New("it is")
		}
		return nil
	}}}
	fexpect(t, fcompare(t, st, afused()))
	f := afused()
	f.Audit = true
	if d := fcompare(t, st, f); !strings.Contains(d, "true, [\"") && d != "" {
		t.Errorf("with Audit: %s", d)
	}
}

// 4. A crash of the outside that moves the part too, and Moves doesn't say so: it was not asked, even where the state is kept; now what a
// crash does is asked at every point.
func TestAuditCrashThatMoves(t *testing.T) {
	st := stageOf(fmemberOf(map[string][]Out{"go": {Do("one", nil), Do("zero", nil)}},
		map[string]func(aworld) aworld{"one": set(1), "zero": set(0)}),
		fline(fsends("go"), func(n aworld) EnvEvent[aworld] {
			if n.X == 1 {
				n.X = 7
			}
			return EnvEvent[aworld]{World: n, Crash: true}
		}))
	st.Sys.Invariants = []macchina.Invariant[aworld]{{Name: "x is never 7", Check: func(w aworld) error {
		if w.X == 7 {
			return errors.New("it is")
		}
		return nil
	}}}
	if d := fcompare(t, st, afused()); d != "" {
		t.Error(d)
	}
}

// 5. MoreCrashes too low: the dead event was lost, and nothing said so; now the exploration stops.
func TestAuditMoreCrashesTooLow(t *testing.T) {
	crash := func(n aworld) EnvEvent[aworld] { return EnvEvent[aworld]{World: n, Crash: true} }
	st := stageOf(fmemberOf(map[string][]Out{"go": {Do("one", nil)}}, map[string]func(aworld) aworld{"one": set(1)}),
		fline(fsends("go"), crash, crash))
	st.Shows = func(_ aworld, m Msg) (Msg, bool) { return m, m.Type == DeadType }
	f := afused()
	f.MoreCrashes = func(w aworld) int { return max(0, 3-w.U) } // right
	if d := fcompare(t, st, f); d != "" {
		t.Errorf("with the right count: %s", d)
	}
	f.MoreCrashes = func(aworld) int { return 0 }
	if d := fcompare(t, st, f); !strings.Contains(d, "can't step from") {
		t.Errorf("not stopped: %s", d)
	}
}

// 6. "Comes to rest": a run that goes round until an event of the outside lets it out. The whole's own check says the
// stage doesn't rest by itself; the outside first doesn't.
func TestAuditRescuedByAnInput(t *testing.T) {
	st := stageOf(waits(), fline(fsends("go"), fsends("open")))
	f := afused()
	f.OutsideFirst = true
	fexpect(t, fcompare(t, st, f))
	f.OutsideFirst = false
	if d := fcompare(t, st, f); d != "" {
		t.Errorf("the runs alone: %s", d)
	}
}

// waits takes go, which waits while X is 0, and open, which sets it.
func waits() Member[aworld] {
	c := &Consumer[int]{Name: "m", Takes: []string{"go", "open"}, Initial: []int{0},
		Machine: macchina.StepFunc[int, In, Out](func(n int, in In) (int, []Out) {
			switch {
			case in.Name != Deliver:
				return n, nil
			case in.Type == "open":
				return n, []Out{Do("open", nil)}
			case n == 0:
				return n, []Out{Wait("closed")}
			}
			return n, nil
		})}
	return Join(c, func(w aworld, m Msg) (int, In) { return w.X, Delivery(m.Type, nil) },
		func(w aworld, _ int, o Out) []Outcome[aworld] {
			return []Outcome[aworld]{{Fact: Fact("done", nil), World: set(1)(w)}}
		})
}

// 7. The outside first with an outside that goes round: the run is put off for ever, and nothing says so.
func TestAuditOutsideGoesRound(t *testing.T) {
	st := stageOf(fmemberOf(map[string][]Out{"go": {Do("one", nil)}}, map[string]func(aworld) aworld{"one": set(1)}),
		func(w aworld) []EnvEvent[aworld] {
			n := w
			switch w.U {
			case 0:
				n.U = 1
				return []EnvEvent[aworld]{{World: n, More: []Msg{{Type: "go", ID: "go"}}}}
			default:
				n.U = 3 - w.U
				return []EnvEvent[aworld]{{World: n}}
			}
		})
	st.Sys.Invariants = []macchina.Invariant[aworld]{{Name: "x is never 1", Check: func(w aworld) error {
		if w.X == 1 {
			return errors.New("it is")
		}
		return nil
	}}}
	f := afused()
	f.OutsideFirst = true
	fexpect(t, fcompare(t, st, f))
}

// 8. A condition at rest that asks something where the outside isn't done.
func TestAuditSettledBeforeTheOutsideIsDone(t *testing.T) {
	st := stageOf(fmemberOf(map[string][]Out{"go": {Do("one", nil)}}, map[string]func(aworld) aworld{"one": set(1)}),
		fline(fsends("go"), silent))
	st.Sys.Settled = []macchina.Invariant[aworld]{{Name: "at rest u is 2", Check: func(w aworld) error {
		if w.X == 1 && w.U != 2 {
			return errors.New("it isn't")
		}
		return nil
	}}}
	f := afused()
	f.OutsideFirst = true
	d := fcompare(t, st, f)
	if !strings.Contains(d, "at rest u is 2") {
		t.Error("no difference")
	}
	t.Log(d)
}

// 9. An event of the outside that only what a run wrote lets happen, gone again when the run ends: the events asked
// inside a run were those there were at its start;
// now the state where they change is kept. Moves says every event moves the part, as fuseOther's does.
func TestAuditEventEnabledInsideARun(t *testing.T) {
	first := fline(fsends("go"))
	st := stageOf(fmemberOf(map[string][]Out{"go": {Do("one", nil), Do("zero", nil)}},
		map[string]func(aworld) aworld{"one": set(1), "zero": func(w aworld) aworld {
			if w.X == 1 {
				w.X = 0
			}
			return w
		}}),
		func(w aworld) []EnvEvent[aworld] {
			evs := first(w)
			if w.X == 1 && w.Y == 0 {
				n := w
				n.X, n.Y = 7, 1
				evs = append(evs, EnvEvent[aworld]{World: n, Input: true})
			}
			return evs
		})
	st.Sys.Invariants = []macchina.Invariant[aworld]{{Name: "x is never 7", Check: func(w aworld) error {
		if w.X == 7 {
			return errors.New("it is")
		}
		return nil
	}}}
	f := &Fused[aworld]{Same: func(a, b aworld) bool { return false }, With: func(dst, _ aworld) aworld { return dst },
		Moves: func(EnvEvent[aworld]) bool { return true }}
	if d := fcompare(t, st, f); d != "" {
		t.Error(d)
	}
	f.Audit = true
	if d := fcompare(t, st, f); !strings.Contains(d, "true, [\"") && d != "" {
		t.Errorf("with Audit: %s", d)
	}
}
