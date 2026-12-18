package kvasir

import (
	"fmt"
	"slices"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// placedw is a world of one consumer's value and the place its outside is in.
type placedw struct {
	Up int `json:"up"`
	V  int `json:"v"`
}

type placeds struct{}

// placedStage has one consumer whose run writes V=1 and then V=0. From four places alike (0, 10, 20, 30) the outside sends
// its event and is then at the next one (1, 11, 21, 31), alike too. V=1 is also the world of a state kept at each of
// these but bad: a condition, or whether the event x is ignored, says something else there; bare: at the blank place too.
func placedStage(bad int, bare, condition bool) Stage[placedw] {
	c := &Consumer[placeds]{Name: "own", Takes: []string{"own"}, Initial: []placeds{{}},
		Machine: macchina.StepFunc[placeds, In, Out](func(s placeds, in In) (placeds, []Out) {
			if in.Name == Deliver {
				return s, []Out{Do("one", nil), Do("two", nil)}
			}
			return s, nil
		})}
	m := Join(c, func(placedw, Msg) (placeds, In) { return placeds{}, Delivery("own", nil) },
		func(w placedw, _ placeds, o Out) []Outcome[placedw] {
			if w.V < 2 {
				w.V = 0
				if o.Name == "one" {
					w.V = 1
				}
			}
			return []Outcome[placedw]{{Fact: Fact("ok:"+o.Name, nil), World: w}}
		})
	sys := &System[placedw]{Name: "a run from four places", Members: []Member[placedw]{m}, Crashes: -1,
		Env: func(w placedw) []EnvEvent[placedw] {
			if w.Up%10 == 0 {
				return []EnvEvent[placedw]{{Msg: Msg{Type: "own", ID: "own"}, World: placedw{w.Up + 1, w.V}, Input: true}}
			}
			return nil
		},
		Fused: &Fused[placedw]{
			Same:  func(a, b placedw) bool { return a.V == b.V },
			With:  func(dst, src placedw) placedw { dst.V = src.V; return dst },
			Moves: func(EnvEvent[placedw]) bool { return true },
			Place: func(dst, src placedw) placedw { dst.Up = src.Up; return dst },
			Class: func(w placedw) uint64 { return uint64(w.Up % 10) },
		}}
	for _, up := range []int{0, 10, 20, 30} {
		sys.Initial = append(sys.Initial, placedw{Up: up})
	}
	for _, up := range []int{1, 11, 21, 31} {
		if up != bad {
			sys.Initial = append(sys.Initial, placedw{Up: up, V: 1})
		}
	}
	reads := func(w placedw) bool { return (w.Up == bad || bare && w.Up == 0) && w.V == 1 }
	if condition {
		sys.Invariants = []macchina.Invariant[placedw]{{Name: "by the place", Check: func(w placedw) error {
			if reads(w) {
				return fmt.Errorf("broken there")
			}
			return nil
		}}}
	} else {
		sys.Carried = func(w placedw, m Msg) placedw {
			if m.Type == "x" && reads(w) {
				w.V = 2
			}
			return w
		}
	}
	return Stage[placedw]{Sys: sys}
}

const cantStep = "a state the model can't step from"

// A condition, or an ignored event, that reads the place is refused though a kept state has had the same world already: by
// default where it says something else with the place blank, and from each place wherever it does.
func TestAWorldKeptIsAskedWithItsPlaceBlankInsideARun(t *testing.T) {
	x := []Msg{{Type: "x", ID: "x"}}
	for _, condition := range []bool{true, false} {
		for _, bare := range []bool{true, false} {
			for _, places := range []bool{false, true} {
				for _, bad := range []int{-1, 1, 11, 21, 31} {
					stage := func() Stage[placedw] {
						st := placedStage(bad, bare, condition)
						st.Sys.Fused.AuditPlaces = places
						return st
					}
					name := fmt.Sprintf("a condition %v, bare %v, from each place %v, at %d", condition, bare, places, bad)
					st := stage()
					if !condition {
						st.Ignores = x
					}
					rep, _, _, _ := CheckStageKept(Whole{Workers: 1}, st)
					broke := [][]string{rep.Broken}
					if !condition {
						_, _, k, err := CheckStageKept(Whole{Workers: 1}, stage())
						if err != nil {
							t.Fatal(err)
						}
						rep, _ = k.CheckIgnores(Whole{Workers: 1}, x)
						broke = append(broke, rep.Broken)
					}
					for i, b := range broke {
						refused := slices.Contains(b, cantStep)
						switch {
						case bare || places && bad > 0:
							if !refused {
								t.Errorf("%s, pass %d: broke %q, want it refused", name, i, b)
							}
						case bad < 0 && len(b) > 0:
							t.Errorf("%s, pass %d: nothing reads the place, and it broke %q", name, i, b)
						}
					}
				}
			}
		}
	}
}

// Where the outside goes first, Audit asks the worlds inside the runs put off, and those they end in, in the ignoring
// pass too: an event that is ignored in every state kept and not there is found. (Without Audit they are not asked.)
func TestTheAuditedIgnoringPassAsksTheRunsPutOff(t *testing.T) {
	x := []Msg{{Type: "x", ID: "x"}}
	for _, remember := range []bool{false, true} {
		for _, inside := range []bool{true, false} {
			for _, audit := range []bool{true, false} {
				for _, leaf := range []bool{false, true} {
					st := placedStage(-1, false, true)
					sys := st.Sys
					sys.Invariants = nil
					sys.Env = func(w placedw) []EnvEvent[placedw] { // from 1, the event queued, the outside goes first
						if w.Up == 0 {
							return []EnvEvent[placedw]{{Msg: Msg{Type: "own", ID: "own"}, World: placedw{1, w.V}, Input: true}}
						}
						if w.Up == 1 {
							return []EnvEvent[placedw]{{World: placedw{2, w.V}, Input: true}}
						}
						if w.Up == 3 {
							return []EnvEvent[placedw]{{Msg: Msg{Type: "own", ID: "own"}, World: placedw{2, w.V}, Input: true}}
						}
						return nil
					}
					v := 5 // what no run has written yet
					sys.Initial = []placedw{{V: v}}
					m := &sys.Members[0]
					effect := m.effect
					m.effect = func(w placedw, run any, o Out) []Outcome[placedw] {
						w.V = 0
						return effect(w, run, o)
					}
					sys.Fused.Moves = func(EnvEvent[placedw]) bool { return false }
					sys.Fused.OutsideFirst, sys.Fused.Quiet, sys.Fused.Audit = true, true, audit
					if !remember {
						sys.Fused.Place, sys.Fused.Class = nil, nil
					}
					sys.Carried = func(w placedw, m Msg) placedw {
						if m.Type == "x" && w.Up == 1 && (inside && w.V == 1 || !inside && w.V == 0) {
							w.V = 2
						}
						return w
					}
					if leaf { // where the outside's event leads is reached from here sooner: the pass makes nothing from that state
						sys.Initial = append(sys.Initial, placedw{Up: 3, V: v})
					}
					_, _, k, err := CheckStageKept(Whole{Workers: 1}, st)
					if err != nil {
						t.Fatal(err)
					}
					rep, _ := k.CheckIgnores(Whole{Workers: 1}, x)
					if slices.Contains(rep.Broken, "ignores x x") != audit {
						t.Errorf("remembered %v, inside %v, audited %v, a leaf %v: broke %q", remember, inside, audit, leaf, rep.Broken)
					}
				}
			}
		}
	}
}
