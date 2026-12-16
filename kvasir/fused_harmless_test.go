package kvasir

import (
	"strings"
	"testing"
)

// A harmless event (the page written) that only a state inside a run notices: the run's second command breaks where it
// finds the page, and no state at rest does. Step by step the stage is refused, and so is the whole. With atomic runs that
// state isn't kept, so Harmless can't ask it: the library refuses the two together, and without that refusal the stage
// would pass.
func TestHarmlessInsideARunIsRefusedWithFused(t *testing.T) {
	page := func(w gapw) gapw { w.Page = true; return w }
	own := gmember("own", []string{"own", "x"}, func(s gaps) []Out {
		if s.T == "x" {
			return []Out{Do("page", nil)}
		}
		return []Out{Do("one", nil), Do("two", nil)}
	}, nil, func(w gapw, _ gaps, o Out) gapw {
		switch o.Name {
		case "page":
			return page(w)
		case "one":
			w.B = true
		case "two":
			w.Bad, w.B = w.Bad || w.Page && w.B, false
		}
		return w
	}, nil)
	start := own.start
	own.start = func(_ gapw, m Msg) any { return start(gapw{}, m) } // it reads nothing of the world
	sys := System[gapw]{Name: "noticed inside a run", Members: []Member[gapw]{own}, Initial: []gapw{{}}, Crashes: -1,
		Invariants: invBad, Env: func(w gapw) []EnvEvent[gapw] {
			if w.A {
				return nil
			}
			w.A = true
			return []EnvEvent[gapw]{{Msg: Msg{Type: "own", ID: "own"}, World: w}}
		}}
	x := []Msg{{Type: "x", ID: "x"}}
	harmless := func(b, a gapw) bool { b.Page = a.Page; return a == b }
	// the whole: the event comes before the run, whose second command finds the page
	stage, whole := stageAndWhole(t, sys, x, harmless)
	refused(t, stage, whole)

	fused := sys
	fused.Fused = &Fused[gapw]{
		Same:  func(a, b gapw) bool { a.A, a.Sent = b.A, b.Sent; return a == b },
		With:  func(dst, src gapw) gapw { src.A, src.Sent = dst.A, dst.Sent; return src },
		Moves: func(EnvEvent[gapw]) bool { return false },
	}
	st := Stage[gapw]{Sys: &fused, Ignores: x, Harmless: harmless}
	if _, _, err := CheckStage(Whole{Workers: 1}, st); err == nil || !strings.Contains(err.Error(), "Harmless") {
		t.Errorf("Fused and Harmless together: %v, want them refused", err)
	}
	defer func(old string) { planted = old }(planted)
	planted = plantedFusedHarmless
	if rep, _, err := CheckStage(Whole{Workers: 1}, st); err != nil || !rep.Complete || len(rep.Broken) > 0 {
		t.Errorf("planted %q: broken %q, %v (the test no longer sees what the refusal is for)", planted, rep.Broken, err)
	}
	planted = ""
	fused.LostAcks = 1
	st.Harmless = nil
	if _, _, err := CheckStage(Whole{Workers: 1}, st); err == nil || !strings.Contains(err.Error(), "LostAcks") {
		t.Errorf("Fused and LostAcks together: %v, want them refused", err)
	}
}
