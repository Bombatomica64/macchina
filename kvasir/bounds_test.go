package kvasir

import "testing"

// Every word of length n is possible. A hidden branch may remember the
// position of any one 1. No observation ever reveals that position.
func TestHiddenPositions(t *testing.T) {
	type world struct{ Depth, Position int }
	for _, n := range []int{4, 8, 12, 40} {
		sys := System[world]{Initial: []world{{}}, Crashes: -1}
		sys.Env = func(w world) []EnvEvent[world] {
			if w.Depth == n {
				return nil
			}
			w.Depth++
			out := []EnvEvent[world]{
				{Msg: Msg{Type: "zero"}, World: w},
				{Msg: Msg{Type: "one"}, World: w},
			}
			if w.Position == 0 {
				w.Position = w.Depth
				out = append(out, EnvEvent[world]{Msg: Msg{Type: "one"}, World: w})
			}
			return out
		}
		st := Stage[world]{
			Sys: &sys, Shared: func(Msg) bool { return true },
			Obs: func(world) world { return world{} },
		}
		rep, in, err := CheckStage(Whole{Workers: 1}, st)
		if err != nil || !rep.Complete {
			t.Fatalf("n=%d: %v %+v", n, err, rep)
		}
		t.Logf("n=%d worlds=%d probe=%d raw=%d minimal=%d", n, rep.States, in.Probe, in.Raw, len(in.Next))
		// Different remaining lengths require different live states, plus one sink.
		// The quotient must avoid building all the subsets.
		if !in.Quotiented || in.Raw != n+2 || len(in.Next) != n+2 || rep.States != (n+1)*(n+2)/2 {
			t.Fatalf("unexpected sizes at n=%d", n)
		}
		q := in.Start
		for d := 0; d <= n; d++ {
			if in.Weight[q] != float64(d+1) {
				t.Fatalf("depth %d: weight %g", d, in.Weight[q])
			}
			q = in.Next[q][0].To
		}
		if n == 40 {
			continue
		}
		if n <= 8 {
			// A second audience sees when a position is chosen. After
			// that signal another choice can no longer occur.
			two := st
			two.Weight = func(s SysState[world]) float64 { return float64(1 + s.World.Position) }
			two.To = []Audience[world]{{}, {Signals: func(before, after world) []Msg {
				if before.Position != after.Position {
					return []Msg{{Type: "chosen"}}
				}
				return nil
			}}}
			_, ins, _, err := ConfirmStageTo(Naive{}, Whole{Workers: 2, Dir: t.TempDir()}, two)
			if err != nil {
				t.Fatal(err)
			}
			if !ins[0].Quotiented || len(ins[0].Next) >= len(ins[1].Next) {
				t.Fatal("expected different futures for the two audiences")
			}
		}
		// Reveal the position at rest. Completing with zeros now distinguishes
		// every two prefixes of the same length that differ in a bit.
		st.Obs = func(w world) world { return w }
		rep, in, err = CheckStage(Whole{Workers: 1}, st)
		if err != nil || !rep.Complete {
			t.Fatalf("visible n=%d: %v %+v", n, err, rep)
		}
		t.Logf("visible n=%d worlds=%d probe=%d raw=%d minimal=%d", n, rep.States, in.Probe, in.Raw, len(in.Next))
		if len(in.Next) != (1<<(n+1))+n {
			t.Fatalf("expected one state per prefix and %d sinks", n+1)
		}
	}
}

// A different callback for each possible single failing pair, plus the
// all-good callback. Counting doesn't affect the result of Carried.
func TestIgnoreQueryBound(t *testing.T) {
	msgs := []Msg{{Type: "a"}, {Type: "b"}, {Type: "c"}}
	initial := []int{0, 1, 2, 3}
	for bad := -1; bad < len(initial)*len(msgs); bad++ {
		calls := make(map[[2]int]int)
		sys := System[int]{Initial: initial, Crashes: -1, Carried: func(w int, m Msg) int {
			j := int(m.Type[0] - 'a')
			calls[[2]int{w, j}]++
			if w*len(msgs)+j == bad {
				return w + 1
			}
			return w
		}}
		o := Whole{Workers: 1}
		rep, _, kept, err := CheckStageKept(o, Stage[int]{Sys: &sys})
		if err != nil || !rep.Complete {
			t.Fatalf("first pass: %v %+v", err, rep)
		}
		rep, err = kept.CheckIgnores(o, msgs)
		if !rep.Complete || (len(rep.Broken) > 0) != (bad >= 0) || (err != nil) != (bad >= 0) {
			t.Fatalf("bad=%d: %v %+v", bad, err, rep)
		}
		if bad == -1 {
			for w := range initial {
				for j := range msgs {
					if calls[[2]int{w, j}] != 1 {
						t.Fatalf("calls: %v", calls)
					}
				}
			}
		}
	}
}

// A and B have internal self-loops and the same labelled future, despite
// different numbers of edges. Changing only what is seen at rest must split
// them, including when that difference is two labelled moves away.
func TestCyclicAudience(t *testing.T) {
	g := audienceGraph{
		ioff: []uint64{0, 1, 2, 2, 2, 2, 2}, ito: []uint32{0, 1},
		loff: []uint64{0, 2, 3, 4, 5, 5, 5}, lto: []uint32{2, 3, 3, 4, 5}, llab: []uint32{1, 1, 1, 2, 2},
		end: []int32{-1, -1, -1, -1, 0, 0},
	}
	r := g.representatives()
	if r == nil || r[0] != r[1] || r[2] != r[3] || r[0] == r[2] || r[4] == r[2] {
		t.Fatalf("classes %v", r)
	}
	g.end[5] = 1
	if r := g.representatives(); r != nil {
		t.Fatalf("merged distinguishable futures %v", r)
	}
}

// The same node can be reached with two different interface states. It
// counts once at each, including when an internal cycle visits it again.
func TestWeightsAcrossPrefixes(t *testing.T) {
	g := audienceGraph{
		ioff: []uint64{0, 0, 1, 2}, ito: []uint32{2, 1},
		loff: []uint64{0, 2, 2, 2}, lto: []uint32{1, 1}, llab: []uint32{1, 2},
		end: []int32{-1, -1, -1},
	}
	w := g.unionWeights([]uint32{0}, []float64{2, 3, 5}, 0, [][]Edge{{{1, 1}, {2, 2}}, nil, nil})
	if len(w) != 3 || w[0] != 2 || w[1] != 8 || w[2] != 8 {
		t.Fatalf("weights %v", w)
	}
}
