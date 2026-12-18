package kvasir

import (
	"errors"
	"testing"
)

func TestUpstreamRetryHistories(t *testing.T) {
	for _, reliable := range []bool{true, false} {
		name := "one fault"
		if reliable {
			name = "reliable"
		}
		t.Run(name, func(t *testing.T) {
			worker := rmember{name: "worker", takes: []string{"t0"}, prog: [2][]rop{{{kind: "set", j: 1, v: 1}}}}
			sys := &System[rworld]{Name: name, Crashes: -1, BoundFaults: true, Reliable: reliable, EveryOrder: true, Initial: []rworld{{Up: 1, Env: 2}}, Members: []Member[rworld]{worker.member()},
				Env: func(w rworld) []EnvEvent[rworld] {
					var es []EnvEvent[rworld]
					if w.Env > 0 {
						n := w
						n.Env--
						es = append(es, EnvEvent[rworld]{World: n, Input: true, Msg: Msg{Type: "t0", ID: "same"}})
					}
					if w.Up > 0 {
						n := w
						n.Up--
						es = append(es, EnvEvent[rworld]{World: n, Input: true, Crash: true})
					}
					return es
				}}
			st := Stage[rworld]{Sys: sys, Obs: func(w rworld) rworld { return w }, WorldWeight: func(w rworld) float64 { return float64(2 + w.Up) }}
			o := Whole{MaxStates: 10000, Workers: 2, Dir: t.TempDir()}
			full, a, err := CheckStageTo(o, st)
			if err != nil {
				t.Fatal(err)
			}
			st.MoreCrashes = func(w rworld) int { return w.Up }
			got, b, _, kept, err := ConfirmStageKept(Naive{Raw: true}, o, st)
			if err != nil {
				t.Fatal(err)
			}
			if got.Restarts != 0 || got.States >= full.States || got.Edges >= full.Edges || got.CrashOnly != reliable || got.SpentRetries == reliable || b[0].Whole <= float64(got.States) {
				t.Fatalf("full %+v, reduced %+v", full, got)
			}
			if err := sameLanguage(a[0], b[0]); err != nil {
				t.Fatal(err)
			}
			if _, _, err := ConfirmIgnores(Naive{Raw: true}, o, kept, nil); err != nil {
				t.Fatal(err)
			}
			for _, bad := range []func(rworld) int{
				func(rworld) int { return 0 },
				func(w rworld) int { return w.Up - 1 },
				func(w rworld) int { return w.Up + w.V[1] },
			} {
				st.MoreCrashes = bad
				r, ins, _, err := ConfirmStageTo(Naive{Raw: true}, o, st)
				if err != nil || r.Restarts == 0 || r.CrashOnly || r.SpentRetries || r.States != full.States || ins[0].Whole != a[0].Whole {
					t.Fatalf("invalid bound: %+v, %v", r, err)
				}
			}
			st.Weight = func(s SysState[rworld]) float64 { return 1 }
			r, ins, err := CheckStageTo(o, st)
			if err != nil || r.Restarts != 0 || r.States != full.States || ins[0].Whole != float64(full.States) {
				t.Fatalf("full-state weight: %+v, %v", r, err)
			}
		})
	}
}

// rstage's inputs form a DAG. Exercise the same world with its upstream
// position opaque to the explorer and with a checked remaining-crash bound.
func TestRandomUpstreamRetries(t *testing.T) {
	t.Parallel()
	o := Whole{MaxStates: rmax, Workers: 2}
	checked := 0
	for seed := range min(seeds, 128) {
		st := rstage(seed)
		if st.Sys.Crashes >= 0 || st.Harmless != nil {
			continue
		}
		st.Sys.BoundFaults = true
		st.Weight = nil
		st.WorldWeight = func(w rworld) float64 { return float64(1 + w.Up) }
		full, a, err := CheckStageTo(o, st)
		if !full.Complete {
			continue
		}
		var remaining func(rworld) int
		remaining = func(w rworld) int {
			left := 0
			for _, ev := range st.Sys.Env(w) {
				n := remaining(ev.World)
				if ev.Crash {
					n++
				}
				left = max(left, n)
			}
			return left
		}
		st.MoreCrashes = remaining
		got, b, _, err2 := ConfirmStageTo(Naive{Raw: true, MaxStates: 20 * rmax}, o, st)
		if errors.Is(err2, ErrDisagree) || len(a) != len(b) {
			t.Fatalf("seed %d: %v", seed, err2)
		}
		if diff := sameVerdict(full, got, err, err2); diff != nil {
			t.Fatalf("seed %d: %v", seed, diff)
		}
		for i := range a {
			if diff := sameLanguage(a[i], b[i]); diff != nil {
				t.Fatalf("seed %d: %v", seed, diff)
			}
		}
		checked++
	}
	if checked == 0 {
		t.Fatal("no upstream stages checked")
	}
	t.Logf("%d upstream stages confirmed", checked)
}
