package kvasir

import "testing"

func TestCrashOnlyDeliveryCounts(t *testing.T) {
	for _, tc := range []struct {
		name                    string
		crashes, limit          int
		external, forced, merge bool
	}{
		{"one crash", 1, 2, false, false, true},
		{"two crashes", 2, 3, false, false, true},
		{"can die", 2, 2, false, false, false},
		{"external crash", 1, 2, true, false, false},
		{"fails after command", 1, 2, false, true, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			prog := []rop{{kind: "set", j: 1, v: 1}}
			if tc.forced {
				prog = append(prog, rop{kind: "fail"})
			}
			m := rmember{name: "worker", takes: []string{"t0"}, prog: [2][]rop{prog, prog}}
			sys := &System[rworld]{Name: tc.name, Reliable: true, Crashes: tc.crashes, MaxDeliver: tc.limit, IdleCrash: true, Initial: []rworld{{Env: 2}}, Members: []Member[rworld]{m.member()},
				Env: func(w rworld) []EnvEvent[rworld] {
					if w.Env == 0 {
						return nil
					}
					w.Env--
					return []EnvEvent[rworld]{{World: w, Msg: Msg{Type: "t0", ID: "same"}, Crash: tc.external && w.Env == 0}}
				}}
			st := Stage[rworld]{Sys: sys, Obs: func(w rworld) rworld { return w }}
			o := Whole{Workers: 2, MaxStates: 10000, Dir: t.TempDir()}
			full, a, _, err := checkStageOnce(o, st, false)
			if err != nil {
				t.Fatal(err)
			}
			got, b, _, kept, err := ConfirmStageKept(Naive{Raw: true}, o, st)
			if err != nil {
				t.Fatal(err)
			}
			if got.CrashOnly != tc.merge || !got.Complete || (got.States < full.States) != tc.merge || (got.Edges < full.Edges) != tc.merge {
				t.Fatalf("full %+v, result %+v", full, got)
			}
			if err := sameLanguage(a[0], b[0]); err != nil {
				t.Fatal(err)
			}
			if _, _, err := ConfirmIgnores(Naive{Raw: true}, o, kept, nil); err != nil {
				t.Fatal(err)
			}
		})
	}
}
