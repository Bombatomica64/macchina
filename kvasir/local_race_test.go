//go:build race

package kvasir

import (
	"slices"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

func TestLocalQueryResultMutation(t *testing.T) {
	for _, write := range []bool{false, true} {
		c := &Consumer[int]{Name: "worker", Takes: []string{"job"}, Initial: []int{0},
			Machine: macchina.StepFunc[int, In, Out](func(s int, in In) (int, []Out) {
				if in.Name == Deliver {
					return s, []Out{Do("finish", nil)}
				}
				return s, nil
			})}
		m := JoinEnd(c, func(_ []int, m Msg) (int, In) { return 0, Delivery(m.Type, nil) },
			func(w []int, _ int, _ Out) []Outcome[[]int] {
				return []Outcome[[]int]{{World: slices.Clone(w), Fact: Fact("done", nil)}}
			},
			func(w []int, _ int, _ Ended) []int {
				if !write {
					w = slices.Clone(w)
				}
				w[0]++
				return w
			})
		sys := System[[]int]{Initial: [][]int{{0}}, Members: []Member[[]int]{m}, Crashes: -1, Reliable: true,
			Env: func(w []int) []EnvEvent[[]int] {
				if w[0] != 0 {
					return nil
				}
				return []EnvEvent[[]int]{{World: []int{1}, Msg: Msg{Type: "job"}}}
			}}
		rep, err := CheckWhole(Whole{Workers: 1}, &sys)
		if !rep.Complete || (err != nil) != write || write && !strings.Contains(err.Error(), "writes the world returned") {
			t.Fatalf("write %v: %+v %v", write, rep, err)
		}
	}
}
