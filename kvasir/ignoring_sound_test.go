package kvasir

import (
	"slices"
	"strings"
	"testing"
)

// What ignoring says, on random systems: where the system alone passes the check of an event of another's (strict, or
// with any change taken for harmless and the simulation left to judge it), the system with that event published at any
// moment, twice at most, breaks exactly what it breaks alone, coming to rest included.
func TestIgnoringIsSoundOnRandomSystems(t *testing.T) {
	t.Parallel()
	const others = 2
	passed, changed, refusedWell := [2]int{}, 0, 0
	for seed := range seeds / 4 {
		for _, typ := range []int{1, rtypes - 1} {
			for k, harmless := range []func(b, a rworld) bool{nil, func(b, a rworld) bool { return true }} {
				alone := rsystem(seed)
				m := Msg{Type: rtype(typ), ID: "other"}
				rep, _, err := CheckStage(Whole{Workers: 1, MaxStates: rmax}, Stage[rworld]{Sys: alone, Ignores: []Msg{m},
					Harmless: harmless})
				if err != nil && !rep.Complete {
					continue
				}
				whole := rsystem(seed)
				env := whole.Env
				whole.Env = func(w rworld) []EnvEvent[rworld] {
					evs := env(w)
					if w.Up < others { // a root stage has no stage before it: its place there counts the other's events
						n := w
						n.Up++
						evs = append(evs, EnvEvent[rworld]{Msg: m, World: n})
					}
					return evs
				}
				wrep, _ := CheckWhole(Whole{Workers: 1, MaxStates: 4 * rmax}, whole)
				if !wrep.Complete {
					continue
				}
				if slices.ContainsFunc(rep.Broken, func(b string) bool { return strings.HasPrefix(b, "ignores ") }) {
					if !slices.Equal(wrep.Broken, slices.DeleteFunc(slices.Clone(rep.Broken),
						func(b string) bool { return strings.HasPrefix(b, "ignores ") })) {
						refusedWell++
					}
					continue
				}
				passed[k]++
				if wrep.States > (others+1)*rep.States {
					changed++
				}
				if !slices.Equal(rep.Broken, wrep.Broken) {
					t.Errorf("seed %d, %s, harmless %v: alone it breaks %q, with the event %q", seed, m.Type, harmless != nil,
						rep.Broken, wrep.Broken)
				}
			}
		}
	}
	t.Logf("passed: %d strict, %d harmless; %d refused where the whole breaks more", passed[0], passed[1], refusedWell)
	if passed[0] == 0 || passed[1] <= passed[0] || refusedWell == 0 || changed == 0 {
		t.Errorf("the test sees nothing: %v passed, %d changed, %d refused", passed, changed, refusedWell)
	}
}
