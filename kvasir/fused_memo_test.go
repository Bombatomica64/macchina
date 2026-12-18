package kvasir

import (
	"fmt"
	"os"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
	"github.com/Bombatomica64/macchina/internal/longtest"
)

// placeMistakes break what Fused.Place and Class say of a system, each as a change of a model could: rare is one place of
// the outside.
var placeMistakes = []struct {
	name  string
	first uint64 // the first seed whose verdicts it makes wrong, the checks left out, and not with them
	plant func(sys *System[rworld], rare int)
}{
	{"a step reads the place", 0, func(sys *System[rworld], rare int) {
		effect := sys.Members[0].effect
		sys.Members[0].effect = func(w rworld, run any, o Out) []Outcome[rworld] {
			outs := slices.Clone(effect(w, run, o))
			if w.Up == rare {
				for i := range outs {
					outs[i].World.V[1] = (outs[i].World.V[1] + 1) % 3
				}
			}
			return outs
		}
	}},
	{"a load reads the place", 0, func(sys *System[rworld], rare int) {
		start := sys.Members[0].start
		sys.Members[0].start = func(w rworld, e Msg) any {
			if w.Up == rare {
				for i := range w.V {
					w.V[i] = (w.V[i] + 1) % 3
				}
			}
			return start(w, e)
		}
	}},
	{"an event carried reads the place", 0, func(sys *System[rworld], rare int) {
		was := sys.Carried
		sys.Carried = func(w rworld, e Msg) rworld {
			if was != nil {
				w = was(w, e)
			}
			if w.Up == rare && e.Type != mover && !strings.HasPrefix(e.ID, "up:") {
				w.V[3] = 1
			}
			return w
		}
	}},
	{"a condition reads the place", 2, func(sys *System[rworld], rare int) {
		sys.Invariants = append(sys.Invariants, macchina.Invariant[rworld]{Name: "by the place", Check: func(w rworld) error {
			if w.Up == rare && w.V[3] > 0 {
				return fmt.Errorf("the lock is held there")
			}
			return nil
		}})
	}},
	{"whether an event is ignored reads the place", 2, func(sys *System[rworld], rare int) {
		was := sys.Carried
		sys.Carried = func(w rworld, e Msg) rworld {
			if was != nil {
				w = was(w, e)
			}
			if w.Up == rare && e.ID == "other" && w.V[3] > 0 {
				w.V[2] = (w.V[2] + 1) % 3
			}
			return w
		}
	}},
	{"where an event leads reads what a run wrote", 6, func(sys *System[rworld], _ int) {
		env, moves := sys.Env, sys.Fused.Moves
		sys.Env = func(w rworld) []EnvEvent[rworld] {
			evs := env(w)
			for i := range evs {
				e := &evs[i]
				if !e.Last && !e.Stop && (e.Crash || moves(*e)) && e.World.Up > w.Up+1 && w.V[1] == 1 {
					e.World.Up--
				}
			}
			return evs
		}
	}},
	{"Class is told what a run wrote", 12, func(sys *System[rworld], rare int) {
		env, more := sys.Env, sys.Fused.MoreCrashes
		sys.Env = func(w rworld) []EnvEvent[rworld] { // an event more at one place, once a run has written
			evs := env(w)
			if w.Up == rare && w.V[1] == 1 && w.Env == 0 {
				n := w
				n.Env = 1
				evs = append(evs, EnvEvent[rworld]{World: n, More: []Msg{{Type: "t0", ID: "extra"}}})
			}
			return evs
		}
		if more == nil {
			more = func(rworld) int { return 0 }
		}
		ids := map[string]uint64{}
		sys.Fused.Class = func(w rworld) uint64 {
			key := fmt.Sprint(more(w))
			for _, e := range sys.Env(w) {
				key += fmt.Sprint(" ", e.Crash, e.Msg, e.More, e.Input, e.Last, e.Stop, e.World.V, more(e.World))
			}
			if _, ok := ids[key]; !ok {
				ids[key] = uint64(len(ids))
			}
			return ids[key]
		}
	}},
	{"a run reads the other events queued", 0, func(*System[rworld], int) { planted = plantedFusedReadsQueue }},
}

// saysOf is what an exploration and its ignoring pass say of a random stage with a mistake, and the error that stopped it.
func saysOf(seed uint64, plant func(*System[rworld], int), remember, places bool) (says, stopped string, used int) {
	st, _, _ := hstage(seed, false, false)
	if plant != nil {
		plant(st.Sys, 2+int(seed%3))
	}
	st.Sys.Fused.Audit, st.Sys.Fused.AuditPlaces = false, places
	if !remember {
		st.Sys.Fused.Place, st.Sys.Fused.Class = nil, nil
	}
	o := Whole{Workers: 1, MaxStates: 3000}
	rep, ifs, k, err := CheckStageKept(o, st)
	for err != nil && (strings.Contains(err.Error(), "Quiet") || strings.Contains(err.Error(), "fails by itself")) {
		if strings.Contains(err.Error(), "Quiet") {
			st.Sys.Fused.Quiet = false
		} else {
			st.Sys.Fused.MoreCrashes = nil
		}
		rep, ifs, k, err = CheckStageKept(o, st)
	}
	says = fmt.Sprint(rep.States, rep.Edges, rep.Complete, rep.Broken)
	for _, i := range ifs {
		says += jsonKey(i)
	}
	const refused = "a state the model can't step from"
	if slices.Contains(rep.Broken, refused) {
		return says, fmt.Sprint(err), rep.Remembered
	}
	if !rep.Complete { // which states it has is by the order they were met
		return "", "", 0
	}
	if k != nil {
		g, err := k.CheckIgnores(o, otherIgnores(st))
		if says += fmt.Sprint(g.Broken); slices.Contains(g.Broken, refused) {
			return says, fmt.Sprint(err), rep.Remembered
		}
	}
	return says, "", rep.Remembered
}

// What Place and Class say wrongly of a model stops the exploration where it would say something false. One seed each;
// MACCHINA_LONG=1 (or SEEDS) counts over many, with those it misses.
func TestAPlaceReadStopsTheExploration(t *testing.T) {
	defer func(old string) { planted, twins, unchecked = old, false, false }(planted)
	twins = true
	n, _ := strconv.Atoi(os.Getenv("SEEDS"))
	n = max(n, longtest.Size(1, 600))
	for _, m := range placeMistakes {
		wrong, stopped, silent, strict := 0, 0, []uint64(nil), 0
		var seen []uint64 // some it is wrong in and stopped in: where first comes from
		planted = ""
		for i := range uint64(n) {
			seed := i
			if n == 1 {
				seed = m.first
			}
			want, refused, _ := saysOf(seed, m.plant, false, false)
			if refused != "" || want == "" { // seen without anything remembered
				continue
			}
			unchecked = true
			free, _, _ := saysOf(seed, m.plant, true, false)
			unchecked = false
			got, why, _ := saysOf(seed, m.plant, true, false)
			if free != want {
				wrong++
			}
			switch {
			case why != "":
				stopped++
				if free != want && len(seen) < 3 {
					seen = append(seen, seed)
				}
			case got != want:
				silent = append(silent, seed)
				if _, why, _ := saysOf(seed, m.plant, true, true); why != "" {
					strict++
				}
			}
		}
		t.Logf("%-45s wrong in %3d of %d, stopped in %3d %v, missed in %d %v, %d of them seen from each place", m.name, wrong, n, stopped, seen,
			len(silent), silent, strict)
		if stopped == 0 || n == 1 && wrong == 0 {
			t.Errorf("%s: wrong in %d, stopped in %d", m.name, wrong, stopped)
		}
	}
}

// A step that asks whether the place is there and does at the places looked at what it does at the blank one is missed:
// AuditPlaces looks at each.
func TestAuditPlacesSeesAPlaceReadAtOnePlaceAlone(t *testing.T) {
	defer func() { twins = false }()
	twins = true
	for _, seed := range []uint64{54, 237} {
		want, _, _ := saysOf(seed, placeMistakes[0].plant, false, false)
		got, why, _ := saysOf(seed, placeMistakes[0].plant, true, false)
		t.Logf("seed %d: the sample sees it: %v, the verdicts are the same: %v", seed, why != "", got == want)
		if _, why, _ := saysOf(seed, placeMistakes[0].plant, true, true); !strings.Contains(why, "a run remembered isn't the one taken here") {
			t.Errorf("seed %d: from each place: %.300q, want it refused", seed, why)
		}
	}
}

// A state the ignoring pass can't make again is a verdict, its path too, and the other workers end.
func TestTheIgnoringPassSurvivesAPanic(t *testing.T) {
	st, _, _ := hstage(2, false, false)
	_, _, k, err := CheckStageKept(Whole{Workers: 4}, st)
	if k == nil {
		t.Fatal(err)
	}
	k.stage.Sys.Members[0].effect = func(rworld, any, Out) []Outcome[rworld] { panic("no such place") }
	rep, _ := k.CheckIgnores(Whole{Workers: 4}, nil)
	if !slices.Contains(rep.Broken, "a state the model can't step from") || !strings.Contains(strings.Join(rep.Violations, ""), "no such place") {
		t.Errorf("broke %q", rep.Broken)
	}
}
