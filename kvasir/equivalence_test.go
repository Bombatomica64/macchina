package kvasir

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// The explorers' equivalence corpus on the random systems: System.Check's verdict (its states, the known bugs found,
// the error with every counterexample), macchina.Explore on the system's safety and liveness specs with every
// violation and its trace, CheckWhole's report (its timings apart) at 3,000 and 20,000 states, and a random stage's
// exploration (its report and interfaces) and ignoring pass, written to $EXPLORE_DUMP/kvasir.jsonl.
// scripts/explore-equivalence.sh runs it on two commits and compares the files byte for byte.
func TestEquivalenceDump(t *testing.T) {
	dir := os.Getenv("EXPLORE_DUMP")
	if dir == "" {
		t.Skip("EXPLORE_DUMP unset: run by scripts/explore-equivalence.sh")
	}
	f, err := os.Create(filepath.Join(dir, "kvasir.jsonl"))
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	enc := json.NewEncoder(f)
	seed0, _ := strconv.ParseUint(os.Getenv("EXPLORE_SEED0"), 10, 64) // audit: a fresh range
	for i := range uint64(300) {
		seed := seed0 + i
		for _, max := range []int{300, 3000} {
			sys := rsystem(seed)
			sys.MaxStates = max
			rep, err := sys.Check()
			line := map[string]any{"seed": seed, "max": max, "check": rep, "err": fmt.Sprint(err)}
			for _, live := range []bool{false, true} {
				s := *sys
				s.live = live
				answers := map[string][]string{}
				for _, mb := range sys.Members {
					answers["queue:"+mb.name] = []string{"deliver:" + mb.name}
					answers["run:"+mb.name] = []string{"answer:" + mb.name, "crash:"}
				}
				var invs []macchina.Invariant[SysState[rworld]]
				for _, inv := range sys.Invariants {
					invs = append(invs, macchina.Invariant[SysState[rworld]]{Name: inv.Name,
						Check: func(s SysState[rworld]) error { return inv.Check(s.World) }})
				}
				initial := []SysState[rworld]{}
				for _, w := range sys.Initial {
					initial = append(initial, SysState[rworld]{World: w})
				}
				xrep := macchina.Explore(macchina.Spec[SysState[rworld], SysEvent, Out]{
					Machine:    macchina.StepFunc[SysState[rworld], SysEvent, Out](s.step),
					Initial:    initial,
					Events:     s.events,
					Quiescent:  SysState[rworld].Settled,
					Invariants: invs,
					Answers:    answers,
					EventName:  SysEvent.EventName,
				}, macchina.Options{MaxStates: max, Walks: 20, WalkLength: 50, Seed: seed, AllViolations: true,
					MaxViolations: 50, Budget: []int{0, 0, 8}[seed%3]})
				line[fmt.Sprintf("explore live=%v", live)] = xrep
			}
			if max == 3000 {
				wrep, err := CheckWhole(Whole{Workers: 1, MaxStates: max}, rsystem(seed))
				wrep.Elapsed, wrep.PeakHeap = 0, 0
				line["whole"], line["whole err"] = wrep, fmt.Sprint(err)
				// deeper: long queues on the depth-first stack (seed 276's grow with the depth), and more complete
				// explorations for "comes to rest"
				wrep, err = CheckWhole(Whole{Workers: 1, MaxStates: 20_000}, rsystem(seed))
				wrep.Elapsed, wrep.PeakHeap = 0, 0
				line["whole 20000"], line["whole 20000 err"] = wrep, fmt.Sprint(err)
				// a stage's exploration (its interfaces) and its ignoring pass, both depth-first over states kept on
				// a stack
				st := rstage(seed)
				o := Whole{Workers: 1, MaxStates: max}
				srep, ifaces, kept, err := CheckStageKept(o, st)
				srep.Elapsed, srep.PeakHeap = 0, 0
				for i, f := range ifaces {
					ifaces[i] = canonicalInterface(f)
				}
				line["stage"], line["stage interfaces"], line["stage err"] = srep, ifaces, fmt.Sprint(err)
				if kept != nil && srep.Complete {
					irep, err := kept.CheckIgnores(o, otherIgnores(st))
					irep.Elapsed, irep.PeakHeap = 0, 0
					line["ignores"], line["ignores err"] = irep, fmt.Sprint(err)
				}
			}
			if err := enc.Encode(line); err != nil {
				t.Fatal(err)
			}
		}
	}
}

// canonicalInterface is f with its states numbered in breadth-first order from Start, each state's edges by label
// (an end step's by its sink's Obs): stage.buildFor numbers the automaton's states in a Go map's order, which changes
// from run to run, so two runs compare by the automaton, not its numbering.
func canonicalInterface[W any](f *Interface[W]) *Interface[W] {
	if f == nil || len(f.Next) == 0 {
		return f
	}
	sorted := func(es []Edge) []Edge {
		es = slices.Clone(es)
		slices.SortFunc(es, func(a, b Edge) int {
			if a.Label != b.Label {
				return a.Label - b.Label
			}
			return f.End[a.To] - f.End[b.To]
		})
		return es
	}
	num := map[int]int{f.Start: 0}
	order := []int{f.Start}
	for i := 0; i < len(order); i++ {
		for _, e := range sorted(f.Next[order[i]]) {
			if _, ok := num[e.To]; !ok {
				num[e.To] = len(order)
				order = append(order, e.To)
			}
		}
	}
	for v := range f.Next { // unreachable states, in their order
		if _, ok := num[v]; !ok {
			num[v] = len(order)
			order = append(order, v)
		}
	}
	g := *f
	g.Start = 0
	g.Next, g.End = make([][]Edge, len(order)), make([]int, len(order))
	g.Weight = nil
	if f.Weight != nil {
		g.Weight = make([]float64, len(order))
	}
	for n, v := range order {
		for _, e := range sorted(f.Next[v]) {
			g.Next[n] = append(g.Next[n], Edge{Label: e.Label, To: num[e.To]})
		}
		g.End[n] = f.End[v]
		if f.Weight != nil {
			g.Weight[n] = f.Weight[v]
		}
	}
	return &g
}
