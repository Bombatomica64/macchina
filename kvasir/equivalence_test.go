package kvasir

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// The explorers' equivalence corpus on the random systems: System.Check's verdict (its states, the known bugs found,
// the error with every counterexample), macchina.Explore on the system's safety and liveness specs with every
// violation and its trace, and CheckWhole's report (its timings apart), written to $EXPLORE_DUMP/kvasir.jsonl.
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
			}
			if err := enc.Encode(line); err != nil {
				t.Fatal(err)
			}
		}
	}
}
