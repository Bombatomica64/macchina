package kvasir

import (
	"fmt"
	"os"
	"runtime/metrics"
	"sync/atomic"
	"testing"
	"time"
)

// TestExploreMemory measures an exploration's memory, by hand: KVASIR_MEMORY="<check|whole|arena> <seed> <max
// states>" runs System.Check, CheckWhole (one worker) or BuildArena on the random system of that seed, bounded to that
// many states, and logs the peak of the live heap (what the exploration keeps, sampled every 50 ms) and that over the states. Seed 276's
// queues pile up duplicates (a run publishes, waits and is redelivered), so its states grow with the depth: it is the
// one to measure. Run its binary under /usr/bin/time -v for the peak RSS.
func TestExploreMemory(t *testing.T) {
	var kind string
	var seed uint64
	var max int
	if _, err := fmt.Sscanf(os.Getenv("KVASIR_MEMORY"), "%s %d %d", &kind, &seed, &max); err != nil {
		t.Skip(`KVASIR_MEMORY="<check|whole|arena> <seed> <max states>" unset`)
	}
	var peak atomic.Uint64
	done := make(chan struct{})
	go func() {
		live := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
		for {
			select {
			case <-done:
				return
			case <-time.After(50 * time.Millisecond):
			}
			metrics.Read(live)
			if v := live[0].Value.Uint64(); v > peak.Load() {
				peak.Store(v)
			}
		}
	}()
	sys := rsystem(seed)
	sys.MaxStates = max
	start := time.Now()
	var what string
	switch kind {
	case "check":
		rep, err := sys.Check()
		what = fmt.Sprintf("System.Check: states %d, err %.120v", rep.States, err)
	case "whole":
		rep, err := CheckWhole(Whole{Workers: 1, MaxStates: max}, sys)
		what = fmt.Sprintf("CheckWhole: states %d, edges %d, depth %d, complete %v, broken %q, err %v", rep.States,
			rep.Edges, rep.MaxDepth, rep.Complete, rep.Broken, err != nil)
	case "arena":
		a, err := BuildArena(Game[rworld]{Sys: sys, MaxStates: max}, false)
		states := 0
		if a != nil {
			states = a.Arena.States
		}
		what = fmt.Sprintf("BuildArena: states %d, err %v", states, err)
	default:
		t.Fatalf("kind %q: check, whole or arena", kind)
	}
	close(done)
	t.Logf("%s\n%s seed %d, %d states at most: %v, peak live heap %.1f MiB, %.0f bytes a state", what, kind, seed, max,
		time.Since(start).Round(time.Millisecond), float64(peak.Load())/(1<<20), float64(peak.Load())/float64(max))
}
