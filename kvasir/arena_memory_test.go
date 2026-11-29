package kvasir

import (
	"bytes"
	"reflect"
	"runtime/metrics"
	"sync/atomic"
	"testing"
	"time"

	"github.com/Bombatomica64/macchina/internal/longtest"
)

// The arena tells its states apart by their bytes, not by their hash: with every hash cut to 4 bits (states collide
// by the thousand), the arenas of the random systems are the same, vertex for vertex, edge for edge, state for state.
func TestArenaStatesAreToldApartByTheirBytes(t *testing.T) {
	defer func() { arenaHashMask = ^uint64(0) }()
	compared := 0
	for seed := range longtest.Size[uint64](15, 60) { // the full 60 under MACCHINA_LONG=1 (-race: 92 s)
		for _, live := range []bool{false, true} {
			arenaHashMask = ^uint64(0)
			want, werr := BuildArena(Game[rworld]{Sys: rsystem(seed), MaxStates: 3000}, live)
			arenaHashMask = 0xf
			got, err := BuildArena(Game[rworld]{Sys: rsystem(seed), MaxStates: 3000}, live)
			if (werr == nil) != (err == nil) {
				t.Fatalf("seed %d live %v: error %v, with the hash cut %v", seed, live, werr, err)
			}
			if werr != nil {
				continue
			}
			if !reflect.DeepEqual(want.Arena, got.Arena) || !reflect.DeepEqual(want.Events, got.Events) {
				t.Fatalf("seed %d live %v: another arena with the hash cut (%d states, %d)", seed, live,
					want.Arena.States, got.Arena.States)
			}
			for i := range want.Arena.States {
				w, g := want.State(i), got.State(i)
				if !bytes.Equal(appendOf(nil, &w), appendOf(nil, &g)) {
					t.Fatalf("seed %d live %v: state %d differs with the hash cut", seed, live, i)
				}
			}
			compared++
		}
	}
	if compared < longtest.Size(20, 60) {
		t.Fatalf("only %d arenas compared", compared)
	}
}

// The arena keeps its states packed: on random system 276, whose queues grow with the depth (a run that publishes,
// waits and is redelivered publishes again), an arena of 8,000 states keeps the heap at a few MiB, where its states
// kept whole with their keys took hundreds.
func TestArenaStatesArePacked(t *testing.T) {
	var peak atomic.Uint64
	done := make(chan struct{})
	go func() {
		live := []metrics.Sample{{Name: "/gc/heap/live:bytes"}}
		for {
			select {
			case <-done:
				return
			case <-time.After(5 * time.Millisecond):
			}
			metrics.Read(live)
			if v := live[0].Value.Uint64(); v > peak.Load() {
				peak.Store(v)
			}
		}
	}()
	_, err := BuildArena(Game[rworld]{Sys: rsystem(276), MaxStates: 8000}, false)
	close(done)
	if err == nil {
		t.Fatalf("system 276 explored whole in 8,000 states: it no longer grows its queues, the test sees nothing")
	}
	if peak.Load() > 48<<20 {
		t.Errorf("live heap %d MiB at 8,000 states: the arena keeps the queues whole", peak.Load()>>20)
	}
}
