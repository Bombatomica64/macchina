package kvasir

import (
	"testing"

	"github.com/Bombatomica64/macchina/internal/longtest"
)

// Audit (PR #46): an arena is exactly the reachable states (when it fits MaxStates), whatever the hash: its states'
// bytes are pairwise distinct (no two merged), every state's every successor (made from State(i), as the builder
// makes them) has the bytes of some state of the arena (none lost), and the path the arena keeps for a state,
// stepped again from its initial world, gives that state's bytes. Under the full hash, a 1-bit hash and a constant
// one (every state collides with every other: the byte check alone tells them apart).
func TestAudit3ArenaIsTheReachableSet(t *testing.T) {
	defer func() { arenaHashMask = ^uint64(0) }()
	checked := 0
	for _, mask := range []uint64{^uint64(0), 1, 0} {
		arenaHashMask = mask
		for seed := uint64(300); seed < 300+longtest.Size[uint64](10, 40); seed++ { // all 40 under MACCHINA_LONG=1
			for _, live := range []bool{false, true} {
				a, err := BuildArena(Game[rworld]{Sys: rsystem(seed), MaxStates: 400}, live)
				if err != nil {
					continue // too large, or refused alike under every hash (TestArenaStatesAreToldApartByTheirBytes)
				}
				index := map[string]int{}
				for i := range a.Arena.States {
					s := a.State(i)
					k := string(appendOf(nil, &s))
					if j, dup := index[k]; dup {
						t.Fatalf("mask %x seed %d live %v: states %d and %d have the same bytes", mask, seed, live, j, i)
					}
					index[k] = i
				}
				for i := range a.Arena.States {
					s := a.State(i)
					for _, e := range a.sys.events(s) {
						s2 := a.sys.move(s, e)
						s2.sent = nil
						if _, ok := index[string(appendOf(nil, &s2))]; !ok {
							t.Fatalf("mask %x seed %d live %v: a successor of state %d (%s) is not in the arena", mask, seed, live, i, e.EventName())
						}
					}
					root, steps := a.Path(i)
					r := SysState[rworld]{World: a.sys.Initial[root]}
					for _, k := range steps {
						r = a.sys.move(r, a.sys.events(r)[k])
						r.sent = nil
					}
					if index[string(appendOf(nil, &r))] != i {
						t.Fatalf("mask %x seed %d live %v: state %d's path leads elsewhere", mask, seed, live, i)
					}
				}
				checked++
			}
		}
	}
	if checked < longtest.Size(30, 60) {
		t.Fatalf("only %d arenas checked", checked)
	}
}
