package kvasir

import (
	"math/big"
	"testing"
)

// Audit (PR #46): the arena of opaqueSys (audit_opaque_test.go) publishing 1 and 2 on its one path. On
// origin/splp/integration the arena keeps the states it reached, so a settled state has Sum 3 (1 and 2 delivered);
// with the states packed, the queue [1, 2] (the same bytes: *big.Int's fields are unexported) comes back [1, 1].
func TestAudit3ArenaOpaque(t *testing.T) {
	for _, pair := range [][2]any{{big.NewInt(1), big.NewInt(2)}, {secret{1}, secret{2}}} {
		a, err := BuildArena(Game[auditW]{Sys: opaqueSys(pair)}, false)
		if err != nil {
			t.Fatal(err)
		}
		var sums []int
		found := false
		for i := range a.Arena.States {
			s := a.State(i)
			if s.Settled() && s.World.N == 2 {
				sums = append(sums, s.World.Sum)
				found = found || s.World.Sum == 3
			}
		}
		if !found {
			t.Errorf("%T: no settled state with 1 and 2 delivered (Sum 3): settled sums %v of %d states", pair[0], sums, a.Arena.States)
		}
	}
}
