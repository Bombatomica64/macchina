package kvasir

import (
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
	"testing"

	"github.com/Bombatomica64/macchina"
)

// Random arenas for the solver against brute force: every positional strategy of the controller, each checked as the
// one-player graph it leaves (the controller has positional winning strategies in all three games, so the controller
// wins from v exactly when one of them wins from v).

func randomArena(r *rand.Rand) *Arena {
	n := 2 + r.IntN(9)
	obs := r.IntN(3)
	a := &Arena{}
	for i := range obs {
		a.Obligations = append(a.Obligations, fmt.Sprintf("o%d", i))
	}
	for v := range n {
		x := GameVertex{Owner: Owner(r.IntN(3)), State: v}
		if x.Owner == Max {
			x.Kind = ChoiceVertex
		} else {
			x.Kind = StateVertex
			x.Settled = r.IntN(4) == 0
		}
		x.Bad = r.IntN(8) == 0
		a.V = append(a.V, x)
		a.Pending = append(a.Pending, uint64(r.IntN(1<<obs)))
		m := 1 + r.IntN(3)
		var out []GameEdge
		for range m {
			e := GameEdge{To: r.IntN(n), Answers: uint64(r.IntN(1 << obs))}
			if r.IntN(2) == 0 {
				e.Answers = 0
			}
			out = append(out, e)
		}
		a.Out = append(a.Out, out)
	}
	a.Init = []int{0}
	return a
}

// onePlayer says, for every vertex, whether the strategy σ (an edge per controller vertex) wins from it: the graph
// σ leaves, searched directly.
func onePlayer(a *Arena, sigma []int, fair Fairness, safe bool) []bool {
	n := len(a.V)
	next := func(v int) []GameEdge {
		if a.V[v].Owner == Max {
			return a.Out[v][sigma[v] : sigma[v]+1]
		}
		return a.Out[v]
	}
	settled := func(v int) bool { return a.V[v].Kind == StateVertex && a.V[v].Settled }
	reachFrom := func(v int) []bool {
		seen := make([]bool, n)
		seen[v] = true
		st := []int{v}
		for len(st) > 0 {
			u := st[len(st)-1]
			st = st[:len(st)-1]
			for _, e := range next(u) {
				if !seen[e.To] {
					seen[e.To] = true
					st = append(st, e.To)
				}
			}
		}
		return seen
	}
	// bad loops: vertices on a cycle avoiding rest (fair, for BusFair) / from which rest is unreachable
	badLoop := make([]bool, n)
	switch fair {
	case StrongFair:
		for v := range n {
			r := reachFrom(v)
			can := false
			for u := range n {
				can = can || r[u] && settled(u)
			}
			badLoop[v] = !can
		}
	default:
		// u is on a bad loop when a cycle through u avoids rest and meets every obligation (BusFair): the vertices
		// that reach u and that u reaches without rest form u's component
		for u := range n {
			if settled(u) {
				continue
			}
			fwd := reachWithout(n, u, next, settled, false)
			bwd := reachWithout(n, u, next, settled, true)
			var comp []int
			for v := range n {
				if fwd[v] && bwd[v] {
					comp = append(comp, v)
				}
			}
			cyclic := false
			var met uint64
			for _, v := range comp {
				met |= ^a.Pending[v]
				for _, e := range next(v) {
					if fwd[e.To] && bwd[e.To] {
						cyclic = true
						met |= e.Answers
					}
				}
			}
			all := uint64(1)<<len(a.Obligations) - 1
			badLoop[u] = cyclic && (fair == Adversarial || met&all == all)
		}
	}
	win := make([]bool, n)
	for v := range n {
		r := reachFrom(v)
		win[v] = true
		for u := range n {
			if r[u] && (badLoop[u] || safe && a.V[u].Bad) {
				win[v] = false
			}
		}
	}
	return win
}

// reachWithout: the vertices reached from (or, back, reaching) u by a path of at least one edge not through rest.
func reachWithout(n, u int, next func(int) []GameEdge, settled func(int) bool, back bool) []bool {
	adj := make([][]int, n)
	for v := range n {
		if settled(v) {
			continue
		}
		for _, e := range next(v) {
			if settled(e.To) {
				continue
			}
			if back {
				adj[e.To] = append(adj[e.To], v)
			} else {
				adj[v] = append(adj[v], e.To)
			}
		}
	}
	seen := make([]bool, n)
	st := []int{u}
	for len(st) > 0 {
		v := st[len(st)-1]
		st = st[:len(st)-1]
		for _, w := range adj[v] {
			if !seen[w] {
				seen[w] = true
				st = append(st, w)
			}
		}
	}
	return seen
}

// bruteForce: the controller wins from v when some positional strategy does.
func bruteForce(a *Arena, fair Fairness, safe bool) []bool {
	n := len(a.V)
	var ctrl []int
	for v := range n {
		if a.V[v].Owner == Max {
			ctrl = append(ctrl, v)
		}
	}
	sigma := make([]int, n)
	win := make([]bool, n)
	for {
		w := onePlayer(a, sigma, fair, safe)
		for v := range n {
			win[v] = win[v] || w[v]
		}
		i := 0
		for ; i < len(ctrl); i++ {
			if sigma[ctrl[i]]++; sigma[ctrl[i]] < len(a.Out[ctrl[i]]) {
				break
			}
			sigma[ctrl[i]] = 0
		}
		if i == len(ctrl) {
			return win
		}
	}
}

func TestSettlementAgainstBruteForce(t *testing.T) {
	for seed := range uint64(3000) {
		r := rand.New(rand.NewPCG(seed, 7))
		a := randomArena(r)
		for _, fair := range []Fairness{Adversarial, BusFair, StrongFair} {
			for _, safe := range []bool{false, true} {
				sol, err := SolveSettlement(a, fair, safe)
				if err != nil {
					t.Fatal(err)
				}
				if err := CheckSettlement(a, sol); err != nil {
					t.Fatalf("seed %d %s safe %v: %v", seed, fair, safe, err)
				}
				if want := bruteForce(a, fair, safe); !slices.Equal(sol.Win, want) {
					t.Fatalf("seed %d %s safe %v: solver %v, brute force %v\n%+v", seed, fair, safe, sol.Win, want, a)
				}
			}
		}
	}
}

// Planted mistakes: a certificate with one winning bit flipped, or a strategy edge moved, fails its check (when the
// change makes it wrong: brute force says so).
func TestTheCertificateCheckerSeesPlantedMistakes(t *testing.T) {
	caught, planted := 0, 0
	for seed := range uint64(2000) {
		r := rand.New(rand.NewPCG(seed, 9))
		a := randomArena(r)
		fair := Fairness(r.IntN(3))
		safe := r.IntN(2) == 0
		sol, _ := SolveSettlement(a, fair, safe)
		v := r.IntN(len(a.V))
		bad := *sol
		bad.Win = slices.Clone(sol.Win)
		bad.Win[v] = !bad.Win[v]
		planted++
		if CheckSettlement(a, &bad) != nil {
			caught++
		} else {
			t.Errorf("seed %d: flipping vertex %d's verdict passed the checker", seed, v)
		}
	}
	t.Logf("%d of %d planted mistakes caught", caught, planted)
}

// No choice point: the game's answers are the existing checkers'. StrongFair is CheckWhole's "comes to rest" (and,
// with Safe, all its conditions); BusFair is System.Check's livelock; the counts of states and steps are
// CheckWhole's; the second checker agrees on whether a state that can't come to rest exists.
func TestWithoutChoicesTheGameIsTheExistingChecks(t *testing.T) {
	compared, live, counters := 0, 0, 0
	for seed := range seeds {
		sys := rsystem(seed)
		if !small(sys) {
			continue
		}
		rep, _ := CheckWhole(Whole{Workers: 1}, sys)
		a, err := BuildArena(Game[rworld]{Sys: sys}, false)
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		if a.Arena.States != rep.States || a.Transitions != rep.Edges {
			t.Fatalf("seed %d: arena %d states %d steps, CheckWhole %d %d", seed, a.Arena.States, a.Transitions, rep.States, rep.Edges)
		}
		for _, safe := range []bool{false, true} {
			sol, err := SolveSettlement(&a.Arena, StrongFair, safe)
			if err != nil {
				t.Fatal(err)
			}
			if err := CheckSettlement(&a.Arena, sol); err != nil {
				t.Fatalf("seed %d: %v", seed, err)
			}
			want := !slices.Contains(rep.Broken, "comes to rest")
			if safe {
				want = len(rep.Broken) == 0
			}
			if got := sol.Wins(&a.Arena); got != want {
				t.Fatalf("seed %d safe %v: the game says %v, CheckWhole broke %q", seed, safe, got, rep.Broken)
			}
		}
		// a loss comes with the environment's play, stepped through the reducers and replayed (record)
		for _, safe := range []bool{false, true} {
			ans, err := Settle(Game[rworld]{Sys: sys}, SettleQuestion{Fair: StrongFair, Safe: safe})
			if err != nil {
				t.Fatalf("seed %d: %v", seed, err)
			}
			if !ans.Wins && (ans.Counter == nil || len(ans.Counter.Trace) == 0 && len(ans.Counter.Steps) > 0) {
				t.Fatalf("seed %d: lost without a counterexample", seed)
			}
			if ans.Wins && ans.Policy == nil {
				t.Fatalf("seed %d: won without a policy", seed)
			}
			counters++
		}
		nrep, _ := CheckNaive(Naive{}, sys)
		sol, _ := SolveSettlement(&a.Arena, StrongFair, false)
		if sol.Wins(&a.Arena) != (nrep.Stuck == 0) {
			t.Fatalf("seed %d: the game and the second checker disagree (stuck %d)", seed, nrep.Stuck)
		}
		compared++

		if seed%3 != 0 {
			continue // System.Check is the slow part: a third of the systems
		}
		la, err := BuildArena(Game[rworld]{Sys: sys, MaxStates: 20_000}, true)
		if err != nil && strings.Contains(err.Error(), "MaxStates") {
			continue // the liveness exploration of a large one: System.Check would take minutes
		}
		if err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		lsol, _ := SolveSettlement(&la.Arena, BusFair, false)
		if err := CheckSettlement(&la.Arena, lsol); err != nil {
			t.Fatalf("seed %d: %v", seed, err)
		}
		_, cerr := sys.Check()
		livelock := cerr != nil && strings.Contains(cerr.Error(), macchina.CheckLivelock+":")
		if cerr != nil && strings.Contains(cerr.Error(), "not all explored") {
			continue
		}
		if !lsol.Wins(&la.Arena) {
			c, err := la.Counter(Policy{}, SettleQuestion{Fair: BusFair})
			if err != nil || c == nil || c.LoopFrom < 0 {
				t.Fatalf("seed %d: the bus-fair loss has no fair loop: %v", seed, err)
			}
		}
		if lsol.Wins(&la.Arena) == livelock {
			t.Fatalf("seed %d: the bus-fair game says %v, System.Check: %v", seed, lsol.Wins(&la.Arena), cerr)
		}
		live++
	}
	t.Logf("compared %d systems with CheckWhole and the second checker, %d with System.Check's liveness; %d answers with their evidence", compared, live, counters)
}

// CheckWhole passing implies the strong-fair game won: AG EF rest over the whole graph (the controller's vertices
// taken every way, as CheckWhole takes them) means the controller choosing at random wins almost surely, and then a
// positional policy does too. The converse fails (the demo).
func TestCheckWholePassingImpliesTheStrongFairGameWon(t *testing.T) {
	implied := 0
	for seed := range uint64(3000) {
		r := rand.New(rand.NewPCG(seed, 21))
		a := randomArena(r)
		for _, safe := range []bool{false, true} {
			// the controller's vertices as everyone's: what CheckWhole sees
			all := *a
			all.V = slices.Clone(a.V)
			for v := range all.V {
				if all.V[v].Owner == Max {
					all.V[v].Owner = Min
				}
			}
			whole, _ := SolveSettlement(&all, StrongFair, safe)
			game, _ := SolveSettlement(a, StrongFair, safe)
			for v := range a.V {
				if whole.Win[v] && !game.Win[v] {
					t.Fatalf("seed %d safe %v vertex %d: every choice settles, yet the controller loses", seed, safe, v)
				}
				if whole.Win[v] {
					implied++
				}
			}
		}
	}
	t.Logf("%d vertices where the whole graph settles", implied)
}
