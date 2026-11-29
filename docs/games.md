# Games and exact LP: `game/` and `lp/`

Two standard-library packages for strategy synthesis and quantitative checking on explicit state graphs, built
around OpenAI's *Strongly polynomial linear programming* (November 24 2026). This page says what each solver
guarantees, which parts follow the paper and which are classical reference algorithms, and the two modelling
caveats that matter for Macchina: who the controller is, and how big the explicit arena is.

## The one-paragraph summary

Every answer is exact (`math/big`) and comes with a certificate that a separate, deliberately simple checker
verifies (`lp.Check`, `game.Check`, `game.CheckTropical`). The checkers take the question from the caller, validate
it (problem shape, arena, objective) and return errors, never panics, on malformed input. The paper's strongly polynomial machinery (extremal-price
search, calibration, logarithmic compression) is *not* executable at any size (its constants give at least 2^76
probes already at N = 1 and coefficients of about 10^19 bits at N = 31), so it is never on the default path: where
the paper's reductions are practical they are implemented faithfully, and the one impractical component, the side
oracle, is a pluggable interface whose paper implementation returns `ErrUnsupported` and whose reference
implementation is an exact Bland-rule simplex. Nothing in these packages is labelled strongly polynomial.

## `lp`: exact linear programming

Canonical form (shared with the Rust implementation, `spec/CONVENTIONS.md`): maximize `cᵀx` subject to `Ax ≤ b`,
`x` free. `lp.Solve(p, lp.Options{...})` returns a `Result` with one of:

| Status | Certificate | `lp.Check` verifies |
|---|---|---|
| `optimal` | `X`, `Y`, `Value` | `AX ≤ b`, `Y ≥ 0`, `AᵀY = c`, `bᵀY = cᵀX = Value` |
| `infeasible` | Farkas `Y` | `Y ≥ 0`, `AᵀY = 0`, `bᵀY < 0`, `|supp Y| ≤ rank A + 1` (CONVENTIONS changelog item 2) |
| `unbounded` | `X`, ray `D` | `AX ≤ b`, `AD ≤ 0`, `cᵀD > 0` |

Backends:

| Backend | What it is | Faithful? | Complexity |
|---|---|---|---|
| `lp.Simplex` (default) | two-phase dense tableau, Bland's rule, duals from the artificial columns; a Farkas vector is reduced to support `≤ rank A + 1` (exact Carathéodory steps on the support's `[A b]` columns) | classical reference | exact; exponential worst case |
| `lp.Certificates` | the paper's certificate pipeline (§3.3–3.4, proof of Theorem 1) over a `SideOracle` | reductions: yes; side oracle: pluggable | that of the oracle |

The `Certificates` backend implements, exactly as in the paper: the homogenized slack space
`C = {(αb − Ax, α)}` and its complement `C⊥ = {(y, −bᵀy) : Aᵀy = 0}`; the side decision at the homogenizing
coordinate; witness-circuit recovery by restricting coordinates to zero while a witness survives, until the
subspace is a line (every restriction is formed from the original input plus the zero list, §3.5); the Farkas
certificate with `|supp y| ≤ 1 + rank A`; mixed strict/weak systems homogenized with `α ≥ 1` and strict slacks
`≥ 1`; the unbounded test on the recession system; and the strictly complementary optimal pair (`b − Ax + y > 0`)
from the single mixed system `Ax ≤ b, y ≥ 0, Aᵀy = c, bᵀy = cᵀx, b − Ax + y > 0`. Tests assert strict
complementarity (this backend) and the support bound (both backends) on every vector and random instance.

`lp.Check` also validates the problem (a ragged or incomplete `A`, `b`, `c` is an error) and enforces the support
bound with its own exact rank. `lp/check_test.go` breaks one checker condition per case; against `lp`'s own tests
every source mutant of `lp/check.go` in `audit/mutants` is killed except one equivalent (counting only positive
support entries, after `y ≥ 0` was checked).

Measured limits of `lp.Certificates` (shared server, `go test -bench`, random feasible bounded LPs with `m = 2n`
rows of 8-bit entries, reference oracle): n = 1: 21 ms, n = 2: 0.3 s, n = 4: 4 s, n = 5 and 6: 24-26 s, n = 8:
59 s (17,000 pivots, 3·10⁷ rational operations); the simplex takes 0.5 ms, 7 ms, 128 ms and 1.8 s at n = 2, 4, 8,
12. Every side decision and every witness restriction is a full simplex phase 1, so the backend is for checking the
paper's reductions on small inputs, not for the LPs the game solvers build (they use `lp.Simplex` by default).

The side oracle answers "does the subspace contain `v ≥ 0` with `vᵢ > 0`?":

- `lp.SimplexSides` (default, **reference**): phase 1 of the Bland simplex on `{v ≥ 0, Kv = 0, vᵢ = 1}`.
- `lp.PriceSearchSides` (**the paper's oracle, not implemented**): returns `ErrUnsupported`. The paper answers
  label queries by Theorem 2 (recursive markets of experts) on bases calibrated by Theorem 3 (reciprocal scaling,
  Frank–Tardos rounding, LLL scales). Even shrunken constants would void the guarantees, and there is no
  executable reference to test an implementation against.

Also in `lp`: `DetNewton`, the paper's division-free determinant (Newton's identities on the integer-scaled matrix,
one division at the end), tested against elimination; a Cramer's-rule line generator built on it, tested to span
the same line as the elimination one; strict fixture parsing (`ParseRat` rejects decimals, `+`, `-0`, unreduced
fractions: inputs are never coerced); and `Stats` (rational operations, pivots, oracle calls, maximum bit length
`bitlen(num) + bitlen(den)` of any counted intermediate).

## `game`: explicit games

An `Arena` has `Max` (controller), `Min` (environment) and `Random` vertices; Random edges carry exact
probabilities that `Validate` requires to be positive and to sum to exactly 1; every vertex needs an outgoing edge.
`game.Solve(arena, objective, options)` returns values for Max at every vertex, a positional strategy for each
player that is optimal from every vertex, and a certificate; `Solve` runs `Check` on its own result before
returning it.

`game.Check(arena, objective, chance, solution)` checks a solution as the answer to the caller's question: it
validates the arena (`Validate`: probabilities positive and exactly 1, every vertex with a move) and the objective
(known kind, target vertices of the arena, `λ ∈ (0,1)` for discounted), requires the solution's echoed `Objective`
(target compared as a set) and `Chance` to be that question, and reads nothing about the question from the
solution. `chance` matters only for the qualitative objectives, as `Options.Chance`. `ParseSolution` rejects a
strategy entry naming a non-successor (also at forced vertices), an unknown vertex or one of the other owner.

| Objective | Algorithm | Values | Certificate checked by `Check` |
|---|---|---|---|
| `reachability`, `safety` (deterministic, or Random resolved by `Chance`) | linear-time attractor (classical) | 0/1 | `gain_bias` of the mean-payoff encoding, biases in closed form from the attractor ranks (linear time) |
| `reachability`, `safety`, `stochastic_reach` (stochastic) | mean-payoff encoding (paper §6: absorbing target, reward 1), then as mean payoff | Max's optimal probability | `gain_bias` |
| `buchi`, `cobuchi`, `parity` (max-parity) | Zielonka (classical); Büchi/co-Büchi as two-priority parity | 0/1 | `parity_regions` |
| `buchi` on stochastic arenas, `Chance: AlmostSure` | attractor algorithm for almost-sure Büchi (classical) | 1 = Max wins with probability 1 | `almost_sure_buchi` |
| `discounted` (`v = ext(w + λv)`, unnormalized) | strategy iteration (default) or the paper's halving (`Method: Halving`) | exact | `bellman` |
| `meanpayoff` (liminf average), deterministic or stochastic | no cycle but self-loops: backward induction; otherwise discounted candidates near λ = 1, accepted only with an exact gain/bias proof | exact | `gain_bias` |
| tropical systems (`SolveTropical`) | Corollary 12: the Akian–Gaubert–Guterman mean-payoff game | max-support solution | evaluation + no nonnegative cycle under Min's strategy |

What the certificates mean (the checker fixes the positional strategies and checks only local inequalities and
graph reachability on the induced one-player games):

- `bellman`: the values satisfy the Shapley equations and the strategies attain them; the operator is a
  contraction, so these are the values and the strategies are optimal.
- `gain_bias`: with Max's strategy fixed, `vᵢ ≤ P_a v` and `vᵢ + hᵢ ≤ r_a + P_a h` for every action left to Min
  (Max guarantees at least `v`); with Min's strategy fixed, the reversed inequalities for a second bias (Min
  guarantees at most `v`). The solver first tries, without any LP, `h = hb + M·v` with `hb` the bias of the
  strategy pair's Markov chain (it satisfies the second optimality equation when the free player's response is
  Blackwell optimal) and `M` the least rational that fixes the gain-worsening actions; otherwise one feasibility LP
  per strongly connected component of the side's action graph, downstream biases fixed (closed form for single
  vertices).
- `almost_sure_buchi`: per vertex a level (0 = won; `k` = removed in round `k`) and a rank. With Max's strategy
  fixed the won region is closed and reaches the target with positive probability whatever Min does (the checker's
  own attractor computation); each lost level is a target-free trap that Min keeps closed (Max may only drop to a
  lower level) plus a region whose Min edge, some Random edge and every Max edge descend in rank. By induction on
  the level, Max loses with positive probability.
- `parity_regions`: with Max's strategy fixed, everything reachable from a won vertex is won and every reachable
  cycle has even maximal priority; symmetrically for Min.

Planted-defect tests perturb values and change strategies at single vertices: the checker rejects every change
that makes a strategy suboptimal (any accepted change is re-verified optimal by brute force). `game/check_test.go`
breaks one condition per case (wrong or invalid question, invalid arena, shapes, certificate kinds); against
`game`'s own tests every source mutant of `game/certificate.go` in `audit/mutants` is killed except the two the
audit classified as equivalent for soundness (g25: region closure, implied by the two cycle checks; g29: Random
vertices kept on both sides of `parity_regions`, which then checks sure winning).

**Exact evaluation is sparse.** Every policy evaluation (`(I − λP)v = r`, chain gains and biases) is Gaussian
elimination on sparse rows with diagonal pivots in Markowitz order, class by class (safe on the strictly diagonally
dominant discounted systems and on the M-matrices of chains; a zero pivot falls back to dense elimination), and the
mean-payoff reduction warm-starts each discount from the previous strategies. **Arenas without cycles but
self-loops** (kvasir's finite budgets) skip the discounted reduction: mean payoff, and reachability, safety and
stochastic reachability through their encoding, are solved by exact backward induction (a self-loop counts its own
weight, a Random vertex leaves its loops with probability 1) whenever `Method` is `StrategyIteration`;
`Stats.Acyclic` reports it, and the acyclicity test (the topological sort) is tested against an independent
depth-first search. Method `Halving` always keeps the paper's route.

Measured on kvasir's 2-tick demo arena (2678 vertices, 5446 edges; shared server, one test, `GOMAXPROCS=4`):

| question | before (dense evaluation, two whole-arena bias LPs) | now |
|---|---|---|
| stochastic reachability, `Solve` | 8 min 56 s (78 % in the bias LPs; kvasir measured 10 min 33 s) | 0.66 s strategy iteration, 0.13 s backward induction (taken: acyclic) |
| mean payoff (cycles through a restart hub), `Solve` | kvasir measured 5 min 15 s | 0.93 s, no LP |
| the same through kvasir's `GameSolver` | 10 min 33 s / 5 min 15 s | 85 ms / 0.89 s |
| 1-tick arena (109 vertices), reachability / mean payoff | 100 ms / 291 ms | 1.5 ms / 12 ms |

### Paper-faithful versus reference, for games

- **MDP evaluation by LP** (§6.2, fixed discount): `min Σx s.t. x ≥ r_a + B_a x` for the maximizer, `max Σx s.t.
  x ≤ r_a + B_a x` for the minimizer, best responses read from tight actions. Faithful; it is how `Halving`
  computes policy guarantees.
- **Gap halving** (§6.3): policy guarantees `L ≤ v ≤ U` from the two MDPs, three clipped updates from the midpoint
  with radii `W/4, W/8, W/16`, then one clipped solve on each side to extract new policies; we assert the width at
  least halves every round and stop exactly at `W = 0`. The clipped equation
  `uᵢ = [ext_a (r_a + B_a y − yᵢ + P_a u)]_{−H}^{H}` is where the paper calls Proposition 11 (price search on the
  contraction); here a floating-point Krasnoselskii–Mann iteration only *proposes* a cell (one attaining action per
  state and a clip status), and the fixed point is computed *exactly* by the cell LP of Corollary 10 and verified.
  If no cell is found within the budget the solver returns `ErrUnsupported`, never an approximation.
- **Halving near λ = 1, measured**: on the audit's 5-vertex deterministic game at λ = 99999/100000 the halving
  solver gives up after 48 s (`ErrUnsupported`, cell not located; strategy iteration: milliseconds), and on
  kvasir's 1-tick demo arena it reports `ErrUnsupported` (Proposition 11); on the 2-tick arena (2678 vertices) it
  was killed by a 12 GB memory cap after 10 min 46 s, where strategy iteration takes 147 ms and 5.4 s. The
  mean-payoff reduction runs it at such discounts. Use it to exercise the paper's algorithm on small arenas, not for
  answers on large ones.
- **Mean payoff**: the paper's Blackwell route (the symbolic LP over `Q(t)`, §6.2–6.3, and the Gimbert–Zielonka
  transfer) is not implemented. Reference route: strategy iteration (or halving) at discounts `1 − 1/(n 2^k)` (and
  the Zwick–Paterson discount `1 − 1/(4n³W)` on deterministic arenas, which is known to suffice), a candidate
  accepted only when its exact multichain gain admits a `gain_bias` certificate. On stochastic arenas termination
  relies on Blackwell optimality within 48 tried discounts; past that the solver says `ErrUnsupported`.
- **Strategy iteration, attractors, Zielonka, the tropical Bellman–Ford**: classical.
- **Brute force** (`oracle_test.go`): enumeration of all positional strategy pairs with exact Markov-chain
  evaluation, the test oracle for every objective on small random arenas.

### What the paper proves, and what it does not

- Deterministic arenas: strongly polynomial (rewards, discounts and weights may be arbitrary reals).
- One player (MDPs): strongly polynomial even with arbitrary real probabilities.
- **Two-player stochastic games are not strongly polynomial in the paper**: the step bound is polynomial in the
  arena *and the bit lengths of the transition probabilities* (polynomial bit time on binary rational input; this
  covers simple stochastic games). Removing the dependence on probability bits is one of the paper's open
  questions.
- None of these bounds transfers to this code, whose cell location and side oracle are not the paper's.

## Controller versus environment: who is Max?

A Macchina reducer is deterministic: `Step(state, event)` has one successor. It exposes **no controller choices**:
every event the explorer tries (host facts, deliveries, failures, crashes, ticks) is something the world does to
the system. In a game reading those are **Min's** moves. A move belongs to **Max** only when the model explicitly
declares a decision controllable: a policy the system may choose (retry or give up, which consumer takes a queue,
a backoff), named as such in the event classification. Making an uncontrolled event Max's would synthesize a
"strategy" that commands the environment, and every verdict built on it would be wrong. When in doubt an event is
Min's: that is the conservative reading (a property won against a stronger environment holds against the real
one). Random is for events with a *known exact* distribution; a fault with unknown frequency is Min's.

`game.FromGraph` builds an arena from an explored state graph (states `0..S−1`, transitions labelled by events),
classified per event name or per transition:

```go
x, err := game.FromGraph(game.Graph{States: s, Transitions: ts}, game.Classification{
    Owner: func(event string) game.Owner { ... },    // Max only for declared controllable decisions
    Prob:  func(t game.Transition) *big.Rat { ... }, // for Random events, exact
    // or, per transition (replaces Owner and Prob; for events whose name does not decide the class):
    // Transition: func(i int, t game.Transition) game.Class { return game.Class{Owner: ..., Group: ..., Prob: ...} },
    Priority: func(state int) int { ... },            // optional, for parity
    SelfLoopDeadlocks: false,                         // terminal states should already self-loop
})
sol, err := game.Solve(x.Arena, game.Objective{Kind: game.Reachability, Target: x.Vertices(doneStates)}, game.Options{})
```

A state's transitions fall into classes, one per (owner, group), all Min transitions together (`Class.Group`
names the decision or the chance draw a transition belongs to: kvasir's two members answering commands in one state
are two Random groups). A state with one class becomes a vertex of that owner. A state with several becomes a Min
vertex (the environment schedules) whose Min transitions lead directly to their targets and which may yield
(`yield:<owner>[:<group>]`, weight 0) to one auxiliary vertex per Max or Random class; each Random group's
probabilities must sum to exactly 1. The controller never pre-empts the environment. `x.StateVertex` and
`x.EdgeTransition` map back to states and transitions, so a strategy reads as "in state s, fire event e".
Auxiliary steps count as steps for mean payoff (they have weight 0; read averages accordingly).

`Options.Chance` says how qualitative objectives read Random vertices: `Probabilistic` (default: reachability and
safety values are probabilities; Büchi/co-Büchi/parity on stochastic arenas are `ErrUnsupported`), `Adversarial`
(Random resolved by Min: sure winning), `Cooperative` (by Max), `AlmostSure` (probabilities kept; Büchi value 1
where Max wins with probability 1, 0 where Min makes Max lose with positive probability; the other objectives are
`ErrUnsupported` under it).

## Explicit versus succinct

Every bound and every running time here is in the size of the **explicit** arena: its vertices and edges (and, for
stochastic games, the probability bits). For Macchina the explicit arena is the state graph the explorer builds, and
that graph is exponential in the Go model (a product of every component's state, queue contents and budgets).
"Polynomial" therefore means polynomial in a number that is itself exponential in the program. The usual remedies
of `GUIDE.md` (worlds with only the models they are about, stages, compact fingerprints) apply before a game is
built; a game is solved on the graph the exploration already produced, not instead of it.

## Fixtures and the shared vectors

`lp.ParseProblem`, `game.ParseGame`, `game.ParseTropical` read the shared fixture format; `lp.Result.MarshalJSON`,
`game.SolutionJSON` and `game.TropicalResult.MarshalJSON` write the shared outcome format, and `game.ParseSolution`
reads another implementation's outcome so its certificate can be checked here. `testdata/splp/` vendors the 87
vectors of `spec/vectors` (LP, games, tropical); the tests solve every one with every applicable backend and method,
compare values (and unique optima) exactly, check our certificates, and check that each vector's own expected
certificate passes our checkers.

## Open problems

- The paper's side oracle (Theorems 2–3) and Proposition 11 are not implemented; both are galactic. A research
  harness with shrunken constants (marked "guarantee: none") could exercise their data flow on N ≤ 2.
- The halving solver's clipped fixed point is located heuristically (exactness is verified, termination of the
  search is not guaranteed); an exact reference (strategy iteration on the clipped game with ±H stop options)
  would remove the float step.
- Mean payoff on stochastic arenas relies on Blackwell optimality being reached among the tried discounts; a
  direct multichain strategy-improvement or the paper's symbolic `Q(t)` LP would make termination unconditional.
- Quantitative stochastic parity (the paper's priority mean payoff) is not implemented; of the qualitative
  stochastic questions only almost-sure Büchi is (co-Büchi, parity and positive-probability winning are not).
- The dense `big.Rat` simplex allocates per operation; a fraction-free integer tableau would be several times
  faster for larger LPs. The game solvers avoid it on the common path (LP-free biases, sparse evaluation), but
  the per-component bias LP fallback, the halving solver's MDP LPs and the `Certificates` backend still use it.
