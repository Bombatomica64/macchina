# Games and exact LP: `game/` and `lp/`

Two standard-library packages for strategy synthesis and quantitative checking on explicit state graphs, built
around OpenAI's *Strongly polynomial linear programming* (November 24 2026). This page says what each solver
guarantees, which parts follow the paper and which are classical reference algorithms, and the two modelling
caveats that matter for Macchina: who the controller is, and how big the explicit arena is.

## The one-paragraph summary

Every answer is exact (`math/big`) and comes with a certificate that a separate, deliberately simple checker
verifies (`lp.Check`, `game.Check`, `game.CheckTropical`). The paper's strongly polynomial machinery (extremal-price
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
| `infeasible` | Farkas `Y` | `Y ≥ 0`, `AᵀY = 0`, `bᵀY < 0` |
| `unbounded` | `X`, ray `D` | `AX ≤ b`, `AD ≤ 0`, `cᵀD > 0` |

Backends:

| Backend | What it is | Faithful? | Complexity |
|---|---|---|---|
| `lp.Simplex` (default) | two-phase dense tableau, Bland's rule, duals from the artificial columns | classical reference | exact; exponential worst case |
| `lp.Certificates` | the paper's certificate pipeline (§3.3–3.4, proof of Theorem 1) over a `SideOracle` | reductions: yes; side oracle: pluggable | that of the oracle |

The `Certificates` backend implements, exactly as in the paper: the homogenized slack space
`C = {(αb − Ax, α)}` and its complement `C⊥ = {(y, −bᵀy) : Aᵀy = 0}`; the side decision at the homogenizing
coordinate; witness-circuit recovery by restricting coordinates to zero while a witness survives, until the
subspace is a line (every restriction is formed from the original input plus the zero list, §3.5); the Farkas
certificate with `|supp y| ≤ 1 + rank A`; mixed strict/weak systems homogenized with `α ≥ 1` and strict slacks
`≥ 1`; the unbounded test on the recession system; and the strictly complementary optimal pair (`b − Ax + y > 0`)
from the single mixed system `Ax ≤ b, y ≥ 0, Aᵀy = c, bᵀy = cᵀx, b − Ax + y > 0`. Tests assert strict
complementarity and the support bound on every vector and random instance.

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

| Objective | Algorithm | Values | Certificate checked by `Check` |
|---|---|---|---|
| `reachability`, `safety` (deterministic, or Random resolved by `Chance`) | linear-time attractor (classical) | 0/1 | `gain_bias` of the mean-payoff encoding, biases in closed form from the attractor ranks (linear time) |
| `reachability`, `safety`, `stochastic_reach` (stochastic) | mean-payoff encoding (paper §6: absorbing target, reward 1) | Max's optimal probability | `gain_bias` |
| `buchi`, `cobuchi`, `parity` (max-parity) | Zielonka (classical); Büchi/co-Büchi as two-priority parity | 0/1 | `parity_regions` |
| `discounted` (`v = ext(w + λv)`, unnormalized) | strategy iteration (default) or the paper's halving (`Method: Halving`) | exact | `bellman` |
| `meanpayoff` (liminf average), deterministic or stochastic | discounted candidates near λ = 1, accepted only with an exact gain/bias proof | exact | `gain_bias` |
| tropical systems (`SolveTropical`) | Corollary 12: the Akian–Gaubert–Guterman mean-payoff game | max-support solution | evaluation + no nonnegative cycle under Min's strategy |

What the certificates mean (the checker fixes the positional strategies and checks only local inequalities and
graph reachability on the induced one-player games):

- `bellman`: the values satisfy the Shapley equations and the strategies attain them; the operator is a
  contraction, so these are the values and the strategies are optimal.
- `gain_bias`: with Max's strategy fixed, `vᵢ ≤ P_a v` and `vᵢ + hᵢ ≤ r_a + P_a h` for every action left to Min
  (Max guarantees at least `v`); with Min's strategy fixed, the reversed inequalities for a second bias (Min
  guarantees at most `v`). Biases are found by one feasibility LP per side.
- `parity_regions`: with Max's strategy fixed, everything reachable from a won vertex is won and every reachable
  cycle has even maximal priority; symmetrically for Min.

Planted-defect tests perturb values and change strategies at single vertices: the checker rejects every change
that makes a strategy suboptimal (any accepted change is re-verified optimal by brute force).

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

`game.FromGraph` builds an arena from an explored state graph (states `0..S−1`, transitions labelled by events)
with a per-event `Classification`:

```go
x, err := game.FromGraph(game.Graph{States: s, Transitions: ts}, game.Classification{
    Owner: func(event string) game.Owner { ... }, // Max only for declared controllable decisions
    Prob:  func(t game.Transition) *big.Rat { ... }, // for Random events, exact
    Priority: func(state int) int { ... },            // optional, for parity
    SelfLoopDeadlocks: false,                         // terminal states should already self-loop
})
sol, err := game.Solve(x.Arena, game.Objective{Kind: game.Reachability, Target: x.Vertices(doneStates)}, game.Options{})
```

A state whose enabled events all have one class becomes a vertex of that owner. A state with mixed classes becomes
a Min vertex (the environment schedules) whose environment events lead directly to their targets and which may
yield to an auxiliary Max vertex (choosing among the controllable events) or an auxiliary Random vertex. The
controller never pre-empts the environment. `x.StateVertex` and `x.EdgeTransition` map back to states and
transitions, so a strategy reads as "in state s, fire event e". Auxiliary steps count as steps for mean payoff
(give them weight 0, as `FromGraph` does, and read averages accordingly).

`Options.Chance` says how qualitative objectives read Random vertices: `Probabilistic` (default: reachability and
safety values are probabilities; Büchi/co-Büchi/parity on stochastic arenas are `ErrUnsupported`), `Adversarial`
(Random resolved by Min: sure winning), `Cooperative` (by Max).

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
- Quantitative stochastic parity (the paper's priority mean payoff) is not implemented.
- The dense `big.Rat` simplex allocates per operation; a fraction-free integer tableau would be several times
  faster for larger LPs.
