# Games on kvasir: what the controller can guarantee

An optional layer on top of kvasir (`kvasir/game_*.go`). Nothing in `Check`, `CheckWhole`, `CheckStage`,
`System.Check` or the second checker changes: a model that never declares a choice point is checked exactly as before,
and the layer is only reached through its own functions (`Settle`, `BuildArena`, `SolveSettlement`,
`SuccessProbability`, `RetryOverhead`).

The existing checks answer "does every configuration work?". The game layer answers "can the production system be
configured so that it works, against everything the environment may do?", returns that configuration (a policy a host
can be given), and, when the answer is no, the environment's play, stepped through the real reducers.

## 1. Controllability: who decides what

A reducer is deterministic: from its state and its input it computes its outputs, so it exposes no choice. A System
explores the environment's choices: which queued event is delivered next (JetStream), how each command comes out
(`Effect`'s outcomes, failures included), crashes, the outside's events (`Env`). In the game they all belong to the
environment (Min), and nothing ever moves from the environment to the controller.

The controller's decisions are declared, one by one, as **choice points**: the reducer asks

```go
kvasir.Choose("recovery", obs{Kind: "transient", Attempts: s.Attempts}, "retry", "compensate", "abort")
```

where the production code consults a policy (retry or compensate, which worker, which recovery action, which retry
strategy). The answer is the fact named by the chosen alternative and nothing else. `obs` is the whole of what the
decision may depend on, the controller's observation. In production the host answers the choice point with
`Policy.Answer(consumer, out)`, looking the policy up by `PolicyKey{Consumer, Point, Obs}` (the consumer's queue name:
pods of one consumer run one policy). The member's `Effect` answers a choice with `kvasir.ChoiceOutcomes(w, o)` and the
consumer's `Answers` with `kvasir.ChoiceAnswers(o)`.

What the arena builder refuses (an error, never a silent coercion):

- an alternative named `error`, `fail`, `wait`, `published` or `deliver`, or one answered with a fact that
  `System.Fault` calls a failure (asked of the fact the choice really answers, its data included): a failure is the
  environment's;
- a choice answered with data (a host answers with the alternative alone: `Policy.Answer`);
- a choice whose explored outcomes are not exactly its alternatives in order, or that changes the world, or that counts
  as a fault: the environment can't interfere in a choice, and a choice only answers;
- an alternative never explored.

For every existing checker a choice point is a command like any other, its alternatives its outcomes: they explore
every alternative, so they answer for every policy at once.

A **set of candidate policies** is expressed the same way: a choice point at the start of a run whose alternatives
are the candidate policies (an observation with nothing in it makes the choice global).

## 2. The arena

`BuildArena(Game{Sys, Probabilities, Assumption}, live)` explores the System (the same steps as `CheckWhole`; the
counts of states and steps are `CheckWhole`'s, tested) and lays out:

| vertex | owner | edges |
|---|---|---|
| a state of the System | Min (the bus, the outside) | one per step; a step answering a choice point or an assumed distribution goes through the vertex below |
| a choice point being answered by a member in a state | Max | one per alternative |
| a command with an assumed distribution being answered in a state | Random | one per outcome, with its probability |

`live` builds it as `System.Check`'s liveness exploration does (failures counted, at most `Faults`). The initial
vertices are the initial states, each once: a world repeated in `System.Initial` is one state, as in `CheckWhole` and
`System.Check`.

**Probabilities** are given only explicitly (`Game.Probabilities`: command name, fact, an exact rational written `n`
or `n/d` in decimal digits, like `"1/20"`; a leading zero is decimal, as written, and signs, `0x`, `_`, decimals and
exponents are refused), labelled as assumptions (`GameArena.Assumptions`, reported with every quantitative answer, with `Game.Assumption`, the
source), never inferred from production data. Checked: positive exact rationals summing to exactly 1; wherever the
command is answered its outcomes are exactly the listed facts, each once (a fault bound that takes failures away in a
state is reported, not renormalised). A command not listed stays adversarial. A distribution for a choice point
(`choose:<point>`) is refused: a choice is the controller's, never chance.

**The fairness obligations** of the bus are on the arena: `queue:<q>` (queue q is served: open while q is not empty,
answered by a delivery from q, by any pod that takes from it; per queue, not per event: an event may wait for ever while
others of its queue are redelivered) and `run:<m>` (m's run takes its next step: open while m runs, answered by
m's next answer or a crash).

The arena is **explicit**: every state of the System is a vertex, identified by its exact bytes (a hash picks the
candidates, each compared byte for byte: no fingerprints) and kept with its queues packed, each run of the same event
once (`GameArena.State` unpacks it). See section 8.

## 3. Three questions about "comes to rest"

Write Settled for "nothing queued, nothing running".

1. **AG EF Settled** (`CheckWhole`'s "comes to rest"): from every reachable state, some continuation reaches rest. It is
   a property of the whole graph, every choice point taken every way. Equivalently: every run under strong transition
   fairness (every step enabled infinitely often is taken infinitely often) visits rest infinitely often.
2. **Every fair execution settles** (`System.Check`'s livelock check): no run that meets the bus's fairness (every
   non-empty queue served, every run stepped) and has finitely many failures (`Faults`) avoids rest for ever.
3. **The controller can force settlement** (the game): there is a policy such that every run the environment can make,
   under the stated fairness, visits rest infinitely often (and, with `Safe`, never breaks an invariant or a settled
   condition).

`SettleQuestion.Fair` picks the environment of question 3:

| Fairness | the environment | equals, without choice points |
|---|---|---|
| `StrongFair` | strong transition fairness of every environment and chance edge | 1, `CheckWhole` (with `Safe`: all of `CheckWhole`'s conditions) |
| `BusFair` (arena built live) | every queue obligation (per queue, not per event) and run obligation met infinitely often; faults ≤ `Faults` | 2, `System.Check`'s livelock |
| `Adversarial` | anything | (stronger than both) |

With choice points, 1 and 2 treat the controller's choices as they treat the environment's: every reachable state
under every policy counts, so a state that only a bad policy reaches can break them; the game asks for **one** policy
that works. If `CheckWhole` passes, the game with `StrongFair` is won (a policy picking uniformly at random wins with
probability 1 in the MDP, and in an MDP a pure positional policy then also wins almost surely; tested on random
arenas); the converse fails, which is the game's point: the demo's `CheckWhole` finds a listing planned and left (a
policy that retries a rejected listing until dead letter), and the game finds the policy that never does.

### The objectives and the reductions

The controller's objective is GF Settled (a state at rest with nothing left to do loops on itself, so a run that
ends at rest satisfies it), and with `Safe` also G ¬Bad.

- **Adversarial**: a Büchi game. Solved by the classical iteration of attractors (O(n·m)).
- **BusFair**: the environment wins a play that eventually avoids rest and meets every obligation infinitely often (or
  reaches a bad state): FG ¬Settled ∧ ⋀_c GF F_c, with F_c "c not pending, or answered by the edge taken", exactly
  `macchina`'s definition of a fair cycle. The controller's objective, GF Settled ∨ ⋁_c FG ¬F_c, is a Rabin
  condition, so the controller has positional winning strategies. Solved by growing the environment's region: in what
  is left, the controller's attractor to rest; in the rest, for each obligation, the region where the environment
  cannot force it (the controller keeps it pending for ever: won), until none is left, which is the environment's core;
  the environment's attractor of that core joins its region (O(k·n²·m) worst case, k obligations).
- **StrongFair**: strong transition fairness on the environment's edges is replaced by probabilities. For ω-regular
  objectives on finite arenas, the controller wins against every strongly transition-fair environment exactly when it
  wins with probability 1 once those vertices are random with any positive probabilities (Pnueli's "extreme fairness",
  1983; for games, Banerjee, Majumdar, Mallik, Schmuck and Soudjani, "A direct symbolic algorithm for solving stochastic
  Rabin games", TACAS 2022, and the later work on extended fairness assumptions). So the question is almost-sure Büchi in an MDP (every non-controller vertex random):
  Win = νY. μX. Y ∩ [(Settled ∩ APre(Y)) ∪ PPre(Y, X)], APre(Y): Max some edge into Y, Random every edge into Y;
  PPre(Y, X): Max some edge into X, Random every edge into Y and some into X. Pure positional strategies suffice. Bad
  states start outside Y (safety against fair edges is safety against adversarial ones: a fair environment may still
  take the bad edge).

No LP is needed for any qualitative question, and none is used. Quantitative values need one (section 5).

## 4. Evidence: certificates, policies, counterexamples

**Certificates.** `CheckSettlement` shares nothing with the solver but the arena:

- *winning*: the strategy fixed, every vertex reachable from the winning region is in it and not bad; Adversarial: no
  cycle avoiding rest; BusFair: no strongly connected set avoiding rest that meets every obligation; StrongFair: rest
  reachable from every reachable vertex (a finite Markov chain);
- *losing*: Adversarial and BusFair, the environment's region in layers (bad states; then cores, where it keeps the play
  away from rest and brings each obligation on by decreasing ranks, and attractor parts with ranks), each vertex's
  condition read off its own edges; StrongFair, the round of the outer fixpoint that removed each vertex, checked to be a
  pre-fixpoint of that round's inner fixpoint (which bounds the winning region from above; the strategy check bounds it
  from below).

**Policies.** A strategy chooses per vertex, a vertex being a whole System state; production chooses per `PolicyKey`.
`Settle` reads the strategy as a policy when it chooses alike at every vertex of one key it can reach (then the policy
agrees with the strategy wherever the play goes, and wins); checks it (`CheckPolicy`: the environment's game against
it, solved and certified). Otherwise it enumerates the memoryless observation-based policies, each a game of the
environment alone (synthesis with imperfect information is NP-hard for memoryless observation-based policies, EXPTIME
with memory):

- the pure ones (one alternative per key; their number, the product of the keys' alternatives, bounded by
  `MaxPolicies`). Past `MaxPolicies` the strategy read as a policy (at each key, its choice at the first winning vertex)
  is checked and returned when it wins (`PolicySource` "best effort").
- under `StrongFair`, when no pure one wins, the randomized ones (`RandomPolicy`: per key a support the host picks
  among at random, with any positive probabilities; `CheckRandomized`). Only the supports matter for an almost-sure
  objective, so enumerating each key's non-empty subsets is exact for memoryless policies; a randomized policy can win
  where every pure one loses (a wrong call retried, the observation not saying which call is right:
  `TestAuditRandomizedObservationPolicyWinsWhereSettleFindsNone`). Under `Adversarial` and `BusFair` randomizing can't
  help: the controller must win every play, and the plays of a randomized policy include those of the pure policy that
  always picks one alternative of each support.

"No policy" therefore means no memoryless observation-based policy (of the classes `PolicySource` names as tried); a
policy with memory, or one that observes more, might still win. The perfect-information answer stays an upper bound and
is reported.

**Counterexamples.** When no policy is found, `Settle` returns the environment's play against the best-effort policy (the
strategy where it wins, the first alternative elsewhere): a path to a bad state, or a lasso whose loop avoids rest
(Adversarial), avoids rest and meets every obligation (BusFair: every non-empty queue served, so another event of a
served queue may starve in it), or stays where rest can't be reached (StrongFair). It is
stepped through the System's reducers with `macchina.Recorder`, each step checked to reach the arena's state, and the
record replayed with `macchina.Replay` (no divergence allowed): the code's own path. `Counter(policy, q)` gives the
environment's play against any given policy. The environment's full winning strategy (it may need memory against all
policies) is the loss certificate, not a single trace.

## 5. Quantitative questions

- `SuccessProbability(a, success, opt)`: the probability the controller guarantees that the System ends at rest (the
  outside done) in a world where `success` holds, chance following the stated distribution, everything else (delivery
  order, crashes, undistributed outcomes) adversarial: a simple stochastic game, max over policies, min over the
  environment.
- `RetryOverhead(a, cost, opt)`: the worst-case long-run cost per System step, `cost` per step (`Redeliveries`: a
  delivery of an event that failed before). A run that ends at rest starts again from an initial world, so the long
  run is over cycles; chance is the environment here (worst case). A mean-payoff game in which every System step is
  exactly two edges (a plain step through a vertex of its own; a step through a choice or chance vertex is two edges
  already) and a restart none: a step into a state at rest with nothing left goes to a hub, the environment's, whose
  edges are the first halves of the initial states' steps. So the mean per edge is the mean per step (cost 1 on every
  step gives 1: `TestAuditRetryOverheadIsPerArenaEdge`). An initial world with no step is left out of the restart (it
  adds neither step nor cost); with none taking a step the question is an error.
- `QuantOptions.Among`: a settlement game solved on the same arena; the controller keeps to the moves that stay in its
  winning region, and a policy is returned only if `CheckPolicy` passes against Among's question. Without cycles but at
  rest, staying in the region is keeping the guarantee and `Value` is the best a guarantee-keeping strategy achieves;
  with cycles staying is necessary, not sufficient, and `Value` is an upper bound (a strategy that stays may still
  lose: `TestAuditAmongWithCyclesReturnsALosingPolicyUnchecked`).
- Policies as in section 4, pure and memoryless: `PolicyValue` is the best pure memoryless observation-based policy's
  guarantee (randomizing, or memory, can do better for a quantity, up to `Value`). The enumeration branches on a key
  only where the play under the choices made so far reaches one of its vertices, and there only on the alternatives
  that vertex still offers, so a policy is excluded only by a vertex it reaches
  (`TestAuditAmongEnumerationMissesTheBestSafePolicy`); it stops at a policy achieving `Value`, which bounds every
  policy's. Past `MaxPolicies` the best of those tried is reported as such.

**Which algorithm, and why.**

- `AcyclicSolver`: kvasir's finite budgets (`Env` runs out, `MaxDeliver`, `Crashes`) usually give an arena with no cycle
  but the self-loops at rest. Then stochastic reachability is backward induction (linear, exact), and the mean payoff
  of an arena whose every cycle goes through the restart hub is the unique λ with G(λ) = 0, G(λ) the backward-induction
  value of Σ(w − λ) over one cycle (strictly decreasing); λ has denominator at most the longest cycle L, so bisection to
  width 1/L² and the Stern–Brocot search give it exactly. No LP.
- `GameSolver` (package `game`): cyclic arenas (waits that NAK without counting, an outside that loops) need it:
  strategy iteration with exact evaluation, or the strongly polynomial route of the November 2026 paper through
  discounted games (`Method: Halving`), which package `game` reports unsupported where the paper's Proposition 11 is
  needed (the demo hits it).

**Checking** (`CheckReach`, `CheckMeanPayoff`, nothing solved again): reachability values must be a super-solution with
Min's strategy fixed (so Max gets no more), and a sub-solution with Max's fixed from which, wherever the value is
positive, the target is reached with positive probability whatever Min does (a bounded submartingale that can't stay
positive away from the target, so Max gets at least the values). Mean payoff (no chance; integer weights): with Max's
strategy fixed the least mean cycle Min can reach is at least the value, with Min's fixed the greatest Max can reach is
at most it (Karp, exact).

## 6. Validation

| what | against | result |
|---|---|---|
| settlement solver, 3 fairness modes × safe | every positional strategy of the controller, each graph searched directly (3000 random arenas) | equal on every vertex |
| certificate checker | one winning bit flipped (2000 random arenas) | every flip rejected |
| StrongFair, no choice points | `CheckWhole` "comes to rest" and all conditions; the second checker's stuck states; counts of states and steps (373 random systems) | equal |
| `CheckWhole` passing ⇒ StrongFair game won | the controller's vertices given to everyone (3000 random arenas) | holds |
| BusFair, no choice points | `System.Check`'s livelock (125 random systems in the suite, shared queues included; 279 + 83 in longer runs) | equal |
| Adversarial | package `game`'s Büchi solver (1500 random arenas) | equal |
| StrongFair, acyclic | package `game`'s stochastic reachability = 1, environment random (25 systems) | equal |
| StrongFair, cyclic included | package `game`'s almost-sure Büchi (`Chance: AlmostSure`), environment random, arena through `FromGraph` per transition, certificate checked (373 random systems, 62 cyclic) | equal |
| `GameArena.Export` (`FromGraph`, per-transition classes) | the adversarial settlement at every System state (373 random systems); the demo's `SuccessProbability` with chance and choice groups (`TestDemoExport`, package `game`'s certificate checked; chance planted as the environment's: caught) | equal |
| `AcyclicSolver`, `GameSolver` (both methods) | brute force over every pair of positional strategies, exact Markov chains (1500 / 300 random arenas) | equal |
| `CheckReach`, `CheckMeanPayoff` | one value perturbed | rejected |
| counterexamples | `macchina.Replay` of every one produced (746 answers on random systems) | no divergence |
| audit regressions (`kvasir/audit_*_test.go`) | repeated initial worlds; randomized observation policies; best effort past `MaxPolicies`; choice faults by data; probabilities' grammar; distributions on choice points; `Among`'s enumeration and its check with cycles; cost per System step; per-queue fairness labelled | each fixed, pinned |

## 7. Demonstration: a production-shaped retry and compensation workflow

`kvasir/game_demo_test.go`: the planner takes Dagr's tick, plans a listing and publishes it; the writer pushes it to the
marketplace (ok, transient, rejected: the environment's), then a choice point `recovery` (retry: fail and be
redelivered up to `MaxDeliver` = 3, then dead letter where nobody acts; compensate: publish to the compensator, which
unplans; abort); one crash anywhere. At rest, a planned listing must be pushed or compensated. Assumed (illustrative)
distribution: P(ok) = 17/20, P(transient) = 1/10, P(rejected) = 1/20.

Qualitative (`TestDemoSettlementPolicy`, a world where the marketplace always rejects one listing): `CheckWhole` breaks
"a planned listing is pushed or compensated" (some policy retries the rejected listing into dead letter); the game wins
under `StrongFair`, `BusFair` and `Adversarial`, with a checked policy.

Quantitative (`TestDemoQuantitative`; times on the shared server, one goroutine):

| world | System (= CheckWhole) | CheckWhole | arena | build | settlement solve+check | P(pushed): strategy / best policy | solve / check | retries/step: best policy / least |
|---|---|---|---|---|---|---|---|---|
| 1 tick | 85 states, 132 steps | 3 ms | 109 vertices | 0.5 ms | 0.04 ms | 391/400 / 391/400 (6 keys, the first policy tried) | 0.08 ms / 0.04 ms | 2/11 / 1/8 |
| 1 tick, writer blind to attempts | 85, 132 | 2 ms | 109 | 0.3 ms | 0.03 ms | 391/400 / **17/20** (2 keys) | 0.08 ms / 0.05 ms | 1/8 / 1/8 |
| 2 ticks | 1916 states, 4806 steps | 22 ms | 2678 vertices | 26 ms | 1.1 ms | 3199757/3200000 / 3199757/3200000 (12 keys, the first policy tried) | 5 ms / 3 ms | 5/24 / 2/15 |

Package `game` on the same questions (`TestDemoWithPackageGame`): strategy iteration gives the same values every time
(the mean payoff is reported as a reward, so the least retries per step read −1/8 and −2/15). 1 tick
(`KVASIR_GAME_LP=1`): P = 391/400 in 1.2 ms, mean payoff −1/8 in 34 ms (the acyclic solver: 0.2 ms and 7 ms); the
halving route reports itself unsupported on this arena (the clipped fixed point's cell is not located: Proposition 11).
2 ticks (`KVASIR_GAME_LP=2`, 2678 vertices): P = 3199757/3200000 in 147 ms, the mean payoff −2/15 in 5.4 s (the
acyclic solver: 20 ms and 0.51 s; our checkers take 15 ms and 56 ms on package game's answers); the halving route did
not finish: it was killed by the 12 GB memory cap after 10 min 46 s. (Before package game's sparse exact evaluation,
strategy iteration took 10 min 33 s and 5 min 15 s here.) The acyclic solver stays the fast path; strategy iteration
is the route for arenas with cycles, at seconds, not minutes, on this size.

What the numbers say:

- 391/400 = 1 − (3/20)²: the crash at the worst moment costs one of the three deliveries.
- Compensating at once gives 17/20; the best policy retries a failure once, then compensates.
- **Blind** (the observation without the attempt count), the perfect-information controller still gets 391/400, but no
  policy production can run does better than compensating at once (17/20): retrying without knowing the attempt
  risks the dead letter, which breaks consistency. The observation is part of the controllability model, and it
  matters.
- With the attempt count, the success-optimal strategy is a policy at 2 ticks too (3199757/3200000, the first policy
  tried). The least retry overhead is not reached by any of the first 4096 policies: the writer's count misses a
  delivery cut by a crash, so at one observation a retry is cheap in some states and not in others, and the strategy's
  2/15 retries per step is not a policy there. The search then runs to `MaxPolicies`, every policy solved and
  certified (about 0.2 s each on this arena: the default 4096 take about 15 minutes; the best of the first 150 costs
  4/21 per step). The default test suite searches the first 4, `MACCHINA_LONG=1` all 4096. A policy
  keyed on the bus's delivery count would close the gap; kvasir's `Load` does not see it today (section 9).
- The cost of the game over plain exploration is the explicit arena (about the same time as `CheckWhole` to build here,
  and memory per state that `CheckWhole` does not need) plus solving, which on these sizes is below the exploration.

## 8. Explicit versus succinct

Every complexity bound above, and package `game`'s (strongly) polynomial bounds, are in the size of the **explicit**
arena, which is the explored state graph: exponential in the Go model (its worlds, queues, runs). The game is EXPTIME-
complete in the succinct model, as model checking is PSPACE-hard; nothing here changes that. The layer is for worlds
of a game's size (it keeps every state, packed: `Game.MaxStates`, default 200,000), not for `CheckWhole`'s hundreds of
millions of fingerprints; stages (`compose.go`) are not supported by the game layer.

What a won game proves: in the model, with the stated fairness and the stated probabilities, the returned policy keyed
on the stated observation achieves the guarantee. As for the rest of kvasir, the loads, effects and seams are copies of
the code; and here also: that production's host really answers each choice point from the policy, and only from the
observation.

## 9. Open problems

- **The delivery count is not observable.** A member's `Load` reads the world and the event, not the bus's delivery
  count (`queued.Fails`), so a retry policy keyed on JetStream's `NumDelivered` can't be modelled faithfully; the demo
  keys on a counter kept in the world instead (on the demo that costs nothing: a pure policy reaches the
  perfect-information bound).
- **Per-event fairness.** `BusFair`, like `System.Check`, assumes each non-empty queue is served, not each queued event
  delivered: a loop that redelivers one event while another waits in its queue is fair
  (`TestAuditBusFairnessIsPerQueueNotPerEvent`; conservative: the verdict can only be a loss JetStream would avoid).
  Per-event obligations would need more than the 64 obligation bits per vertex (one per distinct queued event) here,
  and requests keyed by the event in `System.Check`.
- **Memory.** Policies are memoryless; observation-based policies with memory (a knowledge or belief-support
  construction) are not searched.
- **Imperfect information** is handled by enumeration (bounded by `MaxPolicies`); a knowledge-based (subset)
  construction or a SAT encoding would scale further.
- **Stages.** The game layer works on a whole System; games over `CheckStage`'s interfaces are not designed.
- **Expected cost.** An expected-cost-optimal recovery (a stochastic shortest path / discounted objective with chance
  kept) and a per-request ratio (retries per processed listing, not per step) are not built; the mean payoff here is
  worst case per step.
- **Fault bounds and probabilities.** With `BoundFaults` or the liveness exploration a failure outcome disappears after
  `Faults`, and a stated distribution then no longer matches the outcomes: the arena builder refuses. Probabilistic
  questions use the unbounded safety exploration.
- **`System.Check` on a shared queue, and forced failures** (pre-existing in `System.Check`, fixed on
  `fix/system-check-shared-queue`, draft PR #39, not on this branch). Its queue requests were named per member, so a delivery by the
  second pod of a shared queue left a request pending: a livelock in which only that pod delivers was reported "not all
  explored", and a correct wait loop on a shared queue failed (`TestAuditSystemCheckMissesSharedQueueLivelock`,
  `TestAuditSystemCheckSharedQueueWaitLoopNeverCompletes`). And a failure the command can't avoid was counted in
  `Faults`, so a poison job republished from dead letter never repeated a state (`TestAuditForcedFailureLoopNeverCompletes`;
  the bus-fair game inherits it through the live arena). The game's obligations are per queue already. The audit tests
  pin today's behaviour here and flip when the fix is merged.
- **Package `game` and kvasir.** `GameSolver` (the `QuantSolver` adapter) builds package `game`'s arena from the
  conventions' form with its constructors. `GameArena.Export` builds it from the System's state graph with
  `game.FromGraph`, each step classified on its own (`Classification.Transition`): a step's name (`answer:writer`) is the
  same for a choice, a distributed command and an environment command, so a classification by name can't tell them
  apart; the group key per transition (`choice:<member>`, `chance:<member>`) lets a state hold a choice and independent
  chance draws (two members answering at once), each its own auxiliary vertex (`TestExportIsTheKvasirArena`: the
  adversarial settlement agrees at every System state; `TestDemoExport`: the demo's guaranteed probability). `StrongFair` is cross-checked against package `game`'s
  almost-sure Büchi (`Chance: AlmostSure`, the attractor algorithm, its certificate checked by `game.Check`) on cyclic
  arenas too (`TestStrongFairIsAlmostSureBuchi`). Still missing there: generalized Büchi obligations (or strong
  transition fairness) as objectives, so `BusFair` and `StrongFair` could be solved and certified in package `game`
  rather than only cross-checked.
