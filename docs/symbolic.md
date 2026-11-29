# Symbolic checking: proofs for every parameter value

`macchina.Explore` and `kvasir.CheckWhole` prove a model on concrete worlds: a budget of 8 events, MaxAttempts 3, a
room of 1 or 1000, four products. Whatever is proven there is proven for those values only, and the worlds grow with
them (a budget of N events is N times the states, a pipeline of N products and a room of N is N⁴ and more). The
`symbolic` package proves properties of a model **for every value of its parameters at once**, when the part of the
state that grows is integers moved by affine steps: counters, budgets, retry counts, rooms and caps, queue lengths.

It is not a faster explorer and it does not reduce the state explosion of an opaque model (`docs/por.md` shows where
that time goes; a polynomial LP solver over an exponential graph doesn't change it). It replaces enumeration by
reasoning where the reasoning is complete enough: an inductive invariant checked by linear programming covers every
state, of every instance, with one LP per obligation.

The summary first:

- **The model is the code.** A model is written in a small typed DSL (`symbolic.Model`: locations, integer
  variables, parameters, guarded affine updates); `Model.Machine()` *is* the reducer, derived from it, and
  `Model.Spec(params)` its macchina specification. There is no second copy of the business logic to drift.
- **Four answers.** Every check returns **Proven** (with a certificate that a separate, short checker validates:
  `CheckCertificate`), **Disproven** (with a counterexample on concrete parameters, found by `macchina.Explore` and
  replayed through the reducer with `macchina.Replay`), **Unknown** (with the reason), or **Vacuous** (no parameter
  value satisfies `Assume`, certified by Farkas multipliers that `CheckVacuity` checks: the claim is about no
  instance). An obligation the LP can't certify is never reported as proven; a counterexample of an abstraction is
  never reported as a counterexample; a claim about an empty parameter space is never reported as proven. A Proven
  verdict may be marked **Conditional** (`Assume` has a rational point but no integer one was found).
- **Proven means for every parameter value satisfying `Assume`, over the unbounded integers.** The reducer computes
  in `int64` and panics with `ErrOverflow` instead of wrapping: for `Model.Machine`, a Proven claim holds of every
  execution as long as no step overflows, and an execution that would leave `int64` ends in that panic instead. No
  bound excluding overflow is proven.
- **Liveness, three claims kept apart**: every execution reaches the target (no fairness), every fair execution does,
  and a target location stays reachable (`AG EF` over locations: **not** kvasir's "comes to rest", which also needs
  nothing queued nor running).
- **Two stages**, assume-guarantee style, over the counts of the labels the first stage emits: kvasir's compositional
  conditions, with an over-approximation of the interface that is documented and sufficient for safety only.
- **Opaque reducers are untouched**: exhaustive checking stays what it was; nothing here changes `macchina` or `kvasir`.

## What a model is

```go
m := &symbolic.Model{
	Name:      "retry with budget",
	Params:    []string{"A", "L"},               // MaxAttempts, the event budget: any values
	Vars:      []string{"attempt", "left"},
	Assume:    []Constraint{Ge(V("A"), K(1)), Ge(V("L"), K(1))},
	Locations: []string{"idle", "requesting", "backoff", "done", "failed"},
	Init:      []Init{{Loc: "idle", Set: map[string]Expr{"attempt": K(0), "left": V("L")}}},
	Transitions: []Transition{
		{Event: "err", From: "requesting", To: "backoff",
			Guard:  []Constraint{Lt(V("attempt"), V("A")), Ge(V("left"), K(2))},
			Update: map[string]Expr{"left": V("left").Plus(-1)}},
		// ...
	},
	Terminal:   []string{"done", "failed"},
	Quiescent:  []string{"idle"},
	Answers:    map[string][]string{"Fetch": {"ok", "err"}},
	Properties: []Property{{Name: "attempts", Must: []Constraint{Le(V("attempt"), V("A"))}}},
}
```

The supported subset, exactly:

- the state is a location (finite) and a vector of `int64` variables; parameters are integer constants of an instance,
  constrained by `Assume`;
- a guard is a conjunction of affine constraints with integer coefficients (`≤`, `=`; `<` is `≤ … − 1`, exact over
  the integers); a disjunction is two transitions;
- an update sets some variables to affine expressions of the old state (all at once), the others keep their values;
- two transitions on one event from one location must have disjoint guards (checked: claim `deterministic`); an event
  no transition takes leaves the state as it is (a stray event), and `Events` lists only the events some transition
  takes, as `macchina.Spec.Events` does;
- outputs are static (commands, facts, decisions by name), and `Answers` is macchina's fairness;
- properties are conjunctions of affine constraints at some locations (or everywhere); "this location is unreachable"
  is `False()` there.

What is outside it: data that is not an integer (strings, ids, sets, maps), multiplication of two variables, integer
division and modulo, a guard that reads a collection. Such a reducer stays an ordinary Go reducer, checked
exhaustively as before. A mixed reducer (control flow over data plus counters) can keep its counters in a model only
if the model is the reducer for those counters; the package has no mechanism to make a hand-written reducer and a
model agree beyond the instances explored (see "Open problems").

The reducer computes in `int64` and **panics with `ErrOverflow`** rather than wrap around, so it never silently leaves
the integers the proofs are about. During a counterexample search an instance on which the reducer panics (an
overflow in an update, a guard or an initial state; two transitions enabled at once) tells nothing: the claims it
would have decided stay Unknown, with the panic and the instance in the reason, and the check itself never crashes.

## The checks

| Function | Claims | Proven by | Disproven by |
|---|---|---|---|
| `Check` | each property; `deterministic` | an inductive invariant (validated or synthesized) that implies it | `macchina.Explore` on instances, replayed |
| `Terminates` | `every execution reaches the target`; `every fair execution reaches the target`; `a target location stays reachable (AG EF)` | invariant + lexicographic ranking function + no stuck state | stuck state, fair lasso (macchina's livelock), any lasso (macchina's budget cycle), a state the target can't be reached from (complete instance) |
| `Within` | every execution from an initial state reaches the target within `bound(params)` events | invariant + one ranking function bounded at the start | a path of `bound` events outside the target (macchina's budget check) |
| `AssumeGuarantee` | A's contract, A's and B's properties, joint properties | A's invariant, B's invariant fed by the contract, an LP per pair of locations | a counterexample on the whole (`Compose`), replayed |

The target is a set of locations (default: terminal and quiescent), never a condition on the variables.

Before any of them, each check decides whether `Assume` has a point at all (below, "Assumptions"); the counterexample
search uses `Options.Instances`, by default the combinations of 0..6 per parameter that satisfy `Assume`, the
smallest sums first, at most 100.

### Assumptions: vacuity and conditional proofs

Every claim is "for every parameter value satisfying `Assume`". If no integer satisfies it, every claim is true and
useless (a `False()` property, an infinite loop "terminating"). So each check first (`assume.go`):

1. tries the instances, then the rounding of an LP's rational point of `Assume` (each parameter floor or ceil), then a
   box around 0 (at most 65,536 candidates), for an **integer witness**. Found: the claims are about at least one
   instance; the certificate carries the witness (`Certificate.Witness`), which `CheckCertificate` re-checks;
2. if the LP finds no rational point, its Farkas multipliers (`Assume ⇒ 0 ≤ −1`, checked by `CheckVacuity` with the
   checker's own rules) prove there is no integer point either: every claim is **Vacuous** (reason "vacuous:
   assumptions unsatisfiable"), with no certificate and the multipliers in `Report.Assumptions`;
3. a rational point and no integer witness found: integer feasibility is NP-hard in general and the search gives
   up. The proofs go ahead, and every Proven verdict is marked **Conditional** (`Verdict.Conditional`, and said in
   the reason): it is vacuous if `Assume` has no integer point after all.

`AssumeGuarantee` inherits this per side; a joint claim is Vacuous when B's side (whose `Assume` is both stages')
is, and Conditional when it is.

### Invariants: validation, synthesis, and what is not attempted

Three routes, kept apart in the code (`invariant.go`) and here:

1. **Validation of a given invariant** (`Options.Invariant`): per location a conjunction of affine constraints. Each
   obligation is an implication `P ⇒ g·z ≤ β` (initiation: the initial states imply each constraint; consecution:
   the invariant at a transition's source and its guard imply each constraint at its target after the update;
   property: the invariant implies the property). Each is one LP, `max g·z` over `P`, whose dual solution is the
   obligation's certificate (affine Farkas lemma). Over the rationals this is complete for the given invariant; over
   the integers, one Chvátal–Gomory rounding is allowed (`g` integral, `g·z ≤ ⌊yᵀb⌋`), which proves e.g.
   `2x ≤ 1 ⇒ x ≤ 0`.
2. **Karr's analysis** (general synthesis, of equalities only): every affine equality that holds at a location on all
   paths of the control graph, guards ignored. Exact linear algebra, polynomial, and complete for affine equalities of
   the guard-free over-approximation. It finds the conservation laws (`room + spent = Cap`,
   `waiting + inflight + done + failed = received`) with no hint.
3. **Houdini** (template synthesis with fixed coefficients): from a finite set of candidate inequalities per location
   (the properties, the guards, the guards shifted by their transitions' updates, Karr's equalities, bounds between
   pairs of variables and parameters, `Options.Candidates`), the largest inductive subset, by dropping every candidate
   one obligation refutes until none is. A candidate broken by a reachable state of a small concrete instance is
   dropped without an LP (it is false). Every step is an LP with fixed coefficients.

**Not attempted: synthesis with unknown coefficients** (`c·x ≤ d` for any `c`, Farkas multipliers times unknown `c`
in the premise): it is bilinear. The package does not relax it (no fixing of one side by heuristics presented as a
proof): a property that needs an invariant outside the candidates returns Unknown, with the counterexample to
induction (a rational point of the premise breaking the goal) in the reason, so the user can add a candidate.

Whichever route, the final invariant goes through validation again and its certificate through `CheckCertificate`:
the synthesis is never trusted.

### Ranking functions

With the invariant fixed, "f decreases along transition t" is, by the affine Farkas lemma, linear in f's coefficients
and the multipliers together (the premise is a fixed polyhedron), so ranking synthesis is an LP, not bilinear:

- `Terminates` synthesizes a **lexicographic** affine ranking function (Alias, Darte, Feautrier, Gonnord 2010): at
  each level one LP finds an affine `f` per location, ≥ 0 before and non-increasing along every transition still
  unranked, decreasing by `δ_t ∈ [0, 1]`, maximizing `Σ δ_t`. The transitions any such `f` can decrease strictly can
  all be decreased by one (a sum of solutions, scaled), so the optimum has `δ_t = 1` on exactly those; they take this
  level and leave. It ends with every transition ranked (Proven) or a level that ranks none (Unknown: no
  lexicographic affine ranking function exists for this invariant). Transitions whose guard can never hold are
  certified dead (Farkas) and left out.
- `Within` synthesizes one `f` with `f ≥ 0` before every transition out of a non-target location, a decrease of 1 along
  each transition between two of them, and `f(z₀) + 1 ≤ bound` at every initial state: then an execution of `n`
  events whose first `n` states are outside the target has `n ≤ f(z₀) + 1 ≤ bound`.
- No location outside the target is stuck: for each, the invariant and the negation of one constraint of each
  outgoing guard (a case split, at most 4096 cases; integer negation `a·z ≥ b + 1`) have no point.

Soundness of the lexicographic condition: take an infinite execution staying outside the target and the smallest
level `j` among the transitions it takes infinitely often. After some point it takes only transitions of level ≥ `j`,
along which component `j` never increases, and those of level `j` (infinitely many) decrease it by 1 while it is ≥ 0
before them: impossible.

### Liveness: three claims, kept apart

| Claim | Meaning | Implies |
|---|---|---|
| `every execution reaches the target` | from every reachable state, every execution (any order of the events the reducer takes, no fairness) visits the target: no infinite run outside it, no stuck state outside it (AG AF) | both below |
| `every fair execution reaches the target` | the same, for the executions macchina's fairness allows (every requested command is eventually answered) | AG EF, if no stuck state |
| `a target location stays reachable (AG EF)` | from every reachable state some execution reaches a target location. A set of locations only: **not** `kvasir.CheckWhole`'s "every state can still come to rest", which also needs nothing queued nor running (the DSL has no running handlers, and on a `Compose` whole the target ignores the queues `q.<label>`) | – |

Only the first is ever proven symbolically; the other two are then Proven as *implied*, and say so. The fair one is
disproven only by a lasso macchina's livelock check reports on an instance, re-checked fair by the package's own
classifier (a command never answered on the loop and pending at its start or requested in it makes it unfair); AG EF
only by a state of a completely explored instance from which the target can't be reached, confirmed by exploring
again from that state alone (complete, the target never met). Otherwise they stay Unknown, even when the first claim
is disproven: the retry model without its charge for stray timers has a timer storm (Disproven: every execution), but
the storm keeps `Fetch` pending, so it is unfair, and the end stays reachable (both Unknown, no counterexample on the
instances). That is exactly the README's distinction between a livelock and an unfair cycle.

### Two stages: assume-guarantee

`Compose(a, b)` is the whole system of two acyclic stages: A's transitions emit labels (`Emits`), B's transitions with
an `Input` take one from a queue, in any order. A queue of events without data is a multiset of identical events, so
a count: `q.<label>`, exactly kvasir's bus for them. `AssumeGuarantee(a, b, G, joint)`:

1. A with a counter `sent.<label>` per label B takes (added mechanically, `withSent`) proves the **contract** `G`, an
   affine constraint over the counters and A's parameters (A's own invariant may be stronger);
2. B, fed by an environment that may emit any multiset of labels an A transition emits whenever `G` still holds
   after it (`withEnv`, also mechanical), proves B's properties;
3. **joint properties** (over both stages and the counters) follow from A's invariant and B's invariant together, one
   LP per pair of locations; `CheckAG` checks the three certificates and the joint obligations.

*Soundness.* Every run of the whole projects to a run of A with its counters (B's steps stutter there) and to a run of
B's side (each A step is an environment step: enabled, since `G` holds in every reachable state of A, the one after the
step included; each B step is the same step). So every reachable state of the whole has an A part reachable in A and a
B part reachable in B's side, with the same parameters and `sent` counters: both invariants hold at once, and so does
whatever they imply.

*Against kvasir's conditions* (`compose.go`, GUIDE.md "The stages are exact"): acyclic, A takes nothing (rejected
otherwise); B's part changes only by B's transitions and the labels (structural: B's model has nothing else); labels A
emits that B doesn't take are not counted (ignored events change nothing by construction); stage-local assumptions are
`Assume`, a parameter shared by name. The crash and dead events are not modelled.

*The whole's target.* `Compose`'s terminal and quiescent locations are the pairs of goal locations, whatever is
queued: `Terminates` on the whole proves that a target **location** stays reachable, not that the queues drain. A whole
whose B never takes a label it was sent reaches its target with the labels queued for ever and nothing enabled, and
the claim holds (`TestTargetReachableIgnoresQueues`); kvasir would report that state as never at rest.

*What it gives up.* kvasir's `Interface` is the exact language of A's labels (a minimal automaton) with A's settled
observations. The contract keeps only how many labels of each kind were emitted (the Parikh image, over-approximated
by a polyhedron), not their order nor A's state at rest. That is sufficient for **safety** properties of B and joint
invariants (an over-approximation of B's inputs keeps every reachable state); it is **not** used for B's conditions at
rest nor "comes to rest", which need the order and A's rest: `AssumeGuarantee` does not claim them. A property B can
only prove thanks to the order of A's labels comes back Unknown. A counterexample on B's side may be spurious (the
environment can emit counts A can't reach in that order): it is never reported. Disproven comes only from the whole,
on concrete parameters, replayed through `Compose`'s reducer.

## Why it is sound, and what is trusted

- **Certificates.** `CheckCertificate` (certificate.go, written apart from the prover: it shares the model's types and
  `math/big`, no solver and no obligation generator) derives every obligation the claim needs from the model, the
  claimed invariant and ranking functions, and checks each one's multipliers: `y ≥ 0`, `Σ yᵢ aᵢ = g`, `Σ yᵢ bᵢ ≤ β`
  (or its floor, for an integral goal), or for an empty premise `Σ yᵢ aᵢ = 0`, `Σ yᵢ bᵢ < 0`. A missing obligation
  rejects the certificate. The certificate names the model by the hash of its canonical JSON, and may carry a
  `Witness` (parameter values satisfying `Assume`, checked); without one it may be vacuous.
- **Untrusted certificates.** Decoding and checking a certificate from anywhere fails with an error, never a panic
  (`FuzzCertificate`). Rationals are parsed strictly, in the form `RatString` writes (`-7/2`): no base prefix (`010`
  would be octal 8 to `big.Rat`), no exponent (`1e999999999` would be computed), at most 65,536 characters.
- **The LP solver is not trusted.** A wrong solver can make a check Unknown, never a wrong Proven: its outputs are
  certificates checked independently. `Simplex` (exact, Bland's rule, a dual route for long premises) is the default;
  `LPPackage` plugs in the `lp` package (its reference simplex, or the paper's certificate pipeline).
- **Counterexamples** come from `macchina.Explore` on the reducer, are recorded with `macchina.Recorder`, replayed with
  `macchina.Replay`, and the claim's failure is checked again on the replayed states (a property broken; a loop that
  returns to its start, outside the target; a stuck state; a path of the bound's length).
- **The trusted base**: `Model.Validate` and `Hash`, the checker (certificate.go, about 500 lines with its comments,
  and `CheckVacuity` in assume.go), `withSent`, `withEnv` and `Compose` for assume-guarantee (about 250 lines), Go's
  `math/big`. The reducer the claims are about is `Model.Machine`, the
  same transitions the checker reads.
- **Integers.** Every proof is over the rationals (sound for the integers), plus one rounding for integral goals. The
  reducer works in `int64` and panics on overflow; a claim about every execution excludes nothing silently, but an
  execution that would leave `int64` ends in that panic: Proven is "for every parameter value satisfying `Assume`,
  of every execution until it would overflow `int64`".

## Where it applies in the reference system

Every lifecycle model in the reference system (`cmd/app/lifecycle_*_test.go`) is data-rich: rows with stages, families, ids,
batches as lists. About a quarter of their world fields are integers, and those are exactly the budgets, caps and
retries the exhaustive worlds pin to small values: `Ticks` (2 to 8), `Room`/`Cap`/`Spent` (a room of 1 or 1000),
`Attempts`/`MaxAttempts` (2), `InsertCap`/`DeleteCap`/`Budget`. The invariants about them are affine
("the batches never pass the model's caps": `Spent ≤ Cap`; "a product is sent at most max_attempts times a step":
`Sends ≤ 2·MaxAttempts`). The symbolic route fits the consumers whose control is such a counter core (a rate limiter,
a retry loop with a budget, a batcher with a room), written in the DSL so that the derived reducer is the one that
runs; the data-rich rest stays exhaustive. `pipeline_test.go` is that shape (harvester ; batcher with room, cap and
retry budget), proven for every N, Cap and R, where `TestIdunnBatchesAtRest` explores worlds of 1 to 4 products. The
package does not, and cannot soundly, lift the reference system's existing Go reducers: see "Open problems".
`docs/case-study.md` carries this through on one consumer, the ads API writer (`internal/tyr`): its row
lifecycle and its day's cap and batches, proven for every limit, cross-checked and measured.

## Measured against exhaustive exploration

CPU time (user + system, from `getrusage`; the shared machine's load made wall clock meaningless), `GOMAXPROCS=4`,
`SYMBOLIC_MEASURE=1 go test ./symbolic -run Measure`. Exhaustive: `macchina.Explore` on the derived reducer's spec,
complete, every check passing. Symbolic: the whole verdict set, certificates checked.

**Retry with budget** (`retry_test.go`: A attempts, a budget of L events, stray timers charged):

| instance | states | edges | CPU | result |
|---|---|---|---|---|
| A=3 L=8 | 57 | 71 | 1 ms | complete, every check passes |
| A=3 L=64 | 617 | 799 | 4 ms | complete, every check passes |
| A=8 L=256 | 6,217 | 8,200 | 54 ms | complete, every check passes |
| A=16 L=1024 | 49,425 | 65,552 | 409 ms | complete, every check passes |
| A=32 L=4096 | 394,273 | 524,320 | 3.15 s | complete, every check passes |
| **every A ≥ 1, L ≥ 1**, symbolic | – | – | 266 ms | 761 LPs: both properties, determinism, AG AF termination, ≤ L events, all Proven |

**Pipeline** (`pipeline_test.go`: harvester ; batcher, N products, room Cap, retry budget R; exhaustive on the whole,
`Compose`):

| instance | states | edges | CPU | result |
|---|---|---|---|---|
| N=2 Cap=2 R=1 | 27 | 42 | 2 ms | complete, every property holds |
| N=4 Cap=4 R=2 | 206 | 498 | 4 ms | complete, every property holds |
| N=8 Cap=8 R=3 | 2,382 | 7,757 | 85 ms | complete, every property holds |
| N=12 Cap=12 R=4 | 11,968 | 44,064 | 396 ms | complete, every property holds |
| N=24 Cap=24 R=8 | 253,099 | 1,073,928 | 7.7 s | complete, every property holds |
| N=32 Cap=32 R=12 | 998,217 | 4,405,172 | 30.4 s | complete, every property holds |
| **every N, Cap, R ≥ 0**, assume-guarantee (two stages) | – | – | 1.75 s | 697 LPs, 10/10 Proven (contract, A's and B's properties, determinism, 2 joint) |
| **every N, Cap, R ≥ 0**, symbolic on the product | – | – | 1.92 s | 811 LPs, 6/6 Proven |

What each can prove: exhaustive exploration proves the instance it was given, and its cost grows with the parameters
(the pipeline's states grow about as N⁴: ×4 from N=24 to N=32); it also checks what the symbolic side cannot (any Go
reducer, data, kvasir's bus with crashes, dead events and "comes to rest" on the explored world). The symbolic proof
costs the same for every instance and covers all of them, but only for models in the DSL, and only what its
invariants and ranking functions can express; below about ten thousand states the exhaustive check is cheaper. On
this two-stage pipeline the assume-guarantee proof and the proof on the product cost about the same: the product of
one-location stages is no bigger, so the split pays only when the stages' locations multiply.

The LP solver: the same retry properties took 62 ms with the `lp` package's reference simplex (251 LPs, all certified,
the same verdicts) and 77 s with its certificate pipeline (the paper's reductions over a simplex side oracle: about
0.3 s an LP, same verdicts). The LPs here are small (tens of variables, a few hundred rows at most); the solver's
asymptotics don't matter at that size, and the strongly polynomial bound would not change any verdict: it only
removes the solver's worst case, never the number of obligations, which grows with the model, not with its state
space.

## Tests

- `lp_test.go`: the simplex and its dual route on thousands of random LPs, every outcome checked against the shared
  conventions' certificate rules with no solver code; the `lp` package behind the same interface, both backends.
- `retry_test.go`: macchina's retry example for every A and L; ≤ L events proven, L − 1 disproven with a replayed
  path; the free-timer bug separating the three liveness claims; macchina agreeing on every instance it finishes.
- `pipeline_test.go`: the Idunn-shaped pipeline by assume-guarantee; a wrong contract disproven on A; a contract too
  weak left Unknown, not Disproven (B's side's counterexample is spurious); a planted bug in B disproven on the whole;
  the whole explored by macchina on 48 instances, agreeing.
- `adversarial_test.go`: eleven ways of breaking a certificate, each rejected (a multiplier, a negative one, a missing
  obligation, an unproven property claimed, the invariant weakened, another model, another model with its hash forged,
  a false vacuity, a ranking coefficient, an unranked transition, a missing deadlock case) and the JSON round trip
  kept valid; false invariants given never prove anything; four planted mistakes each disproven with a replayed
  counterexample; Chvátal–Gomory rounding accepted only for integral goals; Karr finding the conservation laws with no
  candidates; overflow panicking; and **80 random models** (the first 30 in the default suite, all 80 with `MACCHINA_LONG=1`): whatever is Proven for all parameters is never contradicted
  by macchina's exhaustive exploration of 16 instances each, termination included.
- `checker_rules_test.go`: hand-written certificates, each probing one rule of the checker: a false claim wrong in
  exactly one way (negative multiplier, combination below the goal, too few multipliers, vacuous bound 0, a missing
  determinism pair, rounding one too far, zero decrease, a ranking unbounded below, a lexicographic increase, the
  deadlock negation, each Within obligation, another model, an invalid model, an unknown invariant variable) and
  valid ones an over-strict checker would refuse (floor rounding with a negative bound); the strict rational syntax.
  These kill the checker mutants of `audit/mutants` that once survived this suite.
- `semantics_test.go`: AG EF on a `Compose` whole ignores the queues and is named so; an unsatisfiable `Assume` gives
  Vacuous everywhere with checked Farkas multipliers; `2N = 1` gives Conditional; `N ≥ 10⁶` finds its witness, which
  the certificate carries and the checker re-checks.
- `robustness_test.go`: an overflow during the counterexample search (in a guard, in an initial state) leaves the
  claims Unknown with the reason, never a panic or an error; decoding untrusted certificates never panics;
  `FuzzCertificate` (`go test ./symbolic -run '^$' -fuzz FuzzCertificate -fuzztime 2m`).
- `measure_test.go`: the table above (`SYMBOLIC_MEASURE=1`).
- `casestudy_tyr_test.go`: the the reference system case study (`docs/case-study.md`): two models of the ads API
  writer proven for every limit, four planted mistakes disproven with replayed counterexamples, macchina agreeing on
  153 instances with the exact bound attained, and its measurements (`SYMBOLIC_MEASURE=1`).

## Open problems

- **A hand-written reducer and a model.** The package proves models that are the reducer. For a reducer written in Go
  that keeps counters among other data, there is no proof transfer: checking, on every transition of a bounded world,
  that an abstraction of the Go reducer's step equals the model's step (a differential test) shows agreement on that
  world only, which the exhaustive explorer already covers; it says nothing about the parameter values beyond it.
  Making it a proof would need the Go reducer's counter part to be affine by construction, i.e. written in the DSL.
- **Unknown coefficients.** Invariants outside the candidates (and Karr's equalities) need bilinear synthesis
  (or a different method: abstract interpretation with polyhedra and widening, which is sound but would need its own
  certificate path). Not done.
- **Fair termination.** Proven only through unconditional termination. A ranking argument under macchina's fairness
  (Streett-style, a decrease required only along answered commands) would prove the free-timer retry; not done.
- **Data.** Symmetric workers and messages with data (ids, payloads) are outside the DSL; counter abstraction applies
  only to events without data, as here. The crash and dead events of kvasir are not modelled in `Compose`.
- **Stages beyond two, and kvasir's own stages.** `AssumeGuarantee` is for two DSL stages; a chain is the same rule
  applied along it. Checking a contract against an opaque kvasir stage's `Interface` (a minimal automaton) would be an
  invariant of the automaton's states over label counts: possible, not done.
