# Strongly polynomial optimization for Macchina: report

What OpenAI's *Strongly polynomial linear programming* (November 24 2026; Lean formalization pinned at openai/math
`3344da59`) gives Macchina, what was built to find out, and what to do next. Written 29 November 2026 from the
research branches `splp/*` (#39 to #49, merged into `main` on 29 November 2026 after independent audits, on Lorenzo's
authorization) and the mathematical audit behind them.

**The short answer.** The paper's own algorithms gave Macchina no practical benefit: the parts that run are about
10³ times slower than a textbook simplex on our problems, the parts that would make them strongly polynomial cannot
run at any size, and the bounds are in the size of the explicit state graph, which is exponential in a Go model.
The work it prompted did pay: exact solvers with independently checked certificates, **proofs for every parameter
value** of counter models (one 266 ms proof instead of a 3.15 s exploration per instance), a **game layer** on kvasir
that answers "can production be configured so that it works?" with a policy a host can load, **compositional games**
that solve pipelines a single arena can't hold, and five pre-existing checker bugs and a 60× memory reduction found on
the way. None of those wins depends on the paper.

## 1. How to read the claims

Every statement below carries one of these labels.

| label | meaning |
|---|---|
| **[V] verified mathematics** | proved in Lean against the comparator's statement, or re-derived in the audit (`spec/MATHEMATICAL_FOUNDATIONS.md`) |
| **[M] manuscript claim** | stated and proved in the paper, not formalized and not re-proved here |
| **[R] independently reproduced** | measured or checked by us on code we ran, with a second implementation, brute force or a certificate checker as the judge |
| **[H] engineering hypothesis** | a judgement we expect to hold but have not measured |
| **[O] unresolved** | an open problem, ours or the paper's |

Symbolic and game verdicts are always one of: **Proven** with a certificate a separate checker validates,
**Disproven** with a counterexample replayed through the reducers, or **Unknown** with the reason (plus **Vacuous**
in `symbolic`, for an empty parameter space, certified by Farkas multipliers).

## 2. What the paper establishes

- **[V]** Lean proves `strongly_polynomial_feasibility` and `strongly_polynomial_optimization` for rational LPs
  (`Ax ≤ b`, `m, d ≥ 1`) on a RAM model, with only the axioms `propext`, `Quot.sound`, `Classical.choice`; the
  infeasibility certificate has support at most `rank A + 1`. Static audit clean; a partial rebuild (319 of 1552
  modules) found no errors.
- **[V]** The Lean output is weaker than the manuscript's Theorem 1: no strict complementarity, the ray normalized to
  `cᵀv = 1`, rationals only.
- **[M]** The real-number model, strict complementarity, and the game results: strongly polynomial for
  deterministic arenas and for one player (MDPs, real probabilities allowed).
- **[V]** Two-player *stochastic* games are **not** strongly polynomial in the paper: the bound depends on the bit
  lengths of the probabilities (polynomial bit time). Third-party summaries that say otherwise overstate it.
- **[V]** The constants are galactic: the extremal-price search needs at least 2⁷⁶ probes already at N = 1, and the
  compression's coefficients reach about 10¹⁹ bits at N = 31. The side oracle (Theorems 2–3) and Proposition 11
  cannot be executed at any size.
- **[V]** One harmless slip (Lemma 5.1: `2 − 2Dη`, not `2 − Dη`; the conclusion stands). No mathematical error found
  in the parts re-derived; Theorems 2–4 and Proposition 10 were not re-proved by hand (Lean covers 2–4 for rational LP).
- **[V]** Every bound is in the size of the **explicit** input. For Macchina the explicit object is the explored
  state graph, `2^Θ(|program|)` vertices: "polynomial" means polynomial in a number already exponential in the code.

## 3. Classification of each application

| application | where | classification | evidence |
|---|---|---|---|
| Pre-existing `System.Check` fixes: shared-queue deliveries, forced failures | #39 (into `main`) | **production-ready** (merged) | [R] 3 reproducers fail on `main`, pass after; 26/600 random systems change, all from "not all explored" to a definite verdict; no definite verdict changes; second checker agrees |
| `macchina.Explore` / `System.Check` memory | #42 (into `main`) | **production-ready** (merged; audit finding fixed) | [R] the independent audit found a wrong answer (`checkKey` merged states whose data has its own JSON marshaler: a reachable violation missed), fixed at the shared encoder (#48) and re-checked; 71.7 → 1.2 KB/state; seed 276 at 200k states: OOM at 12 GB → 449 MB; byte-identical JSON reports on 3009 machines + 600 systems vs `main`; exact keys, no hashing added |
| `CheckWhole` and arena-builder memory | #44 (on #42), #46 (on #40) | **correct experimental** (audited: the encoder blind spot again, fixed by #48 and by packing only `reflect.DeepEqual` runs) | [R] seed 276 `CheckWhole`: 20k states 424 MiB → 18.5 MiB, 60k 3.4 GiB → 49 MiB, 200k OOM → 154 MiB in 4 min; `System.Check` 200k 34 → 13 min; arena at 60k states OOM → 96 MiB; byte-identical reports (600 + 3009, arena 1200) |
| Pre-existing kvasir bugs found on the way | #47, #48 (into `main`) | **production-ready** (merged) | [R] #48: the state encoder ignored custom JSON/text marshalers, so `CheckWhole` took states differing only in such data (`big.Int`, `netip.Addr`, decimals) for one and missed a reachable violation; #47: `CheckWhole`'s depth wrapped at 65,536 and a stage's `Interface` was numbered nondeterministically; each fix has a test failing on `main` |
| `symbolic/`: proofs for every parameter value | #40 | **correct experimental**; the largest measured benefit | [R] retry model: every A, L proven in 266 ms vs 3.15 s for one instance (A=32, L=4096, 394k states); pipeline: every N, Cap, R in 1.75 s vs 30.4 s for N=32 (998k states); 1277 Proven claims vs exhaustive exploration, 0 contradictions; 80 random models; checker mutants 36/37 killed |
| Case study: the reference system's ads API writer (`internal/tyr`) as two DSL models | #45 (into #40) | **correct experimental** (the models); the current Go code is **not** covered | [R] 21 claims Proven for every MaxAttempts, MaybeSentMax, rows, cap and batch (at most M sends on errors, at most U unanswered, a maybe-sent row never discarded, never past the day's cap, termination within 2·max(M,U) and 3·min(N,C)+2 events, one event less Disproven); 4 planted bugs Disproven with replayed counterexamples; 153 small instances agree with exhaustive search; row proof 7.5 s vs 1 ms for the production instance M=U=12 (coverage, not speed), run proof 0.89 s vs 1.25 s at N=C=1024 |
| kvasir game layer: `Settle`, policies, certificates, counter-plays | #40 | **correct experimental** | [R] equal to `CheckWhole` on 373 random systems and to `System.Check` on 125; 3000 arenas vs brute force; 2000 certificate flips rejected; 746 counter-plays replayed; demo: retry-once-then-compensate 391/400 vs compensate-at-once 17/20 |
| Quantitative questions (`SuccessProbability`, `RetryOverhead`) | #40 | **correct experimental**, illustrative inputs | [R] values cross-checked by three solvers and exact checkers; [H] the probabilities in the demo are assumed, not measured from production |
| Compositional stage games (`SettleStage`, `SettlePipeline`) | #41 (into #40) | **correct experimental** (after the audit's fix) | [R] the independent audit disproved the theorem as first stated (a later stage feeding back an event the earlier stage also produces was answered `Won`, the whole lost; replayed); C1 restated and enforced on produced events and inputs; the audit's harder generator (forks, backward and shared publishes): 0 wrong `Won` of 4707 (6 before); 587 random chains: every Won agrees with the whole and its composed policy wins the whole; 9 stages × 2 ticks: whole 377k vertices 5.5 s vs stages 9.7k vertices 0.2 s; 10 stages × 3 ticks: whole doesn't fit, stages 0.7 s; [H] a written proof sketch (ours, not machine-checked), StrongFair always, Adversarial/BusFair only without outside cycles (else Unknown) |
| `lp.Simplex` + `lp.Check`: exact LP with certificates | #40 | **correct experimental** | [R] 87/87 shared vectors; thousands of random LPs; Farkas support reduced to `rank A + 1`; mutants 81/86 killed (no unsound survivor) |
| Classical game solvers: attractors, Zielonka, strategy iteration (sparse exact), almost-sure Büchi, acyclic fast path | #40 | **correct experimental** | [R] brute force on 1500/300 arenas; 2678-vertex stochastic reach 8 min 56 s → 0.66 s after the sparse rewrite |
| `lp.Certificates`: the paper's certificate pipeline (Thm 1 reductions) | #40 | **no measurable practical benefit** | [R] same verdicts as simplex; 0.3 s an LP vs ~0.25 ms (symbolic's 251 LPs: 77 s vs 62 ms); n = 4: 3.9 s vs ms; pivots flat in bit length but big-number work is not |
| `game` `Method: Halving` (paper §6.2–6.3) | #40 | **no measurable practical benefit** | [R] `ErrUnsupported` on the 1-tick demo arena (cell not located; Proposition 11 not implemented); on the 2-tick arena (2678 vertices) killed by a 12 GB memory cap after 10 min 46 s; strategy iteration 1.2 ms / 147 ms |
| The paper's side oracle (price search, calibration, compression) | not implemented (`PriceSearchSides` → `ErrUnsupported`) | **no measurable practical benefit** (not executable) | [V] ≥ 2⁷⁶ probes at N = 1 |
| Tropical systems (Cor. 12) | #40 (`game.SolveTropical`) | **no measurable practical benefit** | [R] correct on the shared vectors; no Macchina consumer |
| "Strongly polynomial verification of Macchina models" | – | **mathematically inapplicable** | [V] bounds in the explicit graph, exponential in the program; two-player stochastic games (chance + environment + controller) not strongly polynomial even in the paper; our LPs are small, so the solver's worst case never decided a verdict |

## 4. Measurements, before and after

CPU or wall time on the shared server, `GOMAXPROCS=4`, as recorded in the docs of each branch.

| question | before (what existed) | after (this work) | what changed it |
|---|---|---|---|
| retry model, all A ≥ 1, L ≥ 1 | 3.15 s for one instance (A=32, L=4096, 394,273 states); nothing for "all" | 266 ms, every instance, 761 LPs, certificates checked | `symbolic` (no paper dependence) |
| Idunn-shaped pipeline, all N, Cap, R | 30.4 s for N=32 (998,217 states) | 1.75 s assume-guarantee, 1.92 s on the product | `symbolic` |
| same retry properties, LP backend | – | simplex 62 ms; paper's certificate pipeline 77 s | the paper's route is 10³× slower |
| kvasir demo, 1 tick: P(pushed), retries per step | not expressible | 391/400 and 1/8: acyclic solver 0.2 ms / 7 ms; strategy iteration 1.2 ms / 34 ms; halving unsupported | game layer |
| kvasir demo, 2 ticks (2678 vertices) | not expressible | 3199757/3200000 and 2/15: acyclic 20 ms / 0.51 s; strategy iteration 147 ms / 5.4 s (was 10 min 33 s / 5 min 15 s before the sparse rewrite); halving killed at 12 GB after 10 min 46 s | sparse exact strategy iteration |
| 9-stage pipeline, 2 ticks, settlement | whole arena 377k vertices, 5.5 s | stages 9.7k vertices, 0.2 s | compositional games (#41) |
| 10-stage pipeline, 3 ticks | does not fit in one arena | 0.7 s | compositional games (#41) |
| `System.Check`, seed 276, 200k states | OOM-killed at 12 GB after 1 min 45 s | 449 MB, completes | #42 |
| `System.Check`, seeds 0–99, 20k states | 107 MB RSS, 9.4 s | 78 MB RSS, 9.9 s, same states and errors | #42 |
| `System.Check`, 600 random systems | 81 "not all explored" | 55; 20 new livelocks, 2 hidden violations shown | #39 |

## 5. Facts by kind

**Verified mathematics [V].** Section 2. In addition, every certificate our tools emit is checked by a checker that
shares no code with the solver (`lp.Check`, `game.Check`, `symbolic.CheckCertificate`, `kvasir.CheckSettlement`,
`CheckReach`, `CheckMeanPayoff`), and those checkers were mutation-tested: an unsound checker would be the one way to
get a wrong Proven, so this is where the audits concentrated.

**Manuscript claims [M].** Real-number model; strict complementarity; deterministic games and MDPs strongly
polynomial; the Zwick–Paterson discount bound `1 − 1/(4n³W)` used for deterministic mean payoff (taken from the
literature; any answer it produces is still certificate-checked, so soundness does not depend on it).

**Independently reproduced [R].** The 87 shared vectors (LP, games, tropical) solved by Go, Rust and the Python
reference (`refsolve.py`) with identical values; the paper's reductions implemented faithfully twice (Go
`lp.Certificates`, Rust `PaperBackend`) with the same flat-in-bits operation counts and the same 10³–10⁴× slowdown;
every row of section 4.

**Engineering hypotheses [H].**

- A fraction-free integer tableau would make the exact simplex several times faster for larger LPs; nothing measured
  so far is LP-bound.
- The symbolic route fits the reference system consumers whose control is a counter core (rate limiter, retry with budget,
  batcher with a room), *if* they are written in the DSL so the derived reducer is the one that runs.
- The quantitative answers are as good as the assumed probabilities; production rates (NATS redeliveries, the feed
  outcomes) would have to be measured.

**Unresolved [O].**

- Existing hand-written Go reducers cannot be proven for all parameters: no proof transfers from a model to a
  separate reducer (`docs/symbolic.md`, "Open problems").
- The delivery count (`NumDelivered`) is not observable to a kvasir member, so a policy keyed on it can't be modelled
  faithfully; per-event fairness; policies with memory; imperfect information by enumeration only.
- Stage games: quantitative questions do not compose; a stage's loss is Unknown, not a loss; `UnderPolicy` (a stage
  explored under the policy of the one before) has no test that fails when the wrong policy is used (audit mutants
  S17, S20 survive; no wrong answer found); C2 and the safety contract are assumed, not checked.
- `game`: halving's cell location is heuristic; mean payoff on stochastic arenas relies on Blackwell optimality being
  reached among 48 discounts (else `ErrUnsupported`).
- The paper: removing probability bit lengths for stochastic games is open (its §10).

## 6. Roadmap, in priority order

1. **Review and land #48, #39 and #47** (pre-existing checker bugs: missed states with marshaled data, shared-queue
   deliveries and forced failures, depth wrap and interface numbering; small, independent of the research). #48
   first: #42, #44 and the game arena (#40, #46) share its encoder.
2. **Review and land #42**, then #44 stacked on it: memory is what stops larger worlds today, and these changes are
   exact (no hashing added), with byte-identical evidence.
3. **One production pilot of `symbolic`**: #45 models the reference system's ads API writer and proves its limits for every
   value; the pilot is to make that derived reducer the one `internal/tyr` runs (steps in
   `docs/case-study.md`), so the proofs cover production code. This is the only route to all-parameter
   guarantees on real code; it needs a team decision to accept a DSL-written reducer.
4. **The game layer on a real retry/compensation decision**: declare the choice point in the real consumer's model,
   ship the returned `Policy` as configuration. Prerequisite: make the delivery count observable to `Load`.
5. **Stage games (#41)**, audited and fixed, for pipelines too large for one arena; first add a test that pins
   `UnderPolicy`.
6. **Keep `lp`/`game` as libraries with certificates**; invest only where a consumer appears (fraction-free tableau,
   exact halving cell, unconditional stochastic mean payoff).
7. **Do not invest** in the paper's side oracle, calibration or compression, nor in labelling anything "strongly
   polynomial": no Macchina question gets faster or more certain from it.

## 7. Where the evidence lives

- Mathematics: the audit's `MATHEMATICAL_FOUNDATIONS.md`, `PROOF_SCOPE.md`, `ALGORITHM_SPECIFICATIONS.md`,
  `CONVENTIONS.md` and the 87 vectors (vendored in `testdata/splp/`).
- Code and per-component documentation: `docs/games.md` (`lp`, `game`), `docs/symbolic.md`, `docs/games-kvasir.md`
  (game layer; section 10 on #41's branch for stages); `audit/` and `kvasir/audit_*_test.go` for the independent audits.
- Pull requests: #39, #47, #48 (pre-existing checker fixes), #40 (this research, integration), #41 (stage games),
  #42 (memory), #44 (`CheckWhole` memory, on #42), #45 (the reference system case study), #46 (arena memory, on #40), #49 (vendoring the new
  packages). Independent audits: `audit/*` branches.
