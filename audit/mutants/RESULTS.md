# Checker mutation audit (Agent J)

Base: splp/audit = origin/splp/symbolic merged with origin/splp/game-lp (580a688). Reproduce from the repo root:
`python3 audit/mutants/run_mutants.py [ids...]` (nice, GOMAXPROCS=4; writes results.json, restores each file with
`git checkout`), then `python3 audit/mutants/report.py`. "Package tests" = `go test ./lp|./game|./symbolic`;
"audit tests" = `go test -run TestLP|TestGame|TestSymbolic ./audit` with AUDIT_NO_PY=1. The audit column of
mutants run only once reflects the first version of the audit tests (a lower bound); lp07 g22 g25 g29 s01 s25 s27
s33 s34 were re-run after the isolated tests were added.

## Summary

| checker | mutants | killed by package tests | killed by audit tests | survivors of both |
|---|---|---|---|---|
| lp/check.go | 30 | 4 | 30 | none |
| game/certificate.go | 35 | 26 | 33 | g25, g29 (both equivalent for soundness, below) |
| symbolic/certificate.go | 37 | 19 | 36 | s33 (equivalent for soundness, below) |

**Package-suite survivors = missing tests in the authors' code.**

- lp: 26 of 30 survive `go test ./lp`. The lp suite has no negative checker test at all: every condition of
  lp.Check (primal feasibility, y >= 0, A^T y = c, both value equalities, Farkas b^T y < 0, A d <= 0, c^T d > 0,
  lengths, unknown status) can be deleted without a package test failing. The checker itself is correct (all 30 are
  killed by audit/lp_certmut_test.go), but nothing in lp guards it against regressions.
- game: g01-g04 (lengths, missing values, strategy edge of another vertex, strategy at vertex 0), g07 (bellman for a
  non-discounted objective), g22 (long h), g24 (non-0/1 parity values), g25, g29 survive the package suite.
- symbolic: s01 negative multipliers, s02 fewer multipliers, s04 vacuous bound 0, s05 combination differs from goal,
  s07 rounding by truncation, s08 floor-1, s14 hash unchecked, s21/s22 determinism, s23 short level list, s25 zero
  decrease, s26 ranking lower bound, s27 lexicographic increase, s29/s36 Within, s30 deadlock negation off by one,
  s33, s34 survive the package suite. Of these s01, s04, s05, s07, s08, s25, s26, s27, s29, s30, s36 are soundness
  holes if introduced (they accept certificates of false claims: audit tests with false claims kill them).

**Equivalent (for soundness) survivors.**

- g25 (parity region closure unchecked): closure is implied by the two cycle checks. If a vertex w claimed lost is
  reachable from a won region under MaxStrategy, then either w reaches an odd-max cycle in the sigma-graph (side 1
  rejects) or Max playing sigma from w with Min fixed to tau yields an even-max cycle reachable from w in the
  tau-graph (side 0 rejects). Redundant check, not a hole.
- g29 (random vertices allowed in parity_regions under Probabilistic chance): with every random edge kept on both
  sides the check becomes sure winning for both players, which implies values exactly 1 / 0 in probability; more
  permissive than the code's contract but sound.
- s33 (invariant names an unknown variable): the unknown name's coefficient is dropped by rowsOf, and every row
  still needs its init/step obligations; no false property can be proven, but a certificate could carry an
  invariant text mentioning a variable it does not constrain (cosmetic).

## Certificate-mutation tests (audit/*_certmut_test.go)

- LP: 5,348 corruptions (4,638 invalid, all rejected; 710 still valid, e.g. another optimal x, all accepted) of both backends' certificates on all 55 lp vectors (each entry of x, y, d +-2^-200,
  negated, zeroed, nil; support rotated; lengths +-1; value +-2^-200; x pushed 2^-200 beyond each row; status
  relabelled; Farkas y = 0; ray d = 0): lp.Check agrees with the audit's independent validity predicate on every
  one. Plus 30 hand cases each breaking exactly one condition (TestLPCheckIsolatedDefects).
- Games: 1,078 corruptions on all 22 game vectors: every wrong value (+-2^-200, +1, nil) and every non-strategy
  is rejected; 71 evidence-only corruptions (h vectors, kind relabelling) are accepted with values/strategies still
  optimal (harmless). Hand cases for parity/Büchi/co-Büchi (24), bellman, gain_bias, stochastic, safety.
- Symbolic: 2,248 obligation corruptions of the retry model's safety, termination and Within certificates (delete,
  +1/7, negate, zero->1, drop/extra multiplier, vacuous flip, non-rational, 1/0): all rejected. 23 claim
  mutations (false property, false invariant row, determinism of overlapping transitions, termination of the
  free-timer model, target shrunk, Within L-1, halved ranking, forged hashes for changed updates/guards/Assume/
  init): all rejected. Hand certificates for CG rounding with negative bounds, vacuous bound 0, deadlock integer
  negation, negative multiplier, zero decrease, lexicographic increase, invalid model.

## Findings (reproduced; tests skip with "AUDIT FINDING" unless AUDIT_STRICT=1)

**Status on splp/game-lp-fixes:** findings 1-5 are fixed and their tests are ordinary regression tests (no flag):
game.Check(a, obj, chance, s) takes the question from the caller and validates lambda, targets and the arena; the
simplex reduces Farkas support and lp.Check enforces the bound and validates the problem; ParseSolution rejects
non-successors. check_certificates.py rejects lambda outside (0,1). lp/check_test.go and game/check_test.go add
negative checker tests: against the packages' own tests the only surviving mutants of lp/check.go and
game/certificate.go are lp35 (equivalent: y >= 0 is checked before the support count) and g25, g29 (equivalent for
soundness, below). New mutants lp31-35 and g36-51 cover the new conditions and the almost-sure Büchi checker.

1. TestGameCheckTrustsTheSolutionsObjective (medium for standalone use): game.Check(a, s) reads Objective, Lambda,
   Target and Chance from the Solution and never range-checks lambda. Accepted: bellman with lambda = 1 and
   value 5 on a weight-0 loop; lambda = 2 and value -1 on a weight-1 loop (sum diverges); values for "reach {0}"
   presented for "reach {1}"; a Cooperative solution (value 1) for a question whose probabilistic value is 1/2.
   check_certificates.py also accepts lambda = 1. Solve sets these itself, so Solve's self-check is unaffected;
   callers checking foreign certificates must compare s.Objective/s.Chance (ParseSolution never sets Chance).
2. TestGameCheckDoesNotValidateTheArena (low): Check never calls a.Validate; accepts a certificate on an arena whose
   random probabilities sum to 1 + 2^-200.
3. TestLPFarkasSupportBound (low, convention): lp.Check omits |supp y| <= rank A + 1 (CONVENTIONS changelog item 2);
   the Python checker enforces it. The infeasibility conclusion is still sound.
4. TestLPCheckDoesNotValidateTheProblem (robustness): lp.Check panics (index out of range) on a ragged problem.
5. TestGameParseSolutionForcedVertexLeniency (cosmetic): ParseSolution replaces a strategy entry naming a
   non-successor at a forced/absorbing vertex by the forced edge; same leniency in check_certificates.py.
6. Python checker (spec tool, logged by the vector tests): accepts LP outcomes with extra x/y entries (zip
   truncation), crashes (no verdict) on short vectors or missing value, accepts long h vectors and malformed
   strategy entries at forced vertices. Go is the stricter checker in every disagreement.

### lp/check.go: 30 mutants, 30 ran; killed by package tests 4, by audit tests 30, by either 30

| id | mutant | package tests | audit tests |
|---|---|---|---|
| lp01 | vector length: longer vectors accepted | **SURVIVED** | killed |
| lp02 | vector nil-entry check disabled | **SURVIVED** | killed |
| lp03 | dot product skips index 0 | killed | killed |
| lp04 | row 0 of A x <= rhs never checked | **SURVIVED** | killed |
| lp05 | last row of A x <= rhs never checked | **SURVIVED** | killed |
| lp06 | A x <= rhs made strict (rejects tight rows) | killed | killed |
| lp07 | y[0] >= 0 never checked | **SURVIVED** | killed |
| lp08 | y > 0 required (rejects zeros) | killed | killed |
| lp09 | last y entry never sign-checked | **SURVIVED** | killed |
| lp10 | optimal: x length unchecked | **SURVIVED** | killed |
| lp11 | optimal: y length unchecked | **SURVIVED** | killed |
| lp12 | optimal: primal feasibility unchecked | **SURVIVED** | killed |
| lp13 | optimal: y >= 0 unchecked | **SURVIVED** | killed |
| lp14 | optimal: last column of A^T y = c unchecked | **SURVIVED** | killed |
| lp15 | optimal: A^T y >= c only... (A^T y <= c accepted) | **SURVIVED** | killed |
| lp16 | optimal: value check || -> && | **SURVIVED** | killed |
| lp17 | optimal: b^T y = value dropped | **SURVIVED** | killed |
| lp18 | optimal: c^T x = value dropped | **SURVIVED** | killed |
| lp19 | infeasible: y length unchecked | **SURVIVED** | killed |
| lp20 | infeasible: y >= 0 unchecked | **SURVIVED** | killed |
| lp21 | infeasible: A^T y <= 0 accepted | **SURVIVED** | killed |
| lp22 | infeasible: b^T y = 0 accepted | **SURVIVED** | killed |
| lp23 | infeasible: b^T y < 0 unchecked | **SURVIVED** | killed |
| lp24 | unbounded: base point feasibility unchecked | **SURVIVED** | killed |
| lp25 | unbounded: A d <= 0 unchecked | **SURVIVED** | killed |
| lp26 | unbounded: c^T d = 0 accepted | **SURVIVED** | killed |
| lp27 | unbounded: d length unchecked | **SURVIVED** | killed |
| lp28 | unknown status accepted | **SURVIVED** | killed |
| lp29 | col(j) reads column 0 | killed | killed |
| lp30 | unbounded: x length unchecked | **SURVIVED** | killed |

### game/certificate.go: 35 mutants, 35 ran; killed by package tests 26, by audit tests 33, by either 33

| id | mutant | package tests | audit tests |
|---|---|---|---|
| g01 | values length: extra values accepted | **SURVIVED** | killed |
| g02 | missing value accepted (nil deref later) | **SURVIVED** | killed |
| g03 | strategy edge of another vertex accepted | **SURVIVED** | killed |
| g04 | strategy at vertex 0 not validated | **SURVIVED** | killed |
| g05 | probabilities ignored when unresolved | killed | killed |
| g06 | Chance resolution inverted | killed | killed |
| g07 | bellman accepted for any objective with a lambda | **SURVIVED** | killed |
| g08 | bellman: random vertex value may exceed the average | killed | killed |
| g09 | bellman: Max takes the min | killed | killed |
| g10 | bellman: Min takes the max | killed | killed |
| g11 | bellman: v = ext unchecked (only attainment) | killed | killed |
| g12 | bellman: strategy attainment unchecked | killed | killed |
| g13 | bellman: weight subtracted | killed | killed |
| g14 | gain_bias: lower side disabled (sgn 0) | killed | killed |
| g15 | gain_bias: upper side disabled (sgn 0) | killed | killed |
| g16 | gain_bias: fixed players swapped | killed | killed |
| g17 | gain_bias: gain inequality unchecked | killed | killed |
| g18 | gain_bias: bias inequality unchecked | killed | killed |
| g19 | gain_bias: fixed player's strategy edge not checked either | killed | killed |
| g20 | gain_bias: absorbing reward inverted | killed | killed |
| g21 | gain_bias: safety edge weight 0 | killed | killed |
| g22 | gain_bias: long h accepted | **SURVIVED** | killed |
| g23 | gain_bias: random reward not probability-weighted | killed | killed |
| g24 | parity: non-0/1 value read as 1 | **SURVIVED** | killed |
| g25 | parity: region closure unchecked | **SURVIVED** | **SURVIVED** |
| g26 | parity: cycle check on the wrong parity | killed | killed |
| g27 | parity: cycles through equal priorities missed | killed | killed |
| g28 | parity: Min side looks for odd cycles | killed | killed |
| g29 | parity: random vertices allowed | **SURVIVED** | **SURVIVED** |
| g30 | Büchi: non-target priority even | killed | killed |
| g31 | co-Büchi: target priority 2 | killed | killed |
| g32 | parity: cycle search disabled | killed | killed |
| g33 | parity: region not started from vertex 0 | killed | killed |
| g34 | gain_bias accepted unchecked | killed | killed |
| g35 | gain_bias: vertex 0 unchecked | killed | killed |

### symbolic/certificate.go: 37 mutants, 37 ran; killed by package tests 19, by audit tests 34, by either 36

| id | mutant | package tests | audit tests |
|---|---|---|---|
| s01 | negative multipliers accepted | **SURVIVED** | killed |
| s02 | fewer multipliers than premises accepted | **SURVIVED** | killed |
| s03 | vacuous: negative combination accepted | killed | killed |
| s04 | vacuous: bound 0 accepted (0 <= 0 is no contradiction) | **SURVIVED** | killed |
| s05 | combination may differ from the goal | **SURVIVED** | killed |
| s06 | rounding with a non-integral goal accepted | killed | **SURVIVED** |
| s07 | rounding truncates toward 0 (ceil for negatives) | **SURVIVED** | killed |
| s08 | rounding one too far (floor - 1) | **SURVIVED** | killed |
| s09 | final bound unchecked | killed | killed |
| s10 | equalities read as <= only | killed | killed |
| s11 | after(): unchanged variables dropped | killed | killed |
| s12 | after(): update constant sign flipped | killed | killed |
| s13 | ranking constant sign flipped | killed | killed |
| s14 | model hash unchecked | **SURVIVED** | killed |
| s15 | init obligations skipped | killed | killed |
| s16 | step obligations unchecked | killed | killed |
| s17 | step goal is the source invariant | killed | killed |
| s18 | pre(): target invariant assumed (circular) | killed | killed |
| s19 | claimed properties unchecked | killed | killed |
| s20 | properties checked at the wrong locations | killed | killed |
| s21 | determinism unchecked | **SURVIVED** | killed |
| s22 | determinism skips adjacent pairs | **SURVIVED** | killed |
| s23 | short level list accepted (would panic) | **SURVIVED** | killed |
| s24 | dead transitions unchecked | killed | **SURVIVED** |
| s25 | ranking decrease of 0 accepted | **SURVIVED** | killed |
| s26 | ranking lower bound unchecked | **SURVIVED** | killed |
| s27 | lexicographic: earlier components may increase | **SURVIVED** | killed |
| s28 | within: f <= Within (off by one) | killed | killed |
| s29 | within: f >= 0 before entering the target unchecked | **SURVIVED** | killed |
| s30 | deadlock: guard negation off by one (unsound) | **SURVIVED** | killed |
| s31 | deadlock cases skipped | killed | killed |
| s32 | deadlock checked at target locations only | killed | killed |
| s33 | invariant may name unknown variables | **SURVIVED** | **SURVIVED** |
| s34 | model not validated | **SURVIVED** | killed |
| s35 | ckLin bound uses the wrong scale | killed | killed |
| s36 | within: initial bound unchecked | **SURVIVED** | killed |
| s37 | deadlock obligations unchecked | killed | killed |
