# Partial-order reduction in kvasir

`Whole.Reduce` (opt-in, default off) with `System.Footprints`: a persistent-set reduction over one member's answers
at a time. The code is `kvasir/por.go` and the expansion loop of `explore` (`kvasir/whole.go`); the tests are
`kvasir/por_test.go`. This note replaces the study of October 2026 (PR #24), which concluded that no state-reducing
reduction is sound here. That conclusion assumed every step had to be invisible to every check, `Settled` and the ends
at rest included. They need not be. The reduction below still reaches every state at rest, so only the checks made on
*every* state constrain it.

## In short

- **What is reduced:** in a state where a running member's next answers commute with every step that any other member,
  the outside or the bus can take before them, and where those answers change nothing that a check on every state
  reads, the explorer expands only those answers. Otherwise it expands every step.
- **Where independence comes from:** the model declares it. kvasir cannot read footprints off an opaque `W`, so each
  member, the outside (`Env`) and `Carried` declare the parts of the world they read and write, and the model declares
  the parts the every-state checks read (`Footprints.Checks`). A wrong declaration is unsound, and kvasir only checks
  one part of it (see "What isn't covered").
- **What it keeps:** the same invariants, `Settled` conditions, "comes to rest", known bugs, stage interfaces (the
  same minimal automaton, labels, ends at rest and events published) and the same ignoring pass. On random systems
  and stages, `por_test.go` compares each of them with the unreduced explorer, which the second checker
  (`naive.go`) already confirms.
- **What it saves:** a lot where runs are independent (four independent counters: 1,297 → 145 states). Little on
  random systems whose members share most of the world. **Nothing on the reference system's stages as they are modelled.** There
  the members of a stage, its outside and its invariants all read and write the same component's part of the world,
  so no answer is independent of the outside or invisible to the invariants (details below).

## Which steps are independent

A step is `env` (the outside, or in a later stage the stage before's interface), `deliver`, `answer` or `crash`.

| Pair | Independent when |
|---|---|
| two members' answers, or an answer and another member's delivery | their footprints are disjoint (neither writes what the other reads or writes), counting `Carried` on the side that publishes |
| an answer and the outside's step | the same, with `Env`'s footprint and `Carried`'s (the outside publishes) |
| an answer and a crash, from the bus or an input carrying one | never: the crash cuts the run short |
| an answer and another's failure, while failures are bounded (`BoundFaults`) and some are left | never: the budget is shared, and spending it removes failure outcomes from every member |
| two deliveries to one member, or a delivery and a publish into that queue | never in a persistent set: a publish can bring a new event to deliver, which conflicts with the one chosen. Deliveries are never reduced |

The queues are multisets (`canonical`), so a publish and another member's delivery commute. A step's other effects
(its run, its queue, a NAK back to a shared queue) are its own.

**Static check or dynamic check.** Applying a·b and b·a and comparing fingerprints proves one diamond. A persistent
set needs independence along every *future* path that avoids the set, and one diamond doesn't show that. A dynamic
check would also cost more steps than it saves, so the prototype uses declared footprints, checked once per system
(`newReducer`, bitsets over the declared parts) and per state only for what depends on the state (below).

## Which variant

**Persistent (stubborn) sets.** In a state s, the set is all the enabled answers of one running member m (every
outcome of its pending command), when:

1. **C1, persistence:** m's footprint is independent of every other member's footprint, of `Env`'s and of `Carried`'s
   (statically). No crash may still come: the bus's budget is spent (`Crashes`), and the outside's `EnvCrash(w)` says
   none may follow. No counted failure may come (`BoundFaults` with budget left disables the reduction). Then no step
   that any path from s takes before m's answers can disable them, be disabled by them, or fail to commute with them.
2. **C2, invisibility:** m's writes (and `Carried`'s, if the answer publishes) avoid `Footprints.Checks`. In a stage,
   each chosen answer's label is internal (no shown publish, no signal). A member whose answers may publish is chosen
   only if `Carried` writes nothing, since two `Carried` calls in either order must commute.
3. **C3, the cycle proviso:** if a chosen answer leads to a state already seen, and that answer left every queue and
   every run as it found them except m's run state (`successor.still`), the state is expanded in full. Why this is
   enough: a cycle made only of reduced states is made only of answers. Answers only add to queues and only end runs.
   So every step on such a cycle is `still`, and the last state on the cycle to look up its successor finds that
   successor already seen. This holds in any search order, so it also holds for the parallel DFS. Without the `still`
   restriction (any successor seen already → full) the proviso threw away about 85% of the reductions.

**Sleep sets** keep every state and drop edges. They cost "comes to rest" (a pruned edge makes a state look stuck: the
2026 study's argument still holds) and a sleep set stored per state, and they save no states. Not built. Persistent
sets reduce states, which is what bounds memory and the passes after the exploration.

## Why each check survives

The lemma (the standard one for persistent sets with C3): for every state z that the full graph reaches by a path π,
the reduced graph reaches z·u, where u is a sequence of chosen answers. Each u step is enabled at z, invisible and
non-input. The reduced path is π's steps in an order that keeps the non-chosen steps' relative order, plus the u steps.
Taking the first step of π that is in the set to the front is persistence. Taking a chosen step when none of π's is in
the set is also persistence. C3 bounds how often the second case happens in a row.

- **(a) Invariants** read `Checks`. z·u agrees with z there, because u writes no checked part.
- **(b) Settled.** If z is at rest, no answer is enabled there, so u is empty and **z itself** is reached. That is
  every state at rest with its whole world, so `Settled`, `Obs`'s ends at rest and "its outside done" need not be in
  `Checks`.
- **(c) "Comes to rest".** A stuck state (one that can't reach rest without inputs) stays stuck along any steps, and u
  has no inputs, so a stuck z gives a stuck z·u in the reduced graph, which is a subgraph. Conversely, from a reduced
  state that reaches rest in the full graph, the lemma's path (no inputs added) reaches the same state at rest in the
  reduced one. The **count** of stuck states differs; the condition broken does not.
- **(d) Stage interfaces.** The chosen answers carry the internal label, and the other steps keep their order. Their
  labels read only `Checks` parts (`Shows`' before-world, `Signals`), the env's events (whose reads no chosen answer
  writes) and their own run. So every word of labels the full graph produces, ending at rest with some `Obs`, the
  reduced graph produces too, and nothing else. The minimal automaton is a function of that language, so `Next`,
  `End`, `Labels` and `Obs` are the same. `Published`, `Produced` and `Inputs` are the same because each publish is a
  step of π. **`Weight`, `Whole` and `Raw` differ:** they count states and subsets of states.
- **(e) The ignoring pass** checks an ignored event against each kept state's world. It is sound when `Checks` covers
  what those checks read: the ignored events' members' reads and writes, `Carried`'s, `Harmless`'s. The same applies to
  `Stage.Ignores` during the exploration.

## Measured

`go test ./kvasir -run TestTheReduction -v`, two workers.

| Systems | States | Edges |
|---|---|---|
| four independent counters to 4 (`counters`) | 1,297 → 145 | 4,321 → 161 |
| 378 random systems with parts of their own (`lstage`), whole | 37,235 → 33,969 (−8.8%) | 114,431 → 88,095 (−23%) |
| the same, as stages | 37,235 → 34,372 (−7.7%) | 114,431 → 89,641 (−21.7%) |
| 374 random systems of `rsystem` | 88,144 → 87,278 (−1.0%) | 267,140 → 262,527 (−1.7%) |
| the same without crashes, failures unbounded | 63,238 → 63,037 (−0.3%) | 228,465 → 226,043 (−1.1%) |
| 377 random stages of `rstage` | no state saved | −0.2% |

`rsystem`'s members share three values, the lock and the values the labels read, so few answers qualify. `lstage` gives
each member a value of its own. Every comparison agrees: the same conditions broken, the same known bugs, the same
interfaces, the same ignoring pass.

**The planted mistakes** (`TestTheReductionComparisonSeesAPlantedMistake`):

- the footprints left unread (any running member's answers alone) breaks a random stage's interface;
- the cycle proviso left out loses an invariant on `poller` (a run that polls for ever while the event that would break
  the invariant waits to be delivered).

**the reference system: not run, and it would save nothing as modelled.** In the writer's stage of «a new item, the hour, a new
pod», the members are Hermod's writers lifted on `wholeWorld.Hermod`. The stage's outside writes `Hermod` too (the
census's age, `hermodEnv`, and the planner's `sigWant` signal, which `carriedWhole` applies to `Hermod`), and its
invariants read `Hermod`. At field granularity, every writer's footprint meets the outside's and the checks', so
`newReducer` marks no member and the states stay as they are (about 340k). To save anything there:

- the parts would have to be finer than a component (Hermod's rows, its runs' records, the census's clock apart);
- the invariants would have to declare which of those parts they read;
- the inputs would have to touch none of what the writer's answers read.

That is model work in the reference system, not explorer work. The October study already measured that most edges there close a
diamond between an input and a writer's answer, which this reduction can't take apart: an input is visible.

## What isn't covered

- **Footprints are trusted.** kvasir checks only the crash declaration (an outside's crash where `EnvCrash` says none
  may come is reported as the condition "footprints"). A member that reads or writes a part it didn't declare makes
  the reduction unsound without any error. A checked declaration would need the model's projection onto parts
  (`Part(w, name)`) to compare before and after, which costs a part comparison per step. Reads would need a perturbed
  world per step.
- **Deliveries are never reduced** (see the table), nor are steps of a state where a crash or a counted failure may
  still come. In the reference system's root stages, the crash budget (one) keeps everything before the crash unreduced.
- **Stage weights** (`Interface.Weight`, `Whole`, `Raw`) and the reports' `States`, `Edges`, `Settled` and stuck counts
  are those of the reduced graph. They can't be compared with an unreduced run, and the second checker (`naive.go`)
  can't confirm a reduced run directly. The tests compare reduced with unreduced instead.
- **Liveness under fairness** (`System.Check`'s second exploration, `macchina.Explore`) isn't reduced. Only `explore`
  is.
- `Carried` is one footprint for every event. A footprint per event type would let publishing answers qualify where
  `Carried` writes.

## Against the literature

| Published error | Does `por.go` have it? | Test |
|---|---|---|
| **The ignoring problem** (a step put off for ever around a cycle; Valmari). In a parallel search "the successor is on the stack" means nothing | No. The proviso is on the seen table, not on a stack. A cycle of reduced states is made of answers only, each `still`. Each state looks its successors up once, in one go before it decides, and each was inserted before its own lookups. So on the cycle the last state to look up finds its successor seen, and is expanded in full, in any order of the workers | `TestTheReductionIgnoresNothingAroundACycle`, `TestTheReductionLetsAPollerWait`; `plantedPORNoProviso` is caught |
| **Inconsistent labelling** (Neele, Valmari, Willemse, arXiv 1910.09829): with the weak condition D1, the chosen step need not be enabled in the states between, so two orders with the same visible steps may pass through other labels | Not in the paper's form: the independence is of whole footprints, so the chosen answer is enabled, and commutes, in every state between. That is their D1′ (and the ample sets' C1). **But `por.go` had its own labelling gap**: it looked at a publish's label only in the present state, while `Shows` reads the world, which another member could still write. Fixed: a publishing answer is taken alone only where no other step writes what the checks read | `TestTheReductionReadsWhatALabelReads`; `plantedPORLabelUnread` is caught |
| **The gap in the classic proof** (Holzmann and Peled's on-the-fly algorithm; met again by Brunner and Lammich, JAR 2018; a counterexample to the theorem itself by Siegel, CAV 2019). The reduced set is chosen for a pair of a state and a place of the property's automaton, so two places of one state may each put a step off on the other's account | No. Nothing is composed with the property on the fly. A state is expanded once, its set chosen once, and the checks are predicates on states. A stage's Interface is built after the exploration. The place in the Interface of the stage before is part of the state, and its steps are steps of the system | `TestTheReductionOnSiegelsCounterexample` |
| **Branching properties need C4** (Gerth, Kuiper, Peled, Penczek: a reduced set is one step alone, or all) | Not enforced: an answer's outcomes are taken together. Not needed for what is checked. "Comes to rest" is "from every state, some state at rest", not CTL in general, and C0, C1 and C3 keep it: a state that can't rest stays so along chosen answers, and a way to rest is a way in the reduced graph, reordered. A check of another branching property would need C4 | `TestTheReductionKeepsEveryBranch` |
| **Wrong footprints** | Yes, still: they are the model's word. Only the outside's crash is checked | none: "What isn't covered" |
