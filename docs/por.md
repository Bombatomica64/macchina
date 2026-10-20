# Partial-order reduction in kvasir: the design, and why it isn't built

A study of partial-order reduction (POR) for `CheckWhole` and `CheckStageTo`, measured on the reference system's whole cycle by
stages. The conclusion first:

- **No state-reducing POR is sound for what kvasir checks** (ample, persistent or stubborn sets): every step is visible
  to some check made in every state.
- **Sleep sets** keep every state, so they keep every check made on states. But they drop edges, and two results are
  read off the edges: "comes to rest" and the edge count. Pruned edges make "comes to rest" report states as stuck when
  they are not, and that happens on almost every diamond, so sleep sets as such are not sound here either.
- What is sound is a **commutation cache**: keep every edge, and close a commuting diamond by looking its corner up
  instead of computing it. It needs to know what each step reads and writes. kvasir doesn't know that: the world, the
  outside (`Env`), `Carried` and `Lift`'s lenses are opaque functions. To know it, kvasir would need lenses it owns,
  footprints declared for `Env` and `Carried` and checked on every call, and a fingerprint built from the parts of the
  state. By measurement, all that would save at most about 20% of the time.
- The profile shows where the time goes instead. Two exact fixes save more than any POR could: one is in this change
  (the outside's events computed once a state, −40%), the other is in `compose.go` (the `Ignores` check computes the
  outside's events and drops them, 25% of what is left).

So the honest answer is the one the brief allowed: no sound reduction gives a gain worth what it costs, so no POR
switch ships. What ships is the exact fix and this document.

## What kvasir checks, and what each check reads

| Check | Read off | Needs every state | Needs every edge |
|---|---|---|---|
| `Invariants` | each state's world | yes | no |
| `Settled` | each state with nothing queued nor running | yes | no |
| a stage's `Ignores` (and `Harmless`) | each state's world, by running the ignored event's runs | yes | no |
| a stage's ends at rest, `Obs`, `Weight`, `Interface.Whole` | each state | yes | no |
| "comes to rest" | backward reachability from the settled states over the non-input edges | yes | **yes** |
| the interface (`Interface`, labels, `Raw`, minimal automaton) | the labelled edges, subsets over the internal (ε) steps | yes | the language of labels, and the subsets each word reaches |
| `Published` | each edge's publishes | no | every distinct publish |
| `WholeReport.States/Edges/Settled`, the second checker's agreement | counts | yes | `Edges` is the count |
| a model that can't step (panic) | each state's events and moves | yes | every step taken once |
| `Bugs`, the violation's path | the first path to a violating state (`wholePath`) | yes | no (any path is a counterexample) |
| fingerprints | each state's bytes | — | — |
| `Consumer.Check`'s `Edges` (the map: types taken → published) | a consumer's runs, not a System's | not affected | not affected |

## The candidates

### Ample / persistent / stubborn sets (fewer states)

They expand, in a state, a subset of the enabled steps. That is sound for a property only if every step left
unexpanded is *invisible* to it (condition C2), plus C0, C1 and the cycle proviso C3. Here every step is visible to
some check made in every state:

- a member's step writes its part of the world, which the invariants read (Hermod's invariants read Hermod's part);
- an outside's step (in a later stage, the interface before it) changes `Ups` and puts an event in a queue: `Settled`
  is about the queues being empty, and the stage's conditions at rest read `Ups` (`upObs` in the reference system);
- `Ignores` runs on every state, over the whole world, so every change to the world is visible to it;
- the interface is the language of the labels: a step with a label is visible, and one without a label is not
  ε-equivalent across subsets, because the subset after a word is a set of *states*, and pruning states changes it.

A reduction whose expanded steps must all be invisible, in a system where none is, is no reduction. The invariants
could be cut into per-part properties to make some steps invisible to each of them. But `Ignores`, the ends at rest
and the interface's subsets would still need every state. **Not sound; not built.**

### Sleep sets (the same states, fewer edges)

In a state s, a step t is put to sleep in s·a when t was explored from s before a and t is independent of a there.
From s·a, t is not taken: its target s·a·t = s·t·a is reached through s·t. The known result holds, and every reachable
state is reached, so every check of the first five rows of the table is kept. The interface is kept too if steps with
a label never commute with each other (independence must hold only between two steps of which at most one has a
label, and inputs depend on everything). Then every path of the full graph has a reduced path that is a permutation of
it with the same word of labels and the same last state. So every word reaches the same set of states, and the raw
automaton, its minimisation, `Raw` and the weights stay the same.

What breaks:

- **"Comes to rest"** reads the edges. Take p with two independent steps, a and t, and let x = p·a. In x, t is asleep.
  Let the rest of x's runs end (each step after a independent of t, so t stays asleep in every one of them). The last
  of those states has only t enabled, and t is asleep: in the reduced graph it has no edge at all. It isn't settled (t
  is still queued or running), so the backward pass finds it stuck, while in the full graph t leads to rest. This
  happens at the end of almost every diamond, so the check would always fail. The only way back is to know where the
  pruned edge goes: s·a·t is the same state as s·t·a, but naming it means walking up the tree that first reached each
  state and keeping, for every edge, which step it was. That costs more memory per edge than the edges themselves
  (about 2 bytes an edge now).
- **The edge count** changes, and the second checker's agreement compares it. That one could be relaxed, but "comes to
  rest" can't.
- With the explorer's state caching, a state reached first with sleep set Z₁ and again with Z₂ ⊉ Z₁ must expand Z₁ \ Z₂
  again, which needs a sleep set stored per state, per worker, under a lock. `wnode` is 12 bytes now.

**Sleep sets that prune: not sound for "comes to rest"; not built.**

### The commutation cache (every edge, some computed by lookup)

Keep every edge, but don't compute an edge that closes a commuting diamond. In s·a, for a step t that commutes with a
in s, the target's fingerprint is fp(s·a) ⊕ Δt(s), where Δt(s) is what t changed in s. Look it up: on a hit, record
the edge; on a miss, compute the move as now. Every edge is still recorded and every state expanded, so every row of
the table holds as it does today, including "comes to rest", the edge count and the second checker's agreement, with
no condition on the search order. It is sound when the composed fingerprint is exactly the real one, which needs:

1. **a fingerprint built from the state's parts**: the world's fields, each queue as a multiset (a sum of its events'
   hashes, so adding one and taking one out commute), each run, the crash and fault counts; two seeded sums, the same
   2⁻¹²⁷ bound per pair;
2. **t's step in s·a the same as in s**: the same run (another member's step doesn't touch it), its event still queued
   (the queues are multisets; a shared queue makes two deliveries dependent), the same `Faults` and `Crashes`, and the
   same parts of the world read. That last condition is the one kvasir can't check today.

**Independence from what kvasir knows.** A state is `World` (an opaque `W`), the queues by consumer, the runs by
member, `Crashes`, `Faults`. kvasir can see writes (compare the parts before and after a step), but not reads. Each
step goes through a function of the whole world:

| Step | Reads | Writes |
|---|---|---|
| `env` | `Env(W)`: anything | its `World`: anything; each event it publishes goes through `Carried`: anything |
| `deliver` | the load: anything (`Lift`: whatever `get` reads, a closure) | the run; the queue; at an end `end` (anything) and maybe a dead event through `Carried` |
| `answer` | `Effect`: anything (`Lift`: `get`) | its outcome's world (`Lift`: whatever `set` writes); a publish goes through `Carried` |
| `crash` | every run | every run, every queue, every host's `end` |

With `Carried` set, as in the reference system (`carriedWhole`, where the seams are), every publish reads and writes the whole
world. So the independence kvasir can prove on its own is empty in practice. To make it non-empty:

- **lenses kvasir owns**: `Lift` by field name (reflection), so that a lifted member reads and writes only that field
  by construction, not by trust;
- **`Env`'s footprint**, declared and checked in every state: compute `Env` on the world with the undeclared fields
  zeroed, merge, and require the same events as on the real world (one more `Env` call per state);
- **`Carried`'s footprint**, by event type, checked the same way, but on every publish. That doubles a cost paid on
  every edge, which eats the gain.

This is POR on the members' declared state, as the brief offered. It is sound once those checks are in place, and the
measurement below bounds what it can win.

## What was measured

In the reference system, `kvasir/por`, worlds «a new item, the hour», «…, a new pod», «a stream change on an item admitted» and
«…, one fault», by stages, `GOMAXPROCS=2`.

**Where the time goes** (CPU profile of the four worlds, the explorer at macchina 4044b4b): 49% in the stage's outside
(the reference system's `stageEnv`), called once for `events` and **once again for each outside step** (`move` recomputed the
whole list of the outside's events to take one). The models' own loads and effects are under 0.5%. An edge's cost is
the explorer's: the move's copying, `Carried`, the encoding of the state and its hash.

**After computing the outside once a state** (this change: `eventsIn`/`moveIn`, the list `events` read reused by every
step from the state), the same counts of states and edges in every stage, and:

| world (writer's stage, 6/6) | states | edges | before | after |
|---|---|---|---|---|
| a new item, the hour | 2,670 | 7,764 | 264 ms | 196 ms |
| … a new pod | 67,409 | 246,289 | 7.0 s | 5.4 s |
| a stream change on an item admitted | 299 | 562 | 32 ms | 29 ms |
| … one fault | 59,209 | 400,264 | 23.5 s | 12.3 s |
| the four worlds, every stage and pass | | | 41.6 s | 25.2 s |

Then the profile is: the stages' `Ignores` check 61% (of which 25% is `ignoresHarmlessly` calling `events`, which
computes the outside's events only to drop them, and 12% is encoding the world again for each ignored event to compare
it); the moves 9%; fingerprinting the successors about 12%. **What depends on the number of edges is about a fifth of
the time; what depends on the number of states is most of the rest.**

**How many edges a reduction could spare.** A scratch count (not kept) of the edges x→y where x was first reached from
p by a step a, the same step u is enabled in p, and p·u·a = y: the edges that close a one-step diamond.

| writer's stage | edges | closing a diamond | of the edges, the outside's |
|---|---|---|---|
| … a new pod | 246,289 | 62.8% | 71% |
| … one fault | 400,264 | 56.7% | 82% |

Most of the closing edges are the outside's steps (the interface before, `env`) and the writer's answers: «env after
answer» 134,357 and «answer after env» 44,769 of 226,780 in «one fault». Some of those diamonds commute only in the
order (an input carrying the planner's signal into Hermod's part, `sigWant`, does not commute with the writer), so
these shares are upper bounds.

**The bound.** About 60% of the edges, a fifth of the time spent on edges, and a cache hit still costing a lookup:
about 10% here. At «everything at once»'s 11.7 edges a state (6.8 here), and with the `Ignores` cost removed (below),
the share of edges might reach half, for about 20–25%. That would need lenses kvasir owns, `Env`'s and `Carried`'s
footprints declared and checked, a fingerprint by parts, and the reference system's `Lift`s rewritten. The exact fixes below
cost far less for more.

## What to do instead (exact, no switch)

1. **The outside's events once a state** (this change, `system.go`/`whole.go`): the same states, edges, interfaces
   and violations, 40% less time on these worlds. The more inputs a stage has, the more it saves: «everything at
   once»'s writer stage, at 11.7 edges a state, mostly inputs.
2. **The `Ignores` check without the outside** (`compose.go`'s `ignoresHarmlessly`: it calls `sys.events`, which
   computes `Env`, and then keeps only `deliver` and `answer`): `sys.eventsIn(s, nil)` gives the same events without
   it. Encoding `w` once per state, not once per ignored event and per end, saves another 12%. This is left to the
   change to `compose.go`'s passes in progress, so the two don't collide.
3. **Fingerprints by parts, incrementally**: hash each part of the state (the world's fields, each queue, each run),
   and re-hash only those whose value changed (a field whose bits are the same as the parent's, such as a slice header
   pointing at the same array, is the same value, because models never mutate their inputs). An outside's step in a
   later stage changes `Ups` and a queue, not the big parts. This is also the first piece of the commutation cache, if
   it is ever wanted.
4. Only then, if the edges dominate a profile, the commutation cache above.

## What this change does not do

No `Options.Reduce` and no `APP_WHOLE_POR`: there is no reduction to switch on. The second checker (`naive.go`) is
untouched and still compares states, edges, states at rest, conditions broken, stuck states and interfaces with the
explorer on hundreds of random systems and stages, so the fix above is checked as every change to the explorer is.
