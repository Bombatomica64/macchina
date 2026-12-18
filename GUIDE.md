# Proving an event-driven system: the guide

For an agent (or a person) asked to turn a system of consumers, queues and workers into a proven state machine with
`macchina` and `kvasir`, as the reference system did. Read it whole before starting; it says what to do, in what order, what
"done" means, and when to stop and ask.

The idea comes from @ohdearlordylord ([Hapsland](https://github.com/dearlordylord/hapsland)): instead of
specifications that drift from the code, the system is a state machine, a reducer read off the code. The reference system took it
two steps further: the reducer **is** the code that runs in production, and it is **proven**, layer by layer, up to
what the system is for.

The worked example is a private production event system (the reference system below); its paths are cited as
examples.

## The method in four layers

1. **Each consumer is a pure reducer** (`macchina`, `kvasir.Consumer`): `state + input → state + commands`. The handler
   loads the state, then `kvasir.Handle` drives the run: it feeds the delivery to the reducer, executes the commands it
   answers with (a read, a write, a publish) in order, and feeds each result back as a fact. The reducer decides; the
   I/O stays in the handler. **The reducer runs in production**, so what is proven is what runs.
   `Consumer.Check` explores every run from every state the load may return, with every answer each command may get
   (an error always among them): every run ends within its budget, nothing deadlocks, the invariants hold in every
   state, the end conditions hold at the end of each run.
2. **Each component that keeps state between runs gets a lifecycle model** (`kvasir.System`): its members (the real
   reducers, each with a hand-written `load`, what its handler reads from the world, and `effect`, how each command
   may change the world), a small world standing for the database, the bus (any queued event may come next, a failed
   run NAKs, the MaxDeliver-th failure goes to dead, a wait NAKs without counting, one crash anywhere cuts every run;
   a member that acts only on one consumer's dead events, its own, takes `kvasir.DeadOf(name)`, not `DeadType`: every
   other consumer's dead event delivered to it would interleave with its runs for nothing: in the reference system, a writer's
   stage 31 times larger on a world with one fault),
   and the outside's events (`Env`, with a budget so the exploration ends). Checked: invariants in every state,
   `Settled` conditions at rest, and that every state can still come to rest (no loop for ever). **The loads and
   effects are the one place the proof is about a copy of the code**: keep them small and write them by reading the
   handlers.
3. **The graph**: every event type published is taken by someone or is a declared end; every loop of the graph has a
   lifecycle model proving it ends.
4. **The intents**, what the system is for, end to end: a catalogue (`intent.md`) where each intent has the condition
   that checks it, or is a declared gap, and a test that fails when catalogue and conditions disagree. They are checked
   at rest in **one world** composed of the lifecycle models (`kvasir.Lift` puts each model on its part; one bus, one
   clock, one crash), **with the outside working** (`System.Reliable`: databases and APIs answer; pods are yours, so
   the crash stays). Where a model had an imagined outside for a neighbour, the neighbour's real publish now does it:
   a *seam*, the contract between the two, written once (in the reference system, `carriedWhole`). Then **with the outside
   failing finitely**: `Faults` failures (`BoundFaults`), an error or a fact `System.Fault` names (a download cut, a
   store's fault reported in a fact), after which everything answers; each intent has its *form under faults*, the
   same outcome or an alarm that says why not, checked in the same worlds.

### When the whole world is too big: stages

Independent components multiply. When a world doesn't finish (`kvasir.CheckWhole` stops at `MaxStates` or `MaxHeap`,
`WholeReport.Deepest` shows where it keeps growing), cut it into **stages** along the events and explore each with
`kvasir.CheckStage` (`kvasir/compose.go`; the example is `kvasir/example_test.go`, the real one the reference system's
`cmd/app/compose_test.go`):

- order the stages so events flow forward (in the reference system: feed path → stream → Syn → Hermod);
- the first stage has the outside, the clock and the crash (`IdleCrash: true`); a later one has its own outside plus,
  as `Env`, the interface of the stage before (`Input: true`), and `Crashes: -1`;
- `Stage.Shows` says which published events a later stage takes (the label), with any part of this stage's world the
  later stage's seam needs (the reference system: what Hermod owes Google after an event, which only Syn's part knows);
- `Stage.Obs` is the stage's part of the world at rest; the last stage checks every intent on its world with the
  earlier parts taken from the interface's sinks;
- `Stage.Ignores`: every event another stage published that this one never hears from the stage before must change
  nothing here, checked in every state. Run the earlier stages again with the later stages' events; the last stage
  checks its own in its single pass. The second pass needn't explore again: `Ignores` changes no step, so
  `CheckStageKept` keeps the tree the exploration reached its states by (about 12 bytes a state) and
  `Explored.CheckIgnores` steps along it once a state, checking the new events on each distinct world: the same
  report as exploring again, without its every successor, interface or backward pass (`ConfirmIgnores` confirms it
  with the second checker).

It is the whole exploration, not an approximation, when those checks pass and a stage's part of the world changes only
by its own members, its outside and the labels. **Validate it once** with planted mistakes (mutation testing): put
errors in the seams on purpose and require the whole and the stages to break the same conditions on the worlds the
whole can finish (the reference system: `TestTheStagesFindWhatTheWholeFinds`, 18 of 18). The stages' size bound
(`Interface.Whole`) is an upper bound and can be very loose: don't size a run with it.

- an event a stage takes only to redo something idempotent (the reference system: Saga rewriting its page on every event it
  takes) need not be relayed to it through the stages between: there it is an ignored event, and `Stage.Harmless`
  accepts its change when the change only goes toward what the conditions require and nothing reads it otherwise (a
  page written again); check every reader before using it;
- a row a later stage reads directly (not through an event) travels as a label too: `Stage.Signals` gives, for a
  step, the changes to this stage's part that a later stage reads, which the later stage's `Carried` applies to its
  copy (the reference system: Saga reading the proposals njord-proposals wrote); they must pass through the stages between
  (`Shows` keeps them);
- each stage records only its own part's announcements, and the world at rest is merged field by field, each field
  from the stage that writes it.

- the stages need not be a chain: `Stage.To` gives a stage one audience per later stage (`CheckStageTo`, an
  Interface each), so independent branches (in the reference system: the main chain, the nightly chain's start, the sales path)
  don't carry each other's events, and the last stage joins them on the clock and the crash. Keep the stages a tree:
  two paths from one stage joined again (a diamond) pair runs of that stage that differ, an over-approximation that
  can raise false alarms and blows up the joining stage;

What doesn't cut: components that read each other's state both ways (a lock and its handover, the reference system's Hermod
targets, sweep, apply and census); keep them in one stage and shrink that stage instead (a queue is a multiset:
`kvasir` keeps it canonical; drop what the outside's failures would add where the outside is assumed to work).

## The steps, in order

1. **The runtime**: vendor `macchina` and `kvasir` (`scripts/vendor-into.sh`), write the host that runs a reducer in
   production, and put the simplest component on it. *Done when*: it runs in production from its reducer and its
   `Consumer.Check` passes in CI.
2. **Every component on the machine**, a group per PR. *Done when*: the list of components off the machine is empty
   and a test keeps it empty.
3. **CI runs the machine**: the e2e tests record every run `Handle` drives (`kvasir.Observe`) and fail on an edge of
   the map never run, a command's answer never explored, or an impure reducer (`kvasir.Impure`). *Done when*: an
   edge without an e2e turns CI red.
4. **Lifecycle models** for every component with state between runs. *Done when*: each has its `System` passing, with
   `Bugs` empty or each entry in an issue.
5. **The graph**: no unproven loop. *Done when*: a new loop without a proof fails a test.
6. **The intents and the whole world**: `intent.md` and its test; the whole world, run by hand, with a report
   (states, time, memory, what it found); stages for the worlds too big. *Done when*: every world is explored
   completely (whole or by stages), or the report says why not, and the intents hold, or each violation is a bug with
   its issue.
7. **Keep it true**: the repository's agent instructions say that a handler reading or writing something new changes
   its model in the same PR, a new stateful component gets a model, a new intent goes in the catalogue, and a change
   to a model or a seam means running the whole world; a scheduled job runs the whole world weekly and opens an issue
   on a violation.
8. **Three times**: after the merge, the whole suite green three times on the last commit of `main`.

## Rules, so the proof doesn't cheat

- A known bug goes in a `Bugs` map (condition → what's wrong): the check reports it with its counterexample every
  time, and **fails when it no longer shows** until the entry is removed. At the end, every `Bugs` map is empty.
- Every bug found gets its **own** issue and PR, with the counterexample, the consequence and an e2e that reproduces
  it, never inside the proof's stack. Read the production code the counterexample crosses before calling it a bug:
  two of the reference system's violations were the composition's own mistakes (a seam counting a redelivered event twice; an id
  read in the wrong model's form).
- An exploration is complete or says so (states, where it stopped, why). Never a cap that hides incompleteness.
- Model callbacks, including loads, effects, reducers, `Env`, `Carried` and the host's end, must be pure.
  Treat inputs and returned values as immutable, including their backing arrays and maps. Clone before writing.
  The explorer can [reuse the same result](docs/compute-bounds.md#sharing-work-during-exploration) in several states.
- Seams dedup a republished event by its id, as the code does, or they find false bugs.
- A model's panic is a violation with its path, not the end of the exploration: it is often an interleaving the
  component's own model never saw (that is how the reference system found a Hermod race).
- A world whose depth grows with its states is infinite, not big: something grows without end (in the reference system, an id
  gaining a suffix every round). No memory finishes it; find the loop (`WholeReport.Deepest`).

## Performance (the explorations run many times: they must be fast)

In the order it mattered in the reference system:

- **Each world only with the models it is about**: an idle component in the same world multiplies the states for
  nothing (773,593 → past 5 million with two idle ones).
- **A compact fingerprint, not JSON** (kvasir's binary encoder; 64% of the time had been `json.Marshal`). It tells
  states apart exactly where their JSON does, never less (that would lose states) and not more where the two would
  count one state twice: a nil and an empty slice or map are one state in a field with `omitempty` (JSON writes
  neither, a reducer's `len` reads 0 in both, and a slice cloned or re-sliced to empty is ordinary Go), two elsewhere
  (`null` and `[]`). The second checker and `System.Check`, keyed by the JSON, count the same states (macchina#26).
  `System.Check` keeps its keys with each queue's runs of equal events written once with their count (the same
  identity as the JSON, `kvasir/checkkey.go`), and macchina's explorer keeps keys, not states: a system whose queues
  pile up duplicates went from about 70 KB to about 1 KB a state.
- **All cores** (`Whole.Workers`), and memory per state: about 50–80 bytes with `CheckWhole`.
- **Stages** before more memory: four times the memory gave four times the states and no end; stages turned 41
  million states into 1.9 million, and finished a world that 48 GiB couldn't.
- **The explorer's own work, not the models'**: in the reference system's stages the loads and effects were under 0.5% of the
  time; a stage's outside (the interface before it) computed again for each of its steps was 49% (now once a state).
  Partial-order reduction was studied and not built: no state-reducing POR is sound for kvasir's checks, and sleep
  sets break "comes to rest" (`docs/por.md`, with the measurements).
- Profile before optimising; keep `MaxStates`/`MaxHeap` on every exploration and a variable to pick the worlds; big
  explorations run by hand (or on a cluster), small ones in CI; respect the machine's RAM. macchina's own suite does
  the same: the large randomized comparisons run reduced by default and at full size with `MACCHINA_LONG=1`
  (README, "Tests").

## Is the explorer right? The second checker, collisions, the stages

The proof rests on the explorer (`CheckWhole`, `CheckStage`) being right. Three things make that more than trust.

**A second checker** (`kvasir/naive.go`): an explorer written apart from the first, from its documentation, that shares
only the models with it. It keeps every state whole (its JSON is the key), so it has no fingerprints. With `Naive.Raw`
it keeps each queue in the order its events came and delivers every one, duplicates included, so the multiset
reduction is not taken on trust: it checks that the states of one class (the same events in another order) take the
same steps into the same classes with the same labels, which makes the reduction a bisimulation. Its bus, its labels,
ends at rest and ignored events are its own code (but `Harmless`, whose independent check is the random comparison of
`TestIgnoringIsSoundOnRandomSystems`). It explores breadth-first on one goroutine, and "comes to rest" is a
forward fixpoint. A stage's interface is its own subset construction, walked against the explorer's from both starts
(the same labels and ends after every word); the explorer's automaton is then shown minimal by the table of
distinguishable pairs, and its weights are summed again. `ConfirmWhole` and `ConfirmStageTo` run both checkers and
fail (`ErrDisagree`) on any difference in states, edges, states at rest, conditions broken, states that can't come to
rest, completeness, or interface. In macchina the two are compared on hundreds of random systems and stages (locks,
waits, interruptions, shared queues, crashes, bounded faults, Carried, dead events; inputs carrying crashes,
audiences, signals, ignored events, weights). Five mistakes planted in the explorer are each caught: 12-bit
fingerprints, a delivery skipped as a duplicate whatever its failures, `minimize` stopped after one round, subsets
without their internal steps, and an ignoring pass that skips the tree's leaves. `minimize` is also checked on random
automata. A repository confirms its own small worlds with `ConfirmWhole`/`ConfirmStageTo` in place of
`CheckWhole`/`CheckStageTo`.

What it found in the explorer, on random stages and before any of them merged: an input carrying a crash took its
world (computed before the crash) after the crash, losing what the crash left (a host's end, a dead event's `Carried`):
now the world first, then the crash; and the strict `Ignores` check looped for ever on a member that waits on the
ignored event.

**Fingerprint collisions.** `CheckWhole` takes 128 bits of each state: two `maphash` sums of its bytes under two
independent random seeds, the second with its last bit forced to 1. The table of the states seen keeps 107 of them, in
16 bytes a state with its id: the second sum whole (63 bits that count), 32 bits of the first in the slot, and 12 more of
the first by the shard the slot is in. Taking the sums as independent random functions, two different states collide with
probability 2⁻¹⁰⁷. Over n states there are n(n−1)/2 pairs, so the chance of any collision is at most n²/2¹⁰⁸: about
8·10⁻¹⁸ at fifty million states, 10⁻¹⁵ at 574 million, 1.2·10⁻¹⁴ at two billion, 6·10⁻¹⁴ at four billion (the most there
can be: a state's id is 32 bits). The seeds are new on
every run, so the chance doesn't accumulate on one unlucky seed. Running a world again is a fresh draw. A collision can
only lose states: a state taken for one already seen is not checked and not expanded. So it can hide a violation but
never invent one, and every violation reported is a path stepped again from the initial world. A stage's subset
construction keys its subsets by two seeded sums of the members' ids, kept whole (at most n²/2¹²⁸). What the bounds
assume is the independence of `maphash` under different seeds. `maphash` is not cryptographic, but the states are not
chosen by an adversary who knows the seeds. On every world small enough for the second checker there is no collision at
all: the counts agree.

**The stages are exact** (the argument behind `compose.go`). Take two stages, A before B. A whole state is A's part
(its world part, its queues, its runs) with B's part. The conditions are those in `compose.go`:

1. *acyclic*: an event B publishes that A takes, or that A's `Carried` sees, does nothing there. Checked by
   `Stage.Ignores` in every state of A, one step at a time: each run of it ends at once and well, publishes nothing,
   and leaves the world as it was. The last stage may let it change the world harmlessly (`Stage.Harmless`): then every
   state is checked again with the changed world in its place, for the same conditions, steps and publishes
   (`harmless.go`).
2. *B's part changes only by B's members, B's own outside, and what A's labels carry* (the clock's event, the events
   shown, the signals).
3. *one crash*: the whole's crash is A's (`IdleCrash`, so it may come when A is idle), and B crashes only on that label
   (`Crashes: -1`).
4. *one step, any order*: what one step does at once (the runs a crash cuts, the events a label carries) leaves the same
   world in any order. A stage does its own and then the label's, the whole does them in its own order. Checked by
   `System.EveryOrder`.

*From the whole to the stages.* Take any path of the whole and drop B's steps and the deliveries to A of B's events.
By (1) those deliveries change nothing and publish nothing, so they only stutter. What is left is a path of A alone
through the same A-parts. Its labels, in order, form a word w of A's labelled graph (internal steps are ε). B's steps,
interleaved with the labels in the same order, form a path of B fed w: by (2), B's part depends on nothing else. The
interface accepts exactly the words of A's paths, since the subset construction and Moore's minimisation both keep the
language. So B's exploration has this path, with the interface in the state for w. Every whole state's A-part is
reached by A and its B-part by B, and so every violation of the whole is found by a stage.

*From the stages to the whole.* Take a path of B fed a word w accepted by the interface. Some path of A has the labels
w. Interleave the two, putting A's internal steps anywhere between the labels. That is a path of the whole: A's steps
don't depend on B, by (1); B's steps depend on A only through the labels, by (2); and the crash is one step, by (3).
So nothing a stage reports is unreachable in the whole. That covers B's invariants and A's.

*At rest.* The whole is at rest when A and B both are. An end edge from interface state q to the sink with Obs o
exists when some subset merged into q has a state at rest, its outside done, whose Obs is o. Minimisation merges only
subsets with the same future, so this holds for every word that leads to q. Pairing B at rest in q with o is therefore
a state of the whole at rest. The converse holds too, so a condition at rest that reads only Obs and B's part is
checked exactly.

*Comes to rest.* Each stage checks it without its inputs. From any whole state, run A to rest (A's own check). Its
labels only feed B's inputs, which are always enabled. Then let B reach rest on its own (B's check). Neither run may
spend a failure (`Faults`): the budget is one for the whole, each stage explores with a copy of it, and the other stage
may have spent it. So a stage's check leaves out the edges that spend one, as it leaves out the inputs. Then deliver to A
the events B published, which by (1) end at once. The whole is at rest. So the stages passing implies the whole
passing. The converse can fail: a state of B that needs more of A's labels to come to rest is reported by B's stage,
and the whole might still reach rest through those labels. In that one direction the stages may raise a false alarm,
but they never miss one.

*Many stages.* Induct along the chain, with A taken as everything so far. With audiences (`Stage.To`), a stage hears
several stages before it. Those are independent branches that share only the clock and the crash, so their words
interleave freely except on those shared labels. The product with synchronisation on them is exact. Two paths from one
stage joined again (a diamond) pairs runs of that stage that differ, which over-approximates.

**Atomic runs** (`System.Fused`, the argument in `fused.go`). In a stage of one member, the states inside a run are most
of the states, and the outside's steps commute with most of them. `Fused` takes a whole run as one step (Lipton's
reduction) and keeps a state inside it only where an event of the outside doesn't commute, at each point a crash can cut,
and where the run shows a label. Three more cuts come with it, each optional: the outside's events alone where the runs
can wait (`OutsideFirst`), the failed deliveries that can no longer kill an event forgotten (`MoreCrashes`), and the end a
stage before comes to chosen only at rest (`EnvEvent.Last`).

- The model declares three things: the member's part of the world (`Same`, `With`) and which of the outside's events may
  change it (`Moves`). The explorer checks them as it goes and stops where one is false. `Fused.Audit` checks them inside
  the runs too, and is slow: run it on the small worlds.
- `Place` and `Class` are optional: with them each different run is taken once, whatever place the stages before are in
  (`memo.go`). A run, a condition inside it and an ignored event's check must not read the place. It is checked as it goes,
  on a sample of the uses: a step that asks first whether the place is there may be missed. `Fused.AuditPlaces` looks at
  each run from every place it is used from, for a few times the cost: use it on the runs nobody waits for.
- What it can't check it asks: an invariant, a run's label and an ignored event's check must read the member's part alone
  when `OutsideFirst` is on, and no condition but those at rest may read the places of the stages before.
- It is refused with `Reduce`, `Harmless`, `Drops`, `LostAcks`, `Copies` and `OnePlace`.
- "Comes to rest" is weaker with `OutsideFirst`: a run that goes round until an event of the outside lets it out is not
  reported. The whole does come to rest.
- Compare with and without it, on every world small enough: the same conditions broken and the same interfaces.

**What a stage hands on.** An end of a stage (`Stage.Obs`) that keeps more than a later condition reads multiplies every
later stage's states. Keep only what a condition still to check reads, and have a test that says so.

## What it does not prove (write it in the final report)

- That a command does the right thing (a rule, a parse, a query): tests.
- The hand-written loads, effects and seams are copies of the code.
- Beyond the budgets: one crash, MaxDeliver, a tick of each kind, small worlds.
- A bus that drops a duplicate, loses an ack or hands out one event at a time, unless the world asks for it:
  `System.Drops`, `LostAcks`, `Copies` and `OnePlace` are off by default. A stage refuses `Drops`, and `Reduce`, `Fused`
  and the second checker refuse all four.
- The outside beyond the stated assumptions.
- An intent nobody wrote: the catalogue exists for that, and its gaps are named. Check what a condition really
  checks: the reference system's planted mistakes showed one checking "nothing pending" where "the right thing arrived" was
  meant.

## When to stop

Done, and the work stops, when **all** of these are true, each verified, not inferred:

1. No component off the machine; a test keeps it so.
2. CI runs every edge of the map at least once; an edge never run, an answer never explored or an impure reducer
   fails CI.
3. Every component with state between runs has its lifecycle model; every loop of the graph is proven to end.
4. Every `Bugs` map is empty, or every entry left has its open issue or PR with counterexample and e2e.
5. Every intent has its condition or is a declared gap with the reason; the catalogue test passes.
6. Every world is explored completely, whole or by stages, within the RAM allowed, or the report says how many states,
   where it stopped and why it can't go further without changing the method.
7. Everything is on `main`, and the whole suite passed three times on the last commit.
8. A final report: the bugs found and their PRs, the intents and gaps, the states per world, and what it doesn't
   prove.

**Stop and ask** (the person who assigned the work) when: a step would change production behaviour beyond fixing a bug
found; an exploration doesn't fit the RAM even with a smaller world and stages; an intent isn't clear from the
documentation (what the system must do is not the agent's call); an authorisation is needed (writes to external
systems, secrets).
