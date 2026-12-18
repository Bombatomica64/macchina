# How much work must Macchina do?

The baseline is Go Kvasir at cc57db6. The mathematical
claims also apply to any implementation with the same contract. They assume
complete exploration, faithful state encodings and no fingerprint collisions.
See [the guide](../GUIDE.md) for what a run actually guarantees.

## Start with the question the caller needs answered

A general optimizer for arbitrary source and unbounded inputs cannot even
decide whether zero input reads suffice. Given a machine M, take a total
reducer on a natural number n and a bit b. Simulate M for n steps and return
b if it halted, false otherwise. A constant answer suffices exactly when M
never halts. Even if n is free to read, deciding whether b can always be
skipped would decide halting. This argument concerns uniform algorithms
over unbounded inputs. It does not rule out proofs for finite models.

For a finite model specify which inputs are legal, which outputs matter,
what evidence the checker may inspect, the allowed error and what one unit
costs. Fix preprocessing and reuse across checks too. A safety verdict, a
shortest counterexample and an explicit interface have different costs.
If both source and intent are fixed and an answer can be hardcoded for
free, the cost of returning a known verdict says nothing about verifying it.

## An exact bound on calls in the strict ignoring pass

Suppose the checker must establish that an opaque Carried(w,m) returns w
on every pair of W distinct reachable worlds and M distinct ignored messages.
Assume arbitrary pure callbacks, at least two possible world values, no
previous answers, no subscribers, no Copies and no Harmless. Count evaluations
of Carried, with the worlds and messages already supplied.

On the all-good callback, any exact checker must ask all WM questions.
Otherwise change the callback only at a missed pair to return a different
world. Every answer seen by the checker stays the same, yet the verdict
must change. One scan attains the bound. Previously known answers subtract
from this count. If a checked contract proves the *effect* depends only on
a projection, the independent questions can instead be counted over that
projection. The contract must also rule out writes to omitted fields.

[CheckIgnores](../kvasir/ignoring.go) deduplicates replayed worlds before
the strict loop. The test checks all 12 one-pair mutations and counts calls
on success. This is a query bound for that obligation, excluding replay,
memory, encoding and scheduling. The first pass has a bounded cache that
can forget worlds. A stronger obligation than the user's actual safety
intent can itself waste work, for example if some pairs cannot co-occur.

## Sharing work during exploration

The [explorer](../kvasir/whole.go) keeps concrete states for the checks
and reuses individual [model queries](../kvasir/local.go) across states.
The signatures of the callbacks tell us exactly which inputs are available.

| Query | Sufficient input | Work still done separately |
|---|---|---|
| Outside events | World | Delivery, crash, bus and label processing |
| Command outcomes | World, member and current run | Filtering outcomes against the remaining fault budget |
| Next run for an ordinary command | Member, current run and answer fact | Host cleanup, queue updates, counters and checks |

The command is the head of the immutable run's queue. For a fixed effect
result the outcome index identifies the fact, so the third row can be
stored in the second row's entry. Answers are computed only when enabled.
Publish answers take the ordinary bus path. A pending command can appear
in many configurations as unrelated queues change. Reusing an answer
still constructs the successor from the **current** configuration.

For pure callbacks equal inputs give equal results. Replacing a call by
its previous result therefore preserves each expanded state's ordered
steps, successor states and labels. Induction from the initial states
preserves reachability. The graph used for the backward rest check is
unchanged. This does not justify merging the states themselves. A fault
may be available in only one, or a queue may enable a different delivery.

Each worker has its own bounded table. A hash chooses a slot. Reuse
requires the entire world's shallow memory to match, including pointers,
and for effects the same immutable run object for that member. The worker
holds typed references so addresses cannot be recycled during a hit.
This relies on the same immutable model inputs and results as the delta
encoder. Even a field omitted from the state encoding can cause a miss.
The table can forget entries and bypass large result lists. During a
fused run the immediately preceding outside events can be reused if the
world is unchanged. Audit mode recomputes them. With the race detector enabled, ordinary
cached expansions also check the encoded world returned by an outside
event or command effect before and after the step. This catches, for
example, a host's end callback writing to a fresh slice allocated by the
effect. It cannot establish purity for arbitrary callbacks.

`WholeReport.EnvReused`, `EffectsReused` and `AnswersReused` count avoided
calls while expanding states. They exclude independent verification and
replay. Counts depend on scheduling, locality and eviction. With an opaque
function and no prior answers, computing its value at every requested
input requires at least one call per distinct input by the same missed-pair
argument as above. These counters measure savings, not a certificate of
that optimum. The table deliberately recognizes only a subset of equal
inputs.

## The same graph can require 14 or 8,204 states

[The test](../kvasir/bounds_test.go) emits n binary labels. A hidden branch
can remember the position of any one observed 1, or remember nothing.
At depth d the reachable worlds are the d possible positions and zero.
Summing gives (n+1)(n+2)/2 worlds. After a particular prefix the subset
contains zero and precisely the positions of its ones, tagged by depth.
Thus the original [buildFor](../kvasir/compose.go) constructed 2^(n+1) − 1 distinct
live subsets before adding observation sinks.

Count explicit deterministic states preserving every possible label prefix
and the set of possible end observations after it. Use one sink per distinct
observation, as Kvasir does. Two prefixes requiring different futures cannot
share a state since the same continuation would then have the same outcome.

* **Hidden position.** All prefixes at depth d permit the same continuations
  and the same final observation. Different depths have different remaining
  lengths. Exactly n+1 live states and one sink suffice and are necessary.
* **Visible position.** Two different equal-length prefixes differ at some
  bit i. Append zeros to length n. Exactly one prefix now permits observation
  i. Every prefix needs its own state, plus n+1 sinks, hence 2^(n+1)+n.

This is the residual-language argument behind Moore refinement. Treat an
end edge as labelled by its observation, since several edges marked -1
can leave one state. Initially separate sinks by observation. Each refinement
separates states by enabled labels and successor classes. A split witnesses
a distinguishing continuation by prepending the differing label to a
previous witness. At stability induction on continuation length proves
equal futures within each class. This proves minimality on reachable inputs
of the form buildFor produces, excluding diagnostic counts and weights.

For the hidden case an alternative can verify a partition by depth before
determinization. Scan the graph to check that each nonfinal world offers
exactly both labels into the next layer and no end, and each final world
has the same end and no moves. These checks suffice by backwards induction.
This takes linear work in this graph. Even the original unit-weight sum
per layer is available analytically here. Zero occurs in 2^d subsets and
each of d positions occurs in half of them, so the sum is 1 at depth zero
and 2^d + d·2^(d−1) otherwise.

## How the builder uses the bound

An audience sees labels and final observations. The builder starts the
ordinary subset construction. For graphs of at most 65,536 nodes and
524,288 edges, it tries [strong bisimulation](../kvasir/quotient.go) once
when the number of discovered states exceeds the graph size or the
distinct subsets contain over four node memberships per graph node on
average. These are cost heuristics. The size caps bound extra heap usage
even when the main graph lives on disk. They do not predict the optimum.

Two nodes in one block have the same end observation and the same set of
(label, destination block) pairs. Internal edges have their own label 0.
Multiplicity cannot affect the set of possible futures. On a DAG, compute
the blocks from the leaves upwards. With cycles, start from observations
and refine until stable. Discard the result if 64 rounds do not suffice.
For each step from any member there is a matching step from every other
member into the same block. By induction this holds for any finite string
of internal steps and hence for closures and visible moves. Starting at the
projected roots and expanding one representative per block therefore
preserves the full language, separately for every audience. Moore
minimization still follows because distinct blocks may have equal futures.

The projection can change which subsets overlap. On this path, follow
the original graph paired with the final interface from the roots.
Internal steps keep the interface state and labelled steps advance it.
The reachable pairs are exactly the possible concrete nodes at each
interface state, by induction on paths. Sum each node's weight once at
each such state. In the hidden example this gives d+1 at depth d.
For nonnegative weights this remains an upper bound on represented
combinations and never exceeds the old per-subset sum. If more than
2^20 extra pairs beyond the first per node are needed, the builder falls
back to the original construction and counting rule. The independent
checker constructs the full original subsets and unions their members
by final state to verify the new weights.

For a nonempty interface, compare these quantities separately.

* `len(Next)` is the minimum explicit state count for the visible language,
  including sinks. It is not a CPU lower bound.
* `Raw` is the number entering minimization. `Probe` counts states discovered
  by abandoned attempts. Include both to measure construction work. Probe
  can vary with batching. `Quotiented` identifies the union counting rule.
* Measure CPU and memory separately. Refinement sorts each node's outgoing
  pairs per round, and the weight pass visits reachable pairs and follows
  their edges. Neither cost appears in the state counts. A smaller
  automaton before minimization need not make a whole run faster.

Run `go test ./kvasir -run 'Test(HiddenPositions|IgnoreQueryBound|CyclicAudience|WeightsAcrossPrefixes)$' -v`.
The hidden case checks the minimum and weights through depth 40. The
visible case checks the exponential minimum through depth 12.

## Related work

* [Clemente and Mayr](https://arxiv.org/abs/1711.09946) study reducing
  nondeterministic automata while preserving language.
* [Valmari and Lehtinen](https://arxiv.org/abs/0802.2826) address efficient
  minimization once a partial deterministic automaton exists.
* [Parsimonious optimal DPOR](https://www.diva-portal.org/smash/get/diva2%3A1906488/FULLTEXT01.pdf)
  illustrates how optimality depends on which executions count as equivalent.

## Merging retry histories during exploration

Consider a reliable stage on the plain bus with a crash budget C below
MaxDeliver. Suppose every counted redelivery comes from a bus crash.
Then each message's count is at most the crashes so far. Even a message
that experiences every remaining crash stays below MaxDeliver.

Erase the counts in queues and runs, keeping the global crash count.
Equal projections have the same world, pending work, and enabled moves
up to duplicate deliveries. Loads see the message without its count.
A crash still ends every active run, calls its end hook and requeues the
message. No dead letter can be generated. Each move matches in both
directions with the same label, input status and projected successor.
This preserves settled states and paths to rest as well as observations.
The explorer performs the projection before queue sorting and insertion,
so it avoids expanding the extra states.

Reliability alone does not establish the premise. An effect can have
only failing outcomes, or a reducer can fail after several commands.
The first such counted failure or any external crash invalidates the
attempt. Up to that first step the projection argument holds, so a
complete search cannot miss the first exception. The stage restarts
with ordinary delivery counts and fresh graph and interface storage.
Progress callbacks can consequently see the state count restart.
As with other reductions, only a complete search establishes a verdict.

This is automatic for eligible stages without Fused, Reduce, Harmless
or a custom Weight. CheckWhole is unchanged.
When WholeReport.CrashOnly is true, States, Edges, interface weights and
the resulting Whole estimates refer to the projected graph. They do
not bound the number of unmerged retry histories. ConfirmStageTo with
Naive.Raw explores those histories and checks each class for matching
labelled successors. Run `go test ./kvasir -run TestCrashOnlyDeliveryCounts`
to exercise both the reduction and fallback.

### Bounded fault injection

A fault and a crash can together kill a message. The stage therefore
keeps counts through the transition spending the last unit of both
budgets, including the dead-letter decision. Once both budgets are
exhausted they stay exhausted. The explorer erases remaining counts on
entry to this region, before sorting queues and computing fingerprints.

There are two exceptions.

* If the last fault answered a command and the run continued, its end
  can still fail. Keep that run's exact count and mark it pending until
  it ends. The marker is the bitwise complement of the nonnegative count
  in the running message. On failure restore the count before deciding
  whether the message dies. Clear it on requeue. A crash spending the
  last unit already ends all active runs.
* A reducer can fail even without a budgeted fault. A counted failure
  after erasure outside the pending run invalidates the search. Retry
  with exact counts for the affected queue, including all members that
  share it. Limit this to two queue exceptions to bound restart costs.
  A further exception or an external crash restores ordinary exploration.

To see why this works, compare states with identical projections. Until
both budgets are spent they are identical. Thereafter the pending run
and exception queues still agree exactly. For every other delivery the
first transition that would consult its erased count invalidates the
attempt before the explorer accepts the successor. Thus a completed
attempt matches all moves in both directions, including publications
and paths to rest. A late restart can cost more CPU than the original
search. The stage report includes discarded attempts in `Elapsed`.
`Restarts` counts them and `DiscardedStates` counts their discovered
nodes. Add that count to `States` to measure all discovered nodes across
attempts. A counterexample decodes pending counts and warns when the
projection may have erased delivery history.

`WholeReport.SpentRetries` marks this counting rule. The same eligibility
restrictions apply as above, with BoundFaults in place of Reliable and
MaxDeliver greater than one. The second checker keeps the actual counts
and records pending runs separately. The raw comparison tests include
duplicate messages, delayed failures and a self-failing queue alongside
a queue whose histories can merge.

### Crashes supplied by earlier stages

With negative `System.Crashes`, a later stage receives crashes through
its inputs. `Stage.MoreCrashes(w)` supplies an upper bound on the number
still possible. The explorer checks the bound on every transition,
including internal commands, publications and end hooks. It must remain
nonnegative, never increase and decrease strictly on every crash. An
invalid transition discards the attempt and restores exact counts.
Without the callback these stages keep their original behavior.

For an acyclic upstream interface, visit its states in reverse topological
order. A sink has bound zero. For each other state take the maximum over
outgoing edges of the destination's bound plus one if the edge carries
a crash. When several inputs must synchronize on **every** crash, the
minimum of their bounds suffices. For independent crash sources use
their sum. The world already stores the upstream positions, so no extra
crash counter enters the fingerprint.

For example, given one upstream interface `in`, its bounds `left` and
the position `w.Up`, a stage can use

```go
st.MoreCrashes = func(w World) int { return left[w.Up] }
st.WorldWeight = func(w World) float64 { return in.Weight[w.Up] }
```

Use `WorldWeight` when the weight depends only on the world. The original
`Weight` callback takes precedence and disables this reduction because
it can observe delivery counts. As at the first stage, `Whole` estimates
combinations of projected states, including projected upstream histories.

By telescoping, crashes so far plus the current bound never exceed the
initial bound. In reliable stages the explorer checks that the bound is
below MaxDeliver before relying on this inequality. In bounded-fault
stages both the fault budget and the upstream bound must reach zero
before counts are erased. A non-crash transition can also drop the bound
to zero. Only a step actually spending a fault marks its run pending.
A later unexpected failure still triggers the exact-queue retry.

Run `go test ./kvasir -run 'Test(RandomUpstreamRetries|UpstreamRetryHistories)'`
for weighted comparisons with unreduced exploration, raw successor
checks, replay, and fallback on malformed bounds.
