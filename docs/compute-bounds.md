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
