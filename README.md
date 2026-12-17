# macchina

A small Go kit for writing a flow as a pure reducer and checking it. It uses the
ideas of [Hapsland](https://github.com/dearlordylord/hapsland)'s agent-flow model,
but none of its code:

- One pure function, `state + event → new state + ordered outputs`. Outputs are
  **commands** (the host must do something and answer with a fact event),
  **facts** (something the reducer established) and **decisions** (policy choices,
  kept for audit and display).
- The host executes commands and feeds their results back as events. Time is
  event data; the reducer never reads a clock or does I/O.
- Because the reducer is pure, the same function drives production, replays
  recorded traces, is explored exhaustively by a model checker, and produces a
  diagram that cannot drift from the code.
- Termination comes from **event budgets**: every delivered event spends one
  unit, and exhaustion moves the machine to a terminal phase. **Terminal phases
  self-loop**: later events change nothing and emit nothing.
- Liveness is checked under a **fairness assumption**: every requested command
  eventually gets one of its declared answering facts. A stalled host is outside
  the model.

Standard library only. The package is about 1200 lines, small enough to copy
into a consumer (see [Distribution](#distribution)).

## The contract

```go
type Machine[S, E, O any] interface {
	Step(state S, event E) (S, []O)
}
type StepFunc[S, E, O any] func(S, E) (S, []O) // adapts a function

// Outputs: use the ready-made type, or implement Classified on your own.
type Output[P any] struct { Kind Kind; Name string; Payload P }
macchina.Command("Fetch", url)  // KindCommand
macchina.Fact("Fetched", n)     // KindFact
macchina.Decision("Retry", n)   // KindDecision
```

`Step` must be deterministic and must not mutate its input state in place (clone
slices and maps before changing them). Output and event names are part of the
contract: traces, fairness declarations and diagrams refer to them, so keep them
as constants. An event's name is its `Name()` method, its value for string types,
or its type name.

States, events and outputs should be JSON-encodable. The explorer identifies
states by their JSON encoding unless you set `Spec.Key`. It keeps each state's
key, its pending commands and its edges' events, but a state itself only until
it has expanded it: a counterexample's states and outputs are rebuilt by
stepping again from the initial state along the path (which is why `Step` must
be deterministic; a replay that reaches another key panics). The memory per
state is about the key's size.

## Exploring

```go
rep := macchina.Explore(macchina.Spec[S, E, O]{
	Machine:    m,
	Initial:    []S{start},
	Events:     func(s S) []E { ... },          // every event that can arrive in s
	Terminal:   func(s S) bool { ... },         // finished; must self-loop
	Quiescent:  func(s S) bool { ... },         // resting; fine if nothing happens next
	Invariants: []macchina.Invariant[S]{{Name: "cap", Check: func(s S) error { ... }}},
	Answers:    map[string][]string{"Fetch": {"ok", "err"}}, // command -> answering events
	Phase:      func(s S) string { ... },       // for the diagram
}, macchina.Options{Budget: 8, Walks: 100, Seed: 1})
if err := rep.Err(); err != nil {
	t.Fatal(err)
}
```

`Events` lists host facts and environment inputs, including parametric ones over
small finite domains (`macchina.Cross` builds the product of two domains). The
explorer searches breadth-first up to `MaxStates` (default 100000) and `MaxDepth`,
so every counterexample is a shortest one. `MaxStates: -1` skips the exhaustive
search, for spaces too big to enumerate; seeded random walks (`Walks`,
`WalkLength`, `Seed`) then run the per-state checks.

By default each check is reported once, with its shortest trace (see [Allow-lists](#allow-lists) for every violation). The checks:

| Check | Fails when |
|---|---|
| `invariant:<name>` | an invariant returns an error in a reachable state |
| `deadlock` | no event is enabled in a state that is neither terminal nor quiescent |
| `unanswered` | a command is pending but none of its answering events is enabled (disable with `AllowUnanswered`) |
| `livelock` | the machine can cycle forever without passing a terminal or quiescent state, along a **fair** cycle: one where every requested command is answered, even if the answer requests it again (disable with `SkipLiveness`) |
| `budget` | with `Budget > 0`: a state reached after `Budget` events is not terminal, or a cycle avoids terminal states |
| `terminal` | an event changes a terminal state or makes it emit outputs |

The explorer tracks pending commands itself: a command listed in `Answers` is
pending from the step that outputs it until an answering event arrives. Each
answering event clears one request of every command it is listed for. Commands
not listed in `Answers` are fire-and-forget.

A cycle is unfair, and so cannot be a livelock, only if some command stays
pending in every state of it and no event in it answers that command. In that
case the host would have to withhold the answer forever, which the fairness
assumption rules out. A cycle whose answering event requests the same command
again is fair: a message whose delivery re-publishes itself is reported as a
livelock. A command used as a long-lived hold must therefore be answered only
by the event that really releases it. Use a separate request per round
otherwise. Liveness and budget checks run on
the explored graph; if the search stopped early (`rep.Complete == false`), they
cover only that part.

A `Violation` prints as a readable trace (`v.String()`) and marshals to JSON
(`{check, message, state, trace: {initial, steps: [{event, outputs, state}], loop_from}}`).
`state` is the `Spec.Key` of the offending state: the state that breaks the
check, or the state where a livelock or budget cycle starts. `loop_from` is the
index of the first step of a repeatable cycle, or -1.

### Allow-lists

A model can have known violations that are accepted for now. With the default
mode, an accepted violation hides any new violation of the same check whose
trace is no shorter. Set `Options.AllViolations` to report every distinct
(check, state) pair, each with its shortest trace. The cap is `MaxViolations`
(default 1000), and `rep.Truncated` is set when the cap is hit. Then compare the
whole set against the allow-list and fail on anything not listed:

```go
allowed := []macchina.ViolationKey{
	{Check: "invariant:walk only on red", State: `{"color":"green","walk":true}`},
}
rep := macchina.Explore(spec, macchina.Options{AllViolations: true})
for _, v := range rep.Unexpected(allowed) {
	t.Errorf("new violation %+v:\n%s", v.Key(), v)
}
if rep.Truncated {
	t.Fatal("too many violations to compare; raise MaxViolations")
}
```

The state is part of the key, so an allow-list entry breaks when the state's
encoding changes. The default key is the state's JSON encoding. `Spec.Key` also
deduplicates states during the search, so it must still tell every distinct
state apart. To match more loosely, filter `rep.Violations` yourself. With `AllViolations`, `livelock` and `budget` cycles are reported
once per strongly connected component, keyed by the component's shallowest
state. Budget overruns are reported per state reached after exactly `Budget`
events. `rep.Violation(check)` still returns the shortest violation of a check.

## Traces and replay

The host records each step as one JSON line:

```json
{"at":"2026-10-13T12:00:00Z","event":"start","state_before_hash":"…","outputs":[…],"state_after":{…}}
```

```go
rec := macchina.NewRecorder(m, w)            // w: file, log sink…
s, outs, err := rec.Step(now, s, event)       // the host supplies the time

recs, err := macchina.ReadTrace(r)
final, err := macchina.Replay(m, initial, recs, macchina.ReplayOptions[S, E]{})
var d *macchina.Divergence                    // first record where the code disagrees:
errors.As(err, &d)                            // d.Index, d.Field, d.Want, d.Got
```

`Replay` re-runs the recorded events through the current code and stops at the
first record whose state hash, outputs or resulting state differ. Payloads are
compared as JSON values. Use it to check production traces against new code.
Set `DecodeEvent` when the event type is an interface. `Observe` sees every
replayed step, e.g. to build a diagram of what production actually did.

## Diagrams

`rep.Diagram` (when `Spec.Phase` is set) holds the phases and the explored
transitions between them, labelled by event name, with counts. A
`DiagramBuilder` builds one from any other source, such as replayed traces.

```go
d := macchina.Explore(spec, macchina.Options{}).Diagram
d.JSON()    // {"phases":[…],"initial":[…],"terminal":[…],"transitions":[{"from","to","event","count"}]}
d.Mermaid() // stateDiagram-v2; events between the same phases share an edge, no counts

// In a test: fails when the committed file is stale.
if err := macchina.CheckGolden("docs/hermod.mmd", d.Mermaid()); err != nil {
	t.Fatal(err)
}
```

Regenerate committed diagrams with `MACCHINA_UPDATE=1 go test ./...`.

### An animated page of a system

`Mermaid()` draws the phases of one reducer. To draw a whole system (services,
components, the numbered events between them, runs stepped and replayed), use
MacchinaView and build one offline page from its contract
([web/README.md](web/README.md)):

```
web/build-page.sh --theme theme.css contract.json > machine.html
```

Build the contract from the code (`kvasir.Edges` gives the routes), not by hand.
The theme is a separate block of custom properties (`--theme`), so the page can wear a
repo's own tokens and be edited afterwards. Agents: `.claude/skills/machine-page/SKILL.md`
has the steps. It needs `python3`.

## Examples

The tests check the kit on three small machines (`examples_test.go`):

- **Traffic light** with a pedestrian button. The invariant "walk only on red"
  holds, with 4 states. A variant whose button works in any colour fails with
  the 2-event counterexample `next, button`. The timer that leaves green and
  yellow is a command (`Wait`) answered by `next`. Without that fairness
  declaration, pressing the button forever while green would be a livelock.
  Without a quiescent phase, the endless cycle is reported as one.
- **Bounded queue** with a seeded liveness bug: when the queue is full at
  `done`, the next item is not dispatched. The explorer reports a `livelock`:
  `arrive, arrive, arrive, done`, then `tick` forever, with two items stranded
  and nothing in flight. The fixed version passes, as do the random walks.
- **Retry with budget**: up to three attempts with backoff, and an event budget
  of 8. The explorer shows that every path ends in `done` or `failed` within 8
  events, and that 7 is not enough. A variant that does not charge stray timer
  events fails the `budget` check with a timer cycle. That cycle keeps `Fetch`
  pending, so it is unfair and is not reported as a livelock.

## kvasir: systems of consumers, the whole, and stages

The `kvasir` package builds on the kit for a system of event consumers: a consumer's reducer driven in production
(`Handle`) and checked run by run (`Consumer.Check`); a lifecycle model across events (`System`: members, the bus with
redelivery, MaxDeliver and dead, one crash, the outside); `CheckWhole` for systems of hundreds of millions of states
(fingerprints of 107 bits, all cores, ~50–80 bytes a state); and `CheckStage`, the compositional proof that explores a
system stage by stage along its events (`kvasir/example_test.go` shows all four on two consumers). A second checker
(`CheckNaive`, `ConfirmWhole`, `ConfirmStageTo`: whole states, queues in order, written apart) confirms `CheckWhole` and
`CheckStage` on small worlds (GUIDE.md, "Is the explorer right?").

[Compute bounds](docs/compute-bounds.md) explains when stages can merge states before building
an interface and how to interpret `Probe`, `Raw`, `len(Next)` and `Weight`.

How to apply it to a codebase, in order, with what "done" means and when to stop: [GUIDE.md](GUIDE.md).

## symbolic: proofs for every parameter value

Exploration proves a model for the values it was given (a budget of 8, three attempts). When the part of the state
that grows is integers moved by affine steps (counters, budgets, retry counts, rooms and caps, queue lengths), the
`symbolic` package proves it for **every** value at once. The model is written in a small typed DSL and is the
reducer (`Model.Machine()`, `Model.Spec(params)` for macchina); `symbolic.Check`, `Terminates`, `Within` and
`AssumeGuarantee` return Proven (with a certificate a separate checker validates), Disproven (a counterexample on
concrete parameters, replayed through the reducer), Unknown, or Vacuous (no parameter value satisfies the model's
assumptions, certified). Opaque reducers keep exhaustive checking, unchanged.
What it proves, how, and what it doesn't: [docs/symbolic.md](docs/symbolic.md).

## game and lp: strategies and exact LP on explicit state graphs

`game` solves explicit games (Max: declared controllable decisions; Min: the environment; Random: known exact
distributions) for reachability, safety, Büchi, co-Büchi, parity, discounted, mean-payoff and stochastic
reachability objectives (and almost-sure Büchi on stochastic arenas), exactly, with positional strategies for both
players and certificates a separate checker verifies; `FromGraph` builds an arena from an explored state graph with
a per-event or per-transition owner classification. `lp` solves linear programs exactly with checkable
certificates. Both follow the reductions of OpenAI's "Strongly polynomial linear programming" where they are
practical and say where they use classical reference algorithms instead: [docs/games.md](docs/games.md). Neither
is used by the explorers, and `scripts/vendor-into.sh` does not copy them.

## Tests

`go test ./...` (CI: `go test -race ./...`) runs every test. The large randomized comparisons and the long
demonstrations run at a reduced size by default, so the whole suite stays within minutes under the race detector;
`MACCHINA_LONG=1` runs the same tests at full size (thousands of random arenas and systems, kvasir's whole demo
policy search, the audit's heavy sweeps): `MACCHINA_LONG=1 go test -timeout 3h ./...`. Nothing is skipped either
way, only sizes change (`internal/longtest`). Narrower switches: `AUDIT_HEAVY=1` (the audit's sweeps alone),
`KVASIR_GAME_LP=1` or `2` (the demo on package `game`'s solvers), `SYMBOLIC_MEASURE=1` (docs/symbolic.md's tables).

## Distribution

Consumers such as `example.local` build in Docker and CI with public modules
only, so they do not import this private module. They vendor its source
instead:

```sh
scripts/vendor-into.sh /path/to/consumer            # -> internal/macchina/
scripts/vendor-into.sh /path/to/consumer pkg/fsm    # another directory
```

The script copies the non-test `.go` files, and `kvasir` next to the copy (`internal/kvasir`, its import of
macchina rewritten). Each file gets a
`// Code generated … at commit <sha>. DO NOT EDIT.` header, and the script writes
`MACCHINA_COMMIT`. Import the package as `<consumer-module>/internal/macchina`.
To update, re-run the script and commit the result. Change the kit here, not in
the copy.

The machine page's renderer, MacchinaView (`web/macchina-view.js` and
`web/macchina-view.css`, no dependencies), is vendored the same way into the
directory of the page that inlines it: `web/vendor-web-into.sh <dir>`. Its data
contract is in [web/README.md](web/README.md).

## License

Copyright (C) 2026 the macchina authors. Licensed under the GNU Affero General Public License v3.0 only; see `LICENSE`.
