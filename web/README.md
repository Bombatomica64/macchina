# MacchinaView: the machine page's renderer

`macchina-view.js` and `macchina-view.css` draw a machine as cards of chips with numbered routes between them, and
replay its runs on it. Two files, no dependencies, no network: a page inlines both (it works under a CSP of
`default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'`) and calls

```js
MacchinaView.render(root, data)
```

- `root` is an element the view draws everything into (a header with `title`, `server`, `built` and `links`, then the
  machine), or `{view, title, server, built, links}`: `view` the element for the machine, and the others optional
  elements of the page's own header that the view fills (`title`, `server`, `built` as text; `links` gets the links
  appended). Use the second form to keep a page's own header.
- `data` is the contract below. The page builds it from its own machine; the view does the rest: route numbers and
  the key, the side a route leaves by, ports spread along a side, gutter lanes for routes inside a column, badges kept
  off each other and off the chips, focus on hover, a popover on click, the chips' state lines, the traces (runs
  linked by `cause`) stepped through with a token on each route, the runs off the machine, and the day replayed on a
  scrubber.

`render` returns a handle:

```js
const mv = MacchinaView.render(root, data)
mv.cards, mv.chips, mv.routes   // the summary: counts, and the routes [{n, from, to, events}] as numbered
mv.traces, mv.offMachine        // the traces and the runs off the machine, as of the last runs given
mv.setRuns(runs)                // replace the runs: traces, state lines, counts and the replay drawn again
mv.destroy()                    // remove every listener and timer the view added, and empty the root
```

`setRuns` keeps the drawing (cards, chips, routes) and redraws only what follows from the runs; it adds no listener
of its own, so call it as often as new runs come. `destroy` cancels the replay, the stepper's autoplay, every pending
timer and animation frame, removes every listener it added (on the document too) and empties the root (with the
`{view, …}` form: the view, and the links it appended). Calling `render` again on the same root destroys the view
drawn there first, so a page that re-renders never stacks document listeners.

## The contract

```
{
  title, server, built,
  cards:    [{id, title, kind, role, x, y, w, cols: [[chipId]]}],
  chips:    [{id, card, title, subtitle, triggers: [triggerId], lane, long, consumers: [{name, takes: [], emits: []}]}],
  routes:   [{from, to, events: []}],
  triggers: [{id, label, kind: "clock"|"start"|"manual"|"schedule"|"webhook"|"queue", meaning, banner: bool, icon}],
  describe: {cards: {id: text}, chips: {id: text}, events: {type: text}},
  runs:     [{id, chip, cause, started, finished, exit, counters, message, verb}],
  links:    [{href, label}],
  labels:   {key: text}
}
```

| field | meaning |
|---|---|
| `title` | the system's name: the header's title, and the first words of a step copied for an agent |
| `server` | where the page was made |
| `built` | RFC 3339 time the page was made; the day's replay ends there |
| `cards[]` | a box of chips (a service, a Deployment, a process). `kind` is the small line above the title (its first word names what a card is, e.g. `SERVICE`), `role` its tooltip, `x`, `y`, `w` its place in drawing units (the banner takes `y < 80`; the height follows from the chips), `cols` the columns of chip ids, top to bottom. A chip of the card no column names goes in the last one; a card without `x`/`y`/`w` goes in a row under the others. |
| `chips[]` | a component in a card. `subtitle` is cut to the chip's width; `triggers` are trigger ids drawn as badges on it; `lane` the lane it serves ("" none); `long` whether a consumer of it runs long. `consumers` take event types and emit others; optional `long` and `maxDeliver` per consumer show in the chip's panel. |
| `routes[]` | events from the chip that publishes them to the chip that takes them; `from` = `to` is a loop. Pairs repeated are merged. The view numbers them in reading order of their start. |
| `triggers[]` | what starts chips without another chip's event: `kind` `clock` (a tick), `start` (a start signal), `manual` (a person), `schedule` (a calendar), `webhook` (a call from outside) or `queue` (a message on a queue), each with its icon; any other kind draws a neutral dot. `icon` (optional) is an SVG path, the `d` attribute, in a 16×16 box, stroked, drawn instead of the kind's (e.g. `"M2 8 H14 M8 2 V14"`). `label` the badge's text, `meaning` the popover's; `banner` also draws it in the row at the top. A run whose `verb` is a trigger id lights its badges. |
| `describe` | the popover's words: what each card and chip (by id) is, and what each event type means |
| `runs[]` | handled events. `chip` the chip that ran it ("" none), `cause` the run that published the event it handled (a trace is a root and its descendants), `finished`/`exit` null while open, `exit` 0 done else failed. Optional `command` names what ran. |
| `links[]` | the header's links |
| `labels` | optional: the view's own words by key (below, «Labels»); a key not given keeps its English default |

Optional extras: `banner: {title, note}` (the text around the banner of triggers), `legend` (a sentence under the
machine on how to read it) and `names: {card, bus, clock}` (what a card is, e.g. "a Deployment on the cluster"; the
bus the events go on, e.g. "NATS"; the clock's name, e.g. "Dagr"; each optional, used in the popovers).

## Runs off the machine

A run is off the machine when the chip of the run that caused it has no route to its chip, or when its chip declares
consumers and none of them takes its `verb`. Such a run is still stepped and replayed, but the event it took is drawn
on a dashed red route of its own (`.route.off`, `--off-machine`), a path drawn for the moment between the cause's chip
and its chip and taken away at the next step; its step panel says why (`offMachineRoute`, `offMachineVerb`), its
trace's size counts it (`traceOff`), the counts above the machine add them up (`countsOffMachine`), and the handle's
`offMachine` holds the number. A contract whose runs follow its routes and consumers has none, and draws as before.

## Labels

Every word the view writes itself is a key of `labels`, English by default. A value is a string where `{name}` is
replaced by the variable of that name (the variables are listed with each key), or, from JS, a function of the
variables (`{n}`, …) returning the string, for plurals a template can't say. A card's kind is pluralised by
`cardKindPlural` (`"{kind}s"`; give the plural itself, e.g. `"servizi"`), a trace's size by `traceOneRun` and
`traceRuns`. An Italian sample is in `testdata/labels-it.json`.

| key | English default | what it is |
|---|---|---|
| `locale` | `en` | the locale numbers are grouped in (toLocaleString), "en" |
| `built` | `built` | the header's word before the time the page was made |
| `theMachine` | `The machine` | the machine's name when data.title is empty |
| `machineAria` | `{title}: a card per {kind} with its chips, and the numbered events between them` | the drawing's aria-label: {title}, {kind} (what a card is) |
| `card` | `card` | what a card is when its kind doesn't say |
| `cardKindPlural` | `{kind}s` | the plural of what a card is: {kind} |
| `counts` | `{cards} {cardKinds}, {chips} components, {consumers} consumers, {routes} routes; {runs} runs in {traces} traces` | the line above the machine: {cards}, {cardKinds}, {chips}, {consumers}, {routes}, {runs}, {traces} |
| `countsOffMachine` | `; {n} off the machine` | appended to counts when runs are off the machine: {n} |
| `replayDay` | `▶ replay the day` | the button that replays the day |
| `pause` | `❚❚ pause` | the replay's and the stepper's button while playing |
| `replayTimeAria` | `The time of the replay` | the scrubber's aria-label |
| `speed` | `speed` | the word before the speed |
| `speedAria` | `Speed of the replay` | the speed's aria-label |
| `speed60` | `1 min a second` | the speed of a minute a second |
| `speed600` | `10 min a second` | the speed of ten minutes a second |
| `speed3600` | `1 hour a second` | the speed of an hour a second |
| `routeKey` | `Numbered route key` | the heading of the route key |
| `traces` | `Traces` | the heading of the traces |
| `newestFirst` | `(newest first)` | after the heading of the traces |
| `filterPlaceholder` | `filter: an event, a chip, a run id` | the trace filter's placeholder |
| `filterAria` | `Filter the traces` | the trace filter's aria-label |
| `singleRuns` | `single runs too` | the checkbox that lists single runs too |
| `stepAria` | `The step` | the step pane's aria-label |
| `back` | `◀ back` | the stepper's back button |
| `play` | `▶ play` | the stepper's play button |
| `next` | `next ▶` | the stepper's next button |
| `or` | `or` | before the arrow keys |
| `stepOf` | `step {n} of {total}` | the stepper's place: {n}, {total} |
| `pick` | `Pick a trace, a chip or a route.` | the step pane before anything is picked |
| `noTrace` | `No trace matches.` | the traces when the filter matches none |
| `traceOneRun` | `{n} run` | the size of a trace of one run: {n} |
| `traceRuns` | `{n} runs` | the size of a trace of more runs: {n} |
| `traceFailed` | `, {n} failed` | appended to the size: {n} |
| `traceOpen` | `, {n} open` | appended to the size: {n} |
| `traceOff` | `, {n} off the machine` | appended to the size: {n} |
| `chipState` | `running {running} · done {done}` | a chip's state line: {running}, {done} |
| `chipStateFailed` | ` · failed {failed}` | appended to the state line: {failed} |
| `cardRunning` | `{n} running` | a card's state: {n} |
| `idle` | `idle` | a card's state with nothing running |
| `unfinished` | `unfinished` | the duration of an unfinished run |
| `durMs` | `{n} ms` | a duration: {n} |
| `durS` | `{n} s` | a duration: {n} |
| `durMin` | `{n} min` | a duration: {n} |
| `chipAria` | `{chip} in {card}` | a chip's aria-label: {chip}, {card} |
| `routeAria` | `route {n}: {events}` | a route badge's aria-label: {n}, {events} |
| `close` | `Close` | the popover's close button's aria-label |
| `chipPopKind` | `component · in the {card} {kind}` | the chip popover's first line: {card}, {kind} |
| `chipWhat` | `A component.` | the chip popover's text when describe has none |
| `startsOn` | `starts on` | chip popover: what starts it |
| `publishes` | `publishes` | chip popover: what it publishes |
| `publishesNothing` | `nothing: its work ends here` | chip popover: when it publishes nothing |
| `consumers` | `consumers` | chip popover: its consumers |
| `consumerLongNote` | ` (long: a release pauses it, the next pod resumes it)` | chip popover: after a long consumer's name |
| `now` | `now` | popover: the state now |
| `components` | `components` | card popover: its chips |
| `routePopKind` | `route {n} · an event between components` | the route popover's first line: {n} |
| `routeWhatOne` | `When {from} finishes a piece of work it publishes this event on the bus{bus}, and {to} takes it and starts its own.` | the route popover's text, one event: {from}, {to}, {bus} (" (NATS)" or "") |
| `routeWhatMany` | `When {from} finishes a piece of work it publishes these events on the bus{bus}, and {to} takes them and starts its own.` | the same, more events: {from}, {to}, {bus} |
| `events` | `events` | route popover and panel: its events |
| `from` | `from` | route popover and panel: where it starts |
| `to` | `to` | route popover and panel: where it ends |
| `kindClock` | `a tick of the clock{clock}` | the trigger popover's first line, a clock: {clock} (" (Dagr)" or "") |
| `kindStart` | `a start signal` | the same, a start signal |
| `kindManual` | `a manual trigger` | the same, a manual trigger |
| `kindSchedule` | `a schedule` | the same, a schedule |
| `kindWebhook` | `a webhook` | the same, a webhook |
| `kindQueue` | `a message on a queue` | the same, a queue |
| `kindOther` | `a trigger` | the same, any other kind |
| `starts` | `starts` | trigger popover: the chips it starts |
| `nobody` | `nobody` | trigger popover: when it starts no chip |
| `consumerLine` | `{name}: takes {takes}; publishes {emits}` | a chip's tooltip, a line per consumer: {name}, {takes}, {emits} |
| `nothing` | `nothing` | what a consumer publishes when it publishes nothing |
| `consumer` | `CONSUMER` | the step panel's kind of a consumer |
| `longConsumer` | `LONG CONSUMER` | the step panel's kind of a long consumer |
| `outcomeDone` | `done` | the step panel's outcome, done |
| `outcomeFailedExit` | `failed (exit {exit})` | the step panel's outcome, failed: {exit} |
| `outcomeUnfinished` | `unfinished: running, or its end was never recorded` | the step panel's outcome, unfinished |
| `ok` | `ok` | a run's outcome, short |
| `failed` | `failed` | a run's outcome, short |
| `open` | `open` | a run's outcome, short |
| `run` | `run` | step panel: the run's id |
| `started` | `started` | step panel: when it started |
| `took` | `took` | step panel: how long it took |
| `causedBy` | `caused by` | step panel: its cause |
| `outsideWindow` | `{id} (outside the window)` | a cause outside the runs given: {id} |
| `causeStart` | `the start signal {id}` | a cause that is a start signal: {id} |
| `causeClock` | `the clock: {id}` | a cause that is the clock: {id} |
| `causeTrigger` | `{kind}: {id}` | a cause that is another trigger: {kind} (its kind's words), {id} |
| `causeOutside` | `a source outside the runs` | no cause known |
| `route` | `route` | step panel: the route it came by |
| `counters` | `counters` | step panel: the heading of the counters |
| `setOff` | `set off` | step panel: the heading of what it set off |
| `setOffMay` | `nothing in the window (it may publish {events})` | set off nothing, but could have: {events} |
| `setOffNone` | `nothing: this consumer publishes no event` | set off nothing, and publishes nothing |
| `copyStep` | `Copy this step for the agent` | the button that copies the step for an agent |
| `copied` | `copied` | after the copy |
| `agentIntro` | `{title} ({server}), a step of the machine's replay.` | the copied step's first line: {title}, {server} |
| `agentChain` | `The chain that led to it (oldest first):` | the copied step: before the chain of causes |
| `agentSetOff` | `What it set off:` | the copied step: before what it set off |
| `agentNothing` | `nothing` | the copied step: when it set off nothing |
| `agentWired` | `The consumer as wired:` | the copied step: before the consumers as wired |
| `agentConsumer` | `{name} ({kind} {card}) takes {takes}; publishes {emits}` | the copied step, a consumer: {name}, {kind}, {card}, {takes}, {emits} |
| `agentAsk` | `Why did this step do what it did?` | the copied step's question |
| `lane` | `LANE` | chip panel: before its lane |
| `consumerTakes` | `takes {takes}; publishes {emits}` | chip panel, a consumer: {takes}, {emits} |
| `consumerLong` | `; long (a release cancels it, the next pod resumes)` | chip panel: appended for a long consumer |
| `consumerShort` | `; short` | chip panel: appended for a short consumer |
| `consumerGivesUp` | `; gives up after {n} deliveries` | chip panel: appended with maxDeliver: {n} |
| `runsInWindow` | `runs in the window` | chip panel: its runs |
| `runsInWindowValue` | `{runs}, {failed} failed, {open} open` | chip panel, its runs: {runs}, {failed}, {open} |
| `routeKind` | `ROUTE {n}` | route panel's first line: {n} |
| `routeCarried` | `runs it carried in the window` | route panel: the runs it carried |
| `offMachine` | `off the machine` | step panel: the heading of a run off the machine |
| `offMachineRoute` | `Off the machine: {from} has no route to {to}, yet {to} ran {verb} on its event.` | a run whose cause's chip has no route to its chip: {from}, {to}, {verb} |
| `offMachineVerb` | `Off the machine: {chip} has no consumer that takes {verb}.` | a run whose chip takes no such event: {chip}, {verb} |

## Theme

Every colour the view draws with is a CSS custom property, and so are the fonts and the easing; no rule names a
colour of its own. The defaults below (a dark theme) are declared on `:where(:root)`, so any page that defines them
on `:root` wins. Every rule is scoped under `.mv` (the view adds it to its root), except the header's `.mv-head`,
`.mv-link` and `.mv-offscreen`.

| variable | default | what it colours |
|---|---|---|
| `--gall` | `#16110c` | the darkest ground: inputs, the ink on a lit badge |
| `--gall-2` | `#1e1711` | the machine's ground, a route badge, a message |
| `--walnut` | `#3b2a1c` | borders, buttons, the trace picked |
| `--walnut-2` | `#5b4331` | a card's edge, inputs' borders |
| `--walnut-3` | `#9a7754` | a route, its arrowhead, a busy card's edge, buttons' borders |
| `--linen` | `#efe6d2` | the main text |
| `--linen-2` | `#cfc3aa` | secondary text, a route under focus |
| `--linen-3` | `#a4987f` | quiet text, a chip's edge |
| `--madder` | `#d8452c` | a failed chip's edge |
| `--madder-ink` | `#f58a6c` | failed text, a failed token |
| `--madder-deep` | `#5e1a10` | a failed chip's fill |
| `--woad-1` | `#2b4f7c` | a trigger badge's fill |
| `--woad-2` | `#4a78ad` | a trigger badge's edge, the routes of the steps before |
| `--woad-3` | `#8fb3dc` | a trigger badge's text and icon, the chips of the steps before |
| `--weld` | `#e5bd3e` | the event a step handled: its route, its badge, the lit chip |
| `--lichen` | `#a26fac` | what a step published: its route (dashed) |
| `--lichen-pink` | `#d99ab8` | what a step published: its token, its key line |
| `--green` | `#8aa556` | done, a start badge's edge |
| `--sea` | `#6fb0a8` | a busy chip, a route carrying the replay |
| `--gold` | `#f6d372` | now: the token, focus, hover, links |
| `--card-fill` | `rgba(59, 42, 28, .55)` | a card's fill |
| `--chip-fill` | `#2a2119` | a chip's fill |
| `--chip-lit-fill` | `#3a2d12` | the lit chip's fill |
| `--pop-fill` | `#241b13` | the popover's fill |
| `--pop-shadow` | `rgba(0, 0, 0, .55)` | the popover's shadow |
| `--start-fill` | `#2c3a1c` | a start badge's fill |
| `--start-ink` | `#c5d99a` | a start badge's text and icon |
| `--off-machine` | `var(--madder)` | a run off the machine: its route, its arrowhead, its words |
| `--display` | `'Palatino Linotype', Georgia, serif` | titles |
| `--ui` | `system-ui, …, sans-serif` | everything else |
| `--ease` | `cubic-bezier(.16, 1, .3, 1)` | the pulses |
| `--pad` | `32px` (not declared: the rule's fallback) | the view's side padding |

A light theme, on the page:

```css
:root {
  --gall: #ffffff; --gall-2: #f7f5f0; --walnut: #e4ddd0; --walnut-2: #cfc4b2; --walnut-3: #9a8a72;
  --linen: #1f1a14; --linen-2: #4a4136; --linen-3: #7a6f60;
  --madder: #c0392b; --madder-ink: #b03a24; --madder-deep: #fbe3dd;
  --woad-1: #e3edf8; --woad-2: #7fa3cc; --woad-3: #2b4f7c; --weld: #d39e00; --lichen: #8e5a98; --lichen-pink: #a8467a;
  --green: #5b7d2a; --sea: #2f8a7f; --gold: #b8860b;
  --card-fill: rgba(240, 234, 222, .7); --chip-fill: #ffffff; --chip-lit-fill: #fff4d1;
  --pop-fill: #ffffff; --pop-shadow: rgba(0, 0, 0, .18);
  --start-fill: #e8f1da; --start-ink: #3d5a1a;
  --off-machine: #d0021b;
  color-scheme: light;
}
```

## Vendoring

```
web/vendor-web-into.sh <consumer-dir>
```

copies the two files into `<consumer-dir>`, each with a header naming the source commit, and writes
`<consumer-dir>/MACCHINA_VIEW_COMMIT`. Re-run to update. Don't edit the copies: change them here and vendor again.

## Checks

`go test ./web/` checks that the files exist, that every field of the contract above is documented in the JS
typedef, that every key of `LABELS` is in the table above and in the `Labels` typedef (and nothing else is), and that
no CSS rule names a colour outside the `:where(:root)` block, whose variables are all in the table above. With `node`
on the path it also runs `node web/smoke.js`, which, in a fake DOM (no npm) that counts listeners and timers:

- renders `testdata/example.json`: the counts, a chip's, a route's and a trace's popover and panel, the steps;
  `setRuns` with the same runs (the same traces, no listener more) and with none; a second `render` on the same root
  (no document listener stacked); the replay started, then `destroy` (every listener added is removed, every timer
  and animation frame cleared, the root empty);
- renders `testdata/labels-it.json`, the same checks plus: every label in Italian where the view writes it (the
  counts, the stepper, the step, the buttons, a trace's size, the card kind's own plural), the `manual`, `schedule`,
  `webhook` and `queue` badges and a trigger's own icon and an unknown kind's dot, and its runs off the machine (the
  summary's `offMachine`, the dashed red route when stepped onto, the step panel's words, the counts).

`node web/smoke.js <contract.json>` runs the first set of checks on any page's contract.
