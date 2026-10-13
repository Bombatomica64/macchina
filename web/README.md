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
  linked by `cause`) stepped through with a token on each route, and the day replayed on a scrubber.

`render` returns a summary (`{cards, chips, routes: [{n, from, to, events}], traces}`), handy for checks.

## The contract

```
{
  title, server, built,
  cards:    [{id, title, kind, role, x, y, w, cols: [[chipId]]}],
  chips:    [{id, card, title, subtitle, triggers: [triggerId], lane, long, consumers: [{name, takes: [], emits: []}]}],
  routes:   [{from, to, events: []}],
  triggers: [{id, label, kind: "clock"|"start", meaning, banner: bool}],
  describe: {cards: {id: text}, chips: {id: text}, events: {type: text}},
  runs:     [{id, chip, cause, started, finished, exit, counters, message, verb}],
  links:    [{href, label}]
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
| `triggers[]` | what starts chips without another chip's event: `kind` `clock` (a tick) or `start` (a start signal); `label` the badge's text, `meaning` the popover's; `banner` also draws it in the row at the top. A run whose `verb` is a trigger id lights its badges. |
| `describe` | the popover's words: what each card and chip (by id) is, and what each event type means |
| `runs[]` | handled events. `chip` the chip that ran it ("" none), `cause` the run that published the event it handled (a trace is a root and its descendants), `finished`/`exit` null while open, `exit` 0 done else failed. Optional `command` names what ran. |
| `links[]` | the header's links |

Optional extras: `banner: {title, note}` (the text around the banner of triggers), `legend` (a sentence under the
machine on how to read it) and `names: {card, bus, clock}` (what a card is, e.g. "a Deployment on the cluster"; the
bus the events go on, e.g. "NATS"; the clock's name, e.g. "Dagr"; each optional, used in the popovers).

## Theme

The CSS reads custom properties (`--gall`, `--walnut*`, `--linen*`, `--madder*`, `--woad-*`, `--weld`, `--lichen*`,
`--green`, `--sea`, `--gold`, `--display`, `--ui`, `--ease`, `--pad`). Its defaults are declared on `:where(:root)`,
so any page that defines them on `:root` wins. Every rule is scoped under `.mv` (the view adds it to its root), except
the header's `.mv-head`, `.mv-link` and `.mv-offscreen`.

## Vendoring

```
web/vendor-web-into.sh <consumer-dir>
```

copies the two files into `<consumer-dir>`, each with a header naming the source commit, and writes
`<consumer-dir>/MACCHINA_VIEW_COMMIT`. Re-run to update. Don't edit the copies: change them here and vendor again.

## Checks

`go test ./web/` checks that the files exist and that every field of the contract above is documented in the JS
typedef; with `node` on the path it also runs `node web/smoke.js`, which renders `web/testdata/example.json` in a
fake DOM (no npm), clicks a chip, a route and a trace, and checks the counts. `node web/smoke.js <contract.json>`
checks any page's contract.
