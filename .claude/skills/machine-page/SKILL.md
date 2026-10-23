---
name: machine-page
description: Build an animated, self-contained HTML page of a system of macchina/kvasir machines (cards of chips, numbered routes, traces stepped with a token, a day replayed on a scrubber), themed with the repo's own design tokens, and left for the user to edit. Use when asked to draw, visualize, diagram or "make a page" of a machine or system, instead of Graphviz or Mermaid.
---

# Machine page

The renderer is `web/macchina-view.js` + `web/macchina-view.css` (`MacchinaView`). Its contract and its theme table are
in `web/README.md`: read both first. Do not write a new renderer, do not emit Graphviz, do not hand-draw SVG. The
quality of the page comes from three things you must do, in this order: the contract is read out of the code, the theme
comes from the repo's own tokens, and the result is left as files a person can edit.

Reference look: the saga and cruscotto pages of the reference system (dark walnut ground, linen text, gold for now). The
defaults of the view are that look. A page that ignores the repo's identity and also isn't that look is the failure.

## When it fits

A **system**: cards (services), chips (components), numbered events between them, runs replayed on it. Routes come from
`kvasir.Edges`. For the phases of **one** reducer use `Diagram.Mermaid()` instead.

## Steps

1. **Find the repo's tokens and themes first.** Do not pick colours. Look, in this order, and stop at the first hit:
   - a design-system or `DESIGN.md`/`STYLEGUIDE.md`, a `theme.*`/`tokens.*` file, `tailwind.config.*`, `:root {` custom
     properties in any `.css`, `.scss`, `.html` template, a Figma-export JSON;
   - an existing page of the repo (an admin, status or dashboard page): its fonts, ground, text and accent colours;
   - if the repo already has a MacchinaView page, reuse its theme block unchanged.
   Write down what you found and where, in the final message. If you found nothing, say so and use the view's
   defaults; do not invent a palette.
2. **Map tokens to the view's variables** (the Theme table in `web/README.md`) and write only those into `theme.css`:
   `--gall/--gall-2` ground, `--linen*` text (3 steps), `--walnut*` borders and fills, `--gold` focus/now, `--weld` the
   handled event, `--lichen*` what was published, `--woad*` earlier steps and triggers, `--madder*` failure only,
   `--green`/`--sea` done/busy, `--display`/`--ui` fonts. Keep the roles: failure must be the only red, and now the
   only gold. A light repo gets a light theme (README has one to start from). Check text contrast of `--linen*` on
   `--gall*` is at least 4.5:1. No fonts or files from the network; if the repo has a font, inline it with a
   `@font-face` data URI in `theme.css`.
3. **Build the contract from the code**, never by hand: cards from the services, chips from the consumers, `routes`
   from `kvasir.Edges`, `triggers` for what starts a chip without an event. Add a test that reads the contract out of
   the code and compares it with the checked-in `contract.json`, so the page cannot drift.
4. **Fill the words.** `describe` has a sentence for every card, chip and event type; popovers are what people read.
   `title`, `server` and `built` are set. `labels` carries a translation if the repo's UI is not English.
5. `runs` are optional: none gives the static map; with runs set `cause` so traces link up.
6. **Build:** `web/build-page.sh --theme theme.css --lang <xx> contract.json > machine.html`. Keep `contract.json`,
   `theme.css` and the build command (a Makefile target or the test) in the repo next to the page. A consumer that
   serves the page itself vendors the two view files with `web/vendor-web-into.sh <dir>` and inlines them.
7. **Look at it.** Run `node web/smoke.js contract.json`, then open the page (a browser tool or screenshot), at a
   wide and a narrow width. Check: no overlapping chips or badges, text readable, the failure colour appears only on
   failures, hovering a chip focuses its routes, stepping a trace moves the token. Fix the contract or the theme, not
   the view, and say what you looked at.

## Hand-off: the user edits it

The final message lists, in a few lines: the files (`contract.json`, `theme.css`, `machine.html`), the one command that
rebuilds, where the tokens came from, and how to change things:
- colours and fonts: `theme.css` (or the `<style id="theme">` block in the page), custom properties only;
- words: `labels` in the contract; machine shape: the code that builds the contract;
- never the view files; a change there goes to `web/` here and is vendored again.

## Rules

- Every colour is a custom property of the README's table. Do not add a rule that names a colour (`go test ./web/`
  fails the view on this).
- Keep the CSP `default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'`: nothing from the network.
- Do not edit a vendored copy of the view.
