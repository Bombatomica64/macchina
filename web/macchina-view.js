// MacchinaView: a machine drawn as cards of chips with numbered routes between them, and its runs replayed on it.
// One file, no dependencies, no network: a page inlines it (CSP script-src 'unsafe-inline') with macchina-view.css
// and calls MacchinaView.render(root, data). The page builds data, the contract below, from its own machine: where
// the cards sit, what each piece is in words, which chip each run belongs to. Everything else is done here: the route
// numbers and key, which side a route leaves by, the ports spread along a side, the gutter lanes, the badges placed
// off each other, the focus on hover, the popover on click, the chips' state lines, the traces (runs linked by
// cause) stepped through with a token on each route, and the day replayed on a scrubber.
// See web/README.md in github.com/Bombatomica64/macchina.

/**
 * @typedef {Object} MacchinaData
 * @property {string} title  the system's name, used in the header (when the view draws it) and in the copied step
 * @property {string} server  where the page was made
 * @property {string} built  RFC 3339 time the page was made: the end of the day's replay
 * @property {Card[]} cards
 * @property {Chip[]} chips  in the order they are listed inside their card when no column names them
 * @property {Route[]} routes  one per (from, to) pair of chips, its events merged; numbered by the view
 * @property {Trigger[]} triggers  what starts chips without an event from another chip: clock ticks, a start
 * @property {{cards: Object<string, string>, chips: Object<string, string>, events: Object<string, string>}} describe
 *   what each card, chip (by id) and event type is, in words: the popover's text
 * @property {Run[]} runs  any order; the view sorts them by started
 * @property {Link[]} links  the header's links
 * @property {{title: string, note: string}} [banner]  optional: the title and note of the banner of triggers
 * @property {string} [legend]  optional: the sentence under the machine that says how to read it
 * @property {{card: string, bus: string, clock: string}} [names]  optional: what a card is ("a Deployment on the
 *   cluster"), the bus the events go on ("NATS") and the clock's name ("Dagr"), each optional, for the popovers
 *
 * @typedef {Object} Card  a box of chips (a service, a Deployment, a process)
 * @property {string} id
 * @property {string} title
 * @property {string} kind  the small line above the title, e.g. "SERVICE · feed-service"; its first word names what a card is
 * @property {string} role  the card's tooltip
 * @property {number} x  left edge, in the drawing's units (the drawing grows to fit the cards)
 * @property {number} y  top edge; the banner of triggers takes y < 80
 * @property {number} w  width; the height follows from the chips
 * @property {string[][]} cols  columns of chip ids, top to bottom; a chip of the card not named goes in the last one
 *
 * @typedef {Object} Chip  a component inside a card
 * @property {string} id  unique on the page
 * @property {string} card  its card's id
 * @property {string} title
 * @property {string} subtitle  the second line, cut to the chip's width
 * @property {string[]} triggers  the trigger ids that start it, drawn as badges on it
 * @property {string} lane  "" or the lane it serves (a market), shown in its panel
 * @property {boolean} long  any of its consumers is long-running
 * @property {Consumer[]} consumers
 *
 * @typedef {Object} Consumer
 * @property {string} name
 * @property {string[]} takes  event types (and trigger ids) it handles
 * @property {string[]} emits  event types it may publish
 * @property {boolean} [long]  optional: this consumer is long-running
 * @property {number} [maxDeliver]  optional: deliveries before it gives up
 *
 * @typedef {Object} Route  events from a chip that publishes them to a chip that takes them
 * @property {string} from  chip id
 * @property {string} to  chip id (the same as from: a loop)
 * @property {string[]} events
 *
 * @typedef {Object} Trigger
 * @property {string} id  the event type it publishes, e.g. "clock.hourly"
 * @property {string} label  the badge's text, e.g. "1h"
 * @property {"clock"|"start"} kind
 * @property {string} meaning  the popover's text
 * @property {boolean} banner  drawn in the banner at the top too
 *
 * @typedef {Object} Run  one handled event
 * @property {string} id
 * @property {string} chip  the chip that ran it, "" none
 * @property {string} cause  the run that published the event it handled, "" none
 * @property {string} started  RFC 3339
 * @property {string|null} finished  RFC 3339, null while running
 * @property {number|null} exit  0 done, else failed; null unfinished
 * @property {Object<string, number>} counters
 * @property {string} message
 * @property {string} verb  the event type it handled
 * @property {string} [command]  optional: what ran, shown when no consumer of the chip takes the verb
 *
 * @typedef {Object} Link
 * @property {string} href
 * @property {string} label
 */
'use strict';
(function (global) {
  const SVG = 'http://www.w3.org/2000/svg';

  // render draws data into root: an element (the view draws its own header in it), or {view, title, server, built,
  // links}, elements of the page's own header that the view fills when given.
  function render(root, data) {
    const doc = global.document;
    const els = root && root.nodeType ? { view: root } : root;
    const view = els.view;
    const still = !!(global.matchMedia && global.matchMedia('(prefers-reduced-motion: reduce)').matches);
    const desc = Object.assign({ cards: {}, chips: {}, events: {} }, data.describe || {});
    const names = data.names || {};

    const el = (tag, attrs, ...kids) => {
      const n = tag.startsWith('svg:') ? doc.createElementNS(SVG, tag.slice(4)) : doc.createElement(tag);
      for (const [k, v] of Object.entries(attrs || {})) {
        if (k === 'text') n.textContent = v;
        else if (k === 'on') for (const [ev, fn] of Object.entries(v)) n.addEventListener(ev, fn);
        else if (v !== undefined && v !== null && v !== false) n.setAttribute(k, v);
      }
      for (const k of kids) if (k) n.append(k);
      return n;
    };
    const fmtTime = s => s ? s.slice(11, 19) : '';
    const fmtDur = (a, b) => {
      if (!b) return 'unfinished';
      const ms = Date.parse(b) - Date.parse(a);
      if (ms < 1000) return ms + ' ms';
      const s = Math.round(ms / 1000);
      return s < 120 ? s + ' s' : Math.round(s / 60) + ' min';
    };
    const fmtMinute = t => new Date(t).toISOString().slice(0, 16).replace('T', ' ') + ' UTC';
    const outcome = r => r.exit === null || r.exit === undefined ? 'open' : r.exit === 0 ? 'ok' : 'failed';
    const grouped = n => n.toLocaleString('en');
    const noun = card => ((card && card.kind) || 'card').split(/\s*·\s*/)[0].trim().toLowerCase() || 'card';

    // -- the header -----------------------------------------------------------------------------------------------------
    const links = (data.links || []).flatMap((l, i) => [i ? doc.createTextNode(' · ') : null,
      el('a', { class: 'mv-link', href: l.href, text: l.label })]).filter(Boolean);
    const builtText = data.built ? fmtMinute(Date.parse(data.built)) : '';
    if (els.view === root || els.head) {
      const head = el('header', { class: 'mv-head' },
        el('h1', { class: 'mv-title', text: data.title || '' }),
        el('p', { class: 'mv-sub' }, el('span', { class: 'mv-server', text: data.server || '' })),
        el('p', { class: 'mv-built' }, doc.createTextNode('built '), el('time', { text: builtText }),
          ...(links.length ? [doc.createTextNode(' · '), ...links] : [])));
      (els.head || view).append(head);
    } else {
      if (els.title) els.title.textContent = data.title || '';
      if (els.server) els.server.textContent = data.server || '';
      if (els.built) els.built.textContent = builtText;
      if (els.links) els.links.append(...links);
    }

    // -- the page's parts -------------------------------------------------------------------------------------------------
    view.classList.add('mv');
    const counts = el('span');
    const dayBtn = el('button', { type: 'button', text: '▶ replay the day' });
    const scrub = el('input', { type: 'range', 'aria-label': 'The time of the replay' });
    const dayLabel = el('span', { class: 'quiet' });
    const speedSel = el('select', { 'aria-label': 'Speed of the replay' },
      el('option', { value: 60, text: '1 min a second' }), el('option', { value: 600, selected: '', text: '10 min a second' }),
      el('option', { value: 3600, text: '1 hour a second' }));
    const wrap = el('div', { class: 'machine-wrap' });
    const key = el('ol', { class: 'route-key' });
    const filter = el('input', { type: 'search', placeholder: 'filter: an event, a chip, a run id', 'aria-label': 'Filter the traces' });
    const singles = el('input', { type: 'checkbox' });
    const list = el('ol', { class: 'traces' });
    const prevBtn = el('button', { type: 'button', text: '◀ back' });
    const playBtn = el('button', { type: 'button', text: '▶ play' });
    const nextBtn = el('button', { type: 'button', text: 'next ▶' });
    const stepOf = el('span', { class: 'step-of' });
    const detail = el('div', { class: 'detail' }, el('p', { class: 'quiet', text: 'Pick a trace, a chip or a route.' }));
    view.append(
      el('p', { class: 'legend' }, counts),
      el('p', { class: 'day' }, dayBtn, scrub, dayLabel, el('label', { class: 'quiet' }, doc.createTextNode('speed '), speedSel)),
      wrap,
      data.legend ? el('p', { class: 'legend quiet', text: data.legend }) : null,
      el('details', { class: 'key', open: '' }, el('summary', { text: 'Numbered route key' }), key),
      el('div', { class: 'replay' },
        el('section', { class: 'traces-pane', 'aria-label': 'Traces' },
          el('h2', {}, doc.createTextNode('Traces '), el('span', { class: 'quiet', text: '(newest first)' })),
          el('p', { class: 'filters' }, filter, el('label', {}, singles, doc.createTextNode(' single runs too'))),
          list),
        el('section', { class: 'step-pane', 'aria-label': 'The step' },
          el('p', { class: 'stepper' }, prevBtn, doc.createTextNode(' '), playBtn, doc.createTextNode(' '), stepOf,
            doc.createTextNode(' '), nextBtn, doc.createTextNode(' '),
            el('span', { class: 'quiet' }, doc.createTextNode('or '), el('kbd', { text: '←' }), doc.createTextNode(' '), el('kbd', { text: '→' }))),
          detail)));

    // -- the places: the cards, and the chips in their columns ----------------------------------------------------------
    const HEAD = 56, CHIP = 62, GAP = 12, PAD = 14;
    // the room left of each column of chips, where the routes between chips of that column run, a lane each
    const GUT = 48, COLGAP = 56;
    const cards = new Map();
    for (const c of data.cards || []) cards.set(c.id, Object.assign({}, c, { chips: [] }));
    const chips = new Map();
    for (const c of data.chips || []) {
      if (!cards.has(c.card)) cards.set(c.card, { id: c.card, title: c.card, kind: '', role: '', chips: [] });
      const chip = Object.assign({}, c, { triggers: new Set(c.triggers || []), consumers: c.consumers || [] });
      chip.cardOf = cards.get(c.card);
      chips.set(c.id, chip);
      chip.cardOf.chips.push(chip);
    }
    const place = card => {
      const cols = (card.cols && card.cols.length ? card.cols : [[]]).map(col => col.map(id => chips.get(id)).filter(ch => ch && ch.cardOf === card));
      for (const ch of card.chips) if (!cols.some(col => col.includes(ch))) cols[cols.length - 1].push(ch);
      const colW = (card.w - GUT - PAD - COLGAP * (cols.length - 1)) / cols.length;
      card.h = HEAD + Math.max(...cols.map(c => c.length)) * (CHIP + GAP) + PAD - GAP;
      cols.forEach((col, i) => col.forEach((ch, j) => Object.assign(ch, {
        x: card.x + GUT + i * (colW + COLGAP), y: card.y + HEAD + j * (CHIP + GAP), w: colW, h: CHIP,
      })));
    };
    // the cards the data places, then a row under them for any it doesn't
    const unplaced = c => c.x === undefined || c.y === undefined || c.w === undefined;
    for (const card of cards.values()) if (!unplaced(card)) place(card);
    const below = Math.max(52, ...[...cards.values()].filter(c => !unplaced(c)).map(c => c.y + c.h)) + 40;
    let spare = 0;
    for (const card of cards.values()) if (unplaced(card)) { Object.assign(card, { x: 40 + (spare++) * 330, y: below, w: 300 }); place(card); }
    const W = Math.max(400, ...[...cards.values()].map(c => c.x + c.w)) + 40;
    const H = Math.max(120, ...[...cards.values()].map(c => c.y + c.h)) + 40;
    const triggers = new Map((data.triggers || []).map(t => [t.id, t]));

    // -- the routes: numbered in reading order of their start, as the key lists them -----------------------------------
    const routes = new Map(); // "from→to" → route
    for (const r of data.routes || []) {
      const from = chips.get(r.from), to = chips.get(r.to);
      if (!from || !to) continue;
      const k = from.id + '→' + to.id;
      if (!routes.has(k)) routes.set(k, { key: k, from, to, types: [] });
      for (const t of r.events || []) if (!routes.get(k).types.includes(t)) routes.get(k).types.push(t);
    }
    const ordered = [...routes.values()].sort((a, b) => (a.from.y - b.from.y) || (a.from.x - b.from.x) || (a.to.y - b.to.y) || (a.to.x - b.to.x));
    ordered.forEach((r, i) => { r.n = i + 1; });

    const cx = b => b.x + b.w / 2, cy = b => b.y + b.h / 2;
    // which side of each chip a route leaves and enters by
    for (const r of ordered) {
      const a = r.from, b = r.to;
      if (a === b) { r.kind = 'loop'; continue; }
      if (a.cardOf === b.cardOf && Math.abs(a.x - b.x) < 2) { r.kind = 'gutter'; r.sa = r.sb = 'l'; continue; }
      const dx = cx(b) - cx(a), dy = cy(b) - cy(a);
      r.kind = 'curve';
      if (Math.abs(dx) >= Math.abs(dy) * 0.9) { r.sa = dx > 0 ? 'r' : 'l'; r.sb = dx > 0 ? 'l' : 'r'; }
      else { r.sa = dy > 0 ? 'b' : 't'; r.sb = dy > 0 ? 't' : 'b'; }
    }
    // the routes down a column's gutter: the short ones nearest the chips, one lane per overlap
    {
      const byCol = new Map();
      for (const r of ordered) if (r.kind === 'gutter') {
        const k = r.from.cardOf.id + ':' + r.from.x;
        if (!byCol.has(k)) byCol.set(k, []);
        byCol.get(k).push(r);
      }
      for (const rs of byCol.values()) {
        rs.sort((a, b) => Math.abs(cy(a.from) - cy(a.to)) - Math.abs(cy(b.from) - cy(b.to)));
        const lanes = [];
        for (const r of rs) {
          const lo = Math.min(cy(r.from), cy(r.to)), hi = Math.max(cy(r.from), cy(r.to));
          let i = 0;
          while ((lanes[i] || []).some(([a, b]) => lo < b + 6 && hi > a - 6)) i++;
          (lanes[i] = lanes[i] || []).push([lo, hi]);
          r.lane = i;
        }
      }
    }
    // the routes that share a side are spread along it, ordered by where their other end is, so none lands on another
    const sideOf = new Map();
    const onSide = (chip, side, r, end) => {
      const k = chip.id + ':' + side;
      if (!sideOf.has(k)) sideOf.set(k, []);
      sideOf.get(k).push({ r, end });
    };
    for (const r of ordered) if (r.kind !== 'loop') { onSide(r.from, r.sa, r, 'a'); onSide(r.to, r.sb, r, 'b'); }
    for (const [k, es] of sideOf) {
      const vertical = /:[lr]$/.test(k);
      const other = e => e.end === 'a' ? e.r.to : e.r.from;
      es.sort((x, y) => vertical ? cy(other(x)) - cy(other(y)) : cx(other(x)) - cx(other(y)));
      es.forEach((e, i) => { e.r['off' + e.end] = (i - (es.length - 1) / 2) * (vertical ? 9 : 22); });
    }
    const port = (c, side, off) => side === 'l' ? [c.x, cy(c) + off] : side === 'r' ? [c.x + c.w, cy(c) + off]
      : side === 't' ? [cx(c) + off, c.y] : [cx(c) + off, c.y + c.h];
    const pathOf = r => {
      const a = r.from, b = r.to;
      if (r.kind === 'loop') { // a chip answering itself: a loop on its right edge
        const x = a.x + a.w, y = a.y + 14;
        return `M${x},${y} C${x + 46},${y - 10} ${x + 46},${y + 44} ${x},${y + 34}`;
      }
      const [x1, y1] = port(a, r.sa, r.offa || 0), [x2, y2] = port(b, r.sb, r.offb || 0);
      if (r.kind === 'gutter') { // same column of a card: down the column's gutter, on the route's lane
        const x = x1 - 14 - r.lane * 13;
        return `M${x1},${y1} L${x + 6},${y1} Q${x},${y1} ${x},${y1 + Math.sign(y2 - y1) * 6} L${x},${y2 - Math.sign(y2 - y1) * 6} Q${x},${y2} ${x + 6},${y2} L${x2},${y2}`;
      }
      if (r.sa === 'l' || r.sa === 'r') {
        const m = (x2 - x1) / 2;
        return `M${x1},${y1} C${x1 + m},${y1} ${x2 - m},${y2} ${x2},${y2}`;
      }
      const m = (y2 - y1) / 2;
      return `M${x1},${y1} C${x1},${y1 + m} ${x2},${y2 - m} ${x2},${y2}`;
    };

    // the clock's and the start's little icons, drawn: the fonts may lack the glyphs
    const icon = (kind, x, y) => kind === 'clock'
      ? el('svg:g', { class: 'icon' }, el('svg:circle', { cx: x, cy: y, r: 4.5 }), el('svg:path', { d: `M${x},${y - 2.8} L${x},${y} L${x + 2.2},${y + 1.2}` }))
      : el('svg:path', { class: 'icon solid', d: `M${x - 3},${y - 4} L${x + 4},${y} L${x - 3},${y + 4} z` });

    // -- drawing ----------------------------------------------------------------------------------------------------------
    const uid = 'mv' + (render.count = (render.count || 0) + 1);
    const svg = el('svg:svg', { viewBox: `0 0 ${W} ${H}`, width: W, height: H, class: 'machine', role: 'img',
      'aria-label': `${data.title || 'The machine'}: a card per ${noun([...cards.values()][0])} with its chips, and the numbered events between them` });
    const marker = (id, cls) => el('svg:marker', { id: uid + '-' + id, viewBox: '0 0 10 10', refX: 9, refY: 5, markerWidth: 6, markerHeight: 6, orient: 'auto-start-reverse' },
      el('svg:path', { d: 'M0,0 L10,5 L0,10 z', class: cls }));
    svg.append(el('svg:defs', {}, marker('arrow', 'arrowhead'), marker('arrow-lit', 'arrowhead lit'), marker('arrow-cmd', 'arrowhead cmd')));
    const arrow = cls => `url(#${uid}-${cls === 'lit' ? 'arrow-lit' : cls === 'cmd' ? 'arrow-cmd' : 'arrow'})`;
    // the banner: the triggers every card runs; their badges on the chips they start
    const tickBadges = new Map();
    const bannered = [...triggers.values()].filter(t => t.banner);
    if (bannered.length || data.banner) {
      const banner = el('svg:g', { class: 'clock' });
      if (data.banner && data.banner.title) banner.append(el('svg:text', { x: 40, y: 30, class: 'clock-title', text: data.banner.title }));
      bannered.forEach((t, i) => {
        const g = el('svg:g', { class: 'tick' + (t.kind === 'start' ? ' start' : ''), transform: `translate(${40 + i * 86},44)` },
          el('svg:rect', { width: 78, height: 22, rx: 11 }), icon(t.kind === 'start' ? 'start' : 'clock', 14, 11),
          el('svg:text', { x: 45, y: 15, 'text-anchor': 'middle', text: t.label }),
          el('svg:title', { text: t.id }));
        g.addEventListener('click', ev => explain(tickInfo(t.id), ev));
        tickBadges.set(t.id, [g]);
        banner.append(g);
      });
      if (data.banner && data.banner.note) banner.append(el('svg:text', { x: 40 + bannered.length * 86 + 6, y: 59, class: 'note', text: data.banner.note }));
      svg.append(banner);
    }

    const gCards = el('svg:g'), gRoutes = el('svg:g', { class: 'routes' }), gChips = el('svg:g'), gBadges = el('svg:g'), gTokens = el('svg:g');
    svg.append(gCards, gRoutes, gChips, gBadges, gTokens);
    for (const card of cards.values()) {
      card.g = el('svg:g', { class: 'card', on: { click: ev => explain(cardInfo(card), ev) } },
        el('svg:rect', { x: card.x, y: card.y, width: card.w, height: card.h, rx: 10 }),
        el('svg:text', { x: card.x + PAD, y: card.y + 20, class: 'kind', text: card.kind || '' }),
        el('svg:text', { x: card.x + PAD, y: card.y + 42, class: 'card-title', text: card.title || card.id }));
      card.state = el('svg:text', { x: card.x + card.w - PAD, y: card.y + 42, 'text-anchor': 'end', class: 'card-state', text: '' });
      card.g.append(card.state, el('svg:title', { text: card.role || '' }));
      gCards.append(card.g);
    }
    for (const r of ordered) {
      r.path = el('svg:path', { d: pathOf(r), class: 'route', 'marker-end': arrow() });
      gRoutes.append(r.path);
    }
    const consumerLine = c => `${c.name}: takes ${c.takes.join(', ')}; publishes ${c.emits.join(', ') || 'nothing'}`;
    for (const ch of chips.values()) {
      const sub = ch.subtitle || '';
      ch.g = el('svg:g', { class: 'chip', tabindex: 0, role: 'button', 'aria-label': ch.title + ' in ' + (ch.cardOf.title || ch.card),
        on: { click: ev => { ev.stopPropagation(); showChip(ch); explain(chipInfo(ch), ev); },
          keydown: ev => { if (ev.key === 'Enter') { showChip(ch); explain(chipInfo(ch), ev); } },
          mouseenter: () => focus(ch), mouseleave: () => focus(null) } },
        el('svg:rect', { x: ch.x, y: ch.y, width: ch.w, height: ch.h, rx: 6 }),
        el('svg:text', { x: ch.x + 10, y: ch.y + 19, class: 'chip-title', text: ch.title }),
        el('svg:text', { x: ch.x + 10, y: ch.y + 35, class: 'chip-sub', text: sub.length * 6 > ch.w - 16 ? sub.slice(0, Math.floor((ch.w - 16) / 6)) + '…' : sub }));
      ch.state = el('svg:text', { x: ch.x + 10, y: ch.y + 52, class: 'chip-state', text: '' });
      ch.g.append(ch.state, el('svg:title', { text: ch.consumers.map(consumerLine).join('\n') }));
      // the badges of what starts it, right to left
      let bx = ch.x + ch.w - 6;
      for (const id of [...ch.triggers].reverse()) {
        const t = triggers.get(id);
        if (!t) continue;
        const start = t.kind === 'start';
        const w = t.label.length * 6.2 + 22;
        bx -= w;
        const g = el('svg:g', { class: 'tick small' + (start ? ' start' : ''), transform: `translate(${bx},${ch.y + 6})` },
          el('svg:rect', { width: w, height: 16, rx: 8 }), icon(start ? 'start' : 'clock', 9, 8),
          el('svg:text', { x: 13 + (w - 13) / 2, y: 12, 'text-anchor': 'middle', text: t.label }),
          el('svg:title', { text: t.id }));
        g.addEventListener('click', ev => { ev.stopPropagation(); explain(tickInfo(t.id), ev); });
        tickBadges.set(t.id, (tickBadges.get(t.id) || []).concat(g));
        ch.g.append(g);
        bx -= 4;
      }
      gChips.append(ch.g);
    }
    wrap.append(svg);
    // the route badges: the middle of the route, or the nearest point along it where no other badge and no chip is
    // (measured once the drawing is in the page)
    const placed = [];
    const free = p => placed.every(q => Math.hypot(p.x - q.x, p.y - q.y) > 19) &&
      ![...chips.values()].some(c => p.x > c.x + 4 && p.x < c.x + c.w - 4 && p.y > c.y + 4 && p.y < c.y + c.h - 4);
    for (const r of ordered) {
      const len = r.path.getTotalLength ? r.path.getTotalLength() : 0;
      let p = { x: cx(r.from), y: cy(r.from) };
      if (len) {
        const tries = [.5, .4, .6, .3, .7, .2, .8, .35, .65, .25, .75];
        p = r.path.getPointAtLength(len / 2);
        for (const t of tries) { const q = r.path.getPointAtLength(len * t); if (free(q)) { p = q; break; } }
      }
      placed.push(p);
      r.badge = el('svg:g', { class: 'badge', transform: `translate(${p.x},${p.y})`, tabindex: 0, role: 'button',
        'aria-label': `route ${r.n}: ${r.types.join(', ')}`, on: { click: ev => { showRoute(r); explain(routeInfo(r), ev); } } },
        el('svg:circle', { r: 9 }), el('svg:text', { y: 4, 'text-anchor': 'middle', text: String(r.n) }),
        el('svg:title', { text: `${r.n}. ${r.from.title} → ${r.to.title}: ${r.types.join(', ')}` }));
      gBadges.append(r.badge);
    }

    // -- what each piece is, in words: a click on it says so, where it was clicked -----------------------------------
    const plain = t => desc.events[t] ? `${t} (${desc.events[t]})` : t;
    const uniq = xs => [...new Set(xs)];
    const chipInfo = ch => ({
      kind: `component · in the ${ch.cardOf.title || ch.card} ${noun(ch.cardOf)}`,
      title: ch.title,
      what: desc.chips[ch.id] || 'A component.',
      facts: [
        ['starts on', uniq(ch.consumers.flatMap(c => c.takes)).map(plain).join('; ')],
        ['publishes', uniq(ch.consumers.flatMap(c => c.emits)).map(plain).join('; ') || 'nothing: its work ends here'],
        ['consumers', ch.consumers.map(c => c.name + (c.long ? ' (long: a release pauses it, the next pod resumes it)' : '')).join(', ')],
        ['now', ch.state.textContent],
      ],
    });
    const cardInfo = card => ({
      kind: names.card ? `${noun(card)} · ${names.card}` : card.kind || noun(card),
      title: card.title || card.id,
      what: desc.cards[card.id] || card.role || '',
      facts: [['components', card.chips.map(c => c.title).join(', ')], ['now', card.state.textContent]],
    });
    const routeInfo = r => ({
      kind: `route ${r.n} · an event between components`,
      title: `${r.from.title} → ${r.to.title}`,
      what: `When ${r.from.title} finishes a piece of work it publishes ${r.types.length > 1 ? 'these events' : 'this event'} on the bus${names.bus ? ` (${names.bus})` : ''}, and ${r.to.title} takes ${r.types.length > 1 ? 'them' : 'it'} and starts its own.`,
      facts: [['events', r.types.map(plain).join('; ')], ['from', `${r.from.title}, ${r.from.cardOf.title || r.from.card}`],
        ['to', `${r.to.title}, ${r.to.cardOf.title || r.to.card}`]],
    });
    const tickInfo = id => {
      const t = triggers.get(id) || { id, kind: 'clock', meaning: '' };
      return {
        kind: t.kind === 'start' ? 'a start signal' : 'a tick of the clock' + (names.clock ? ` (${names.clock})` : ''),
        title: t.id,
        what: t.meaning || desc.events[t.id] || '',
        facts: [['starts', [...chips.values()].filter(c => c.triggers.has(t.id)).map(c => c.title).join(', ') || 'nobody']],
      };
    };
    const pop = el('div', { class: 'pop', role: 'dialog', 'aria-live': 'polite', hidden: true });
    wrap.append(pop);
    const explain = (info, ev) => {
      pop.textContent = '';
      pop.append(el('button', { type: 'button', class: 'pop-close', 'aria-label': 'Close', text: '×', on: { click: () => { pop.hidden = true; } } }),
        el('p', { class: 'pop-kind', text: info.kind }), el('h3', { text: info.title }), el('p', { class: 'pop-what', text: info.what }));
      const dl = el('dl');
      for (const [k, v] of info.facts) if (v) dl.append(el('dt', { text: k }), el('dd', { text: v }));
      pop.append(dl);
      pop.hidden = false;
      const box = wrap.getBoundingClientRect();
      const px = (ev && ev.clientX !== undefined ? ev.clientX : box.left + box.width / 2) - box.left + wrap.scrollLeft;
      const py = (ev && ev.clientY !== undefined ? ev.clientY : box.top + 80) - box.top + wrap.scrollTop;
      const w = pop.offsetWidth, h = pop.offsetHeight;
      const left = px + 16 + w > wrap.scrollLeft + wrap.clientWidth ? px - w - 16 : px + 16;
      const top = Math.min(Math.max(wrap.scrollTop + 8, py - 20), wrap.scrollTop + wrap.clientHeight - h - 8);
      pop.style.left = Math.max(wrap.scrollLeft + 8, left) + 'px';
      pop.style.top = Math.max(wrap.scrollTop + 8, top) + 'px';
    };
    doc.addEventListener('keydown', ev => { if (ev.key === 'Escape') pop.hidden = true; });
    doc.addEventListener('click', ev => { if (!pop.hidden && !pop.contains(ev.target) && !svg.contains(ev.target)) pop.hidden = true; });
    // a chip under the pointer: its routes stand out, the others fade
    const focus = ch => {
      svg.classList.toggle('focusing', !!ch);
      for (const r of ordered) {
        const near = !!ch && (r.from === ch || r.to === ch);
        r.path.classList.toggle('near', near);
        r.badge.classList.toggle('near', near);
      }
      for (const c of chips.values()) c.g.classList.toggle('near', !!ch && (c === ch || ordered.some(r => (r.from === ch && r.to === c) || (r.to === ch && r.from === c))));
    };

    // the route key
    for (const r of ordered) {
      r.li = el('li', { value: r.n },
        el('span', { class: 'from', text: `${r.from.title} (${r.from.card})` }),
        doc.createTextNode(' → '),
        el('span', { class: 'to', text: `${r.to.title} (${r.to.card})` }),
        doc.createTextNode(': ' + r.types.join(', ')));
      key.append(r.li);
    }

    // -- the runs -------------------------------------------------------------------------------------------------------
    const runs = (data.runs || []).map(r => Object.assign({}, r, { t0: Date.parse(r.started), t1: r.finished ? Date.parse(r.finished) : Infinity }))
      .sort((a, b) => a.t0 - b.t0);
    const byID = new Map(runs.map(r => [r.id, r]));
    const kids = new Map();
    for (const r of runs) {
      r.chipOf = chips.get(r.chip) || null;
      if (r.cause && byID.has(r.cause)) {
        if (!kids.has(r.cause)) kids.set(r.cause, []);
        kids.get(r.cause).push(r);
      }
    }
    const consumersOf = r => r.chipOf ? r.chipOf.consumers.filter(c => c.takes.includes(r.verb)) : [];
    const what = r => r.command || (r.chipOf ? r.chipOf.title : '?');
    const routeOf = (from, to) => from && to ? routes.get(from.id + '→' + to.id) : null;

    // the state lines: at time t, what each chip and card had running, and what it had done in the window so far
    const stateAt = t => {
      const s = new Map([...chips.keys()].map(id => [id, { running: 0, ok: 0, failed: 0 }]));
      for (const r of runs) {
        if (!r.chipOf || r.t0 > t) continue;
        const x = s.get(r.chipOf.id);
        if (r.t1 > t) x.running++;
        else if (outcome(r) === 'failed') x.failed++;
        else x.ok++;
      }
      return s;
    };
    const drawState = t => {
      const s = stateAt(t);
      for (const ch of chips.values()) {
        const x = s.get(ch.id);
        ch.state.textContent = `running ${x.running} · done ${grouped(x.ok)}` + (x.failed ? ` · failed ${x.failed}` : '');
        ch.g.classList.toggle('busy', x.running > 0);
        ch.g.style.setProperty('--load', Math.min(1, x.running / 3));
        ch.state.classList.toggle('bad', x.failed > 0);
      }
      for (const card of cards.values()) {
        const n = card.chips.reduce((a, ch) => a + s.get(ch.id).running, 0);
        card.state.textContent = n ? `${n} running` : 'idle';
        card.g.classList.toggle('busy', n > 0);
      }
    };

    // -- animation: a token along a route, a pulse on a chip --------------------------------------------------------------
    const tokens = new Set();
    const fly = (r, cls, ms, done) => {
      if (still || !r || !r.path.getTotalLength) { if (done) done(); return; }
      const len = r.path.getTotalLength();
      const dot = el('svg:circle', { r: 5, class: 'token ' + (cls || '') });
      gTokens.append(dot);
      const t0 = global.performance.now();
      const tok = { dot, step: now => {
        const k = Math.min(1, (now - t0) / ms);
        const e = k < .5 ? 2 * k * k : 1 - Math.pow(-2 * k + 2, 2) / 2;
        const p = r.path.getPointAtLength(e * len);
        dot.setAttribute('cx', p.x); dot.setAttribute('cy', p.y);
        if (k >= 1) { dot.remove(); tokens.delete(tok); if (done) done(); }
      } };
      tokens.add(tok);
      kick();
    };
    const pulse = (g, cls) => {
      if (!g || still) return;
      g.classList.remove('pulse', 'pulse-bad');
      if (g.getBBox) void g.getBBox();
      g.classList.add(cls || 'pulse');
    };
    let frameOn = false;
    const frame = now => {
      for (const tok of [...tokens]) tok.step(now);
      if (day.playing) day.tick(now);
      frameOn = tokens.size > 0 || day.playing;
      if (frameOn) global.requestAnimationFrame(frame);
    };
    const kick = () => { if (!frameOn) { frameOn = true; global.requestAnimationFrame(frame); } };

    // -- a trace, a step at a time ----------------------------------------------------------------------------------------
    const roots = runs.filter(r => !r.cause || !byID.has(r.cause));
    const traceOf = root => {
      const out = [];
      const walk = r => { out.push(r); for (const k of kids.get(r.id) || []) walk(k); };
      walk(root);
      return out.sort((a, b) => a.t0 - b.t0);
    };
    const traces = roots.map(r => {
      const steps = traceOf(r);
      return { root: r, steps, failed: steps.filter(s => outcome(s) === 'failed').length, open: steps.filter(s => outcome(s) === 'open').length };
    }).reverse();

    let current = null, step = 0, autoplay = null;
    const drawList = () => {
      list.textContent = '';
      const q = filter.value.trim().toLowerCase();
      let shown = 0;
      for (const t of traces) {
        if (!singles.checked && t.steps.length < 2 && !t.failed && !t.open) continue;
        if (q && !t.steps.some(s => (s.verb + ' ' + what(s) + ' ' + s.chip + ' ' + s.id).toLowerCase().includes(q))) continue;
        if (++shown > 400) break;
        list.append(el('li', { class: 'trace' + (t === current ? ' on' : '') + (t.failed ? ' failed' : '') },
          el('button', { type: 'button', on: { click: () => { stopDay(); open(t, 0); } } },
            el('span', { class: 'when', text: fmtTime(t.root.started) }),
            el('span', { class: 'what', text: (t.root.cause ? '… ' : '') + t.root.verb + ' → ' + what(t.root) }),
            el('span', { class: 'size', text: t.steps.length + (t.steps.length === 1 ? ' run' : ' runs') +
              (t.failed ? `, ${t.failed} failed` : '') + (t.open ? `, ${t.open} open` : '') }))));
      }
      if (!shown) list.append(el('li', { class: 'empty', text: 'No trace matches.' }));
    };
    filter.addEventListener('input', drawList);
    singles.addEventListener('change', drawList);

    const clearLit = () => {
      for (const r of ordered) { r.path.classList.remove('lit', 'cmd', 'seen'); r.path.setAttribute('marker-end', arrow()); r.badge.classList.remove('lit', 'cmd'); r.li.classList.remove('lit', 'cmd'); }
      for (const ch of chips.values()) ch.g.classList.remove('lit', 'seen', 'fail');
      for (const gs of tickBadges.values()) for (const g of gs) g.classList.remove('lit');
    };
    const litRoute = (r, cls) => {
      if (!r) return;
      r.path.classList.add(cls);
      r.path.setAttribute('marker-end', arrow(cls));
      if (cls !== 'seen') { r.badge.classList.add(cls); r.li.classList.add(cls); }
    };
    const open = (t, i) => {
      current = t; step = Math.max(0, Math.min(i, t.steps.length - 1));
      drawList();
      clearLit();
      const r = t.steps[step];
      for (const s of t.steps.slice(0, step)) {
        if (s.chipOf) s.chipOf.g.classList.add('seen');
        litRoute(routeOf(byID.get(s.cause) && byID.get(s.cause).chipOf, s.chipOf), 'seen');
      }
      drawState(r.t0 + 1);
      const cause = byID.get(r.cause);
      const came = routeOf(cause && cause.chipOf, r.chipOf);
      // the accepted event, orange; what the run published, purple dashed
      litRoute(came, 'lit');
      for (const k of kids.get(r.id) || []) litRoute(routeOf(r.chipOf, k.chipOf), 'cmd');
      const land = () => {
        if (r.chipOf) { r.chipOf.g.classList.add('lit'); if (outcome(r) === 'failed') r.chipOf.g.classList.add('fail'); pulse(r.chipOf.g, outcome(r) === 'failed' ? 'pulse-bad' : 'pulse'); }
        for (const k of kids.get(r.id) || []) fly(routeOf(r.chipOf, k.chipOf), 'cmd', 900);
      };
      if (came) fly(came, outcome(r) === 'failed' ? 'bad' : '', 800, land);
      else {
        for (const g of tickBadges.get(r.verb) || []) { g.classList.add('lit'); pulse(g); }
        land();
      }
      if (r.chipOf && r.chipOf.g.scrollIntoView) r.chipOf.g.scrollIntoView({ block: 'nearest', inline: 'nearest', behavior: still ? 'auto' : 'smooth' });
      stepOf.textContent = `step ${step + 1} of ${t.steps.length}`;
      showRun(r, t);
    };
    const go = d => { if (current) open(current, step + d); };
    const stopAuto = () => { if (autoplay) { clearInterval(autoplay); autoplay = null; } playBtn.textContent = '▶ play'; };
    prevBtn.addEventListener('click', () => { stopAuto(); go(-1); });
    nextBtn.addEventListener('click', () => { stopAuto(); go(1); });
    playBtn.addEventListener('click', () => {
      if (autoplay) return stopAuto();
      if (!current) return;
      stopDay();
      if (step >= current.steps.length - 1) open(current, 0);
      playBtn.textContent = '❚❚ pause';
      autoplay = setInterval(() => { if (step >= current.steps.length - 1) stopAuto(); else go(1); }, 1600);
    });
    doc.addEventListener('keydown', ev => {
      if (ev.target && ev.target.closest && ev.target.closest('input, textarea, select')) return;
      if (ev.key === 'ArrowRight' || ev.key === 'j') { stopAuto(); go(1); ev.preventDefault(); }
      if (ev.key === 'ArrowLeft' || ev.key === 'k') { stopAuto(); go(-1); ev.preventDefault(); }
    });

    // -- the day: every run a token on its route at its time ------------------------------------------------------------
    const tMin = runs.length ? runs[0].t0 : Date.now(), tMax = Date.parse(data.built) || (runs.length ? runs[runs.length - 1].t0 : Date.now());
    scrub.min = 0; scrub.max = Math.max(1, Math.round((tMax - tMin) / 1000)); scrub.value = scrub.max;
    let next = 0; // the index of the next run to start in the replay
    const day = {
      playing: false, t: tMax, last: 0,
      seek(t) {
        this.t = Math.max(tMin, Math.min(t, tMax));
        next = runs.findIndex(r => r.t0 > this.t); if (next < 0) next = runs.length;
        scrub.value = Math.round((this.t - tMin) / 1000);
        dayLabel.textContent = fmtMinute(this.t);
        drawState(this.t);
      },
      tick(now) {
        const dt = this.last ? now - this.last : 0; this.last = now;
        const t = this.t + dt * Number(speedSel.value);
        let spawned = 0;
        while (next < runs.length && runs[next].t0 <= t) {
          const r = runs[next++];
          if (spawned++ > 40) continue; // a burst: the counts say it, the tokens don't all fly
          const cause = byID.get(r.cause);
          const rt = routeOf(cause && cause.chipOf, r.chipOf);
          if (rt) { fly(rt, outcome(r) === 'failed' ? 'bad' : '', 700); rt.path.classList.add('flow'); setTimeout(() => rt.path.classList.remove('flow'), 1200); }
          else for (const g of tickBadges.get(r.verb) || []) pulse(g);
          if (r.chipOf) pulse(r.chipOf.g, outcome(r) === 'failed' ? 'pulse-bad' : 'pulse');
        }
        this.t = t;
        if (t >= tMax) { stopDay(); this.t = tMax; }
        scrub.value = Math.round((this.t - tMin) / 1000);
        dayLabel.textContent = fmtMinute(this.t);
        if (!this.drawn || now - this.drawn > 120) { drawState(this.t); this.drawn = now; }
      },
    };
    const stopDay = () => { day.playing = false; dayBtn.textContent = '▶ replay the day'; };
    dayBtn.addEventListener('click', () => {
      if (day.playing) return stopDay();
      stopAuto(); current = null; clearLit(); drawList();
      if (day.t >= tMax) day.seek(tMin);
      day.playing = true; day.last = 0; dayBtn.textContent = '❚❚ pause';
      kick();
    });
    scrub.addEventListener('input', () => { stopDay(); clearLit(); day.seek(tMin + Number(scrub.value) * 1000); });

    // -- the panels -----------------------------------------------------------------------------------------------------
    const kv = (k, v) => el('div', { class: 'kv' }, el('dt', { text: k }), el('dd', {}, typeof v === 'string' ? doc.createTextNode(v) : v));
    const runLink = (r, t) => {
      const i = t ? t.steps.indexOf(r) : -1;
      return i < 0 ? el('code', { text: r.id }) : el('button', { type: 'button', class: 'link', text: r.verb + ' → ' + what(r), on: { click: () => { stopAuto(); open(t, i); } } });
    };
    // the step as text, to ask an agent why: the run, the chain of causes above it, and what it set off
    const forAgent = r => {
      const chain = [];
      for (let c = r; c; c = byID.get(c.cause)) chain.unshift(c);
      const line = x => `- ${x.started} ${x.verb} → ${what(x)} [${outcome(x)}${x.exit ? ' ' + x.exit : ''}, ${fmtDur(x.started, x.finished)}] run ${x.id}` +
        (Object.keys(x.counters || {}).length ? `\n  counters ${JSON.stringify(x.counters)}` : '') + (x.message ? `\n  message: ${x.message}` : '');
      const ks = kids.get(r.id) || [];
      return `${data.title || 'The machine'} (${data.server}), a step of the machine's replay.\n\nThe chain that led to it (oldest first):\n` +
        chain.map(line).join('\n') + `\n\nWhat it set off:\n` + (ks.length ? ks.map(line).join('\n') : '- nothing') +
        `\n\nThe consumer as wired: ` + consumersOf(r).map(c => `${c.name} (${noun(r.chipOf.cardOf)} ${r.chipOf.card}) takes ${c.takes.join(', ')}; publishes ${c.emits.join(', ') || 'nothing'}`).join(' | ') +
        `\n\nWhy did this step do what it did?`;
    };
    let copied = null;
    const copy = text => {
      const done = () => { if (copied) { copied.hidden = false; setTimeout(() => { copied.hidden = true; }, 1500); } };
      if (global.navigator && global.navigator.clipboard && global.isSecureContext) { global.navigator.clipboard.writeText(text).then(done); return; }
      const ta = el('textarea', { class: 'mv-offscreen' }); ta.value = text; doc.body.append(ta); ta.select();
      try { doc.execCommand('copy'); done(); } finally { ta.remove(); }
    };
    const showRun = (r, t) => {
      detail.textContent = '';
      const cs = consumersOf(r);
      const ch = r.chipOf;
      detail.append(el('p', { class: 'kind', text: (ch ? noun(ch.cardOf).toUpperCase() + ' ' + ch.card + ' · ' : '') + (cs.some(c => c.long) || (!cs.length && ch && ch.long) ? 'LONG CONSUMER' : 'CONSUMER') }));
      detail.append(el('h2', { text: r.verb + ' → ' + (cs.map(c => c.name).join(' | ') || what(r)) }));
      detail.append(el('p', { class: 'outcome ' + outcome(r), text: outcome(r) === 'ok' ? 'done' : outcome(r) === 'failed' ? `failed (exit ${r.exit})` : 'unfinished: running, or its end was never recorded' }));
      const dl = el('dl');
      dl.append(kv('run', el('code', { text: r.id })));
      dl.append(kv('started', r.started.replace('T', ' ').slice(0, 19) + ' UTC'));
      dl.append(kv('took', fmtDur(r.started, r.finished)));
      const cause = byID.get(r.cause);
      const trig = triggers.get(r.verb);
      dl.append(kv('caused by', cause ? runLink(cause, t) : r.cause ? el('code', { text: r.cause + ' (outside the window)' })
        : doc.createTextNode(trig ? (trig.kind === 'start' ? 'the start signal ' : 'the clock: ') + trig.id : 'a source outside the runs')));
      const came = routeOf(cause && cause.chipOf, ch);
      if (came) dl.append(kv('route', `${came.n}: ${came.types.join(', ')}`));
      detail.append(dl);
      if (r.message) detail.append(el('pre', { class: 'message', text: r.message }));
      const cnt = Object.entries(r.counters || {});
      if (cnt.length) {
        const tb = el('table', { class: 'counters' });
        for (const [k, v] of cnt.sort()) tb.append(el('tr', {}, el('th', { text: k }), el('td', { text: grouped(v) })));
        detail.append(el('h3', { text: 'counters' }), tb);
      }
      const ks = kids.get(r.id) || [];
      detail.append(el('h3', { text: 'set off' }));
      if (!ks.length) detail.append(el('p', { class: 'quiet', text: cs.some(c => c.emits.length) ? 'nothing in the window (it may publish ' + uniq(cs.flatMap(c => c.emits)).join(', ') + ')' : 'nothing: this consumer publishes no event' }));
      else {
        const ul = el('ul', { class: 'kids' });
        for (const k of ks) ul.append(el('li', {}, runLink(k, t), el('span', { class: 'quiet', text: ' ' + fmtTime(k.started) + ' · ' + outcome(k) })));
        detail.append(ul);
      }
      copied = el('span', { class: 'quiet', hidden: true, text: ' copied' });
      detail.append(el('p', {}, el('button', { type: 'button', class: 'ask', text: 'Copy this step for the agent', on: { click: () => copy(forAgent(r)) } }), copied));
    };
    const showChip = ch => {
      detail.textContent = '';
      detail.append(el('p', { class: 'kind', text: noun(ch.cardOf).toUpperCase() + ' ' + ch.card + (ch.lane ? ' · LANE ' + ch.lane : '') }));
      detail.append(el('h2', { text: ch.title }));
      const dl = el('dl');
      for (const c of ch.consumers) {
        dl.append(kv(c.name, `takes ${c.takes.join(', ')}; publishes ${c.emits.join(', ') || 'nothing'}` +
          (c.long !== undefined ? `; ${c.long ? 'long (a release cancels it, the next pod resumes)' : 'short'}` : '') +
          (c.maxDeliver ? `; gives up after ${c.maxDeliver} deliveries` : '')));
      }
      const rs = runs.filter(r => r.chipOf === ch);
      dl.append(kv('runs in the window', `${rs.length}, ${rs.filter(r => outcome(r) === 'failed').length} failed, ${rs.filter(r => outcome(r) === 'open').length} open`));
      detail.append(dl);
    };
    const showRoute = r => {
      detail.textContent = '';
      detail.append(el('p', { class: 'kind', text: 'ROUTE ' + r.n }));
      detail.append(el('h2', { text: `${r.from.title} → ${r.to.title}` }));
      const n = runs.filter(x => x.chipOf === r.to && byID.get(x.cause) && byID.get(x.cause).chipOf === r.from).length;
      detail.append(el('dl', {}, kv('events', r.types.join(', ')), kv('from', r.from.card), kv('to', r.to.card), kv('runs it carried in the window', grouped(n))));
    };

    const nConsumers = [...chips.values()].reduce((a, c) => a + c.consumers.length, 0);
    const cardNoun = noun([...cards.values()][0]);
    counts.textContent = `${cards.size} ${cardNoun}s, ${chips.size} components, ${nConsumers} consumers, ${routes.size} routes; ${grouped(runs.length)} runs in ${grouped(traces.length)} traces`;
    drawList();
    day.seek(tMax);
    const first = traces.find(t => t.steps.length > 2) || traces[0];
    if (first) open(first, 0);
    return { cards: cards.size, chips: chips.size, routes: ordered.map(r => ({ n: r.n, from: r.from.id, to: r.to.id, events: r.types.slice() })), traces: traces.length };
  }

  global.MacchinaView = { render };
})(typeof window !== 'undefined' ? window : globalThis);
