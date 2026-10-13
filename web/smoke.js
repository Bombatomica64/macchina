// A headless smoke check of macchina-view.js: node web/smoke.js [contract.json]. No dependencies: a fake DOM just
// big enough for the view, that counts the listeners and timers added and removed. Without an argument it checks
// web/testdata/example.json and web/testdata/labels-it.json (Italian labels, every trigger kind, runs off the
// machine); with one, that contract. For each it renders, clicks a chip, a route and a trace, steps the trace, steps
// onto the runs off the machine, calls setRuns, renders again on the same root, replays the day and destroys the view;
// it fails (exit 1) on a throw, a count that doesn't match the contract, a word left in English where the contract
// gives labels, or a listener or timer left behind.
// Also usable as a module: require('./smoke.js').renderHeadless(source, data) returns the view's handle and DOM.
'use strict';
const fs = require('fs');
const path = require('path');
const vm = require('vm');

class Node {
  constructor(doc) { this.ownerDocument = doc; this.parentNode = null; this.childNodes = []; }
  get textContent() { return this.childNodes.map(c => c.textContent).join(''); }
  set textContent(v) { for (const c of this.childNodes) c.parentNode = null; this.childNodes = []; if (v !== '' && v != null) this.append(this.ownerDocument.createTextNode(String(v))); }
  append(...ns) {
    for (let n of ns) {
      if (typeof n === 'string') n = this.ownerDocument.createTextNode(n);
      if (n.parentNode) n.remove();
      n.parentNode = this; this.childNodes.push(n);
    }
  }
  remove() { if (this.parentNode) { const p = this.parentNode; p.childNodes = p.childNodes.filter(c => c !== this); this.parentNode = null; } }
  contains(n) { for (; n; n = n.parentNode) if (n === this) return true; return false; }
}
class Text extends Node {
  constructor(doc, t) { super(doc); this.data = t; this.nodeType = 3; }
  get textContent() { return this.data; }
  set textContent(v) { this.data = String(v); }
}
// listeners on elements and on the document, counted on the document: added, removed
const addListener = (doc, map, ev, fn) => { (map[ev] = map[ev] || []).push(fn); doc.added++; };
const removeListener = (doc, map, ev, fn) => {
  const i = (map[ev] || []).indexOf(fn);
  if (i >= 0) { map[ev].splice(i, 1); doc.removed++; }
};
class Element extends Node {
  constructor(doc, tag) {
    super(doc); this.tagName = tag; this.nodeType = 1; this.attributes = new Map(); this.listeners = {};
    const cls = new Set();
    const el = this;
    this.classList = {
      add: (...c) => { c.forEach(x => cls.add(x)); el.attributes.set('class', [...cls].join(' ')); },
      remove: (...c) => { c.forEach(x => cls.delete(x)); el.attributes.set('class', [...cls].join(' ')); },
      toggle: (c, on) => { if (on === undefined ? !cls.has(c) : on) cls.add(c); else cls.delete(c); el.attributes.set('class', [...cls].join(' ')); },
      contains: c => cls.has(c),
      _set: v => { cls.clear(); String(v).split(/\s+/).filter(Boolean).forEach(x => cls.add(x)); },
    };
    this.style = { setProperty() {} };
    this.hidden = false; this.value = ''; this.checked = false;
  }
  setAttribute(k, v) {
    if (k === 'class') this.classList._set(v);
    if (k === 'hidden') this.hidden = true;
    this.attributes.set(k, String(v));
  }
  getAttribute(k) { return this.attributes.has(k) ? this.attributes.get(k) : null; }
  get id() { return this.getAttribute('id') || ''; }
  addEventListener(ev, fn) { addListener(this.ownerDocument, this.listeners, ev, fn); }
  removeEventListener(ev, fn) { removeListener(this.ownerDocument, this.listeners, ev, fn); }
  dispatch(ev, extra) {
    const e = Object.assign({ type: ev, target: this, stopPropagation() {}, preventDefault() {} }, extra || {});
    for (let n = this; n; n = n.parentNode) for (const fn of [...((n.listeners && n.listeners[ev]) || [])]) fn(e);
  }
  click() { this.dispatch('click'); }
  closest() { return null; }
  getBoundingClientRect() { return { left: 0, top: 0, width: 1000, height: 600 }; }
  get offsetWidth() { return 380; }
  get offsetHeight() { return 200; }
  get clientWidth() { return 1000; }
  get clientHeight() { return 600; }
  get scrollLeft() { return 0; }
  get scrollTop() { return 0; }
  select() {}
  scrollIntoView() {}
  getBBox() { return { x: 0, y: 0, width: 0, height: 0 }; }
  all(pred, out = []) { for (const c of this.childNodes) if (c.nodeType === 1) { if (pred(c)) out.push(c); c.all(pred, out); } return out; }
  byClass(c) { return this.all(e => e.classList.contains(c)); }
  byTag(t) { return this.all(e => e.tagName === t); }
}

function makeDocument() {
  const doc = { listeners: {}, added: 0, removed: 0 };
  doc.createElement = t => new Element(doc, t);
  doc.createElementNS = (ns, t) => new Element(doc, t);
  doc.createTextNode = t => new Text(doc, t);
  doc.addEventListener = (ev, fn) => addListener(doc, doc.listeners, ev, fn);
  doc.removeEventListener = (ev, fn) => removeListener(doc, doc.listeners, ev, fn);
  doc.execCommand = () => true;
  doc.body = new Element(doc, 'body');
  doc.getElementById = id => doc.body.all(e => e.id === id)[0] || null;
  // the listeners still on: added, not removed
  doc.live = () => doc.added - doc.removed;
  doc.onDocument = () => Object.values(doc.listeners).reduce((a, fs) => a + fs.length, 0);
  return doc;
}

// makeWindow: timers and animation frames that never fire on their own, kept until cleared
function makeWindow(document) {
  let id = 0;
  const pending = new Map(); // id → 'timeout' | 'interval' | 'frame'
  const set = kind => () => { pending.set(++id, kind); return id; };
  const clear = () => i => { pending.delete(i); };
  const window = { document, matchMedia: () => ({ matches: true }), performance: { now: () => 0 }, navigator: {}, isSecureContext: false,
    setTimeout: set('timeout'), setInterval: set('interval'), requestAnimationFrame: set('frame'),
    clearTimeout: clear(), clearInterval: clear(), cancelAnimationFrame: clear(), pending };
  window.window = window;
  return window;
}

// renderHeadless evaluates the view's source in a fresh context with a fake DOM and renders data into a fresh root.
function renderHeadless(source, data) {
  const document = makeDocument();
  const root = document.createElement('main');
  document.body.append(root);
  const window = makeWindow(document);
  const ctx = vm.createContext(Object.assign(window, { console, Date, Math, JSON, Map, Set, WeakMap, Object, Array, Number, String, Infinity }));
  vm.runInContext(source, ctx, { filename: 'macchina-view.js' });
  const summary = ctx.MacchinaView.render(root, data);
  return { summary, handle: summary, root, document, window, MacchinaView: ctx.MacchinaView };
}

// the view's English words, read out of its source, and a label as the view writes it for this contract
function labelsOf(source) {
  const block = source.split('const LABELS = {')[1].split('\n  };')[0];
  return vm.runInNewContext('({' + block + '})');
}
function labeller(defaults, data) {
  const labels = Object.assign({}, defaults, data.labels || {});
  return (key, vars) => String(labels[key]).replace(/\{(\w+)\}/g, (m, k) => vars && k in vars ? vars[k] : m);
}

function check(data, name) {
  const source = fs.readFileSync(path.join(__dirname, 'macchina-view.js'), 'utf8');
  const defaults = labelsOf(source);
  const L = labeller(defaults, data);
  const { summary, root, document, window, MacchinaView } = renderHeadless(source, data);
  const fail = msg => { console.error(`smoke (${name}): ${msg}`); process.exit(1); };
  const has = (node, text, what) => { if (!node.textContent.includes(text)) fail(`${what}: no ${JSON.stringify(text)} in ${JSON.stringify(node.textContent.slice(0, 300))}`); };
  const button = text => root.byTag('button').find(b => b.textContent === text) || fail(`no button ${JSON.stringify(text)}`);
  const pairs = new Set(data.routes.map(r => r.from + '→' + r.to));
  if (summary.cards !== data.cards.length) fail(`${summary.cards} cards, want ${data.cards.length}`);
  if (summary.chips !== data.chips.length) fail(`${summary.chips} chips, want ${data.chips.length}`);
  if (summary.routes.length !== pairs.size) fail(`${summary.routes.length} routes, want ${pairs.size}`);
  if (typeof summary.setRuns !== 'function' || typeof summary.destroy !== 'function') fail('the handle lacks setRuns or destroy');
  if (root.byClass('badge').length !== pairs.size) fail('a badge per route');
  if (root.byClass('chip').length !== data.chips.length) fail('a chip drawn per chip');
  const key = root.byClass('route-key')[0];
  if (key.byTag('li').length !== pairs.size) fail('a key line per route');
  const onDocument = document.onDocument();

  // the runs off the machine, as the README defines them
  const chipByID = new Map(data.chips.map(c => [c.id, c]));
  const runByID = new Map((data.runs || []).map(r => [r.id, r]));
  const offRuns = (data.runs || []).filter(r => {
    const ch = chipByID.get(r.chip);
    if (!ch) return false;
    const cause = runByID.get(r.cause);
    if (cause && chipByID.has(cause.chip) && !pairs.has(cause.chip + '→' + r.chip)) return true;
    return !!r.verb && (ch.consumers || []).length > 0 && !(ch.consumers || []).some(c => c.takes.includes(r.verb));
  });
  if (summary.offMachine !== offRuns.length) fail(`${summary.offMachine} runs off the machine, want ${offRuns.length}`);
  const legend = root.byClass('legend')[0];
  if (offRuns.length) has(legend, L('countsOffMachine', { n: offRuns.length.toLocaleString(L('locale')) }), 'the counts');

  // a click on a chip explains it with the describe text; on a route, with its number
  const chip = root.byClass('chip')[0];
  chip.dispatch('click');
  const pop = root.byClass('pop')[0];
  const want = data.describe.chips[data.chips[0].id];
  if (want && !pop.textContent.includes(want)) fail('the chip popover lacks its description');
  has(root.byClass('detail')[0], L('runsInWindow'), 'the chip panel');
  root.byClass('badge')[0].dispatch('click');
  has(pop, L('routePopKind', { n: 1 }), 'the route popover');
  has(root.byClass('detail')[0], L('routeKind', { n: 1 }), 'the route panel');
  // the triggers' popovers
  for (const g of root.byClass('tick')) g.dispatch('click');

  // the traces: the first one opened, its steps walked
  const traces = root.byClass('trace');
  const detail = () => root.byClass('detail')[0];
  if (data.runs.length && !traces.length) fail('no trace listed');
  if (traces.length) {
    traces[0].byTag('button')[0].dispatch('click');
    if (!/→/.test(detail().textContent)) fail('the step panel is empty');
    has(root.byClass('stepper')[0], L('stepOf', { n: 1, total: '' }).trim(), 'the stepper');
    const next = button(L('next'));
    next.dispatch('click'); next.dispatch('click');
  }

  // each run off the machine: its trace found by the filter, stepped onto: the dashed red route when it came from a
  // chip, the words in its step panel
  const filter = root.byTag('input').find(i => i.getAttribute('type') === 'search');
  const singles = root.byTag('input').find(i => i.getAttribute('type') === 'checkbox');
  singles.checked = true; singles.dispatch('change');
  for (const r of offRuns) {
    filter.value = r.id; filter.dispatch('input');
    const t = root.byClass('trace')[0] || fail(`no trace has the run ${r.id}`);
    t.byTag('button')[0].dispatch('click');
    for (let i = 0; i < data.runs.length && !detail().byTag('code').some(c => c.textContent === r.id); i++) button(L('next')).dispatch('click');
    if (!detail().byTag('code').some(c => c.textContent === r.id)) fail(`never stepped onto ${r.id}`);
    has(detail(), L('offMachine'), `the step panel of ${r.id}, off the machine`);
    const cause = runByID.get(r.cause);
    const drawn = root.all(e => e.classList.contains('route') && e.classList.contains('off'));
    if (cause && chipByID.has(cause.chip) && drawn.length !== 1) fail(`${r.id}: ${drawn.length} routes off the machine drawn, want 1`);
    if (!(cause && chipByID.has(cause.chip)) && drawn.length) fail(`${r.id}: a route off the machine drawn with no chip it came from`);
  }
  filter.value = ''; filter.dispatch('input');
  // copy a step: a timer for "copied"
  const ask = root.byClass('ask')[0];
  if (ask) ask.dispatch('click');

  // setRuns: the same runs, the same traces, no listener more; none, no trace
  const handle = summary;
  const traceCount = summary.traces;
  handle.setRuns(data.runs);
  const live = document.live();
  handle.setRuns(data.runs);
  if (document.live() !== live) fail(`setRuns left ${document.live() - live} listeners more`);
  if (handle.traces !== traceCount) fail(`setRuns: ${handle.traces} traces, want ${traceCount}`);
  if (document.onDocument() !== onDocument) fail('setRuns added document listeners');
  handle.setRuns([]);
  if (handle.traces !== 0 || handle.offMachine !== 0) fail('setRuns([]) left traces or runs off the machine');
  if (!singles.checked) has(root.byClass('traces')[0], L('noTrace'), 'the traces with no runs');
  handle.setRuns(data.runs);
  if (handle.offMachine !== offRuns.length) fail('setRuns lost the runs off the machine');

  // the same words in the contract's language: no English default left where the contract gives its own
  if (data.labels) {
    const text = root.textContent + ' ' + root.all(e => true).map(e => [e.getAttribute('aria-label'), e.getAttribute('placeholder')].join(' ')).join(' ');
    for (const [k, v] of Object.entries(defaults)) {
      if (!(k in data.labels) || data.labels[k] === v || /\{/.test(v) || v.length < 8) continue;
      if (text.includes(v)) fail(`the English ${JSON.stringify(v)} (${k}) is on the page, though the contract labels it`);
    }
  }

  // a second render on the same root replaces the first: no document listener stacked
  const again = MacchinaView.render(root, data);
  if (document.onDocument() !== onDocument) fail(`a second render: ${document.onDocument()} document listeners, want ${onDocument}`);
  summary.destroy(); // the first one's handle: already destroyed, does nothing
  if (root.byClass('chip').length !== data.chips.length) fail('destroying a replaced view emptied the new one');

  // the day replayed and the stepper playing, then destroyed: every listener removed, every timer cleared, root empty
  button(L('replayDay')).dispatch('click');
  if (traces.length) button(L('play')).dispatch('click');
  const askAgain = root.byClass('ask')[0];
  if (askAgain) askAgain.dispatch('click');
  if (!window.pending.size) fail('the replay asked for no animation frame');
  again.destroy();
  if (document.live() !== 0) fail(`destroy left ${document.live()} listeners (${document.added} added, ${document.removed} removed)`);
  if (window.pending.size) fail(`destroy left ${window.pending.size} timers: ${[...window.pending.values()].join(', ')}`);
  if (root.childNodes.length) fail('destroy left the root with children');
  console.log(`smoke (${name}): ok, ${summary.cards} cards, ${summary.chips} chips, ${summary.routes.length} routes, ${traceCount} traces, ` +
    `${offRuns.length} off the machine; setRuns, a second render and destroy leave ${document.live()} listeners and ${window.pending.size} timers`);
  return { root, summary: again };
}

// the Italian sample's own checks: its words, the trigger kinds and icons, its runs off the machine
function checkItalian(data) {
  const source = fs.readFileSync(path.join(__dirname, 'macchina-view.js'), 'utf8');
  const { summary, root } = renderHeadless(source, data);
  const fail = msg => { console.error('smoke (labels-it): ' + msg); process.exit(1); };
  const has = (text, node) => { if (!(node || root).textContent.includes(text)) fail(`no ${JSON.stringify(text)}`); };
  has('2 servizi, 4 componenti, 4 consumatori, 3 rotte; 6 esecuzioni in 3 tracce; 2 fuori dalla macchina');
  has('▶ rivedi la giornata'); has('◀ indietro'); has('avanti ▶'); has('passo 1 di 4'); has('Tracce'); has('in corso ');
  has('12.000', root.byClass('detail')[0]); // the first step's counter, grouped in Italian
  has('4 esecuzioni, 1 fallite, 1 fuori dalla macchina');
  has('fatta il ');
  if (!root.all(e => e.getAttribute('aria-label') === 'L\'ora della ripresa').length) fail('the scrubber\'s aria-label is not Italian');
  const kinds = k => root.all(e => e.classList.contains('tick') && e.classList.contains('kind-' + k));
  for (const k of ['manual', 'schedule', 'webhook', 'queue', 'other']) if (!kinds(k).length) fail(`no ${k} badge`);
  const queue = data.triggers.find(t => t.id === 'coda.file');
  if (!kinds('queue').every(g => g.byTag('path').some(p => p.getAttribute('d') === queue.icon))) fail('the queue trigger lacks its own icon');
  if (!kinds('other').every(g => g.byTag('circle').some(c => c.classList.contains('solid')))) fail('an unknown kind is not a dot');
  if (summary.offMachine !== 2) fail(`${summary.offMachine} runs off the machine, want 2`);
  // the clock's popover with the clock's name; a counter grouped the Italian way
  root.byClass('tick')[0].dispatch('click');
  has("un battito dell'orologio (Dagr)", root.byClass('pop')[0]);
  console.log('smoke (labels-it): ok, Italian words, the trigger kinds and icons, 2 runs off the machine');
}

module.exports = { renderHeadless, makeDocument, makeWindow };
if (require.main === module) {
  const read = f => JSON.parse(fs.readFileSync(f, 'utf8'));
  if (process.argv[2]) check(read(process.argv[2]), path.basename(process.argv[2]));
  else {
    check(read(path.join(__dirname, 'testdata', 'example.json')), 'example');
    const it = read(path.join(__dirname, 'testdata', 'labels-it.json'));
    check(it, 'labels-it');
    checkItalian(it);
  }
}
