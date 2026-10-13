// A headless smoke check of macchina-view.js: node web/smoke.js [contract.json]. No dependencies: a fake DOM just
// big enough for the view, the contract in web/testdata/example.json unless one is given. It renders, clicks a chip,
// a route and a trace, and steps the trace; it fails (exit 1) on a throw or a count that doesn't match the contract.
// Also usable as a module: require('./smoke.js').renderHeadless(source, data) returns the view's summary and DOM.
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
  addEventListener(ev, fn) { (this.listeners[ev] = this.listeners[ev] || []).push(fn); }
  dispatch(ev, extra) {
    const e = Object.assign({ type: ev, target: this, stopPropagation() {}, preventDefault() {} }, extra || {});
    for (let n = this; n; n = n.parentNode) for (const fn of (n.listeners && n.listeners[ev]) || []) fn(e);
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
  const doc = { listeners: {} };
  doc.createElement = t => new Element(doc, t);
  doc.createElementNS = (ns, t) => new Element(doc, t);
  doc.createTextNode = t => new Text(doc, t);
  doc.addEventListener = (ev, fn) => { (doc.listeners[ev] = doc.listeners[ev] || []).push(fn); };
  doc.execCommand = () => true;
  doc.body = new Element(doc, 'body');
  doc.getElementById = id => doc.body.all(e => e.id === id)[0] || null;
  return doc;
}

// renderHeadless evaluates the view's source in a fresh context with a fake DOM and renders data into a fresh root.
function renderHeadless(source, data) {
  const document = makeDocument();
  const root = document.createElement('main');
  document.body.append(root);
  const window = { document, matchMedia: () => ({ matches: true }), requestAnimationFrame: () => 0, performance: { now: () => 0 },
    navigator: {}, isSecureContext: false, setTimeout: () => 0, clearInterval() {}, setInterval: () => 0 };
  window.window = window;
  const ctx = vm.createContext(Object.assign(window, { console, Date, Math, JSON, Map, Set, Object, Array, Number, String, Infinity }));
  vm.runInContext(source, ctx, { filename: 'macchina-view.js' });
  const summary = ctx.MacchinaView.render(root, data);
  return { summary, root, document };
}

function check(data) {
  const source = fs.readFileSync(path.join(__dirname, 'macchina-view.js'), 'utf8');
  const { summary, root } = renderHeadless(source, data);
  const fail = msg => { console.error('smoke: ' + msg); process.exit(1); };
  const pairs = new Set(data.routes.map(r => r.from + '→' + r.to));
  if (summary.cards !== data.cards.length) fail(`${summary.cards} cards, want ${data.cards.length}`);
  if (summary.chips !== data.chips.length) fail(`${summary.chips} chips, want ${data.chips.length}`);
  if (summary.routes.length !== pairs.size) fail(`${summary.routes.length} routes, want ${pairs.size}`);
  if (root.byClass('badge').length !== pairs.size) fail('a badge per route');
  if (root.byClass('chip').length !== data.chips.length) fail('a chip drawn per chip');
  const key = root.byClass('route-key')[0];
  if (key.byTag('li').length !== pairs.size) fail('a key line per route');
  // a click on a chip explains it with the describe text
  const chip = root.byClass('chip')[0];
  chip.dispatch('click');
  const pop = root.byClass('pop')[0];
  const want = data.describe.chips[data.chips[0].id];
  if (want && !pop.textContent.includes(want)) fail('the chip popover lacks its description');
  root.byClass('badge')[0].dispatch('click');
  if (!pop.textContent.includes('route 1')) fail('the route popover lacks its number');
  // the traces: the first one opened, its steps walked
  const traces = root.byClass('trace');
  if (data.runs.length && !traces.length) fail('no trace listed');
  if (traces.length) {
    traces[0].byTag('button')[0].dispatch('click');
    const detail = root.byClass('detail')[0];
    if (!/→/.test(detail.textContent)) fail('the step panel is empty');
    for (const b of root.byTag('button')) if (b.textContent === 'next ▶') { b.dispatch('click'); b.dispatch('click'); }
  }
  console.log(`smoke: ok, ${summary.cards} cards, ${summary.chips} chips, ${summary.routes.length} routes, ${summary.traces} traces`);
}

module.exports = { renderHeadless, makeDocument };
if (require.main === module) {
  const file = process.argv[2] || path.join(__dirname, 'testdata', 'example.json');
  check(JSON.parse(fs.readFileSync(file, 'utf8')));
}
