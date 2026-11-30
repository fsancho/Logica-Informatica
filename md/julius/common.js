// JuLIus web front-end · helpers shared by the propositional and first-order pages
// (plain JavaScript, no framework). Every text coming from the server is inserted
// with textContent, never as HTML. The texts of the interface come from texts.js (t(key)), loaded before.

"use strict";

/** Create an element: el("li", {class: "x"}, "text", child, …). */
function el(tag, attrs, ...children) {
  const node = document.createElement(tag);
  for (const [key, value] of Object.entries(attrs || {})) {
    if (value === undefined || value === null || value === false) continue;
    if (key === "class") node.className = value;
    else if (key.startsWith("on")) node.addEventListener(key.slice(2), value);
    else node.setAttribute(key, value === true ? "" : value);
  }
  for (const child of children.flat()) {
    if (child === null || child === undefined) continue;
    node.append(child instanceof Node ? child : document.createTextNode(String(child)));
  }
  return node;
}

const panel = id => document.getElementById(id);

/** Replace the contents of a panel (null and undefined children are skipped). */
function fill(target, ...children) {
  target.classList.remove("muted");
  target.replaceChildren(...children.flat().filter(c => c !== null && c !== undefined));
}

function placeholder(target, text) {
  target.classList.add("muted");
  target.replaceChildren(text);
}

/** Words inside a formula area (labels, messages): normal text instead of math italics. */
const prose = text => el("span", { class: "prose" }, text);

function verdict(kind, text) {
  return el("div", { class: "verdict " + kind }, text);
}

/** Show an API error in a panel: limits as warnings, input errors as errors. */
function showError(target, answer) {
  fill(target, verdict(answer.kind === "limit" ? "warn" : "error", answer.error));
}

// Where the server is: empty on the pages of JuLIus; the widgets of other pages (embed/) set window.JULIUS_API
// (e.g. "http://127.0.0.1:8000") before loading this file.
const JULIUS_BASE = (typeof window !== "undefined" && window.JULIUS_API) || "";

/**
 * The key of a request in the saved answers of a page of the course (embed/snapshot.jl writes them with the same
 * key): the path and the fields of the body in alphabetical order (lists joined), without the settings.
 */
function snapshotKey(path, body) {
  if (body === undefined) return path;
  const keys = Object.keys(body).filter(k => k !== "settings").sort();
  return path + "\u0001" + keys.map(k => `${k}=${Array.isArray(body[k]) ? body[k].join("\u0002") : String(body[k])}`).join("\u0001");
}

async function api(path, body) {
  if (window.JULIUS_OFFLINE) {                       // a page of the course without JuLIus: the saved answers
    const saved = (window.JULIUS_SNAPSHOT || {})[snapshotKey(path, body)];
    return saved || { ok: false, kind: "input", error: t("w.offlineEdit") };
  }
  const changed = Settings.changed();                 // the settings the user changed go with every request
  if (body !== undefined && Object.keys(changed).length) body = { ...body, settings: changed };
  if (JULIUS_LANG !== "en") {                          // the language: the guided tools answer in it (web/src/texts.jl)
    if (body !== undefined) body = { ...body, lang: JULIUS_LANG };
    else path += (path.includes("?") ? "&" : "?") + `lang=${JULIUS_LANG}`;
  }
  const options = body === undefined ? {} : {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify(body),
  };
  try {
    const response = await fetch(JULIUS_BASE + path, options);
    return await response.json();
  } catch {
    return { ok: false, kind: "internal", error: t("common.unreachable") };
  }
}

/** A formation tree {label, children} as nested lists. */
function treeNode(t) {
  const item = el("li", {}, el("span", { class: "node" }, t.label));
  if (t.children.length) item.append(el("ul", {}, t.children.map(treeNode)));
  return item;
}

/**
 * "Read as:" and the formulas the input was read as; a long list (parametric input) comes folded,
 * with `note` (e.g. "16 variables") in its title. Returns a list of elements.
 */
function readAsList(formulas, note = "") {
  const list = el("ul", { class: "plain" }, formulas.map(f => el("li", {}, f)));
  if (formulas.length <= 12) return [el("div", { class: "kv" }, el("span", { class: "k" }, t("common.readAs"))), list];
  return [el("details", { class: "fold" },
             el("summary", {}, t("common.readAsN", { n: formulas.length }) + (note ? ` (${note})` : "")), list)];
}

function renderTrees(target, trees) {
  if (!trees) return placeholder(target, t("common.tooManyTrees"));
  const compound = trees.filter(t => t.tree.children.length > 0);     // an atom is its own tree
  if (!compound.length) return placeholder(target, t("common.onlyAtomic"));
  fill(target, panelTools(graphButton(t("graph.formationTrees"), () => formationForest(compound), "trees", { graphFirst: true })), compound.map(t =>
    el("div", { class: "tree-item" },
       el("span", { class: "formula" }, t.formula),
       el("ul", { class: "tree" }, treeNode(t.tree)))));
}

/**
 * Input form: premises (textarea), conclusion, optional parameters (textarea #parameters, for
 * parametric formulas), symbol buttons and examples.
 * `examples` is a list of {name, premises, conclusion, parameters, …}; `onExample(example)`
 * lets a page fill extra fields; `analyze()` runs the analysis.
 * Returns {read, load}.
 */
function setupInput({ examples, analyze, onExample }) {
  const premisesBox = panel("premises");
  const conclusionBox = panel("conclusion");
  const parametersBox = panel("parameters");                          // only on pages that have it
  let lastField = premisesBox;
  for (const box of document.querySelectorAll("textarea, input[type=text]")) {
    box.addEventListener("focus", () => { lastField = box; });
  }
  for (const button of document.querySelectorAll(".symbols button")) {
    button.addEventListener("click", () => {
      const symbol = button.dataset.symbol;
      const field = lastField;
      const start = field.selectionStart ?? field.value.length;
      const end = field.selectionEnd ?? field.value.length;
      field.value = field.value.slice(0, start) + symbol + field.value.slice(end);
      field.focus();
      field.selectionStart = field.selectionEnd = start + symbol.length;
    });
  }
  const load = example => {
    premisesBox.value = example.premises.join("\n");
    conclusionBox.value = example.conclusion || "";
    if (parametersBox) {
      parametersBox.value = example.parameters || "";
      parametersBox.rows = Math.min(8, Math.max(2, parametersBox.value.split("\n").length));
    }
    if (onExample) onExample(example);
  };
  const select = panel("examples");
  examples.forEach((example, i) => select.append(el("option", { value: String(i) }, example.name)));
  select.addEventListener("change", () => {
    const example = examples[Number(select.value)];
    if (!example) return;
    load(example);
    select.value = "";
    analyze();
  });
  panel("input-form").addEventListener("submit", event => {
    event.preventDefault();
    analyze();
  });
  const read = () => ({
    premises: premisesBox.value.split("\n").map(s => s.trim()).filter(s => s.length > 0),
    conclusion: conclusionBox.value.trim(),
    ...(parametersBox ? { parameters: parametersBox.value } : {}),
  });
  return { read, load };
}

/**
 * Optional input from the URL, so that an exercise can be shared as a link:
 *   ?example=2                                 one of the page's examples (counting from 1)
 *   ?premises=p->q;p&conclusion=q              premises separated by ";" (or several premises=… parameters)
 *   &parameters=n=4                            parameters of parametric formulas (statements separated by ";")
 * Returns true if something was loaded.
 */
function inputFromURL(examples, load) {
  const params = new URLSearchParams(window.location.search);
  const example = examples[Number(params.get("example")) - 1];
  if (example) {
    load(example);
    return true;
  }
  const premises = params.getAll("premises").flatMap(p => p.split(";")).map(s => s.trim()).filter(Boolean);
  if (premises.length || params.get("conclusion")) {
    load({ premises, conclusion: params.get("conclusion") || "", parameters: params.get("parameters") || "" });
    return true;
  }
  return false;
}

/**
 * Checkbox that hides the resolvents (list items) that are not part of the refutation. `onChange()` is called after
 * (the step by step of the list follows only what is shown).
 */
function refutationToggle(steps, count, onChange = () => {}) {
  const box = el("input", { type: "checkbox" });
  box.addEventListener("change", () => {
    steps.forEach(li => { li.hidden = box.checked && !li.classList.contains("refutation"); });
    onChange();
  });
  return el("label", { class: "toggle" }, box, t("common.onlyRefutation", { k: count, n: steps.length }));
}

// ─── Graphs: trees drawn as SVG (no libraries) ────────────────────────────
//
// A tree for drawing is {lines: [text…], cls, edge, children: [...]}:
//   lines   the text of the node: one entry per line, a string (a formula, in the LaTeX-like
//           font), {text, prose: true} (words, in the normal font) or {parts: [{text, prose}…]} (mixed)
//   cls     "closed" | "open" | "unknown" | "sat" | "conflict" | "input" | "root" | undefined (colour)
//   edge    optional label of the edge that comes from the parent: a string (a note, normal font)
//           or {text} (a formula, formula font)
//   hidden  (root only) do not draw this node: draw its children as a forest
//   order   optional: the step of the construction at which the node appears (the graph window can show the tree
//           step by step); without it, the nodes are numbered in preorder (branch by branch, left first)
// The page colours are read from the CSS variables when drawing and written into
// the SVG, so a downloaded file looks the same as on screen.

const GRAPH = { maxNodes: 300, font: 13, lineHeight: 18, padX: 8, padY: 6, gapX: 18, gapY: 34, wrap: 48 };

const SVG_NS = "http://www.w3.org/2000/svg";
function svg(tag, attrs, ...children) {
  const node = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs || {})) if (v !== undefined && v !== null) node.setAttribute(k, v);
  for (const c of children.flat()) if (c !== null && c !== undefined) node.append(c instanceof Node ? c : document.createTextNode(String(c)));
  return node;
}

/** Split a long text into lines of at most `width` characters, at ", " or spaces when possible. */
function wrapText(text, width = GRAPH.wrap) {
  const lines = [];
  let rest = String(text);
  while (rest.length > width) {
    let cut = rest.lastIndexOf(", ", width);
    cut = cut > width / 3 ? cut + 1 : rest.lastIndexOf(" ", width);
    if (cut <= width / 3) cut = width;
    lines.push(rest.slice(0, cut).trimEnd());
    rest = rest.slice(cut).trimStart();
  }
  lines.push(rest);
  return lines;
}

function countNodes(t) {
  return 1 + t.children.reduce((s, c) => s + countNodes(c), 0);
}

/** Keep the first `max` nodes (breadth first); every cut subtree becomes a "… n more nodes" leaf. */
function pruneTree(root, max) {
  const total = countNodes(root);
  if (total <= max) return { tree: root, cut: 0 };
  const copy = n => ({ ...n, children: [] });
  const top = copy(root);
  const queue = [[root, top]];
  let kept = 1;
  while (queue.length) {
    const [orig, made] = queue.shift();
    for (const child of orig.children) {
      if (kept < max) {
        const c = copy(child);
        made.children.push(c);
        queue.push([child, c]);
        kept++;
      } else {
        made.children.push({ lines: [{ text: t("graph.moreNodes", { n: countNodes(child) }), prose: true }], cls: "more",
                             edge: child.edge, order: child.order, children: [] });
      }
    }
  }
  return { tree: top, cut: total - max };
}

function graphColors() {
  // the colours of the theme: on the pages of JuLIus, in :root; in other pages (embed/), only inside the widgets
  const css = getComputedStyle(document.querySelector(".jw") || document.documentElement);
  const v = name => css.getPropertyValue(name).trim();
  return {
    bg: v("--card"), text: v("--text"), muted: v("--muted"), border: v("--border"), soft: v("--soft"),
    accent: v("--accent"), ok: v("--ok"), okBg: v("--ok-bg"), bad: v("--bad"), badBg: v("--bad-bg"),
    warn: v("--warn"), warnBg: v("--warn-bg"), logic: v("--logic"), sans: v("--sans"),
  };
}

/** Lines given as words ({text, prose: true}) rather than formulas. */
const proseLines = (text, width) => wrapText(text, width).map(t => ({ text: t, prose: true }));

const FONT_FILES = ["latinmodern-math.otf", "lmroman10-regular.otf", "lmroman10-italic.otf"];

/** Wait until the three faces of the formula font are loaded (needed to measure text). */
function fontsReady() {
  return document.fonts.load(`${GRAPH.font}px "JuLIus Logic"`, "Aa1(∀¬∧→)").catch(() => null);
}

/** The @font-face rules of the formula font with the files embedded (for a standalone SVG). */
async function embeddedFontCSS() {
  const ranges = ["", "unicode-range: U+0020-0040, U+005B-0060, U+007B-007E, U+00A0-00BF, U+2010-2027;",
                  "unicode-range: U+0041-005A, U+0061-007A, U+00C0-00FF;"];
  const rules = await Promise.all(FONT_FILES.map(async (name, i) => {
    const bytes = new Uint8Array(await (await fetch(`${JULIUS_BASE}/static/fonts/${name}`)).arrayBuffer());
    let binary = "";
    for (let k = 0; k < bytes.length; k += 0x8000) binary += String.fromCharCode(...bytes.subarray(k, k + 0x8000));
    return `@font-face { font-family: "JuLIus Logic"; src: url(data:font/otf;base64,${btoa(binary)}) format("opentype"); ${ranges[i]} size-adjust: 115%; }`;   // (as in style.css)
  }));
  return rules.join("\n");
}

/** Lay out a tree and return an <svg> element with it (and its natural size). */
function drawTree(root) {
  const C = graphColors();
  const ctx = document.createElement("canvas").getContext("2d");
  // A line is a list of parts {text, prose}: formulas in the LaTeX-like font, words in the normal one.
  const fontOf = part => part.prose ? C.sans : C.logic;
  const sizeOf = part => part.prose ? GRAPH.font - 1 : GRAPH.font + 1;
  const widthOf = part => { ctx.font = `${sizeOf(part)}px ${fontOf(part)}`; return ctx.measureText(part.text).width; };
  const measure = line => line.parts.reduce((s, p) => s + widthOf(p), 0);
  const normalize = l => typeof l === "string" ? { parts: [{ text: l }] } : l.parts ? l : { parts: [l] };

  // 1. sizes
  (function size(n) {
    n.lines = n.lines.map(normalize);
    n.w = n.hidden ? 0 : Math.max(...n.lines.map(measure), 10) + 2 * GRAPH.padX;
    n.h = n.hidden ? 0 : n.lines.length * GRAPH.lineHeight + 2 * GRAPH.padY;
    n.children.forEach(size);
    const childrenWidth = n.children.reduce((s, c) => s + c.span, 0) + GRAPH.gapX * Math.max(0, n.children.length - 1);
    n.span = Math.max(n.w, childrenWidth);
    if (n.edge) {                                   // the edge label sits above the node: reserve its width
      const label = typeof n.edge === "string" ? { text: n.edge, prose: true } : { text: n.edge.text };
      n.span = Math.max(n.span, widthOf(label) + 10);
    }
  })(root);

  // 2. heights of each level (all the nodes of a level share the same top)
  const levelHeight = [];
  (function levels(n, d) {
    levelHeight[d] = Math.max(levelHeight[d] || 0, n.h);
    n.children.forEach(c => levels(c, d + 1));
  })(root, 0);
  const top = [0];
  for (let d = 1; d < levelHeight.length; d++) top[d] = top[d - 1] + levelHeight[d - 1] + (d === 1 && root.hidden ? 0 : GRAPH.gapY);

  // 3. positions: each node is centred over the span of its children
  (function place(n, left, d) {
    n.y = top[d];
    const childrenWidth = n.children.reduce((s, c) => s + c.span, 0) + GRAPH.gapX * Math.max(0, n.children.length - 1);
    let x = left + (n.span - childrenWidth) / 2;
    for (const c of n.children) { place(c, x, d + 1); x += c.span + GRAPH.gapX; }
    n.x = left + n.span / 2;
  })(root, 0, 0);

  // 4. the step of each node (preorder if the tree does not give them)
  let numbered = false;
  (function any(n) { if (!n.hidden && n.order !== undefined) numbered = true; n.children.forEach(any); })(root);
  if (!numbered) {
    let k = 0;
    (function pre(n) { if (!n.hidden) n.order = k++; n.children.forEach(pre); })(root);
  }
  const steps = new Set();

  // 5. drawing (each node, edge and edge label carries data-order: the step at which it appears)
  const fills = { closed: [C.badBg, C.bad], conflict: [C.badBg, C.bad], open: [C.okBg, C.ok], sat: [C.okBg, C.ok],
                  unknown: [C.warnBg, C.warn], more: [C.soft, C.muted], input: [C.soft, C.border], root: [C.bg, C.accent],
                  proof: [C.badBg, C.bad] };
  const edges = svg("g", {}), labels = svg("g", {}), nodes = svg("g", {});
  (function draw(n) {
    for (const c of n.children) {
      if (!n.hidden) {
        const both = Math.max(n.order, c.order);      // an edge appears when both of its ends are there
        const y1 = n.y + n.h, y2 = c.y, ym = (y1 + y2) / 2;
        edges.append(svg("path", { d: `M${n.x},${y1} C${n.x},${ym} ${c.x},${ym} ${c.x},${y2}`, fill: "none", stroke: C.muted,
                                   "stroke-width": 1.2, "stroke-opacity": 0.7, "data-order": both }));
        if (c.edge) {                 // a string is a note (normal font); {text} is a formula (formula font)
          // centred just above the child box, with a halo of the background colour over the line
          const formula = typeof c.edge !== "string";
          labels.append(svg("text", { x: c.x, y: y2 - 5, "text-anchor": "middle",
                                      "font-size": formula ? GRAPH.font : GRAPH.font - 2,
                                      "font-family": formula ? C.logic : C.sans, fill: C.accent,
                                      stroke: C.bg, "stroke-width": 4, "stroke-linejoin": "round", "paint-order": "stroke",
                                      "data-order": both },
                            formula ? c.edge.text : c.edge));
        }
      }
      draw(c);
    }
    if (n.hidden) return;
    const [fill, stroke] = fills[n.cls] || [C.bg, C.border];
    const group = svg("g", { "data-order": n.order });
    steps.add(n.order);
    nodes.append(group);
    group.append(svg("rect", { x: n.x - n.w / 2, y: n.y, width: n.w, height: n.h, rx: 5, fill, stroke, "stroke-width": 1.2 }));
    n.lines.forEach((line, i) => {
      const last = i === n.lines.length - 1;
      const lineColor = (n.cls === "closed" || n.cls === "conflict") && last ? C.bad :
                        (n.cls === "open" || n.cls === "sat") && last ? C.ok : null;
      group.append(svg("text", { x: n.x - n.w / 2 + GRAPH.padX, y: n.y + GRAPH.padY + (i + 0.78) * GRAPH.lineHeight,
                                 "xml:space": "preserve" },
        line.parts.map(p => svg("tspan", { "font-size": sizeOf(p), "font-family": fontOf(p),
                                           fill: lineColor || (p.prose ? C.muted : C.text) }, p.text))));
    });
  })(root);

  const margin = 12;
  const width = root.span + 2 * margin;
  const height = top[top.length - 1] + levelHeight[levelHeight.length - 1] + 2 * margin;
  const element = svg("svg", { xmlns: SVG_NS, viewBox: `${-margin} ${-margin} ${width} ${height}`, width, height,
                               style: "font-variant-ligatures: none" },
    svg("rect", { x: -margin, y: -margin, width, height, fill: C.bg }), edges, nodes, labels);
  return { element, width, height, steps: [...steps].sort((a, b) => a - b), accent: C.accent };
}

/**
 * Inside a widget (the pages of the course, the panels of the Analyzer) the graph takes the place of the result in the
 * same box, as small as it can be: its natural size, or the width of the box (a very wide graph keeps a readable size
 * and scrolls). On top, the step by step and ⤢ (the graph window, with zoom and download). The button of the panel
 * switches between the graph and the list.
 */
async function toggleInlineGraph(button, title, build, { onlyIfFits = false } = {}) {
  const tools = button.closest(".panel-tools");
  const box = tools.parentElement;                      // the result of the tool
  const shown = box.querySelector(":scope > .graph-inline");
  if (shown && onlyIfFits) return;                      // (shown first: already there)
  if (shown) {                                          // back to the list
    if (shown.stepper) shown.stepper.stop();
    shown.controls.remove();
    shown.remove();
    for (const c of box.children) c.classList.remove("graph-hidden");
    button.textContent = t("graph.button");
    button.title = t("graph.buttonTitle");
    return;
  }
  await fontsReady();
  const tree = build();
  const { tree: pruned, cut } = pruneTree(tree, GRAPH.maxNodes);
  const drawing = drawTree(pruned);
  // Shown first (graphFirst), only a graph that is readable in the box: not cut, at least 60 % of its size without
  // scrolling sideways and at most 1000 px high at the size it gets (in a hidden tab the box has no width yet: a box of
  // 900 px is assumed). Else, the list stays.
  if (onlyIfFits) {
    const boxWidth = box.clientWidth || 900;
    const fitted = Math.max(Math.min(1, (boxWidth - 4) / drawing.width), 0.6);
    if (cut || drawing.width * 0.6 > boxWidth || drawing.height * fitted > 1000) return;
  }
  const stepper = graphStepper(drawing);
  const area = el("div", { class: "graph-inline-area" }, drawing.element);
  const controls = el("span", { class: "graph-inline-bar" },          // in the row of the button of the panel
    stepper ? stepper.controls : null,
    cut ? el("span", { class: "hint" }, t("graph.cut", { max: GRAPH.maxNodes, cut })) : null,
    el("button", { type: "button", title: t("graph.windowTitle"), onclick: () => showGraph(title, build()) }, "⤢"));
  const wrap = el("div", { class: "graph-inline", tabindex: "0" }, area);
  wrap.stepper = stepper;
  wrap.controls = controls;
  tools.prepend(controls);
  if (stepper) wrap.addEventListener("keydown", stepper.keys);
  // (a class: some set their display). The verdict and the models stay above the graph: the graph replaces only the list
  for (const c of box.children) if (c !== tools && !c.matches(".verdict, .keep-with-graph")) c.classList.add("graph-hidden");
  box.append(wrap);
  const resize = () => {
    const available = area.clientWidth - 4;             // as small as it can be (and readable)
    const scale = Math.min(1, available / drawing.width);
    const size = Math.max(scale, Math.min(1, 0.6));      // never below 60 %: then it scrolls
    drawing.element.setAttribute("width", drawing.width * size);
    drawing.element.setAttribute("height", drawing.height * size);
  };
  if (area.clientWidth > 0) {
    resize();
  } else if (window.ResizeObserver) {                    // in a hidden tab (shown first): sized when it is shown
    const watcher = new ResizeObserver(() => { if (area.clientWidth > 0) { watcher.disconnect(); resize(); } });
    watcher.observe(area);
  }
  button.textContent = t("graph.list");
  button.title = t("graph.listTitle");
}

/** Open the graph viewer (overlay with zoom, fit and SVG download) with a tree. */
async function showGraph(title, tree) {
  await fontsReady();
  const { tree: shown, cut } = pruneTree(tree, GRAPH.maxNodes);
  graphWindow(title, drawTree(shown), cut ? t("graph.cut", { max: GRAPH.maxNodes, cut }) : null,
              shown.x + 12);                                  // start with the root in view
}

/**
 * Step by step in a drawing of drawTree: its elements carry data-order (the step at which they appear). Returns the
 * controls (⏮ ◀ step k of n ▶ ⏭ and ▶ play) or null when there is only one step. The drawing starts complete; the
 * nodes of the current step are outlined. `keys(e)` handles ← and → (the window passes its key presses).
 */
/**
 * The step by step of a list that shows a construction (the nodes of a tableau, the clauses of a resolution), with the
 * controls of the graphs: each item is a step, in the order given (the same as in the graph). It starts with everything
 * shown; going back hides the items after the current one (class step-hidden) and outlines the current one
 * (step-current, on `mark(item)`). Items with `hidden` (only the refutation) are skipped. Returns {controls, refresh}
 * (refresh: after hiding or showing items), or null if there are fewer than two steps.
 */
function listStepper(items, { mark = item => item } = {}) {
  if (items.length < 2) return null;
  let visible = items, k = items.length - 1, timer = null;
  const counter = el("span", { class: "count" });
  function show(i) {
    k = Math.max(0, Math.min(i, visible.length - 1));
    const limit = items.indexOf(visible[k]), all = k === visible.length - 1;
    items.forEach((item, j) => {
      item.classList.toggle("step-hidden", j > limit);
      mark(item).classList.toggle("step-current", !all && j === limit);
    });
    const fold = visible[k].closest("details:not([open])");     // (a folded part of a tableau: open it)
    if (fold && !all) fold.open = true;
    counter.textContent = t("graph.step", { k: k + 1, n: visible.length });
  }
  function refresh() {
    visible = items.filter(item => !item.hidden);
    if (!visible.length) visible = items;
    show(visible.length - 1);
  }
  const stop = () => { clearInterval(timer); timer = null; play.textContent = "⏯"; play.title = t("graph.play"); };
  const play = el("button", { type: "button", class: "graph-play", title: t("graph.play"), onclick: () => {
    if (timer) return stop();
    if (k === visible.length - 1) show(0);
    play.textContent = "⏸"; play.title = t("graph.pause");
    timer = setInterval(() => { if (k >= visible.length - 1) stop(); else show(k + 1); }, 700);
  } }, "⏯");
  const button = (label, title, action) => el("button", { type: "button", title, onclick: () => { stop(); action(); } }, label);
  const controls = el("div", { class: "graph-steps list-steps" },
    button("⏮", t("pl.firstStep"), () => show(0)), button("◀", t("pl.prevStep"), () => show(k - 1)), counter,
    button("▶", t("pl.nextStep"), () => show(k + 1)), button("⏭", t("graph.allSteps"), () => show(visible.length - 1)), play);
  refresh();
  return { controls, refresh };
}

/**
 * The clauses and the resolvents, with the step by step (one clause per step, by number, as the graph) and the
 * checkbox "only the refutation" (the step by step then goes only through what is shown).
 */
function derivationSteps(initial, steps, refuting) {
  const stepper = listStepper([...initial, ...steps]);
  return [stepper ? stepper.controls : null, el("ol", { class: "derivation" }, initial),
          steps.length && refuting ? refutationToggle(steps, refuting, () => stepper && stepper.refresh()) : null,
          steps.length ? el("ol", { class: "derivation" }, steps) : null];
}

function graphStepper(drawing) {
  const steps = drawing.steps || [];
  if (steps.length < 2) return null;
  const parts = [...drawing.element.querySelectorAll("[data-order]")];
  const rect = g => (g.tagName.toLowerCase() === "g" ? g.querySelector("rect") : null);
  parts.forEach(p => { const r = rect(p); if (r) { r.dataset.stroke = r.getAttribute("stroke"); } });
  let k = steps.length - 1, timer = null;
  const counter = el("span", { class: "count" });
  function show(i) {
    k = Math.max(0, Math.min(i, steps.length - 1));
    const limit = steps[k], all = k === steps.length - 1;
    for (const p of parts) {
      const o = Number(p.getAttribute("data-order"));
      p.style.visibility = o > limit ? "hidden" : "";
      const r = rect(p);
      if (r) {                                     // the nodes of this step, outlined (not when everything is shown)
        const now = !all && o === limit;
        r.setAttribute("stroke", now ? drawing.accent : r.dataset.stroke);
        r.setAttribute("stroke-width", now ? 3 : 1.2);
      }
    }
    counter.textContent = t("graph.step", { k: k + 1, n: steps.length });
  }
  const stop = () => { clearInterval(timer); timer = null; play.textContent = "⏯"; play.title = t("graph.play"); };
  const play = el("button", { type: "button", class: "graph-play", title: t("graph.play"), onclick: () => {
    if (timer) return stop();
    if (k === steps.length - 1) show(0);
    play.textContent = "⏸"; play.title = t("graph.pause");
    timer = setInterval(() => { if (k >= steps.length - 1) stop(); else show(k + 1); }, 700);
  } }, "⏯");
  const button = (label, title, action) => el("button", { type: "button", title, onclick: () => { stop(); action(); } }, label);
  show(k);
  const controls = el("span", { class: "graph-steps" },
    button("⏮", t("pl.firstStep"), () => show(0)), button("◀", t("pl.prevStep"), () => show(k - 1)), counter,
    button("▶", t("pl.nextStep"), () => show(k + 1)), button("⏭", t("graph.allSteps"), () => show(steps.length - 1)), play);
  const keys = e => {
    if (e.key === "ArrowLeft") { stop(); show(k - 1); e.preventDefault(); }
    else if (e.key === "ArrowRight") { stop(); show(k + 1); e.preventDefault(); }
  };
  return { controls, keys, stop };
}

/**
 * The graph viewer with any drawing `{element, width, height}` (an <svg>): zoom, fit, 1:1 and SVG
 * download, and step by step when the drawing has steps (drawTree). `note` goes in the toolbar; `startX` is the x
 * (in the drawing) to show first.
 */
function graphWindow(title, drawing, note = null, startX = 0) {
  const { element, width, height } = drawing;
  const stepper = graphStepper(drawing);
  let zoom = 1;
  const area = el("div", { class: "graph-area" }, element);
  const apply = () => { element.setAttribute("width", width * zoom); element.setAttribute("height", height * zoom);
                        zoomLabel.textContent = `${Math.round(zoom * 100)}%`; };
  const zoomLabel = el("span", { class: "count" });
  const setZoom = z => { zoom = Math.min(4, Math.max(0.1, z)); apply(); };
  const fit = () => setZoom(Math.min(1, (area.clientWidth - 8) / width, (area.clientHeight - 8) / height));
  const close = () => { if (stepper) stepper.stop(); overlay.remove(); document.removeEventListener("keydown", onKey); };
  const onKey = e => { if (e.key === "Escape") close(); else if (stepper) stepper.keys(e); };
  const download = async () => {
    const copy = element.cloneNode(true);             // always the complete drawing
    copy.querySelectorAll("[data-order]").forEach(p => {
      p.style.visibility = "";
      const r = p.tagName.toLowerCase() === "g" ? p.querySelector("rect") : null;
      if (r && r.dataset.stroke) { r.setAttribute("stroke", r.dataset.stroke); r.setAttribute("stroke-width", 1.2); }
    });
    copy.setAttribute("width", width);
    copy.setAttribute("height", height);
    try {                                     // embed the formula font, so the file looks the same anywhere
      copy.prepend(svg("defs", {}, svg("style", {}, await embeddedFontCSS())));
    } catch { /* without the font the file still works, with a fallback font */ }
    const text = new XMLSerializer().serializeToString(copy);
    const link = el("a", { href: URL.createObjectURL(new Blob([text], { type: "image/svg+xml" })),
                           download: title.replace(/[^\w-]+/g, "_").toLowerCase() + ".svg" });
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  };
  const button = (label, t, action) => el("button", { type: "button", title: t, onclick: action }, label);
  const overlay = el("div", { class: "graph-overlay", role: "dialog", "aria-modal": "true", "aria-label": title },
    el("div", { class: "graph-window" },
      el("div", { class: "graph-toolbar" },
        el("strong", {}, title),
        note ? el("span", { class: "hint" }, note) : null,
        el("span", { class: "spacer" }),
        stepper ? stepper.controls : null,
        button("−", t("graph.zoomOut"), () => setZoom(zoom / 1.25)), zoomLabel,
        button("+", t("graph.zoomIn"), () => setZoom(zoom * 1.25)),
        button(t("graph.fit"), t("graph.fitTitle"), fit), button("1:1", t("graph.actualTitle"), () => setZoom(1)),
        button(t("graph.download"), t("graph.downloadTitle"), download),
        button("✕", t("graph.close"), close)),
      area));
  overlay.addEventListener("click", e => { if (e.target === overlay) close(); });
  area.addEventListener("wheel", e => { if (e.ctrlKey) { e.preventDefault(); setZoom(zoom * (e.deltaY < 0 ? 1.1 : 1 / 1.1)); } },
                        { passive: false });
  document.addEventListener("keydown", onKey);
  // in other pages (embed/) the window goes inside the widgets' box, so that it has its styles before fit()
  (document.querySelector(".jw-overlay-host") || document.body).append(overlay);
  fit();
  if (zoom < 0.5) setZoom(0.5);          // a large graph opens readable (scroll to see the rest; "Fit" shows it all)
  area.scrollLeft = Math.max(0, startX * zoom - area.clientWidth / 2);
}

/** Row of small buttons at the top right of a panel. */
function panelTools(...buttons) {
  return el("div", { class: "panel-tools" }, buttons);
}

/**
 * Small "Graph" button for a panel; `build()` returns the tree to draw.
 * With `?graph=<panelId>` in the URL the graph opens by itself (a link can show it directly).
 * With `graphFirst` (tableaux and refutations, decided with Fernando on 27-11-2026), inside a widget the graph is shown
 * instead of the list from the start, if it is readable in the box (see toggleInlineGraph: a large graph keeps the
 * list, and its button); if the reader goes back to the list, that widget keeps the list for this tool
 * (e.g. when the strategy of resolution changes and the panel is drawn again).
 */
const GRAPH_CHOICE = new WeakMap();            // widget → {title: "list" | "graph"}: what the reader chose
function graphButton(title, build, panelId, { graphFirst = false } = {}) {
  const button = el("button", { type: "button", class: "graph-button", title: t("graph.buttonTitle"),
                                onclick: async () => {
                                  const widget = button.closest(".jw-widget");
                                  if (!widget) return showGraph(title, build());
                                  await toggleInlineGraph(button, title, build);
                                  const shown = !!button.closest(".panel-tools").parentElement.querySelector(":scope > .graph-inline");
                                  const choice = GRAPH_CHOICE.get(widget) || {};
                                  choice[title] = shown ? "graph" : "list";
                                  GRAPH_CHOICE.set(widget, choice);
                                } },
                    t("graph.button"));
  if (panelId && new URLSearchParams(window.location.search).get("graph") === panelId) {
    setTimeout(() => button.click(), 0);
  } else if (graphFirst) {
    setTimeout(() => {                            // (once the panel is in the page)
      const widget = button.closest(".jw-widget");
      if (widget && button.isConnected && (GRAPH_CHOICE.get(widget) || {})[title] !== "list") {
        toggleInlineGraph(button, title, build, { onlyIfFits: true });
      }
    }, 0);
  }
  return button;
}

/**
 * Formation trees ({label, children}, as sent by the server) as a forest to draw. Step by step they appear by levels,
 * from the root: the decomposition of the formula, its main connective first (decided with Fernando).
 */
function formationForest(trees) {
  const convert = t => ({ lines: [t.label], children: t.children.map(convert) });
  const forest = { hidden: true, lines: [], children: trees.map(t => ({ ...convert(t.tree), cls: "root" })) };
  let queue = [...forest.children], k = 0;
  while (queue.length) {
    const next = [];
    for (const n of queue) { n.order = k; next.push(...n.children); }
    k++;
    queue = next;
  }
  return forest;
}

/** A refutation as a proof tree: ☐ at the top, each resolvent above its parents (shared clauses are repeated). */
function refutationTree(initial, steps, refutation, edgeOf) {
  const clause = new Map(initial.map(c => [c.id, c.clause]));
  const byId = new Map(steps.map(s => [s.id, s]));
  steps.forEach(s => clause.set(s.id, s.resolvent));
  const inRefutation = new Set(refutation);
  const build = (id, edge) => {
    const s = inRefutation.has(id) ? byId.get(id) : undefined;
    const node = { lines: wrapText(`C${id} = ${clause.get(id)}`, 34), edge, cls: s ? undefined : "input", children: [],
                   order: id };                    // step by step: in the order the clauses were obtained
    if (s) node.children = [s.left, s.right].filter(x => x !== null && x !== undefined).map(p => build(p, undefined));
    if (s && edgeOf) node.lines.push(...proseLines(edgeOf(s), 40));
    return node;
  };
  const last = refutation[refutation.length - 1];
  const root = build(last);
  root.cls = "proof";
  return root;
}

// ─── Theme: automatic (system), light or dark ─────────────────────────────

const THEMES = [
  { id: "auto", label: t("theme.auto"), title: t("theme.autoTitle") },
  { id: "light", label: t("theme.light"), title: t("theme.lightTitle") },
  { id: "dark", label: t("theme.dark"), title: t("theme.darkTitle") },
];

function savedTheme() {
  try { return localStorage.getItem("julius-theme") || "auto"; } catch { return "auto"; }
}

function applyTheme(id) {
  if (id === "auto") document.documentElement.removeAttribute("data-theme");
  else document.documentElement.setAttribute("data-theme", id);
  try { localStorage.setItem("julius-theme", id); } catch { /* private mode: the choice is not remembered */ }
}

/** The theme button of the top bar: cycles automatic → light → dark. */
function setupThemeButton() {
  const button = panel("theme");
  if (!button) return;
  const show = id => {
    const t = THEMES.find(x => x.id === id) || THEMES[0];
    button.textContent = t.label;
    button.title = t.title;
  };
  let current = savedTheme();
  show(current);
  button.addEventListener("click", () => {
    current = THEMES[(THEMES.findIndex(t => t.id === current) + 1) % THEMES.length].id;
    applyTheme(current);
    show(current);
  });
}

// ─── Settings: limits and options of the algorithms ───────────────────────
//
// The server describes them (GET /api/settings: default, range, choices) and checks every value it
// gets. Here only the values that differ from the default are kept, in localStorage
// ("julius-settings"), and sent with every request. A link can carry settings for that visit only
// (they are not saved): ?…&settings=pl_max_time:20,fol_equality:unrestricted

const Settings = (() => {
  const KEY = "julius-settings";
  let spec = [];                                     // from the server
  let saved = {};
  let fromURL = {};
  try { saved = JSON.parse(localStorage.getItem(KEY) || "{}") || {}; } catch { saved = {}; }
  for (const item of (new URLSearchParams(window.location.search).get("settings") || "").split(",")) {
    const i = item.indexOf(":");
    if (i > 0) fromURL[item.slice(0, i).trim()] = item.slice(i + 1).trim();
  }

  const find = key => spec.find(s => s.key === key);
  const store = () => { try { localStorage.setItem(KEY, JSON.stringify(saved)); } catch { /* not remembered */ } };

  /** A value as the setting wants it (a number within its range, or one of its choices), or undefined. */
  function normalize(s, v) {
    if (s.choices.length) return s.choices.includes(String(v)) ? String(v) : undefined;
    let x = Number(v);
    if (!Number.isFinite(x)) return undefined;
    x = Math.min(s.max, Math.max(s.min, x));
    return s.integer ? Math.round(x) : x;
  }

  /** The values that differ from the defaults (before the server answers: all the saved ones). */
  function changed() {
    const all = { ...saved, ...fromURL };
    if (!spec.length) return all;
    const out = {};
    for (const [k, v] of Object.entries(all)) {
      const s = find(k);
      const x = s && normalize(s, v);
      if (x !== undefined && x !== s.default) out[k] = x;
    }
    return out;
  }
  const value = s => changed()[s.key] ?? s.default;

  function set(key, v) {
    const s = find(key);
    delete fromURL[key];
    const x = normalize(s, v);
    if (x === undefined || x === s.default) delete saved[key];
    else saved[key] = x;
    store();
    updateButton();
  }
  function reset(keys) {
    for (const k of keys) { delete saved[k]; delete fromURL[k]; }
    store();
    updateButton();
  }

  let button = null;
  function updateButton() {
    if (!button) return;
    const n = Object.keys(changed()).length;
    button.textContent = n ? t("settings.buttonChanged", { n }) : t("settings.button");
    button.classList.toggle("changed", n > 0);
    button.title = n ? t("settings.buttonTitleChanged") : t("settings.buttonTitle");
  }

  const PAGE_GROUPS = { pl: ["pl", "common"], fol: ["fol", "common"], notebook: ["notebook"] };
  const GROUP_NAMES = { limits: t("settings.limits"), options: t("settings.options") };

  function open() {
    const page = document.body.dataset.page;
    const mine = spec.filter(s => (PAGE_GROUPS[page] || []).includes(s.page));
    const none = mine.length ? null : el("p", {}, t("settings.none"));
    const linkText = el("code", { class: "settings-link" });
    const linkLine = el("p", { class: "hint" }, t("settings.link"), linkText);
    const showLink = () => {
      const c = Object.entries(changed()).map(([k, v]) => `${k}:${v}`);
      linkText.textContent = `&settings=${c.join(",")}`;
      linkLine.hidden = !c.length;
    };
    const rows = new Map();
    function row(s) {
      const input = s.choices.length
        ? el("select", {}, s.choices.map(c => el("option", { value: c }, c)))
        : el("input", { type: "number", min: String(s.min), max: String(s.max), step: s.integer ? "1" : "0.5" });
      const undo = el("button", { type: "button", class: "small", title: t("settings.undo", { d: s.default }) }, "↺");
      const show = () => {
        input.value = String(value(s));
        const isDefault = !(s.key in changed());
        undo.disabled = isDefault;
        line.classList.toggle("changed", !isDefault);
        showLink();
      };
      input.addEventListener("change", () => { set(s.key, input.value); show(); });
      undo.addEventListener("click", () => { reset([s.key]); show(); });
      const range = s.choices.length ? "" : ` · ${s.min}–${s.max}`;
      const line = el("div", { class: "setting" },
        el("label", {}, s.label, el("span", { class: "hint" }, t("settings.default", { d: s.default, range })),
           s.help ? el("span", { class: "hint help" }, s.help) : null),
        el("div", { class: "control" }, input, undo));
      rows.set(s.key, show);
      return line;
    }
    const sections = ["limits", "options"].map(g => {
      const items = mine.filter(s => s.group === g);
      return items.length ? el("section", {}, el("h3", {}, GROUP_NAMES[g]), items.map(row)) : null;
    });
    const close = () => { overlay.remove(); document.removeEventListener("keydown", onKey); };
    const onKey = e => { if (e.key === "Escape") close(); };
    const resetAll = el("button", { type: "button", title: t("settings.resetAllTitle") }, t("settings.resetAll"));
    resetAll.addEventListener("click", () => { reset(Object.keys({ ...saved, ...fromURL })); rows.forEach(show => show()); });
    const overlay = el("div", { class: "graph-overlay", role: "dialog", "aria-modal": "true", "aria-label": t("settings.title") },
      el("div", { class: "graph-window settings-window" },
        el("div", { class: "graph-toolbar" }, el("strong", {}, t("settings.title")), el("span", { class: "spacer" }),
           el("button", { type: "button", title: t("graph.close"), onclick: close }, "✕")),
        el("div", { class: "settings-body" },
          el("p", { class: "hint" }, t("settings.intro", {
             when: t(page === "notebook" ? "settings.nextRun" : "settings.nextAnalysis"),
             max: Math.max(...spec.filter(s => s.key.endsWith("time")).map(s => s.max)) })),
          none, sections, linkLine,
          el("div", { class: "actions" }, resetAll, el("button", { type: "button", class: "primary", onclick: close }, t("settings.close"))))));
    overlay.addEventListener("click", e => { if (e.target === overlay) close(); });
    document.addEventListener("keydown", onKey);
    document.body.append(overlay);
    rows.forEach(show => show());
  }

  async function setup() {
    const right = document.querySelector(".topbar .right");
    if (!right || button) return;
    button = el("button", { type: "button", class: "theme-button settings-button" }, t("settings.button"));
    button.addEventListener("click", () => { if (spec.length) open(); });
    right.insertBefore(button, panel("theme"));
    const a = await api("/api/settings");
    if (a.ok) spec = a.settings;
    updateButton();
    if (spec.length && window.location.hash === "#settings") open();          // a link can open this window
  }

  return { changed, setup };
})();

async function checkServer() {
  setupThemeButton();                 // both pages call checkServer() at start
  Settings.setup();
  const info = await api("/api/health");
  panel("status").textContent =
    info.ok ? `${info.app} ${info.version} · Julia ${info.julia}` : t("common.serverDown");
}

// ─── Embedded in a page of the course (an iframe: ?embed=1) ───────────────
//
// The guided tools can be shown inside the pages of the course (embed/julius-embed.js, blocks with `guided:`): without
// the top bar and the tabs, in one column, with the theme the page asks for (&theme=light), and telling the page
// their height, so that the frame grows with them (no scroll bars inside).
(function embedded() {
  const params = new URLSearchParams(window.location.search);
  if (!params.has("embed") || window.parent === window) return;
  document.documentElement.classList.add("embedded");
  const theme = params.get("theme");
  if (theme === "light" || theme === "dark") document.documentElement.setAttribute("data-theme", theme);
  const send = () => {                                 // the height of the content (not of the frame: it would only grow)
    const style = getComputedStyle(document.body);
    const height = document.body.offsetHeight + parseFloat(style.marginTop) + parseFloat(style.marginBottom);
    window.parent.postMessage({ julius: "height", height: Math.ceil(height) }, "*");
  };
  if (typeof ResizeObserver !== "undefined") new ResizeObserver(send).observe(document.body);
  window.addEventListener("load", send);
  send();
})();
