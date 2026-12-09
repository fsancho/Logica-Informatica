// JuLIus web front-end · widgets: the tools of both logics in a box with a selector (uses texts.js, common.js,
// pl.js and fol.js).
//
// Two pieces:
//   Widgets.toolPanel({...})   a selector of tools (tabs, or a drop-down list when the tabs do not fit) and the
//                              result of the chosen tool, for the data that a function gives. The Analyzer pages
//                              use several panels over one common input.
//   Widgets.inputWidget(spec)  a complete widget: its own input (formula or premises and conclusion, parameters,
//                              L-structure) and a tool panel. The pages of the course use it (embed/julius-embed.js);
//                              Widgets.unifyWidget(spec) is the one of unification.
// A spec is what a block of the course says (Widgets.readBlock): formula, premises, conclusion, parameters, structure,
// strategy, depth, logic ("PL" | "FOL") and tools. Texts: t(key) (texts.js).

"use strict";

const Widgets = (() => {

// the tools of each logic, in their usual order
const LOGIC_TOOLS = {
  PL: ["tree", "table", "models", "consequence", "normalforms", "dpll", "cdcl", "tableau", "resolution"],
  FOL: ["tree", "satisfiability", "consequence", "structure", "normalforms", "tableau", "resolution", "herbrand"],
};

/** Formulas (or statements) separated by ";" or by lines. */
const split = text => String(text || "").split(/[;\n]/).map(s => s.trim()).filter(Boolean);

/** The spec of a block of the course: lines "key: value"; `premise:` can be repeated. */
function readBlock(text) {
  const spec = { premises: [], notes: {} };
  for (const line of text.split("\n")) {
    const m = line.match(/^\s*([a-z]+(?:\.[a-z]+)?)\s*:\s*(.*?)\s*$/i);
    if (!m) continue;
    const key = m[1].toLowerCase();
    if (key === "premise" || key === "premises") spec.premises.push(...split(m[2]));
    else if (key.startsWith("note.")) spec.notes[key.slice(5)] = m[2];      // a note for one tool
    else spec[key] = m[2];
  }
  spec.logic = /^(fol|lpo|first)/i.test(spec.logic || window.JULIUS_LOGIC || "") ? "FOL" : "PL";
  const consequence = spec.conclusion !== undefined;
  const defaults = spec.logic === "PL" ? (consequence ? "consequence, table" : "tree, table, models")
    : (spec.structure !== undefined ? "structure, " : "") + (consequence ? "consequence, tableau, resolution" : "tree, satisfiability, tableau");
  spec.tools = (spec.tools || defaults).split(/[\s,]+/).filter(tool => LOGIC_TOOLS[spec.logic].includes(tool));
  if (!spec.tools.length) spec.tools = [LOGIC_TOOLS[spec.logic][0]];
  return spec;
}

// ── A tool panel ──────────────────────────────────────────────────────────────

/**
 * A selector of tools and the result of the chosen one.
 *   logic      "PL" | "FOL"
 *   tools      the tools offered (keys of LOGIC_TOOLS), in order; `initial` is the first one shown
 *   getData()  the input: {premises, conclusion, parameters?} (or null: nothing to analyse yet)
 *   spec       options of the tools (strategy, depth, getStructure()), which they may change
 *   selector   "auto" (tabs if they fit in one line, a drop-down list if not), "tabs" or "select"
 *   onShow(tool, data)  called each time a tool is shown (e.g. to update a link)
 *   notes      {tool: text}: a note shown above the result of that tool (pages of the course)
 *   isOriginal()  whether the input is still the one of the example (if not, the notes are faded, with a warning)
 * Returns {element, show(tool), refresh(), clear(text), current()}.
 */
function toolPanel({ logic, tools, initial, getData, spec = {}, selector = "auto", onShow = () => {},
                     notes = {}, isOriginal = () => true }) {
  let current = tools.includes(initial) ? initial : tools[0];
  const tabs = tools.map(tool => el("button", { type: "button", class: "jw-tab", onclick: () => show(tool) }, t(`w.tool.${tool}`)));
  const select = el("select", { class: "jw-select", "aria-label": t("w.toolLabel") },
                    tools.map(tool => el("option", { value: tool }, t(`w.tool.${tool}`))));
  select.addEventListener("change", () => show(select.value));
  const tabRow = el("div", { class: "jw-tabs" }, tabs);
  const body = el("div", { class: "jw-body panel-body" });
  const element = el("div", { class: "jw-panel" }, el("div", { class: "jw-selector" }, tabRow, select), body);

  function chooseSelector() {                     // tabs, or the list when they do not fit in one line
    const useSelect = selector === "select" || (selector === "auto" && tabRow.scrollWidth > tabRow.clientWidth + 1);
    element.classList.toggle("select-mode", useSelect);
  }
  if (selector === "auto" && typeof ResizeObserver !== "undefined") new ResizeObserver(chooseSelector).observe(element);
  else chooseSelector();

  function show(tool) {
    current = tool;
    tabs.forEach((b, i) => b.classList.toggle("active", tools[i] === tool));
    select.value = tool;
    const data = getData();
    const box = el("div");                      // a new box each time: an answer that arrives late (after
    const note = notes[tool]                    // another tool was chosen) goes to a box no longer shown
      ? el("div", { class: "jw-note" + (isOriginal() ? "" : " stale") }, notes[tool],
           isOriginal() ? null : el("span", { class: "jw-note-stale" }, " " + t("w.noteStale")))
      : null;
    body.replaceChildren(...(note ? [note] : []), box);
    if (!data) return placeholder(box, t("pl.writeFormulas"));
    placeholder(box, t("common.working"));
    onShow(tool, data);
    (logic === "FOL" ? FOL_TOOLS : PL_TOOLS)[tool](data, box, spec);
  }
  const refresh = () => show(current);
  const clear = (text = "—") => placeholder(body, text);
  return { element, show, refresh, clear, current: () => current };
}

// ── The panels of an Analyzer page ────────────────────────────────────────────

/**
 * The tool panels of an Analyzer page, mounted in the elements `ids` (with a drop-down list each). The tool that
 * each one shows first comes from the link (&tools=table,tableau), else from the last visit (localStorage), else
 * from `defaults`; the choice is remembered. Returns the panels.
 */
function analyzerPanels({ logic, ids, defaults, getData, spec = {} }) {
  const key = `julius-analyzer-${logic}`;
  const tools = LOGIC_TOOLS[logic];
  const valid = list => Array.isArray(list) && list.length === ids.length && list.every(x => tools.includes(x));
  let saved = null;
  try { saved = JSON.parse(localStorage.getItem(key) || "null"); } catch { saved = null; }
  const fromURL = (new URLSearchParams(window.location.search).get("tools") || "").split(",").map(s => s.trim()).filter(Boolean);
  const chosen = valid(fromURL) ? fromURL : valid(saved) ? saved : defaults;
  const panels = ids.map((id, i) => toolPanel({
    logic, tools, initial: chosen[i], getData, spec, selector: "select",
    onShow: () => {                                             // remember the tools shown
      try { localStorage.setItem(key, JSON.stringify(panels.map(p => p.current()))); } catch { /* not remembered */ }
    },
  }));
  panels.forEach((p, i) => { panel(ids[i]).append(p.element); p.refresh(); });
  return panels;
}

// ── A complete widget (the pages of the course) ───────────────────────────────

/** «JuLIus» with the logo (a laurel wreath with ⊨), at the top left of a widget. */
const brand = () => el("span", { class: "jw-brand" }, el("span", { class: "logo", title: t("common.motto"), "aria-hidden": "true" }), "JuLIus");

function inputWidget(spec) {
  const server = window.JULIUS_API || "";
  const consequence = spec.conclusion !== undefined;
  const parametric = spec.parameters !== undefined;
  const fol = spec.logic === "FOL";
  // the formulas: one line if they are short; a text area, one formula per line, if they are long or parametric
  const formulas = consequence ? spec.premises : (spec.formula ? split(spec.formula) : spec.premises);
  const long = parametric || formulas.join("; ").length > (consequence ? 35 : 50);   // (premises share their line)
  const box = (tag, label, attrs = {}) =>
    el(tag, { class: "jw-formula", spellcheck: "false", autocomplete: "off", "aria-label": label, ...attrs });
  const formulaBox = long
    ? box("textarea", t(consequence ? "w.premisesOneLine" : "w.formulasOneLine"), { rows: String(Math.min(formulas.length, 8)), wrap: "off" })
    : box("input", t(consequence ? "w.premisesSemicolon" : "w.formula"));
  formulaBox.value = formulas.join(long ? "\n" : "; ");
  const conclusionBox = box("input", t("w.conclusion"), { value: spec.conclusion || "" });
  const parametersBox = box("input", t("w.parametersSemicolon"), { value: spec.parameters || "" });
  const structureLines = split(spec.structure);       // an L-structure: statements separated by ; or lines
  const structureBox = box("textarea", t("w.structureOneLine"),
                           { rows: String(Math.max(2, Math.min(structureLines.length, 8))), wrap: "off" });
  structureBox.value = structureLines.join("\n");
  const hasStructure = fol && (spec.structure !== undefined || spec.tools.includes("structure"));
  spec.getStructure = () => structureBox.value;
  const getData = () => {
    const premises = split(formulaBox.value), conclusion = consequence ? conclusionBox.value.trim() : "";
    if (!premises.length && !conclusion) return null;
    return { premises, conclusion, ...(parametric ? { parameters: split(parametersBox.value).join("\n") } : {}) };
  };

  const link = el("a", { class: "jw-open", target: "_blank", rel: "noopener", title: t("w.openTitle") }, t("w.open"));
  const onShow = (tool, data) => {                // «Open in JuLIus»: the same input in the Analyzer
    const q = new URLSearchParams({ premises: data.premises.join(";") });
    if (data.conclusion) q.set("conclusion", data.conclusion);
    if (data.parameters) q.set("parameters", data.parameters);
    if (hasStructure && structureBox.value.trim()) q.set("structure", split(structureBox.value).join("; "));
    link.href = server + (fol ? "/fol?" : "/?") + q.toString();
  };
  const snapshot = () => JSON.stringify([getData(), hasStructure ? structureBox.value : ""]);
  const original = snapshot();                    // the input of the example, for the notes
  const panel = toolPanel({ logic: spec.logic, tools: spec.tools, initial: spec.tools[0], getData, spec, onShow,
                            notes: spec.notes || {}, isOriginal: () => snapshot() === original });

  const onEnter = e => {                         // Enter analyses (Ctrl+Enter in a text area)
    if (e.key === "Enter" && (e.target.tagName !== "TEXTAREA" || e.ctrlKey)) { e.preventDefault(); panel.refresh(); }
  };
  [formulaBox, conclusionBox, parametersBox, structureBox].forEach(b => b.addEventListener("keydown", onEnter));
  const field = (label, input, wide = false) => el("div", { class: "jw-field" + (wide ? " wide" : "") }, el("span", {}, label), input);
  const fields = consequence
    ? [field(t("w.premises"), formulaBox, long), field(t("w.conclusion"), conclusionBox)]
    : [field(t(long ? "w.formulas" : "w.formula"), formulaBox, long)];          // (no <label>: pages style them)
  if (parametric) fields.push(field(t("w.parameters"), parametersBox));
  if (hasStructure) fields.push(field(t("w.structure"), structureBox, true));
  const widget = el("div", { class: "jw-widget" },
    el("div", { class: "jw-head" }, brand(), fields,
       el("button", { type: "button", class: "primary", onclick: panel.refresh }, t("w.analyse")), link),
    spec.hint ? el("details", { class: "jw-hintbox" }, el("summary", {}, t("w.hint")), spec.hint) : null,
    panel.element,
    el("div", { class: "jw-hint" }, t(fol ? "w.hintFOL" : "w.hintPL") + t(long ? "w.hintLines" : "w.hintSemicolon") +
       (hasStructure ? t("w.hintStructure") : "")));
  panel.refresh();
  return widget;
}

/** Unification (first-order logic): two atoms or terms, and the names that are variables. */
function unifyWidget(spec) {
  const server = window.JULIUS_API || "";
  const box = (value, label) => el("input", { class: "jw-formula", spellcheck: "false", autocomplete: "off", value, "aria-label": label });
  const left = box(spec.left || "", t("w.unifyLeft")), right = box(spec.right || "", t("w.unifyRight"));
  const variables = box(spec.variables || "", t("w.unifyVars"));
  const body = el("div", { class: "jw-body panel-body" });
  const link = el("a", { class: "jw-open", target: "_blank", rel: "noopener", title: t("w.openTitle") }, t("w.open"));
  async function analyse() {
    const q = new URLSearchParams({ unify_left: left.value, unify_right: right.value, unify_vars: variables.value });
    link.href = server + "/fol?" + q.toString();
    const out = el("div");
    body.replaceChildren(out);
    placeholder(out, t("common.working"));
    FOLView.renderUnify(await api("/api/fol/unify", { left: left.value, right: right.value, variables: variables.value }), out);
  }
  [left, right, variables].forEach(b => b.addEventListener("keydown", e => { if (e.key === "Enter") analyse(); }));
  const field = (label, input) => el("div", { class: "jw-field" }, el("span", {}, label), input);
  const widget = el("div", { class: "jw-widget" },
    el("div", { class: "jw-head" }, brand(),
       field(t("w.unify"), left), field(t("w.with"), right), field(t("w.variables"), variables),
       el("button", { type: "button", class: "primary", onclick: analyse }, t("w.unify")), link),
    body,
    el("div", { class: "jw-hint" }, t("w.unifyHint")));
  analyse();
  return widget;
}

// ── The tools of first-order logic ────────────────────────────────────────────

const METHOD_NAMES = { resolution: "fol.method.resolution", tableau: "fol.method.tableau", "tableau (finite models)": "fol.method.finite" };

const FOL_TOOLS = {
  async tree(data, target) {
    const s = await api("/api/fol/summary", data);
    if (!s.ok) return showError(target, s);
    renderTrees(target, s.trees);
  },

  async satisfiability(data, target) {
    const s = await api("/api/fol/summary", data);
    if (!s.ok) return showError(target, s);
    const by = METHOD_NAMES[s.method] ? t("fol.decidedBy", { method: t(METHOD_NAMES[s.method]) }) : "";
    const what = t(s.premises.length === 1 ? "logic.formula" : "logic.set");
    const answer = s.mode === "consequence" ? s.entails : s.satisfiable;
    const texts = s.mode === "consequence"
      ? { yes: ["ok", t("fol.follows", { by })], no: ["bad", t("fol.notFollows", { by })], unknown: ["warn", t("fol.unknownFollows")] }
      : { yes: ["ok", t("fol.isSatBy", { what, by })], no: ["bad", t("fol.isUnsatBy", { what, by })], unknown: ["warn", t("fol.unknownSat")] };
    const [kind, text] = texts[answer];
    fill(target, verdict(kind, text), answer === "unknown" ? el("p", { class: "hint" }, t("fol.unknownHelp")) : null);
  },

  async consequence(data, target, spec) {
    if (!data.conclusion) return placeholder(target, t("w.writeConclusion"));
    return FOL_TOOLS.satisfiability(data, target, spec);
  },

  async structure(data, target, spec) {
    const text = spec.getStructure ? spec.getStructure() : "";
    if (!text.trim()) return placeholder(target, t("w.writeStructure"));
    FOLView.renderStructure(await api("/api/fol/structure", { ...data, structure: text }), target);
  },

  async normalforms(data, target) {
    FOLView.renderNormalForms(await api("/api/fol/normalforms", data), target);
  },

  async tableau(data, target) {
    FOLView.renderTableau(await api("/api/fol/tableau", data), target);
  },

  async resolution(data, target) {
    FOLView.renderResolution(await api("/api/fol/resolution", data), target);
  },

  async herbrand(data, target, spec) {
    const select = el("select", { "aria-label": t("w.depthLabel") },
                      [0, 1, 2, 3].map(d => el("option", { value: String(d) }, String(d))));
    select.value = /^[0-3]$/.test(String(spec.depth ?? "")) ? String(spec.depth) : "2";
    const out = el("div");
    const run = async () => {
      placeholder(out, t("common.working"));
      FOLView.renderHerbrand(await api("/api/fol/herbrand", { ...data, depth: Number(select.value) }), out);
    };
    select.addEventListener("change", () => { spec.depth = select.value; run(); });
    fill(target, el("div", { class: "jw-option" }, el("span", {}, t("w.depth")), select), out);
    run();
  },
};

// ── The tools of propositional logic ──────────────────────────────────────────

const valuationText = v => Object.keys(v).sort().map(k => `${k} = ${v[k] ? 1 : 0}`).join(", ");

let strategies = null;                            // the strategies of resolution (asked once)
const loadStrategies = () => strategies || (strategies = api("/api/pl/strategies").then(a => (a.ok ? a.strategies : [])));

const PL_TOOLS = {
  async tree(data, target) {
    const s = await api("/api/pl/summary", data);
    if (!s.ok) return showError(target, s);
    renderTrees(target, s.trees);
  },

  async table(data, target) {
    PLView.renderTruthTable(await api("/api/pl/truthtable", data), target);
  },

  async models(data, target) {
    const [s, table] = await Promise.all([api("/api/pl/summary", data), api("/api/pl/truthtable", data)]);
    if (!s.ok) return showError(target, s);
    const what = t(s.premises.length === 1 ? "logic.formula" : "logic.set");
    const parts = [];
    if (s.classification === "tautology") parts.push(verdict("ok", t("w.isTautology", { what })));
    else if (s.classification === "contradiction") parts.push(verdict("bad", t("w.isContradiction", { what })));
    else parts.push(s.satisfiable ? verdict("ok", t(s.classification ? "w.isContingent" : "w.isSat", { what }))
                                  : verdict("bad", t("w.isUnsatNoModels", { what })));
    if (table.ok) {
      const vals = r => Object.fromEntries(table.variables.map((x, i) => [x, r.values[i]]));
      const list = (title, rows) => el("div", { class: "kv jw-list" }, el("span", { class: "k" }, `${title} (${rows.length}): `),
        rows.length ? el("ul", { class: "plain" }, rows.map(r => el("li", { class: "formula" }, valuationText(vals(r))))) : t("common.none"));
      const isModel = r => r.columns.slice(0, table.premises).every(Boolean);
      parts.push(list(t("w.models"), table.rows.filter(isModel)), list(t("w.countermodels"), table.rows.filter(r => !isModel(r))));
    } else if (s.model) {
      parts.push(el("div", { class: "kv" }, el("span", { class: "k" }, t("w.aModel")), el("span", { class: "formula" }, valuationText(s.model))));
    }
    fill(target, parts);
  },

  async consequence(data, target) {
    const s = await api("/api/pl/summary", data);
    if (!s.ok) return showError(target, s);
    if (s.mode !== "consequence") return placeholder(target, t("w.writeConclusion"));
    fill(target, s.entails
      ? verdict("ok", t("w.entails"))
      : [verdict("bad", t("w.notEntails")),
         el("div", { class: "kv" }, el("span", { class: "k" }, t("w.counterexample")),
            el("span", { class: "formula" }, valuationText(s.model)))]);
  },

  async normalforms(data, target) {
    PLView.renderNormalForms(await api("/api/pl/normalforms", data), target);
  },

  // With the box «All models» (the block key `dpll: all` checks it from the start): every open branch, and so all the
  // models (asked by Fernando on 27-11-2026)
  async dpll(data, target, spec) {
    const box = el("input", { type: "checkbox", title: t("w.dpllAllTitle") });
    box.checked = String(spec.dpll || "").trim().toLowerCase() === "all";
    const out = el("div");
    const run = async () => {
      placeholder(out, t("common.working"));
      PLView.renderDPLL(await api("/api/pl/dpll", box.checked ? { ...data, all_models: true } : data), out);
    };
    box.addEventListener("change", () => { spec.dpll = box.checked ? "all" : ""; run(); });
    const text = el("span", { title: t("w.dpllAllTitle"), class: "jw-check-text",
                              onclick: () => { box.checked = !box.checked; box.dispatchEvent(new Event("change")); } },
                    t("w.dpllAll"));
    fill(target, el("div", { class: "jw-option" }, box, text), out);
    run();
  },

  async cdcl(data, target) {
    PLView.renderCDCL(await api("/api/pl/cdcl", data), target);
  },

  async tableau(data, target) {
    PLView.renderTableau(await api("/api/pl/tableau", data), target);
  },

  async resolution(data, target, spec) {
    const list = await loadStrategies();
    const select = el("select", { "aria-label": t("w.strategyLabel") },
                      list.map(s => el("option", { value: s.id, title: s.info }, s.name)));
    select.value = list.some(s => s.id === spec.strategy) ? spec.strategy : "none";
    const out = el("div");
    const run = async () => {
      placeholder(out, t("common.working"));
      PLView.renderResolution(await api("/api/pl/resolution", { ...data, strategy: select.value || "none" }), out);
    };
    select.addEventListener("change", () => { spec.strategy = select.value; run(); });
    fill(target, el("div", { class: "jw-option" }, el("span", {}, t("w.strategy")), select), out);
    run();
  },
};

return { LOGIC_TOOLS, readBlock, split, toolPanel, analyzerPanels, inputWidget, unifyWidget };
})();
