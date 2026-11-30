// JuLIus web front-end · propositional logic page (uses common.js).

"use strict";

// Everything is inside a namespace: the notebook page loads this file too and uses its renderers
// (with a target element); the start code at the end only runs on its own page.
const PLView = (() => {

const PL_EXAMPLES = [
  { name: "Modus ponens", premises: ["p -> q", "p"], conclusion: "q" },
  { name: "Affirming the consequent (invalid)", premises: ["p -> q", "q"], conclusion: "p" },
  { name: "Rain or sprinkler", premises: ["p | s", "p -> q", "s -> q", "q -> r"], conclusion: "r" },
  { name: "The investigation", premises: ["p -> q", "q -> r", "r -> s", "(p -> s) -> (q -> p)", "!p"], conclusion: "!q" },
  { name: "De Morgan's law", premises: ["!(p & q) <-> !p | !q"], conclusion: "" },
  { name: "Knights and knaves", premises: ["a <-> !b", "b <-> (a <-> c)", "c <-> a"], conclusion: "" },
  { name: "Pigeonhole: 3 pigeons, 2 holes", conclusion: "",
    premises: ["x(1,1) | x(1,2)", "x(2,1) | x(2,2)", "x(3,1) | x(3,2)",
               "!(x(1,1) & x(2,1))", "!(x(1,1) & x(3,1))", "!(x(2,1) & x(3,1))",
               "!(x(1,2) & x(2,2))", "!(x(1,2) & x(3,2))", "!(x(2,2) & x(3,2))"] },
  { name: "Pigeonhole, parametric: n+1 pigeons, n holes", conclusion: "",
    parameters: "n = 3\npigeons = 1:n+1\nholes = 1:n",
    premises: ["⋀(⋁(x(p,h) for h in holes) for p in pigeons)",
               "⋀(at_most_one(x(p,h) for p in pigeons) for h in holes)"] },
  { name: "N queens (parametric)", conclusion: "",
    parameters: "n = 4",
    premises: ["⋀(exactly_one(r(i,j) for j in 1:n) for i in 1:n)",
               "⋀(exactly_one(r(i,j) for i in 1:n) for j in 1:n)",
               "⋀(¬r(i,j) ∨ ¬r(k,l) for i in 1:n, j in 1:n, k in 1:n, l in 1:n if (i,j) < (k,l) and (i-j == k-l or i+j == k+l))"] },
  { name: "Zebra puzzle (parametric): who owns the zebra?", conclusion: "",
    parameters: ["houses = 1:5",
                 "attrs = {nation: [english, spanish, ukrainian, norwegian, japanese],",
                 "         color:  [red, green, ivory, yellow, blue],",
                 "         pet:    [dog, snails, fox, horse, zebra],",
                 "         drink:  [coffee, tea, milk, juice, water],",
                 "         smoke:  [oldgold, kools, chesterfield, luckystrike, parliament]}"].join("\n"),
    premises: [
      "# each house has exactly one value of each attribute, and each value is in exactly one house",
      "⋀(exactly_one(has(h,a,v) for v in attrs[a]) for h in houses, a in keys(attrs))",
      "⋀(exactly_one(has(h,a,v) for h in houses) for a in keys(attrs), v in attrs[a])",
      "⋀(has(h,nation,english) ↔ has(h,color,red) for h in houses)",
      "⋀(has(h,nation,spanish) ↔ has(h,pet,dog) for h in houses)",
      "⋀(has(h,drink,coffee) ↔ has(h,color,green) for h in houses)",
      "⋀(has(h,nation,ukrainian) ↔ has(h,drink,tea) for h in houses)",
      "# the green house is immediately to the right of the ivory house",
      "⋀(has(h,color,green) ↔ ⋁(has(k,color,ivory) for k in houses if k == h-1) for h in houses)",
      "⋀(has(h,smoke,oldgold) ↔ has(h,pet,snails) for h in houses)",
      "⋀(has(h,smoke,kools) ↔ has(h,color,yellow) for h in houses)",
      "has(3,drink,milk)",
      "has(1,nation,norwegian)",
      "⋀(has(h,smoke,chesterfield) → ⋁(has(k,pet,fox) for k in houses if abs(h-k) == 1) for h in houses)",
      "⋀(has(h,smoke,kools) → ⋁(has(k,pet,horse) for k in houses if abs(h-k) == 1) for h in houses)",
      "⋀(has(h,smoke,luckystrike) ↔ has(h,drink,juice) for h in houses)",
      "⋀(has(h,nation,japanese) ↔ has(h,smoke,parliament) for h in houses)",
      "⋀(has(h,nation,norwegian) → ⋁(has(k,color,blue) for k in houses if abs(h-k) == 1) for h in houses)"] },
];

let currentInput = null;             // what the tool panels analyse (null: nothing written yet)
let panels = [];                     // the two tool panels of the page (widgets.js)
let input = null;

const LONG_VALUATION = 12;     // longer valuations are shown as the list of true variables

function valuationText(valuation) {
  const names = Object.keys(valuation || {}).sort();
  if (names.length > LONG_VALUATION) {
    const trues = names.filter(x => valuation[x]);
    return t("pl.trueLabel") + (trues.join(", ") || t("common.none")) + t("pl.otherFalse", { n: names.length - trues.length });
  }
  return names.length ? names.map(x => `${x} = ${valuation[x] ? 1 : 0}`).join(", ") : "∅";
}

/** The same as parts for a formula area: the words of a long valuation as prose. */
function valuationParts(valuation) {
  const names = Object.keys(valuation || {}).sort();
  if (names.length <= LONG_VALUATION) return [valuationText(valuation)];
  const trues = names.filter(x => valuation[x]);
  return [prose(t("pl.trueLabel")), trues.join(", ") || prose(t("common.none")),
          prose(t("pl.otherFalse", { n: names.length - trues.length }))];
}

const bit = b => (b ? "1" : "0");

/** The Analyzer: the summary of the input, always shown, and the tools chosen in the two panels. */
async function analyze() {
  const data = input.read();
  if (data.premises.length === 0 && !data.conclusion) {
    currentInput = null;
    placeholder(panel("summary"), t("pl.writeFormulas"));
    panels.forEach(p => p.refresh());
    return;
  }
  currentInput = data;
  placeholder(panel("summary"), t("common.working"));
  panels.forEach(p => p.clear(t("common.working")));
  const summary = await api("/api/pl/summary", data);
  if (!summary.ok) {                         // an error in the input: once, in the summary
    showError(panel("summary"), summary);
    panels.forEach(p => p.clear());
    return;
  }
  renderSummary(summary);
  panels.forEach(p => p.refresh());
}

// ─── Summary ──────────────────────────────────────────────────────────────

function renderSummary(s, target = panel("summary")) {
  const parts = [];
  if (s.mode === "consequence") {
    parts.push(s.entails
      ? verdict("ok", t("pl.follows"))
      : verdict("bad", t("pl.notFollows")));
    if (!s.entails) {
      parts.push(el("div", { class: "kv" }, el("span", { class: "k" }, t("pl.counterexample")),
                    el("span", { class: "formula" }, valuationParts(s.model))));
    }
    parts.push(el("p", { class: "hint" }, t("logic.refutationNote")));
  } else {
    const what = t(s.premises.length === 1 ? "logic.formula" : "logic.set");
    parts.push(s.satisfiable ? verdict("ok", t("logic.isSat", { what })) : verdict("bad", t("logic.isUnsat", { what })));
    if (s.classification) {
      parts.push(el("div", { class: "kv" }, el("span", { class: "k" }, t("pl.classification")), t(`pl.class.${s.classification}`)));
    }
    if (s.satisfiable) {
      parts.push(el("div", { class: "kv" }, el("span", { class: "k" }, t("pl.aModel")),
                    el("span", { class: "formula" }, valuationParts(s.model))));
    }
  }
  const varList = el("span", { class: "formula" }, s.variables.join(", ") || t("common.none"));
  parts.push(s.variables.length > 30
    ? el("details", { class: "fold" }, el("summary", {}, t("logic.nVariables", { n: s.variables.length })), varList)
    : el("div", { class: "kv" }, el("span", { class: "k" }, t("logic.variables")), varList));
  parts.push(...readAsList(s.target, t("logic.nVariables", { n: s.variables.length })));
  fill(target, parts);
}

// ─── Truth table ──────────────────────────────────────────────────────────

function renderTruthTable(a, target = panel("truthtable")) {
  if (!a.ok) return showError(target, a);
  const head = el("tr", {},
    a.variables.map(v => el("th", {}, v)),
    a.columns.map((c, i) => el("th", { class: i === 0 ? "sep" : null, title: c },
                               a.mode === "consequence" && i === a.columns.length - 1 ? `⊨? ${c}` : c)));
  const rows = a.rows.map(r => el("tr", { class: r.mark },
    r.values.map(b => el("td", { class: b ? "one" : null }, bit(b))),
    r.columns.map((b, i) => el("td", { class: (i === 0 ? "sep " : "") + (b ? "one" : "") }, bit(b)))));
  const legend = a.mode === "table" ? null : a.mode === "consequence"
    ? el("div", { class: "legend" }, t("pl.premisesTrue"),
         el("span", { class: "swatch model" }), t("pl.conclusionTrue"),
         el("span", { class: "swatch counterexample" }), t("pl.conclusionFalse"))
    : el("div", { class: "legend" }, el("span", { class: "swatch model" }), t("pl.modelsLegend"));
  fill(target, el("div", { class: "tt-wrap" }, el("table", { class: "tt" }, el("thead", {}, head), el("tbody", {}, rows))),
       legend);
}

// ─── Normal forms ─────────────────────────────────────────────────────────

function renderNormalForms(a, target = panel("normalforms")) {
  if (!a.ok) return showError(target, a);
  const of = t(a.mode === "consequence" ? "pl.ofConsequence" : "pl.ofPremises");
  fill(target, el("dl", { class: "forms" },
    el("dt", {}, t("pl.formulaOf", { of })), el("dd", {}, a.formula),
    el("dt", {}, t("logic.nnf")), el("dd", {}, a.nnf),
    el("dt", {}, t("pl.cnf")), el("dd", {}, a.cnf),
    el("dt", {}, t("pl.dnf")), el("dd", {}, a.dnf),
    el("dt", {}, t("logic.clausal", { n: a.clauses.length })),
    el("dd", {}, a.clauses.length ? `{ ${a.clauses.join(", ")} }` : "∅")));
}

// ─── DPLL ─────────────────────────────────────────────────────────────────

function literalValue(literal) {
  return literal.startsWith("¬") ? `${literal.slice(1)} = 0` : `${literal} = 1`;
}

/** The clause set of a DPLL state; long sets come cut by the server (clause_count says how many). */
function clauseSetText(step) {
  if (!step.clauses.length) return "∅";
  const more = step.clause_count > step.clauses.length ? t("pl.nClauses", { n: step.clause_count }) : "";
  return `{${step.clauses.join(", ")}${more}}`;
}

/** One line of the DPLL trace: a list of parts (strings are formulas, prose() parts are words). */
function dpllLine(step) {
  switch (step.action) {
    case "state": {
      const clauses = clauseSetText(step);
      const v = Object.keys(step.valuation).length ? `{${valuationText(step.valuation)}}` : "∅";
      return [`S = ${clauses}    v = ${v}`];
    }
    case "sat": return ["→ ", prose(t("pl.dpll.sat"))];
    case "conflict": return ["→ ", prose(t("pl.dpll.empty")), "☐", prose(t("pl.dpll.conflict"))];
    case "unit": return ["→ ", prose(t("pl.dpll.unit")), step.literal, ": ", literalValue(step.literal)];
    case "pure": return ["→ ", prose(t("pl.dpll.pure")), step.literal, ": ", literalValue(step.literal)];
    case "decide": return ["→ ", prose(t("pl.dpll.split")), step.literal, ": ", prose(t("pl.dpll.try")), literalValue(step.literal)];
    case "backtrack": return ["→ ", prose(t("pl.dpll.backtrack")), literalValue(step.literal)];
    default: return [prose(step.action)];
  }
}

/**
 * With «All models» (a.all_models): every open branch is a partial valuation; its models give any value to the
 * variables it does not assign (free), and different branches give different models.
 */
function dpllModels(a) {
  const free = m => a.variables.filter(x => !(x in m));
  const count = a.models.reduce((n, m) => n + 2 ** free(m).length, 0);
  const head = a.mode === "consequence"
    ? verdict("bad", t("pl.dpll.allNotFollows", { n: a.models.length, m: count }))
    : verdict("ok", t("pl.dpll.allSat", { n: a.models.length, m: count }));
  return [head, el("ol", { class: "dpll-models keep-with-graph" }, a.models.map(m => el("li", {},
    el("span", { class: "formula" }, `{${valuationText(m)}}`),
    free(m).length ? el("span", { class: "hint" }, " " + t("pl.dpll.free", { vars: free(m).join(", "), n: 2 ** free(m).length })) : null)))];
}

function renderDPLL(a, target = panel("dpll")) {
  if (!a.ok) return showError(target, a);
  const head = a.all_models && a.satisfiable ? dpllModels(a) : a.mode === "consequence"
    ? (a.satisfiable ? verdict("bad", t("pl.modelNotFollows", { model: valuationText(a.model) }))
                     : verdict("ok", t("pl.dpll.follows")))
    : (a.satisfiable ? verdict("ok", t("pl.satModel", { model: valuationText(a.model) }))
                     : verdict("bad", t("pl.dpll.unsat")));

  const lines = a.steps.map((step, i) =>
    el("li", { class: `act-${step.action}`, "data-i": String(i) }, "    ".repeat(step.depth), dpllLine(step)));
  const { trace, stepper, show } = stepperView(lines);
  const decisions = a.steps.filter(s => s.action === "decide").length;
  fill(target, panelTools(graphButton(t("pl.dpll.graph"), () => dpllTree(a.steps), target.id || null, { graphFirst: true })), head, stepper, trace,
       el("div", { class: "legend" }, t("pl.dpll.counts", { calls: a.steps.filter(s => s.action === "state").length, decisions })));
  show(0);
}

/**
 * A trace that can be followed step by step: the lines up to the current one are shown. `onShow(k)`
 * is called after each move (the CDCL panel uses it to draw the assignment at that step).
 */
function stepperView(lines, onShow = () => {}) {
  const trace = el("ol", { class: "trace" }, lines);
  const counter = el("span", { class: "count" });
  let current = 0;
  function show(k) {
    if (!lines.length) return;
    current = Math.max(0, Math.min(k, lines.length - 1));
    lines.forEach((line, i) => {
      line.classList.toggle("hidden", i > current);
      line.classList.toggle("current", i === current);
    });
    counter.textContent = t("pl.step", { k: current + 1, n: lines.length });
    const r = lines[current].getBoundingClientRect(), box = trace.getBoundingClientRect(); // scroll the trace only,
    if (r.top < box.top) trace.scrollTop += r.top - box.top;                              // never the page (`box`,
    else if (r.bottom > box.bottom) trace.scrollTop += r.bottom - box.bottom;             // not `t`: that is the texts)
    onShow(current);
  }
  trace.addEventListener("click", event => {
    const li = event.target.closest("li");
    if (li) show(Number(li.dataset.i));
  });
  const button = (label, title, action) => el("button", { type: "button", title, onclick: action }, label);
  const stepper = el("div", { class: "stepper" },
    button("⏮", t("pl.firstStep"), () => show(0)),
    button("◀", t("pl.prevStep"), () => show(current - 1)),
    button("▶", t("pl.nextStep"), () => show(current + 1)),
    button("⏭", t("pl.wholeRun"), () => show(lines.length - 1)),
    counter);
  return { trace, stepper, show };
}

// ─── CDCL ─────────────────────────────────────────────────────────────────

const clauseRef = s => s.clause_id ? [el("span", { class: "cid" }, s.clause_id), ` = ${s.clause}`] : [s.clause];

/** One line of the CDCL trace (strings are formulas, prose() parts are words). */
function cdclLine(s) {
  switch (s.action) {
    case "decide": return [prose(t("pl.cdcl.decide")), literalValue(s.literal), prose(t("pl.cdcl.level", { l: s.level }))];
    case "propagate": return ["  ", literalValue(s.literal), prose(t("pl.cdcl.by")), ...clauseRef(s)];
    case "conflict": return ["  ", prose(t("pl.cdcl.conflict")), ...clauseRef(s), prose(t("pl.cdcl.isFalse"))];
    case "learn": return [prose(t("pl.cdcl.learn")), ...clauseRef(s), prose(t("pl.cdcl.backTo", { l: s.level }))];
    case "restart": return [prose(t("pl.cdcl.restart"))];
    case "sat": return ["→ ", prose(t("pl.cdcl.sat"))];
    case "unsat": return ["→ ", prose(t("pl.cdcl.unsat"))];
    default: return [prose(s.action)];
  }
}

/** The assignment after step k, by decision levels: [[decision, propagated…], …] (level 0 has no decision). */
function cdclTrail(steps, k) {
  const levels = [[]];
  for (const s of steps.slice(0, k + 1)) {
    if (s.action === "decide") levels[s.level] = [{ literal: s.literal, decision: true }];
    else if (s.action === "propagate") (levels[s.level] ||= []).push({ literal: s.literal });
    else if (s.action === "learn" || s.action === "restart") levels.length = s.level + 1;
  }
  return levels;
}

function trailView(levels) {
  return el("div", { class: "cdcl-trail" },
    el("div", { class: "k" }, t("pl.cdcl.trail")),
    el("table", {}, el("tbody", {}, levels.map((lits, i) => {
      const decision = lits.find(l => l.decision);
      const implied = lits.filter(l => !l.decision).map(l => literalValue(l.literal)).join(", ");
      return el("tr", {}, el("td", { class: "lvl" }, String(i)),
        el("td", { class: "formula" }, decision ? literalValue(decision.literal) : "",
           decision && implied ? " ⇒ " : "", implied || (decision ? "" : "—")));
    }))));
}

function renderCDCL(a, target = panel("dpll")) {
  if (!a.ok) return showError(target, a);
  const model = a.model ? valuationText(a.model) : "";
  const head = a.mode === "consequence"
    ? (a.satisfiable ? verdict("bad", t("pl.modelNotFollows", { model }))
                     : verdict("ok", t("pl.cdcl.follows")))
    : (a.satisfiable ? verdict("ok", t("pl.satModel", { model }))
                     : verdict("bad", t("pl.cdcl.unsatVerdict")));
  const c = a.counts;
  const parts = [head];
  if (a.total_steps > a.steps.length) {
    parts.push(verdict("warn", t("pl.cdcl.cut", { total: a.total_steps, n: a.steps.length })));
  }
  if (a.initial && a.initial.length) {
    const more = a.initial_count > a.initial.length ? t("pl.cdcl.firstOf", { a: a.initial.length, b: a.initial_count }) : "";
    parts.push(el("details", { class: "fold" }, el("summary", {}, t("pl.cdcl.input", { n: a.initial_count, more })),
      el("ol", { class: "derivation" }, a.initial.map(x => el("li", {}, el("span", { class: "cid" }, x.id), `= ${x.clause}`)))));
  }
  const lines = a.steps.map((s, i) =>
    el("li", { class: `act-${s.action}`, "data-i": String(i) }, "    ".repeat(s.action === "restart" ? 0 : s.level), cdclLine(s)));
  const trail = el("div");
  const { trace, stepper, show } = stepperView(lines, k => fill(trail, trailView(cdclTrail(a.steps, k))));
  parts.push(stepper, trace, trail,
    el("div", { class: "legend" }, t("pl.cdcl.legend", c)));
  fill(target, parts);
  show(0);
}

/**
 * The DPLL run as a search tree: one node per call (its clause set); the edge
 * from the parent says why the call was made (unit clause, pure literal,
 * decision or backtrack); leaves end in "satisfiable" or "☐".
 */
function dpllTree(steps) {
  const current = [], pending = [];
  let root = null;
  for (const s of steps) {
    if (s.action === "state") {
      const node = { lines: wrapText(clauseSetText(s)), children: [] };
      if (s.depth === 0) root = node;
      else { node.edge = pending[s.depth - 1]; current[s.depth - 1].children.push(node); }
      current[s.depth] = node;
    } else if (s.action === "sat") {
      Object.assign(current[s.depth], { cls: "sat" }).lines.push({ text: t("pl.tree.sat"), prose: true });
    } else if (s.action === "conflict") {
      Object.assign(current[s.depth], { cls: "conflict" }).lines.push({ text: t("pl.tree.conflict"), prose: true });
    } else {
      const what = t({ unit: "pl.tree.unit", pure: "pl.tree.pure", decide: "pl.tree.split", backtrack: "pl.tree.backtrack" }[s.action]);
      pending[s.depth] = `${what}: ${literalValue(s.literal)}`;
    }
  }
  return root;
}

// ─── Semantic tableau ─────────────────────────────────────────────────────

const alphaText = s => `${s.rule}: ${s.formula} ⇒ ${s.result.length ? s.result.join(", ") : "(removed)"}`;

function tableauGraph(n) {
  const lines = [...n.alpha.flatMap(s => wrapText(alphaText(s))), ...n.formulas.flatMap(f => wrapText(f))];
  if (n.alpha.length) lines.splice(n.alpha.length, 0, { text: t("pl.ts.branchFormulas"), prose: true });
  if (n.leaf) lines.push(...proseLines(n.closed ? t("pl.ts.closed", { reason: n.reason }) : t("pl.ts.open")));
  else if (n.beta) lines.push(...wrapText(`${n.beta_rule}: ${n.beta}`));
  const children = n.children.map((c, i) => ({                  // each edge says what the branch adds
    ...tableauGraph(c), edge: n.beta_branches ? { text: `+ ${n.beta_branches[i].join(", ")}` } : undefined }));
  return { lines, cls: n.leaf ? (n.closed ? "closed" : "open") : undefined, children };
}

function tableauNode(n) {
  const box = el("div", { class: "box" + (n.leaf ? (n.closed ? " closed" : " open") : "") },
    el("span", { class: "id" }, t("logic.branch", { id: n.id })),
    n.alpha.length ? el("div", { class: "alphas" }, n.alpha.map(s =>
      el("span", { class: "alpha", title: t("pl.ts.alphaTitle") }, alphaText(s)))) : null,
    n.formulas.map(f => el("div", {}, f)));
  if (n.leaf) {
    box.append(n.closed ? el("span", { class: "mark closed" }, t("pl.ts.closed", { reason: n.reason }))
                        : el("span", { class: "mark open" }, t("pl.ts.open")));
  } else if (n.beta) {
    box.append(el("span", { class: "beta", title: t("pl.ts.betaTitle") }, `${n.beta_rule}: ${n.beta}`));
  }
  const item = el("li", {}, box);
  if (n.children.length) item.append(el("ul", {}, n.children.map(tableauNode)));
  return item;
}

function countLeaves(n) {
  return n.children.length ? n.children.reduce((sum, c) => sum + countLeaves(c), 0) : 1;
}

function renderTableau(a, target = panel("tableau")) {
  if (!a.ok) return showError(target, a);
  const leaves = countLeaves(a.tree);
  let head;
  if (a.closed) {
    head = verdict(a.mode === "consequence" ? "ok" : "bad",
      t("pl.ts.allClose", { n: leaves }) + t(a.mode === "consequence" ? "logic.follows" : "logic.unsatisfiable"));
  } else {
    head = verdict(a.mode === "consequence" ? "bad" : "ok",
      t("pl.ts.someOpen", { k: a.open_branches.length, n: leaves }) +
      t(a.mode === "consequence" ? "pl.ts.counterexamples" : "pl.ts.models"));
  }
  const open = a.open_branches.length
    ? el("ul", { class: "plain keep-with-graph" }, a.open_branches.map(b => el("li", {}, prose(t("logic.branchOf", { id: b.id })), b.literals)))
    : null;
  const tree = el("ul", { class: "tree tableau" }, tableauNode(a.tree));
  const steps = listStepper([...tree.querySelectorAll("li")], { mark: li => li.firstElementChild });  // branch by branch
  fill(target, panelTools(graphButton(t("logic.tableau"), () => tableauGraph(a.tree), target.id || null, { graphFirst: true })),
       head, open, steps ? steps.controls : null, tree, el("div", { class: "legend" }, t("pl.ts.legend")));
}

// ─── Resolution ───────────────────────────────────────────────────────────

function renderResolution(a, target = panel("resolution")) {
  if (!a.ok) return showError(target, a);
  const parts = [];
  if (a.refutation.length) {
    parts.push(panelTools(graphButton(t("logic.refutation"), () =>
      refutationTree(a.initial, a.steps, a.refutation, s => t("pl.res.edge", { l: s.left, r: s.right, v: s.variable })), target.id || null, { graphFirst: true })));
  }
  if (!a.satisfiable) {
    parts.push(verdict(a.mode === "consequence" ? "ok" : "bad",
      t("pl.res.derived") + t(a.mode === "consequence" ? "logic.follows" : "logic.unsatisfiable")));
  } else {
    parts.push(verdict(a.mode === "consequence" ? "bad" : "ok",
      t(a.strategy === "linear" ? "pl.res.linearSat" : "pl.res.saturated") + t(a.mode === "consequence" ? "logic.notFollows" : "logic.satisfiable")));
    if (!a.complete) {
      parts.push(verdict("warn", t("pl.res.incomplete")));
    }
  }
  const refutation = new Set(a.refutation);
  const steps = a.steps.map(s => el("li", { class: refutation.has(s.id) ? "refutation" : null },
    el("span", { class: "cid" }, `C${s.id}`), "= ", prose("Res"), `(C${s.left}, C${s.right}; ${s.variable}) = ${s.resolvent}`));
  const initial = a.initial.map(c => el("li", {}, el("span", { class: "cid" }, `C${c.id}`), `= ${c.clause}`));
  fill(target, parts, derivationSteps(initial, steps, refutation.size));
}

// ─── Start (only on the propositional page) ───────────────────────────────

if (document.body.dataset.page === "pl") {
  panels = Widgets.analyzerPanels({ logic: "PL", ids: ["panel-a", "panel-b"], defaults: ["table", "tableau"],
                                    getData: () => currentInput });
  input = setupInput({ examples: PL_EXAMPLES, analyze });
  checkServer();
  if (inputFromURL(PL_EXAMPLES, input.load)) analyze();
}

return { renderTruthTable, renderNormalForms, renderDPLL, renderCDCL, renderTableau, renderResolution };
})();
