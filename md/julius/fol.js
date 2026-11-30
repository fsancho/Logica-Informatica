// JuLIus web front-end · first-order logic page (uses common.js).
//
// First-order logic is undecidable: the server answers "yes", "no" or "unknown"
// (a method reached its limits), and the page explains the unknown answers.

"use strict";

// Everything is inside a namespace: the notebook page loads this file too and uses its renderers
// (with a target element); the start code at the end only runs on its own page.
const FOLView = (() => {

const FOL_EXAMPLES = [
  { name: "Socrates", premises: ["∀x (Human(x) → Mortal(x))", "Human(socrates)"], conclusion: "Mortal(socrates)",
    structure: "universe = {s, z}\nsocrates = s\nHuman = {s}\nMortal = {s, z}" },
  { name: "Darapti (invalid without existential import)", premises: ["∀x (M(x) → P(x))", "∀x (M(x) → S(x))"],
    conclusion: "∃x (S(x) ∧ P(x))", structure: "universe = {1}\nM = {}\nP = {}\nS = {}" },
  { name: "∀∃ does not give ∃∀", premises: ["∀x ∃y R(x, y)"], conclusion: "∃y ∀x R(x, y)",
    structure: "universe = {1, 2}\nR = {(1, 2), (2, 1)}" },
  { name: "Family: grandfather", conclusion: "Grandfather(john, louis)",
    premises: ["Father(john, peter)", "Father(peter, louis)", "Mother(mary, louis)",
               "∀x ∀y (Father(x, y) → Parent(x, y))", "∀x ∀y (Mother(x, y) → Parent(x, y))",
               "∀x ∀y ∀z (Father(x, z) ∧ Parent(z, y) → Grandfather(x, y))"],
    structure: "universe = {j, p, l, m}\njohn = j; peter = p; louis = l; mary = m\nFather = {(j, p), (p, l)}\nMother = {(m, l)}\nParent = {(j, p), (p, l), (m, l)}\nGrandfather = {(j, l)}" },
  { name: "Infinite Herbrand universe (but a finite model)", premises: ["∀x (P(x) → P(f(x)))", "P(a)"], conclusion: "",
    structure: "universe = {0}\na = 0\nf(0) = 0\nP = {0}" },
  { name: "Only infinite models", conclusion: "",
    premises: ["∀x ∃y R(x, y)", "∀x ¬R(x, x)", "∀x ∀y ∀z (R(x, y) ∧ R(y, z) → R(x, z))"],
    structure: "universe = {1, 2, 3}\nR = {(1, 2), (2, 3)}" },
  { name: "Symmetric + transitive + serial ⇒ reflexive", conclusion: "∀x R(x, x)",
    premises: ["∀x ∀y (R(x, y) → R(y, x))", "∀x ∀y ∀z (R(x, y) ∧ R(y, z) → R(x, z))", "∀x ∃y R(x, y)"],
    structure: "universe = {1, 2}\nR = {(1, 1), (1, 2), (2, 1), (2, 2)}" },
  { name: "Who killed aunt Agatha? (Pelletier 55)", conclusion: "Kills(agatha, agatha)",
    premises: ["Kills(agatha, agatha) ∨ Kills(butler, agatha) ∨ Kills(charles, agatha)",
               "∀x ∀y (Kills(x, y) → Hates(x, y))",
               "∀x ∀y (Kills(x, y) → ¬Richer(x, y))",
               "∀x (Hates(agatha, x) → ¬Hates(charles, x))",
               "∀x (¬Butler(x) → Hates(agatha, x))",
               "Butler(butler)", "¬Butler(agatha)", "¬Butler(charles)",
               "∀x (¬Richer(x, agatha) → Hates(butler, x))",
               "∀x (Hates(agatha, x) → Hates(butler, x))",
               "∀x ¬(Hates(x, agatha) ∧ Hates(x, butler) ∧ Hates(x, charles))"],
    structure: "universe = {a, b, c}\nagatha = a; butler = b; charles = c\nButler = {b}\nKills = {(a, a)}\nHates = {(a, a), (a, c), (b, a), (b, c)}\nRicher = {(b, a)}" },
  { name: "Graph colouring (parametric): a triangle with 2 colours", conclusion: "",
    parameters: "nodes = [a, b, c]\nedges = [(a, b), (b, c), (a, c)]\ncolors = [red, green]",
    premises: ["# each node has exactly one colour",
               "⋀(exactly_one(Color(v, c) for c in colors) for v in nodes)",
               "# the two ends of an edge have different colours",
               "⋀(¬(Color(e[1], c) ∧ Color(e[2], c)) for e in edges, c in colors)"],
    structure: "" },
  { name: "A chain of rules (parametric): level 1 reaches level n", conclusion: "Level(a, n)",
    parameters: "n = 5",
    premises: ["⋀(∀x (Level(x, i) → Level(x, i+1)) for i in 1:n-1)", "Level(a, 1)"],
    structure: "" },
  { name: "Equality: equals can be substituted", premises: ["f(a) = b", "a = c"], conclusion: "f(c) = b",
    structure: "universe = {1, 2}\na = 1; c = 1; b = 2\nf(1) = 2; f(2) = 2" },
  { name: "Equality: a model with two elements", conclusion: "",
    premises: ["∀x (x = a ∨ x = b)", "a ≠ b", "∃x P(x)", "∃x ¬P(x)"],
    structure: "universe = {1, 2}\na = 1; b = 2\nP = {1}" },
];

// Names of the inference steps of resolution (paramodulation and reflexivity with equality).
const STEP_NAMES = { resolution: "Res", factor: "Fact", paramodulation: "Para", reflexivity: "Refl",
                     equality_factoring: "EqFact", demodulation: "Demod" };
const ONE_PARENT = new Set(["factor", "reflexivity", "equality_factoring"]);

let currentInput = null;             // what the tool panels analyse (null: nothing written yet)
let panels = [];                     // the two tool panels of the page (widgets.js)
let input = null;
const structureBox = panel("structure");

const UNKNOWN_HELP = t("fol.unknownHelp");

function triVerdict(answer, texts) {
  // answer: "yes" | "no" | "unknown"; texts: {yes: [kind, text], no: [...], unknown: [...]}
  const [kind, text] = texts[answer];
  return verdict(kind, text);
}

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
  const summary = await api("/api/fol/summary", data);
  if (!summary.ok) {                         // an error in the input: once, in the summary
    showError(panel("summary"), summary);
    panels.forEach(p => p.clear());
    return;
  }
  renderSummary(summary);
  panels.forEach(p => p.refresh());
}

// ─── Summary ──────────────────────────────────────────────────────────────

/** The signature as list items: a label (prose) and the symbols (formula font). */
function signatureText(sig) {
  const sym = list => list.map(s => `${s.name}/${s.arity}`).join(", ");
  const item = (label, text) => [prose(`${label}: `), text || prose(t("common.none"))];
  return [item(t("fol.constants"), sig.constants.join(", ")), item(t("fol.functions"), sym(sig.functions)),
          item(t("fol.predicates"), sym(sig.predicates))];
}

function renderSummary(s, target = panel("summary")) {
  const METHODS = { resolution: "fol.method.resolution", tableau: "fol.method.tableau", "tableau (finite models)": "fol.method.finite" };
  const by = METHODS[s.method] ? t("fol.decidedBy", { method: t(METHODS[s.method]) }) : "";
  const parts = [];
  if (s.mode === "consequence") {
    parts.push(triVerdict(s.entails, {
      yes: ["ok", t("fol.follows", { by })],
      no: ["bad", t("fol.notFollows", { by })],
      unknown: ["warn", t("fol.unknownFollows")],
    }));
    parts.push(el("p", { class: "hint" }, t("logic.refutationNote")));
  } else {
    const what = t(s.premises.length === 1 ? "logic.formula" : "logic.set");
    parts.push(triVerdict(s.satisfiable, {
      yes: ["ok", t("fol.isSatBy", { what, by })],
      no: ["bad", t("fol.isUnsatBy", { what, by })],
      unknown: ["warn", t("fol.unknownSat")],
    }));
  }
  if ((s.mode === "consequence" ? s.entails : s.satisfiable) === "unknown") {
    parts.push(el("p", { class: "hint" }, UNKNOWN_HELP));
  }
  parts.push(el("div", { class: "kv" }, el("span", { class: "k" }, t("fol.signature"))),
             el("ul", { class: "plain" }, signatureText(s.signature).map(t => el("li", {}, t))));
  parts.push(...readAsList(s.target));
  fill(target, parts);
}

// ─── L-structure ──────────────────────────────────────────────────────────

/** «Evaluate»: the tool «Structure» in the first panel, with the structure of the editor. */
function evaluateStructure() {
  if (!currentInput) {
    const data = input.read();
    if (data.premises.length || data.conclusion) currentInput = data;
  }
  panels[0].show("structure");
}

/** The value of each formula in an L-structure, and what it says (model, counterexample…). */
function renderStructure(a, target) {
  if (!a.ok) return showError(target, a);
  const line = (f, prefix) => el("li", { class: f.error ? "error" : (f.value ? "true" : "false") },
    prose(`${f.error ? "?" : f.value ? "✓" : "✗"} ${prefix}`), f.formula, f.error ? prose(`  (${f.error})`) : null);
  const verdicts = {
    "model": ["ok", t("fol.st.model")],
    "not a model": ["bad", t("fol.st.notModel")],
    "counterexample": ["bad", t("fol.st.counterexample")],
    "conclusion true": ["warn", t("fol.st.conclusionTrue")],
    "premises not all true": ["warn", t("fol.st.notAllTrue")],
    "error": ["error", t("fol.st.error")],
  };
  const [kind, text] = verdicts[a.verdict];
  fill(target, verdict(kind, text),
       el("ul", { class: "values" }, a.premises.map(f => line(f, "")),
          a.conclusion ? line(a.conclusion, t("fol.st.conclusion")) : null));
}

// ─── Normal forms ─────────────────────────────────────────────────────────

function renderNormalForms(a, target = panel("normalforms")) {
  if (!a.ok) return showError(target, a);
  const blocks = a.formulas.map(f => {
    const items = [el("dt", {}, t("logic.formulaWord")), el("dd", {}, f.formula)];
    if (f.nnf === f.formula && f.prenex === f.formula) {
      items.push(el("dd", { class: "hint" }, t("fol.nf.already")));
      return el("dl", { class: "forms block" }, items);
    }
    const same = (text, previous) => text === previous ? el("dd", { class: "hint" }, t("fol.nf.same")) : el("dd", {}, text);
    items.push(el("dt", {}, t("logic.nnf")), same(f.nnf, f.formula),
               el("dt", {}, t("fol.nf.prenex", { n: f.skolem_arity })), same(f.prenex, f.nnf));
    if (f.prenex_forms && f.prenex_forms.length > 1) {
      items.push(el("dt", {}, t("fol.nf.allPrenex", { n: f.prenex_forms.length })),
                 el("dd", {}, el("ul", { class: "plain" }, f.prenex_forms.map(g => el("li", {}, `${g.arity} · ${g.formula}`)))));
    }
    return el("dl", { class: "forms block" }, items);
  });
  const of = t(a.mode === "consequence" ? "fol.nf.ofConsequence" : "fol.nf.ofPremises");
  fill(target, blocks,
       el("dl", { class: "forms" },
          el("dt", {}, t("fol.nf.skolem", { of })),
          el("dd", {}, el("ul", { class: "plain" }, a.skolem.map(f => el("li", {}, f)))),
          el("dt", {}, t("logic.clausal", { n: a.clauses.length })),
          el("dd", {}, a.clauses.length ? `{ ${a.clauses.join(", ")} }` : "∅")));
}

// ─── Unification ──────────────────────────────────────────────────────────

async function unify(event) {
  event.preventDefault();
  const target = panel("unify-result");
  placeholder(target, t("common.working"));
  renderUnify(await api("/api/fol/unify", {
    left: panel("unify-left").value, right: panel("unify-right").value, variables: panel("unify-vars").value,
  }), target);
}

function renderUnify(a, target = panel("unify-result")) {
  if (!a.ok) return showError(target, a);
  fill(target, a.unifiable
    ? [verdict("ok", t("fol.unify.mgu", { mgu: a.mgu })),
       el("div", { class: "kv" }, el("span", { class: "k" }, t("fol.unify.both")), el("span", { class: "formula" }, a.result))]
    : verdict("bad", t("fol.unify.not", { left: a.left, right: a.right })));
}

// ─── Semantic tableau ─────────────────────────────────────────────────────

const FOLD_LEVEL = 6;       // deeper branches are folded (infinite tableaux can be very deep)

function countBlocks(n) {
  return 1 + n.children.reduce((s, c) => s + countBlocks(c), 0);
}

function tableauNode(n, level = 0) {
  const leaf = n.children.length === 0;
  const box = el("div", { class: "box" + (leaf ? ` ${n.status}` : "") },
    el("span", { class: "id" }, t("logic.branch", { id: n.id })),
    n.formulas.map(f => el("div", { class: "line" }, el("span", { class: "num" }, `${f.n}:`), ` ${f.formula} `,
                           el("span", { class: "rule", title: ruleTitle(f) }, ruleTag(f)))));
  if (n.split) {
    box.append(el("span", { class: "split", title: t("fol.ts.betaTitle") },
                  prose(t("fol.ts.on", { rule: n.split.rule, n: n.split.n })), n.split.formula));
  }
  if (leaf) {
    const marks = { closed: t("fol.ts.closed", { reason: n.reason }), open: t("fol.ts.openModel"),
                    unknown: t("fol.ts.stopped", { reason: n.reason }) };
    box.append(el("span", { class: `mark ${n.status}` }, marks[n.status] || n.status));
  }
  const item = el("li", {}, box);
  if (!leaf) {
    const children = el("ul", {}, n.children.map(c => tableauNode(c, level + 1)));
    if (level + 1 === FOLD_LEVEL) {
      const hidden = n.children.reduce((s, c) => s + countBlocks(c), 0);
      item.append(el("details", { class: "fold" }, el("summary", {}, t("fol.ts.deeper", { n: hidden })), children));
    } else {
      item.append(children);
    }
  }
  return item;
}

/** "[premise]" or "[5, β→]": the formula number the rule was applied to, and the rule. */
const ruleTag = f => f.from === null || f.from === undefined ? t("fol.ts.premise") : `[${f.from}, ${f.rule}]`;
const ruleTitle = f => f.from === null || f.from === undefined ? t("fol.ts.premiseTitle")
                                                               : t("fol.ts.appliedTo", { rule: f.rule, n: f.from, formula: f.from_formula });

function tableauGraph(n) {
  const lines = n.formulas.map(f => ({ parts: [{ text: `${f.n}: ${f.formula}  ` }, { text: ruleTag(f), prose: true }] }));
  if (n.split) lines.push({ parts: [{ text: t("fol.ts.on", { rule: n.split.rule, n: n.split.n }), prose: true }, { text: n.split.formula }] });
  if (n.children.length === 0) {
    lines.push(...proseLines({ closed: t("fol.ts.closed", { reason: n.reason }), open: t("fol.ts.open"),
                               unknown: t("fol.ts.stoppedShort") }[n.status] || n.status));
  }
  const children = n.children.map(c => ({                       // each edge says what the branch adds
    ...tableauGraph(c), edge: c.added ? { text: `+ ${c.added.join(", ")}` } : undefined }));
  return { lines, cls: n.children.length ? undefined : n.status, children };
}

function useStructure(text) {
  structureBox.value = text;
  structureBox.scrollIntoView({ block: "center", behavior: "smooth" });
  evaluateStructure();
}

function renderTableau(a, target = panel("tableau")) {
  if (!a.ok) return showError(target, a);
  const c = a.mode === "consequence";
  const head = triVerdict({ closed: "no", open: "yes", unknown: "unknown" }[a.status], {
    no: [c ? "ok" : "bad", t("fol.ts.allClose") + t(c ? "logic.follows" : "logic.unsatisfiable")],
    yes: [c ? "bad" : "ok", t("fol.ts.openSat") + t(c ? "fol.ts.givesCounterexample" : "fol.ts.describesModel")],
    unknown: ["warn", t("fol.ts.stoppedVerdict")],
  });
  const leaves = a.leaves;
  const counts = el("div", { class: "legend" },
    t("fol.ts.leaves", { list: ["closed", "open", "unknown"].filter(k => leaves[k]).map(k => t(`fol.ts.leaf.${k}`, { n: leaves[k] })).join(" · ") }));
  const models = a.models.length
    ? el("div", { class: "keep-with-graph" }, el("div", { class: "kv" }, el("span", { class: "k" }, t(c ? "fol.ts.counterexamples" : "fol.ts.models"))),
         a.models.map(m => el("div", { class: "branch-model" }, el("pre", {}, m),
            structureBox ? el("button", { type: "button", onclick: () => useStructure(m) }, t("fol.ts.useStructure")) : null)))
    : null;
  const finite = a.finite_models ? el("p", { class: "hint" }, t("fol.ts.finite")) : null;
  const tree = el("ul", { class: "tree tableau" }, tableauNode(a.tree));
  const steps = listStepper([...tree.querySelectorAll("li")], { mark: li => li.firstElementChild });  // branch by branch
  fill(target, panelTools(graphButton(t("logic.tableau"), () => tableauGraph(a.tree), target.id || null, { graphFirst: true })),
       head, finite, counts, models, steps ? steps.controls : null, tree, el("div", { class: "legend" }, t("fol.ts.legend")));
}

// ─── Resolution ───────────────────────────────────────────────────────────

function renderResolution(a, target = panel("resolution")) {
  if (!a.ok) return showError(target, a);
  const c = a.mode === "consequence";
  const head = triVerdict({ unsat: "no", sat: "yes", unknown: "unknown" }[a.result], {
    no: [c ? "ok" : "bad", t("pl.res.derived") + t(c ? "logic.follows" : "logic.unsatisfiable")],
    yes: [c ? "bad" : "ok", t("fol.res.saturated") + t(c ? "logic.notFollows" : "logic.satisfiable")],
    unknown: ["warn", t("fol.res.unknown", { n: a.iterations })],
  });
  const refutation = new Set(a.refutation);
  const steps = a.steps.map(s => el("li", { class: refutation.has(s.id) ? "refutation" : null },
    el("span", { class: "cid" }, `C${s.id}`),
    ONE_PARENT.has(s.kind)
      ? ["= ", prose(STEP_NAMES[s.kind]), `(C${s.left}) = ${s.resolvent}`]
      : ["= ", prose(STEP_NAMES[s.kind] || "Res"), `(C${s.left}, C${s.right}) = ${s.resolvent}`],
    s.mgu ? el("span", { class: "mgu" }, prose(t("fol.res.with")), s.mgu) : null));
  const tools = a.refutation.length
    ? panelTools(graphButton(t("logic.refutation"), () => refutationTree(a.initial, a.steps, a.refutation,
        s => (ONE_PARENT.has(s.kind) ? `${STEP_NAMES[s.kind]}(C${s.left})`
                                                               : `${STEP_NAMES[s.kind] || "Res"}(C${s.left}, C${s.right})`) +
             (s.mgu ? t("fol.res.withText", { mgu: s.mgu }) : "")), target.id || null, { graphFirst: true }))
    : null;
  const positive = a.strategy === "positive" ? el("p", { class: "hint" }, t("fol.res.positive")) : null;
  const initial = a.initial.map(cl => el("li", {}, el("span", { class: "cid" }, `C${cl.id}`), `= ${cl.clause}`));
  fill(target, tools, head, positive, derivationSteps(initial, steps, refutation.size));
}

// ─── Herbrand · Gilmore ───────────────────────────────────────────────────

function renderHerbrand(a, target = panel("herbrand")) {
  if (!a.ok) return showError(target, a);
  const c = a.mode === "consequence";
  const last = a.levels[a.levels.length - 1];
  const texts = {
    unsat: [c ? "ok" : "bad", t("fol.hb.unsat", { d: last.depth }) + t(c ? "logic.follows" : "fol.hb.setUnsat")],
    sat: [c ? "bad" : "ok", t("fol.hb.sat") + t(c ? "logic.notFollows" : "fol.hb.hasModel")],
    unknown: ["warn", t("fol.hb.unknown", { d: last.depth })],
    limit: ["warn", t("fol.hb.limit", { d: last.depth, n: last.instances })],
  };
  const [kind, text] = texts[a.result];
  const withEq = a.levels.some(l => l.lemmas > 0);         // equality: lemmas added to DPLL
  const table = el("table", { class: "tt words" },
    el("thead", {}, el("tr", {}, ["depth", "terms", "instances", "atoms", ...(withEq ? ["lemmas"] : []), "satCol"]
                                    .map(h => el("th", {}, t(`fol.hb.${h}`))))),
    el("tbody", {}, a.levels.map(l => el("tr", {},
      el("td", {}, l.depth), el("td", {}, l.terms), el("td", {}, l.instances), el("td", {}, l.atoms),
      withEq ? el("td", {}, l.lemmas ?? "—") : null,
      el("td", {}, l.satisfiable === null ? "—" : l.satisfiable ? "SAT" : "UNSAT")))));
  const lemmaPart = !a.total_lemmas ? [] : [
    el("div", { class: "kv" }, el("span", { class: "k" }, t("fol.hb.lemmasTitle", {
       more: a.total_lemmas > a.lemmas.length ? t("fol.hb.firstOf", { a: a.lemmas.length, b: a.total_lemmas }) : "" }))),
    el("ol", { class: "derivation" }, a.lemmas.map(l => el("li", {}, l)))];
  const more = a.total_instances > a.instances.length ? t("fol.hb.firstOfParen", { a: a.instances.length, b: a.total_instances }) : "";
  fill(target, verdict(kind, text), table,
       el("div", { class: "kv" }, el("span", { class: "k" }, t("fol.hb.universe")),
          el("span", { class: "formula" }, `{${a.universe.join(", ")}}`)),
       el("div", { class: "kv" }, el("span", { class: "k" }, t("fol.hb.groundInstances", { more }))),
       el("ol", { class: "derivation" }, a.instances.map(i => el("li", {}, `${i.instance}   ⇝   ${i.propositional}`))),
       lemmaPart);
}

// ─── Start ────────────────────────────────────────────────────────────────

if (document.body.dataset.page === "fol") {
  panels = Widgets.analyzerPanels({ logic: "FOL", ids: ["panel-a", "panel-b"], defaults: ["tableau", "resolution"],
                                    getData: () => currentInput, spec: { getStructure: () => structureBox.value } });
  input = setupInput({
    examples: FOL_EXAMPLES, analyze,
    onExample: example => { structureBox.value = example.structure || ""; },
  });
  panel("evaluate").addEventListener("click", evaluateStructure);
  panel("unify-form").addEventListener("submit", unify);
  checkServer();
  const params = new URLSearchParams(window.location.search);
  const loaded = inputFromURL(FOL_EXAMPLES, input.load);
  if (params.get("structure")) {                 // &structure=universe = {1, 2}; P = {1}   (statements separated by ;)
    structureBox.value = params.get("structure").split(";").map(s => s.trim()).filter(Boolean).join("\n");
  }
  if (params.get("unify_left") && params.get("unify_right")) {     // &unify_left=…&unify_right=…&unify_vars=x, y
    panel("unify-left").value = params.get("unify_left");
    panel("unify-right").value = params.get("unify_right");
    if (params.get("unify_vars") !== null) panel("unify-vars").value = params.get("unify_vars");
    unify({ preventDefault() {} });
  }
  if (loaded) analyze();
}

return { renderTableau, renderResolution, renderNormalForms, renderHerbrand, renderStructure, renderUnify, UNKNOWN_HELP };
})();
