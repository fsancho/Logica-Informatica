// JuLIus widgets for the pages of the course (markdeep): the loader.
//
// A page writes a block like
//
//   ~~~~ none julius
//   tools: tree, table, models
//   formula: ¬(¬(p ∨ q) → (¬r ∧ s))
//   ~~~~
//
// and this script turns it into a widget (web/static/widgets.js) where the formula can be edited and analysed by a
// JuLIus server running on the student's computer (web/start.bat). Without the server, the block is left as it is,
// with a note. The keys of a block are explained in embed/README.md (formula, premises, conclusion, parameters,
// structure, strategy, depth, logic, tools; left, right and variables for unification).
//
// `julia embed/build.jl <folder>` copies next to this file the scripts of the web (texts.js, common.js, pl.js,
// fol.js, widgets.js), the fonts and julius-embed.css. The texts follow the language of the page (texts.js).

(function () {
  "use strict";

  const HERE = document.currentScript.src.replace(/[^/]*$/, "");
  const VERSION = "0.4.32";                          // (put by embed/build.jl: the version of the web)
  const file = name => `${HERE}${name}?v=${VERSION}`;      // so that the browser does not keep old copies
  window.JULIUS_API = window.JULIUS_API || "http://127.0.0.1:8000";
  const SERVER = window.JULIUS_API;

  const css = document.createElement("link");
  css.rel = "stylesheet";
  css.href = file("julius-embed.css");
  document.head.append(css);

  // Markdeep calls markdeepOptions.onLoad when the page is drawn (the blocks exist from then on).
  window.markdeepOptions = window.markdeepOptions || {};
  const previous = window.markdeepOptions.onLoad;
  window.markdeepOptions.onLoad = function () {
    if (previous) previous();
    start();
  };

  function loadScript(src) {
    return new Promise((resolve, reject) => {
      const s = document.createElement("script");
      s.src = src;
      s.onload = resolve;
      s.onerror = () => reject(new Error("could not load " + src));
      document.head.append(s);
    });
  }

  async function serverUp() {
    try {
      const r = await fetch(SERVER + "/api/health");
      return (await r.json()).ok === true;
    } catch {
      return false;
    }
  }

  async function start() {
    const blocks = [...document.querySelectorAll(".julius")].map(div => ({ div, pre: div.closest("pre") || div }));
    if (!blocks.length) return;
    await loadScript(file("texts.js"));                 // the texts (also for the note when there is no server)
    const up = await serverUp();
    const saved = !up && await loadSnapshot();           // without JuLIus: the answers saved next to the page, if any
    window.JULIUS_OFFLINE = !up;                         // (api() in common.js answers from them)
    if (up || saved) {
      for (const f of ["common.js", "pl.js", "fol.js", "widgets.js"]) await loadScript(file(f));
    }
    for (const { div, pre } of blocks) {
      if (/^\s*guided\s*:/im.test(div.textContent)) {          // a guided tool: it needs JuLIus (each step is checked)
        if (up) pre.replaceWith(guidedFrame(div.textContent));
        else pre.before(offlineNote("w.guidedOffline"));
        continue;
      }
      if (!up && !saved) { pre.before(offlineNote()); continue; }
      const spec = Widgets.readBlock(div.textContent);
      const widget = spec.left !== undefined || spec.right !== undefined ? Widgets.unifyWidget(spec) : Widgets.inputWidget(spec);
      if (!up) {                                         // saved results: say so; no link to a server that is not there
        widget.querySelector(".jw-head").after(el("div", { class: "jw-saved" }, t("w.saved")));
        const link = widget.querySelector(".jw-open");
        if (link) link.remove();
      }
      pre.replaceWith(el("div", { class: "jw" }, widget));          // .jw: the styles of JuLIus apply only inside
    }
    document.body.append(el("div", { class: "jw jw-overlay-host" }));   // where the graph window goes (common.js)
  }

  /**
   * The answers saved by embed/snapshot.jl next to the page: index.html → index.julius.js (it sets
   * window.JULIUS_SNAPSHOT). True if it was found.
   */
  async function loadSnapshot() {
    const page = window.location.pathname.split("/").pop() || "index.html";
    const name = page.replace(/\.html?$/i, "") + ".julius.js";
    try {
      await loadScript(`${name}?v=${encodeURIComponent(document.lastModified)}`);
      return !!window.JULIUS_SNAPSHOT;
    } catch {
      return false;
    }
  }

  function offlineNote(key = "w.offline") {
    const note = document.createElement("div");
    note.className = "jw-offline";
    const name = document.createElement("b");
    name.textContent = "JuLIus";
    note.append(name, " " + t(key));
    return note;
  }

  // ── Guided tools: their page of JuLIus in a frame (?embed=1: no top bar, one column, its height sent here) ──

  const GUIDED = { tableau: "/tableau", resolution: "/resolution", normalforms: "/normalforms", semantics: "/semantics" };

  /** A block with `guided: tableau | resolution | normalforms | semantics` and its input (the keys of the widgets). */
  function guidedFrame(text) {
    const spec = Widgets.readBlock(text);
    const kind = GUIDED[(spec.guided || "").toLowerCase()] ? spec.guided.toLowerCase() : "tableau";
    const split = Widgets.split;
    const formulas = spec.conclusion !== undefined ? spec.premises : (spec.formula ? split(spec.formula) : spec.premises);
    const q = new URLSearchParams({ embed: "1", theme: "light", lang: JULIUS_LANG });   // (the language of the page)
    if (kind === "tableau" || kind === "resolution") {
      if (formulas.length) q.set("premises", formulas.join(";"));
      if (spec.conclusion) q.set("conclusion", spec.conclusion);
      q.set("logic", spec.logic);
    } else if (kind === "normalforms") {
      if (formulas.length) q.set("formula", formulas[0]);
      if (spec.goal) q.set("goal", spec.goal.toLowerCase());
    } else {                                             // semantics: a structure and the sentences to evaluate in it
      if (spec.structure) q.set("structure", split(spec.structure).join(";"));
      formulas.forEach(f => q.append("formula", f));
    }
    if (spec.level) q.set("level", spec.level);
    const frame = el("iframe", { class: "jw-guided-frame", src: `${SERVER}${GUIDED[kind]}?${q.toString()}`,
                                 title: t(`w.guided.${kind}`), allow: "local-network-access", loading: "lazy" });
    window.addEventListener("message", e => {            // the page tells its height: the frame follows it
      if (e.source === frame.contentWindow && e.data && e.data.julius === "height") frame.style.height = `${e.data.height + 12}px`;
    });
    return el("div", { class: "jw" }, el("div", { class: "jw-widget jw-guided" },
      el("div", { class: "jw-head" }, el("span", { class: "jw-brand" }, el("span", { class: "logo", "aria-hidden": "true" }), "JuLIus"),
         el("span", { class: "jw-guided-title" }, t(`w.guided.${kind}`))),
      frame));
  }
})();
