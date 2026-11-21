"""An interactive page for exploring a Lean development: its proof graph and dependencies.

    bp = Blueprint(idx, "global_classical_solution", paper=paper, links=links)
    bp.to_html("vlasov_maxwell.html")          # one self-contained file; open in a browser

The page holds, for every theorem the target needs:

* where it sits: the **outline** (the dominator tree: what each lemma alone carries), a
  **map** of the whole development (the same tree drawn to scale, zoomable), and its
  **neighbourhood** in the citation graph (the theorems it uses, those that use it);
* what it says: the statement in words, the Lean signature, the definitions it uses, its
  paper link (author-given) or suggested passages;
* how it is proved: the proof as steps in words, the proof rewritten as a PyLeanX theorem
  (:func:`.structure.restructure`; the top-level steps as PyLeanX constructs citing the
  project's lemmas by full name), and the Lean source.

Everything is computed from the source text, as for :class:`~.blueprint.Blueprint`; the
page claims nothing Lean did not check. It loads no external resources (works offline);
for large developments, ``scripts=False`` / ``sources=False`` keep the file small.
"""

# ruff: noqa: E501  (the page template below is HTML/CSS/JS, kept readable as written)
from __future__ import annotations

import html
import json
from pathlib import Path
from typing import TYPE_CHECKING, Any

from .sketch import definition_words, sketch

if TYPE_CHECKING:
    from .blueprint import Blueprint


def explorer_data(bp: Blueprint, *, scripts: bool = True, sources: bool = True,
                  steps: bool = True, detail: int | None = None, max_steps: int = 400
                  ) -> dict[str, Any]:
    """The data the explorer page shows (also useful on its own, as JSON).

    Every theorem gets its place in the graph, its statement and signature; the proof in
    words (``steps``), the PyLeanX rewrite (``scripts``) and the Lean source (``sources``)
    go to the ``detail`` theorems carrying the largest parts (all by default)."""
    from .blueprint import RESULTS, _lean_signature, short_name
    from .structure import restructure

    idom = bp.dominators()
    weights = bp.weights()
    names = sorted(bp.nodes, key=lambda n: (n != bp.target, -weights.get(n, 0),
                                            bp.nodes[n].depth, n))
    ix = {n: k for k, n in enumerate(names)}
    defs: list[str] = []
    dix: dict[str, int] = {}
    file_lines: dict[str, list[str]] = {}

    def source_of(d: Any) -> str:
        if not d.file:          # indexed from text: the declaration as parsed
            body = d.body.strip("\n")
            return f"{_lean_signature(d)} :=" + (f"\n{body}" if "\n" in body else
                                                  f" {body.strip()}")
        if d.file not in file_lines:
            try:
                file_lines[d.file] = Path(d.file).read_text(encoding="utf-8").split("\n")
            except OSError:
                file_lines[d.file] = []
        return "\n".join(file_lines[d.file][d.line - 1:d.end_line]).rstrip()

    total = weights.get(bp.target, 1) or 1
    nodes: list[dict[str, Any]] = []
    for k, n in enumerate(names):
        node = bp.nodes[n]
        d = node.decl
        full = detail is None or k < detail
        for dn in node.definitions:
            if dn not in dix:
                dix[dn] = len(defs)
                defs.append(dn)
        item: dict[str, Any] = {
            "n": n, "s": node.short, "m": d.module, "l": d.line, "z": d.size,
            "d": node.depth, "sup": node.support,
            "w": weights.get(n, 0), "share": round(weights.get(n, 0) / total, 4),
            "dom": ix.get(idom.get(n, ""), -1) if n != bp.target else -1,
            "u": [ix[u] for u in node.uses if u in ix],
            "ub": [ix[u] for u in node.used_by if u in ix],
            "df": [dix[dn] for dn in node.definitions],
            "words": node.words(), "sig": _lean_signature(d),
            "link": node.link, "doc": d.doc,
        }
        if d.kind == RESULTS:        # several main theorems: the node that holds them
            item["steps"] = [[str(j + 1), bp.nodes[t].short + ": " + bp.nodes[t].words(),
                              0, "cite", [ix[t]]] for j, t in enumerate(bp.targets)]
            item["sig"] = "\n".join(bp.targets)
            item["virtual"] = 1
            nodes.append(item)
            continue
        if steps and full:
            out: list[list[Any]] = []
            for s in sketch(d, bp.index):
                for t in s.walk():
                    if t.words and len(out) < max_steps:
                        out.append([t.number, t.words, t.line, t.kind,
                                    [ix[c] for c in t.cites if c in ix]])
            item["steps"] = out
        if scripts and full:
            try:
                r = restructure(d, bp.index)
                a, b = r.coverage()
                item["py"] = r.script
                item["pyinfo"] = [a, b, r.notes]
            except Exception as e:  # noqa: BLE001 - shown on the page
                item["pyerr"] = f"{type(e).__name__}: {e}"
        if sources and full:
            item["src"] = source_of(d)
        nodes.append(item)
    definitions = []
    for dn in defs:
        d = bp.index.decls[dn]
        definitions.append({"n": dn, "s": short_name(dn), "k": d.kind, "m": d.module,
                            "l": d.line, "words": definition_words(d),
                            "sig": _lean_signature(d)})
    st = bp.stats()
    paper = None
    if bp.paper is not None:
        paper = {"links": [[ix[n], lab, (b.where + (": " + b.title if b.title else ""))
                            if (b := bp.block(lab)) is not None else ""]
                           for n, lab in bp.links.items() if n in ix]}
    unused = sum(1 for d in bp.index if d.kind == "theorem" and d.name not in bp.nodes)
    return {"target": 0, "stats": st, "nodes": nodes, "defs": definitions,
            "paper": paper, "overview": {k: v for k, v in bp.index.overview().items()
                                         if k != "kinds"},
            "unused": unused,
            "modules": sorted({d.module for d in bp.index})}


def explorer_html(bp: Blueprint, *, title: str = "", scripts: bool = True,
                  sources: bool = True, steps: bool = True, detail: int | None = None
                  ) -> str:
    """The explorer page (one self-contained HTML document); see :func:`explorer_data`."""
    data = explorer_data(bp, scripts=scripts, sources=sources, steps=steps, detail=detail)
    name = title or bp.title or f"Proof of {bp.nodes[bp.target].short}"
    blob = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    return (_TEMPLATE.replace("__TITLE__", html.escape(name))
            .replace("__DATA__", blob))


_TEMPLATE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>__TITLE__</title>
<style>
:root {
  --bg: #fbfaf7; --panel: #ffffff; --ink: #1d2025; --muted: #646b75; --line: #e3e1da;
  --accent: #2f5fd0; --accent-soft: #e8eefc; --code: #f4f2ec; --sel: #ffcf4a;
  --p0: #4c78a8; --p1: #f58518; --p2: #54a24b; --p3: #b279a2; --p4: #e45756;
  --p5: #72b7b2; --p6: #9d755d; --p7: #eeca3b; --p8: #ff9da6; --p9: #bab0ac;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --bg: #15171b; --panel: #1d2026; --ink: #e8e6e1; --muted: #9aa1ab; --line: #30343c;
    --accent: #8fb0ff; --accent-soft: #24304a; --code: #23262d; --sel: #b8901c;
  }
}
:root[data-theme="dark"] {
  --bg: #15171b; --panel: #1d2026; --ink: #e8e6e1; --muted: #9aa1ab; --line: #30343c;
  --accent: #8fb0ff; --accent-soft: #24304a; --code: #23262d; --sel: #b8901c;
}
* { box-sizing: border-box; }
body { margin: 0; background: var(--bg); color: var(--ink);
  font: 14px/1.5 system-ui, -apple-system, "Segoe UI", Roboto, sans-serif; }
header { padding: 12px 16px; border-bottom: 1px solid var(--line); background: var(--panel);
  display: flex; flex-wrap: wrap; gap: 8px 16px; align-items: center; }
header h1 { font-size: 17px; margin: 0; }
header .stats { color: var(--muted); font-size: 13px; }
#search { flex: 1 1 220px; max-width: 420px; padding: 6px 10px; border: 1px solid var(--line);
  border-radius: 6px; background: var(--bg); color: var(--ink); font: inherit; }
#results { position: absolute; z-index: 5; background: var(--panel); border: 1px solid var(--line);
  border-radius: 6px; max-height: 360px; overflow: auto; min-width: 320px; display: none;
  box-shadow: 0 6px 20px rgba(0,0,0,.15); }
#results div { padding: 4px 10px; cursor: pointer; }
#results div:hover, #results div.on { background: var(--accent-soft); }
main { display: grid; grid-template-columns: minmax(240px, 320px) minmax(0, 1fr); gap: 0;
  min-height: calc(100vh - 60px); }
aside { border-right: 1px solid var(--line); background: var(--panel); overflow: auto;
  max-height: calc(100vh - 60px); position: sticky; top: 0; }
.tabs { display: flex; gap: 2px; border-bottom: 1px solid var(--line); padding: 0 8px;
  flex-wrap: wrap; }
.tabs button { border: 0; background: none; color: var(--muted); padding: 8px 10px;
  cursor: pointer; font: inherit; border-bottom: 2px solid transparent; }
.tabs button.on { color: var(--ink); border-bottom-color: var(--accent); }
.pane { display: none; padding: 8px 10px 16px; }
.pane.on { display: block; }
.tree ul { list-style: none; margin: 0; padding-left: 14px; }
.tree > ul { padding-left: 0; }
.tree li { margin: 1px 0; }
.row { display: flex; align-items: center; gap: 4px; cursor: pointer; border-radius: 4px;
  padding: 1px 4px; }
.row:hover { background: var(--accent-soft); }
.row.on { background: var(--sel); color: #111; }
.tog { width: 14px; color: var(--muted); flex: none; text-align: center; }
.nm { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; flex: 1; }
.bar { flex: none; width: 36px; height: 6px; background: var(--line); border-radius: 3px;
  overflow: hidden; }
.bar i { display: block; height: 100%; }
.pct { flex: none; width: 34px; text-align: right; color: var(--muted); font-size: 12px; }
section.view { padding: 12px 16px; min-width: 0; }
.card { background: var(--panel); border: 1px solid var(--line); border-radius: 8px;
  padding: 12px 14px; margin-bottom: 12px; }
.card h2 { font-size: 13px; text-transform: uppercase; letter-spacing: .04em; color: var(--muted);
  margin: 0 0 8px; font-weight: 600; display: flex; justify-content: space-between; gap: 8px;
  align-items: center; flex-wrap: wrap; }
.card h2 small { text-transform: none; letter-spacing: 0; font-weight: 400; }
svg { display: block; width: 100%; height: auto; }
svg text { font: 12px system-ui, sans-serif; fill: var(--ink); pointer-events: none; }
svg .box { cursor: pointer; }
svg .box rect { stroke: var(--line); }
svg .box:hover rect { stroke: var(--accent); stroke-width: 2; }
svg .edge { fill: none; stroke: var(--muted); stroke-opacity: .45; }
.title { font-size: 20px; font-weight: 650; margin: 0 0 2px; word-break: break-word; }
.meta { color: var(--muted); font-size: 13px; }
.chips { display: flex; flex-wrap: wrap; gap: 6px; margin: 8px 0; }
.chip { background: var(--accent-soft); border-radius: 10px; padding: 1px 9px; font-size: 12px; }
.crumbs { font-size: 13px; color: var(--muted); margin: 6px 0; line-height: 1.8; }
a, .lnk { color: var(--accent); cursor: pointer; text-decoration: none; }
a:hover, .lnk:hover { text-decoration: underline; }
code, pre { font: 12.5px/1.45 ui-monospace, SFMono-Regular, Consolas, monospace; }
code { background: var(--code); padding: 0 3px; border-radius: 3px; }
pre { background: var(--code); padding: 10px 12px; border-radius: 6px; overflow: auto;
  max-height: 520px; margin: 6px 0; white-space: pre; }
.words { font-size: 15px; margin: 6px 0 10px; }
ol.steps { margin: 4px 0; padding-left: 0; list-style: none; }
ol.steps li { margin: 3px 0; padding-left: calc(var(--lv) * 18px); }
ol.steps .num { color: var(--muted); font-variant-numeric: tabular-nums; margin-right: 6px; }
ol.steps .ln { color: var(--muted); font-size: 11px; margin-left: 6px; }
.k { display: inline-block; font-size: 10.5px; border-radius: 3px; padding: 0 5px; margin-right: 5px;
  background: var(--code); color: var(--muted); text-transform: uppercase; }
.note { color: var(--muted); font-size: 13px; }
.cols { display: grid; grid-template-columns: 1fr 1fr; gap: 12px; }
.list div { padding: 2px 0; }
button.small { font: inherit; font-size: 12px; padding: 2px 8px; border: 1px solid var(--line);
  border-radius: 5px; background: var(--panel); color: var(--ink); cursor: pointer; }
@media (max-width: 820px) {
  main { grid-template-columns: 1fr; }
  aside { position: static; max-height: 46vh; border-right: 0; border-bottom: 1px solid var(--line); }
  .cols { grid-template-columns: 1fr; }
}
</style>
</head>
<body>
<header>
  <h1 id="h1"></h1>
  <span class="stats" id="stats"></span>
  <span style="position:relative;flex:1 1 220px;max-width:420px">
    <input id="search" placeholder="Search theorems…  (/)" autocomplete="off" style="width:100%">
    <div id="results"></div>
  </span>
  <button class="small" id="theme" title="Switch light/dark">◐</button>
</header>
<main>
<aside>
  <div class="tabs" id="ltabs">
    <button data-p="outline" class="on">Outline</button>
    <button data-p="files">Files</button>
    <button data-p="found">Foundations</button>
    <button data-p="info">About</button>
  </div>
  <div class="pane tree on" id="p-outline"></div>
  <div class="pane" id="p-files"></div>
  <div class="pane" id="p-found"></div>
  <div class="pane" id="p-info"></div>
</aside>
<section class="view">
  <div class="card">
    <h2><span>Map of the development <small id="mapnote"></small></span>
      <span><button class="small" id="up">▲ up</button> <button class="small" id="home">⌂ top</button></span></h2>
    <svg id="map"></svg>
  </div>
  <div class="card">
    <h2><span>Neighbourhood <small>used by ← this → uses</small></span></h2>
    <svg id="graph"></svg>
  </div>
  <div class="card" id="detail"></div>
</section>
</main>
<script id="data" type="application/json">__DATA__</script>
<script>
"use strict";
const D = JSON.parse(document.getElementById("data").textContent);
const N = D.nodes, DEFS = D.defs;
const $ = s => document.querySelector(s);
const esc = s => String(s ?? "").replace(/[&<>"]/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]));
const kids = N.map(() => []);
N.forEach((n, i) => { if (n.dom >= 0) kids[n.dom].push(i); });
kids.forEach(k => k.sort((a, b) => N[b].w - N[a].w));
const MAIN = N[0].virtual ? `the ${N[0].u.length} main theorems` : "the main theorem";
// colour by part: the child of the main theorem a node lies under
const part = N.map(() => -1);
kids[0].forEach((c, k) => { const st = [c]; while (st.length) { const x = st.pop(); part[x] = k; st.push(...kids[x]); } });
const PAL = ["--p0","--p1","--p2","--p3","--p4","--p5","--p6","--p7","--p8","--p9"];
const color = i => i === 0 ? "var(--accent)" : part[i] < 0 ? "var(--line)" :
  `var(${PAL[part[i] % PAL.length]})`;
let cur = 0, focus = 0;

const md = (s, cites) => {
  let h = esc(s).replace(/`([^`]+)`/g, "<code>$1</code>");
  (cites || []).forEach(c => {
    const tag = "[" + N[c].n.split(".").pop() + "]";
    h = h.replace(esc(tag), `<span class="lnk" data-i="${c}">${esc(N[c].s)}</span>`);
  });
  return h;
};
const lnk = i => `<span class="lnk" data-i="${i}">${esc(N[i].s)}</span>`;
const pct = x => x >= 0.995 ? "100%" : x >= 0.01 ? Math.round(x * 100) + "%" : x > 0 ? "<1%" : "";

// ---------------- header
$("#h1").textContent = document.title;
const S = D.stats, O = D.overview;
$("#stats").textContent = `${S.theorems} theorems in ${S.files} files (${S.lines.toLocaleString()} lines) needed; chains up to ${S.depth} deep`;

// ---------------- outline (dominator tree)
function treeNode(i, open) {
  const li = document.createElement("li");
  const has = kids[i].length > 0;
  li.innerHTML = `<div class="row" data-i="${i}"><span class="tog">${has ? (open ? "▾" : "▸") : ""}</span>` +
    `<span class="nm" title="${esc(N[i].n)}">${esc(N[i].s)}</span>` +
    `<span class="bar"><i style="width:${Math.max(2, N[i].share * 100)}%;background:${color(i)}"></i></span>` +
    `<span class="pct">${pct(N[i].share)}</span></div>`;
  if (has && open) li.appendChild(treeList(i));
  return li;
}
function treeList(i, all) {
  const ul = document.createElement("ul");
  const big = kids[i].filter(c => all || N[c].share >= 0.005), small = kids[i].length - big.length;
  big.forEach(c => ul.appendChild(treeNode(c, false)));
  if (small > 0 && big.length) {        // the many small parts, behind one row
    const li = document.createElement("li");
    li.innerHTML = `<div class="row more" data-more="${i}"><span class="tog">+</span><span class="nm note">${small} smaller part${small > 1 ? "s" : ""} (each &lt;0.5%)</span></div>`;
    ul.appendChild(li);
  } else if (small > 0) kids[i].forEach(c => ul.appendChild(treeNode(c, false)));
  return ul;
}
function buildOutline() {
  const p = $("#p-outline");
  p.innerHTML = `<p class="note">Each lemma carries the part of the development used only through it (its share of all lines). Click ▸ to open.</p>`;
  const ul = document.createElement("ul");
  ul.appendChild(treeNode(0, true));
  p.appendChild(ul);
}
$("#p-outline").addEventListener("click", e => {
  const row = e.target.closest(".row"); if (!row) return;
  if (row.dataset.more !== undefined) {          // show the small parts too
    const ul = row.parentElement.parentElement;
    ul.replaceWith(treeList(+row.dataset.more, true));
    return;
  }
  const i = +row.dataset.i, li = row.parentElement;
  if (e.target.classList.contains("tog")) {
    const sub = li.querySelector(":scope > ul");
    if (sub) { sub.remove(); row.firstChild.textContent = "▸"; }
    else if (kids[i].length) { li.appendChild(treeList(i)); row.firstChild.textContent = "▾"; }
    return;
  }
  select(i, true);
});
function revealInOutline(i) {
  const chain = []; for (let x = i; x >= 0; x = N[x].dom) chain.unshift(x);
  let li = $("#p-outline > ul > li");
  for (let k = 1; k < chain.length && li; k++) {
    const row = li.querySelector(":scope > .row");
    if (!row) break;
    let sub = li.querySelector(":scope > ul");
    if (!sub) { sub = treeList(chain[k - 1]); li.appendChild(sub); row.firstChild.textContent = "▾"; }
    let next = [...sub.children].find(c => +c.firstChild.dataset.i === chain[k]);
    if (!next && sub.querySelector(":scope > li > .more")) {   // inside the small parts
      const full = treeList(chain[k - 1], true); sub.replaceWith(full); sub = full;
      next = [...sub.children].find(c => +c.firstChild.dataset.i === chain[k]);
    }
    li = next;
  }
  document.querySelectorAll("#p-outline .row.on").forEach(r => r.classList.remove("on"));
  const r = li && li.querySelector(":scope > .row");
  if (r) { r.classList.add("on"); r.scrollIntoView({block: "nearest"}); }
}

// ---------------- files, foundations, about
function buildSide() {
  const byMod = {};
  N.forEach((n, i) => { if (!n.virtual) (byMod[n.m] = byMod[n.m] || []).push(i); });
  const mods = Object.keys(byMod).sort((a, b) => byMod[b].reduce((s, i) => s + N[i].z, 0) - byMod[a].reduce((s, i) => s + N[i].z, 0));
  $("#p-files").innerHTML = `<p class="note">Files with theorems ${MAIN} needs, largest first.</p>` +
    mods.map(m => `<details><summary>${esc(m.split(".").slice(-2).join("."))} <span class="note">(${byMod[m].length})</span></summary>` +
      `<div class="list" style="padding-left:12px">${byMod[m].sort((a, b) => N[a].l - N[b].l).map(i => `<div>${lnk(i)} <span class="note">l.${N[i].l}</span></div>`).join("")}</div></details>`).join("");
  const found = N.map((n, i) => i).filter(i => i).sort((a, b) => N[b].sup - N[a].sup || N[b].z - N[a].z).slice(0, 40);
  $("#p-found").innerHTML = `<p class="note">The lemmas the largest part of the development depends on (number of theorems that need each).</p>` +
    found.map(i => `<div class="row" data-i="${i}"><span class="nm">${esc(N[i].s)}</span><span class="pct" style="width:44px">${N[i].sup}</span></div>`).join("");
  let info = `<p><b>${S.theorems}</b> of the indexed theorems are needed for ${MAIN}; ${D.unused} are not.</p>` +
    `<p>Indexed: ${O.files} files, ${O.declarations} declarations, ${O.lines.toLocaleString()} lines.</p>`;
  info += O.sorry.length ? `<p><b>Unfinished proofs</b> (<code>sorry</code>/<code>admit</code>): ${O.sorry.map(esc).join(", ")}</p>` : `<p>No <code>sorry</code> or <code>admit</code> in the indexed source.</p>`;
  info += O.axioms.length ? `<p><b>Axioms declared</b>: ${O.axioms.map(esc).join(", ")}</p>` : `<p>The indexed source declares no axioms.</p>`;
  if (D.paper && D.paper.links.length) info += `<p><b>Paper links</b> (given by the blueprint's author):</p>` +
    D.paper.links.map(([i, lab, where]) => `<div>${lnk(i)} ↔ <code>${esc(lab)}</code> <span class="note">${esc(where)}</span></div>`).join("");
  info += `<p class="note">Read from the Lean source by PyLeanX. Lean checked the development when it was built; this page is a map of what it checked, not a verification. The PyLeanX tab of a theorem is a rewrite of its proof that Lean can check again (<code>Restructured.verify()</code>).</p>`;
  $("#p-info").innerHTML = info;
}
document.querySelectorAll("#ltabs button").forEach(b => b.onclick = () => {
  document.querySelectorAll("#ltabs button").forEach(x => x.classList.toggle("on", x === b));
  document.querySelectorAll("aside .pane").forEach(p => p.classList.toggle("on", p.id === "p-" + b.dataset.p));
});

// ---------------- map: the dominator tree to scale (icicle)
function drawMap() {
  const svg = $("#map"), W = Math.max(320, svg.clientWidth || 900), RH = 26, LV = 5;
  const rows = [];
  (function lay(i, x0, x1, lv) {
    if (lv >= LV || x1 - x0 < 1.5) return;
    rows.push([i, x0, x1, lv]);
    let x = x0; const tot = N[i].w || 1;
    let inner = 0; kids[i].forEach(c => inner += N[c].w);
    const scale = (x1 - x0) * (inner / tot) / (inner || 1);
    kids[i].forEach(c => { const w = N[c].w * scale; lay(c, x, x + w, lv + 1); x += w; });
  })(focus, 0, W, 0);
  const H = RH * Math.min(LV, 1 + Math.max(...rows.map(r => r[3])));
  svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
  svg.innerHTML = rows.map(([i, x0, x1, lv]) => {
    const w = x1 - x0, on = i === cur;
    const label = w > 46 ? `<text x="${x0 + 4}" y="${lv * RH + 17}">${esc(fit(N[i].s, w - 8))}</text>` : "";
    return `<g class="box" data-i="${i}"><title>${esc(N[i].n)} — ${pct(N[i].share)} of the development</title>` +
      `<rect x="${x0 + .5}" y="${lv * RH + .5}" width="${Math.max(0, w - 1)}" height="${RH - 2}" rx="3" ` +
      `fill="${color(i)}" fill-opacity="${on ? 1 : 0.35}" ${on ? 'stroke="var(--ink)" stroke-width="2"' : ""}/>${label}</g>`;
  }).join("");
  $("#mapnote").textContent = focus ? `— inside ${N[focus].s}` : "— width = share of all lines; click to zoom";
}
const fit = (s, px) => { const n = Math.floor(px / 6.6); return s.length <= n ? s : n > 2 ? s.slice(0, n - 1) + "…" : ""; };
$("#map").addEventListener("click", e => {
  const g = e.target.closest(".box"); if (!g) return;
  const i = +g.dataset.i; focus = (i === focus && N[i].dom >= 0) ? N[i].dom : (kids[i].length ? i : focus);
  select(i, false);
});
$("#up").onclick = () => { if (N[focus].dom >= 0) { focus = N[focus].dom; drawMap(); } };
$("#home").onclick = () => { focus = 0; select(0, true); };

// ---------------- neighbourhood graph
function drawGraph() {
  const svg = $("#graph"), W = Math.max(320, svg.clientWidth || 900);
  const n = N[cur], MAX = 12, BH = 24, GAP = 6;
  const rank = (a, b) => N[b].w - N[a].w || N[b].sup - N[a].sup;
  const L = [...n.ub].sort(rank), R = [...n.u].sort(rank);
  const narrow = W < 560, cw = narrow ? W / 3 - 8 : Math.min(260, W / 3 - 20);
  const xs = [4, W / 2 - cw / 2, W - cw - 4];
  const col = (arr, k) => { const shown = arr.slice(0, MAX); return shown.map((i, j) => [i, xs[k], 8 + j * (BH + GAP)]).concat(
    arr.length > MAX ? [[-arr.length + MAX, xs[k], 8 + MAX * (BH + GAP)]] : []); };
  const lc = col(L, 0), rc = col(R, 2);
  const rowsN = Math.max(lc.length, rc.length, 1), H = 16 + rowsN * (BH + GAP);
  const cy = Math.max(8, H / 2 - BH / 2);
  svg.setAttribute("viewBox", `0 0 ${W} ${H}`);
  let s = "";
  const edge = (x1, y1, x2, y2) => { const m = (x1 + x2) / 2; s += `<path class="edge" d="M${x1},${y1} C${m},${y1} ${m},${y2} ${x2},${y2}"/>`; };
  lc.forEach(([i, x, y]) => { if (i >= 0) edge(x + cw, y + BH / 2, xs[1], cy + BH / 2); });
  rc.forEach(([i, x, y]) => { if (i >= 0) edge(xs[1] + cw, cy + BH / 2, x, y + BH / 2); });
  const box = (i, x, y, main) => {
    if (i < 0) { s += `<text x="${x + 6}" y="${y + 16}" style="fill:var(--muted)">+${-i} more</text>`; return; }
    s += `<g class="box" data-i="${i}"><title>${esc(N[i].n)}</title><rect x="${x}" y="${y}" width="${cw}" height="${BH}" rx="5" ` +
      `fill="${main ? "var(--sel)" : "var(--panel)"}" ${main ? "" : `style="stroke:${color(i)}"`}/>` +
      `<rect x="${x}" y="${y}" width="5" height="${BH}" rx="2" fill="${color(i)}"/>` +
      `<text x="${x + 10}" y="${y + 16}" ${main ? 'style="fill:#111;font-weight:600"' : ""}>${esc(fit(N[i].s, cw - 16))}</text></g>`;
  };
  lc.forEach(([i, x, y]) => box(i, x, y, false));
  rc.forEach(([i, x, y]) => box(i, x, y, false));
  box(cur, xs[1], cy, true);
  if (!L.length) s += `<text x="${xs[0]}" y="${cy + 16}" style="fill:var(--muted)">${cur === 0 ? "(the top)" : N[cur].d === 1 && N[0].virtual ? "(a main theorem)" : "(no users)"}</text>`;
  if (!R.length) s += `<text x="${xs[2]}" y="${cy + 16}" style="fill:var(--muted)">(cites no project theorem)</text>`;
  svg.innerHTML = s;
}
$("#graph").addEventListener("click", e => { const g = e.target.closest(".box"); if (g) select(+g.dataset.i, true); });

// ---------------- detail
let dtab = "steps";
function detail() {
  const n = N[cur];
  const chain = []; for (let x = n.dom; x >= 0; x = N[x].dom) chain.unshift(x);
  let h = `<div class="title">${esc(n.s)}</div><div class="meta">${n.virtual ? "the development's main theorems, together" : esc(n.n) + " — " + esc(n.m) + ", line " + n.l}</div>`;
  h += `<div class="chips"><span class="chip">${n.z} lines</span>` +
    (cur ? `<span class="chip">needed by ${n.sup} theorem${n.sup === 1 ? "" : "s"}</span>` : "") +
    `<span class="chip">carries ${pct(n.share) || "0%"} of the development</span>` +
    `<span class="chip">uses ${n.u.length} · used by ${n.ub.length}</span>` +
    (n.link ? `<span class="chip">paper: ${esc(n.link)}</span>` : "") + `</div>`;
  if (chain.length) h += `<div class="crumbs">Every chain of citations from ${MAIN} passes through: ${chain.map(lnk).join(" › ")} › <b>${esc(n.s)}</b></div>`;
  if (n.doc) h += `<p class="note">${esc(n.doc)}</p>`;
  h += `<div class="words">${md(n.words)}</div><pre>${esc(n.sig)}</pre>`;
  if (n.df.length) h += `<details><summary>Definitions its statement uses (${n.df.length})</summary>` +
    n.df.map(k => `<p><b>${esc(DEFS[k].s)}</b> <span class="note">(${esc(DEFS[k].k)}, ${esc(DEFS[k].m)} l.${DEFS[k].l})</span>: ${md(DEFS[k].words || "")}</p><pre>${esc(DEFS[k].sig)}</pre>`).join("") + `</details>`;
  const tabs = [["steps", "Proof in words"], ["py", "PyLeanX"], ["src", "Lean source"], ["deps", "Uses / used by"]]
    .filter(([k]) => k !== "py" || n.py || n.pyerr).filter(([k]) => k !== "src" || n.src).filter(([k]) => k !== "steps" || n.steps);
  if (!n.steps && !n.py && !n.src) tabs.unshift(["none", "Proof"]);
  if (!tabs.some(([k]) => k === dtab)) dtab = tabs[0][0];
  h += `<div class="tabs" id="dtabs" style="margin-top:12px;padding:0">` + tabs.map(([k, t]) => `<button data-t="${k}" class="${k === dtab ? "on" : ""}">${t}</button>`).join("") + `</div><div id="dbody" style="padding-top:8px"></div>`;
  $("#detail").innerHTML = h;
  dbody();
}
function dbody() {
  const n = N[cur]; let h = "";
  if (dtab === "none") {
    h = `<p class="note">Details of this theorem were not included in the page (it was written with a <code>detail</code> limit); <code>Blueprint.explain</code> and <code>Blueprint.restructure</code> give them.</p>`;
  } else if (dtab === "steps") {
    h = `<p class="note">The proof as written, step by step (read from the source; what a step proves is shown when the source states it).</p><ol class="steps">` +
      n.steps.map(([num, w, line, kind, cites]) => `<li style="--lv:${num.split(".").length - 1}"><span class="num">${esc(num)}.</span><span class="k">${esc(kind)}</span>${md(w, cites)}${line ? `<span class="ln">l.${line}</span>` : ""}</li>`).join("") + `</ol>`;
  } else if (dtab === "py") {
    if (n.pyerr) h = `<p class="note">Not rewritten: ${esc(n.pyerr)}</p>`;
    else {
      const [a, b, notes] = n.pyinfo;
      h = `<p class="note">The theorem as a PyLeanX theorem: its statement, and its proof's top-level steps as PyLeanX constructs (${a} of ${b} steps; the others, and each step's own proof, stay Lean text). Run it with Python; <code>theorem.verify()</code> lets Lean check it against the compiled library.</p>` +
        (notes.length ? `<p class="note">Note: ${notes.map(esc).join("; ")}</p>` : "") +
        `<button class="small" id="copy">Copy</button><pre id="pysrc">${esc(n.py)}</pre>`;
    }
  } else if (dtab === "src") {
    h = `<pre>${esc(n.src)}</pre>`;
  } else {
    const list = (arr, title) => `<div><b>${title}</b> (${arr.length})<div class="list">${arr.slice().sort((a, b) => N[b].w - N[a].w).map(i => `<div>${lnk(i)} <span class="note">${pct(N[i].share)}</span></div>`).join("") || '<div class="note">none</div>'}</div></div>`;
    h = `<div class="cols">${list(n.u, "Uses")}${list(n.ub, "Used by")}</div>`;
  }
  $("#dbody").innerHTML = h;
  const c = $("#copy"); if (c) c.onclick = () => { navigator.clipboard && navigator.clipboard.writeText(n.py); c.textContent = "Copied"; };
}
$("#detail").addEventListener("click", e => {
  const t = e.target.closest("#dtabs button");
  if (t) { dtab = t.dataset.t; document.querySelectorAll("#dtabs button").forEach(b => b.classList.toggle("on", b === t)); dbody(); }
});

// ---------------- selection, links, search
function select(i, refocus) {
  cur = i;
  if (refocus) {           // show the node in the map: focus on its parent part
    let f = N[i].dom >= 0 ? N[i].dom : 0, lv = 0;
    for (let x = f; x >= 0 && lv < 0; x = N[x].dom) lv++;
    focus = kids[i].length ? (N[i].dom >= 0 ? N[i].dom : i) : f;
  }
  drawMap(); drawGraph(); detail(); revealInOutline(i);
  try { history.replaceState(null, "", "#" + encodeURIComponent(N[i].n)); } catch (e) {}
}
document.body.addEventListener("click", e => {
  const a = e.target.closest(".lnk, #p-found .row");
  if (a && a.dataset.i !== undefined) { select(+a.dataset.i, true); window.scrollTo({top: 0, behavior: "smooth"}); }
});
const search = $("#search"), results = $("#results");
let hits = [], hk = 0;
function showHits() {
  results.style.display = hits.length ? "block" : "none";
  results.innerHTML = hits.map((i, k) => `<div data-i="${i}" class="${k === hk ? "on" : ""}">${esc(N[i].s)} <span class="note">${esc(N[i].m.split(".").pop())}</span></div>`).join("");
}
search.addEventListener("input", () => {
  const q = search.value.trim().toLowerCase(); hk = 0;
  if (!q) { hits = []; showHits(); return; }
  const sc = i => { const s = N[i].s.toLowerCase(); return s === q ? 0 : s.startsWith(q) ? 1 : s.includes(q) ? 2 : 3; };
  hits = N.map((n, i) => i).filter(i => N[i].n.toLowerCase().includes(q)).sort((a, b) => sc(a) - sc(b) || N[b].w - N[a].w).slice(0, 30);
  showHits();
});
search.addEventListener("keydown", e => {
  if (e.key === "ArrowDown") { hk = Math.min(hk + 1, hits.length - 1); showHits(); e.preventDefault(); }
  else if (e.key === "ArrowUp") { hk = Math.max(hk - 1, 0); showHits(); e.preventDefault(); }
  else if (e.key === "Enter" && hits.length) { select(hits[hk], true); hits = []; showHits(); search.blur(); }
  else if (e.key === "Escape") { hits = []; showHits(); search.blur(); }
});
results.addEventListener("mousedown", e => { const d = e.target.closest("[data-i]"); if (d) { select(+d.dataset.i, true); hits = []; showHits(); } });
document.addEventListener("keydown", e => { if (e.key === "/" && document.activeElement !== search) { search.focus(); e.preventDefault(); } });
$("#theme").onclick = () => {
  const r = document.documentElement, dark = r.dataset.theme ? r.dataset.theme === "dark" : matchMedia("(prefers-color-scheme: dark)").matches;
  r.dataset.theme = dark ? "light" : "dark";
};
window.addEventListener("resize", () => { drawMap(); drawGraph(); });

buildOutline(); buildSide();
const start = decodeURIComponent(location.hash.slice(1));
const si = N.findIndex(n => n.n === start);
select(si >= 0 ? si : 0, true);
</script>
</body>
</html>
"""


__all__ = ["explorer_data", "explorer_html"]
