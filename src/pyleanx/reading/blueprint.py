"""A Lean development explained top-down: from its main theorem to the lemmas it rests on.

    idx = SourceIndex.load("lean/OAI/Analysis/VlasovMaxwell", root="lean")
    bp = Blueprint(idx, "global_classical_solution", paper=Paper.from_tex("paper/main.tex"),
                   links={"global_classical_solution": "thm:global"})
    print(bp.to_markdown(depth=2))     # the proof of the development, in words
    bp.key_lemmas(10)                  # what most of the proof rests on
    bp.chain("global_classical_solution", "q_lipschitz")   # how a lemma is used

A blueprint is computed from the source text (:mod:`.source`): which declarations the
main theorem's proof cites, recursively; each one's statement in words, its proof as
steps (:mod:`.sketch`), the definitions its statement uses, and where it sits in a paper.

Paper correspondences are of two kinds, always shown apart:

* **links** given by the blueprint's author (``links={lean name: paper label}``): both
  sides are checked to exist, but no machine checks that they say the same thing;
* **suggestions** found by shared vocabulary (:meth:`Paper.connect`), with their score.

Nothing here is a verification. Lean checked the development when it was built; this is
a map of what it checked. For Lean's own account of a single proof (the goals at every
step, certificates for automation), elaborate it with :func:`pyleanx.reading.read_lean`
and attach the reading (:meth:`Blueprint.attach`).
"""

from __future__ import annotations

import json
import re
from collections import Counter
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .paper import Connection, Paper
from .sketch import SketchStep, definition_words, sketch, sketch_text, statement_words
from .source import Declaration, SourceIndex

_STRUCTURAL = ("def", "structure", "inductive", "opaque", "field", "instance")
#: the kind of the extra node that stands for several main theorems together
RESULTS = "results"


@dataclass
class _Described:
    """What :meth:`Paper.connect` reads of a declaration."""

    name: str
    statement: str
    used: tuple[str, ...] = ()


@dataclass(frozen=True)
class OutlineItem:
    level: int
    name: str
    lines: int              # lines of the part of the development only it needs
    via: tuple[str, ...]    # theorems merged into this item (each carries most of it)
    share: float            # lines / lines of the whole development

    @property
    def last(self) -> str:
        return self.via[-1] if self.via else self.name


@dataclass
class Node:
    """One theorem of the blueprint."""

    decl: Declaration
    depth: int                                   # distance from the target
    uses: tuple[str, ...]                        # project theorems its proof cites
    definitions: tuple[str, ...]                 # project definitions its statement uses
    used_by: list[str] = field(default_factory=list)
    support: int = 0                             # theorems of the blueprint that need it
    link: str = ""                               # author's paper label
    suggestions: list[Connection] = field(default_factory=list)
    reading: Any = None                          # a LeanProof, when attached

    @property
    def name(self) -> str:
        return self.decl.name

    @property
    def short(self) -> str:
        return self.decl.name if self.decl.kind == RESULTS else short_name(self.decl.name)

    def words(self) -> str:
        if self.decl.kind == RESULTS:
            return "The main theorems: " + ", ".join(short_name(u) for u in self.uses) + "."
        return statement_words(self.decl.binders, self.decl.statement)


def short_name(name: str, keep: int = 2) -> str:
    """``OAI.RVM.Admissible.population_increment`` -> ``Admissible.population_increment``
    (the part after the namespaces, judged by capitalisation)."""
    parts = name.split(".")
    k = len(parts) - 1
    while k > 0 and parts[k - 1][:1].isupper() and len(parts) - k < keep and \
            parts[k - 1] not in ("OAI",) and not parts[k - 1].isupper():
        k -= 1
    return ".".join(parts[k:])


class Blueprint:
    """The development needed for ``target``, explained (see the module docstring)."""

    _idom: dict[str, str] | None = None
    _weights: dict[str, int] | None = None
    _anchors: dict[str, str] = {}  # noqa: RUF012  (set per page)

    def __init__(self, index: SourceIndex, target: str | Sequence[str], *,
                 depth: int | None = None, paper: Paper | None = None,
                 links: Mapping[str, str] | None = None, suggest: int = 2,
                 title: str = "") -> None:
        self.index = index
        self.paper = paper
        self.title = title
        targets = [target] if isinstance(target, str) else list(target)
        if not targets:
            raise ValueError("a blueprint needs at least one target theorem")
        #: the main theorems, as full names
        self.targets: list[str] = list(dict.fromkeys(index.find(t) for t in targets))
        #: several main theorems hang from one extra node, the development itself
        self.virtual = len(self.targets) > 1
        dist: dict[str, int] = {}
        for t in self.targets:
            sub = None if depth is None else depth - self.virtual
            for name, k in index.closure(t, sub).items():
                k += self.virtual
                if k < dist.get(name, k + 1):
                    dist[name] = k
        self.nodes: dict[str, Node] = {}
        if self.virtual:
            name = title or "Main results"
            if name in index.decls:
                name += " (all)"
            self.target = name
            root = Declaration(name, RESULTS, "", "", "", 1, 0, "", "", "",
                               doc="The development's main theorems, together.")
            self.nodes[name] = Node(root, 0, tuple(self.targets), ())
        else:
            self.target = self.targets[0]
        for name, k in dist.items():
            d = index.decls[name]
            if d.kind != "theorem":
                continue
            u = index.uses(name)
            # the theorems its proof cites, then those it needs through a definition it
            # uses (a definition whose body cites a theorem)
            uses = tuple(dict.fromkeys(
                [t for t in u.proof if index.decls[t].kind == "theorem"]
                + [t for p in u.proof if index.decls[p].kind != "theorem"
                   for t in self._through(p)]))
            defs = tuple(t for t in dict.fromkeys((*u.statement, *(
                t for t in u.proof if index.decls[t].kind in _STRUCTURAL)))
                if index.decls[t].kind in _STRUCTURAL)
            self.nodes[name] = Node(d, k, uses, defs)
        for n in self.nodes.values():
            for t in n.uses:
                if t in self.nodes:
                    self.nodes[t].used_by.append(n.name)
        self._support()
        self.links: dict[str, str] = {}
        if links:
            self.link(links)
        self._suggest = suggest
        self._suggested = False

    # ---- structure
    def _through(self, definition: str) -> tuple[str, ...]:
        """The theorems a definition needs: those its body cites, directly or through the
        definitions it uses."""
        memo: dict[str, tuple[str, ...]] = self.__dict__.setdefault("_through_memo", {})
        if definition in memo:
            return memo[definition]
        out: list[str] = []
        seen = {definition}
        todo = [definition]
        while todo:
            for t in self.index.uses(todo.pop()).proof:
                if t in seen:
                    continue
                seen.add(t)
                if self.index.decls[t].kind == "theorem":
                    out.append(t)
                else:
                    todo.append(t)
        memo[definition] = tuple(out)
        return memo[definition]

    def _support(self) -> None:
        """For each node, how many blueprint theorems depend on it (transitively)."""
        names = list(self.nodes)
        bit = {n: 1 << k for k, n in enumerate(names)}
        reach = dict.fromkeys(names, 0)
        order = sorted(names, key=lambda n: self.nodes[n].depth)
        for _ in range(len(names)):
            changed = False
            for n in order:
                r = reach[n]
                for u in self.nodes[n].used_by:
                    r |= bit[u] | reach[u]
                if r != reach[n]:
                    reach[n] = r
                    changed = True
            if not changed:
                break
        for n, r in reach.items():
            self.nodes[n].support = bin(r).count("1")

    def __getitem__(self, name: str) -> Node:
        return self.nodes[name if name == self.target else self.index.find(name)]

    def __len__(self) -> int:
        return len(self.nodes)

    def layers(self) -> list[list[str]]:
        out: dict[int, list[str]] = {}
        for n in self.nodes.values():
            out.setdefault(n.depth, []).append(n.name)
        return [out[k] for k in sorted(out)]

    def key_lemmas(self, k: int = 10, exclude_target: bool = True) -> list[Node]:
        """The theorems most of the development rests on: most dependents first, then the
        longest proofs (a proxy for how much they contribute)."""
        nodes = [n for n in self.nodes.values() if not (exclude_target and
                                                         n.name == self.target)]
        nodes.sort(key=lambda n: (-n.support, -n.decl.size))
        return nodes[:k]

    def dominators(self) -> dict[str, str]:
        """The immediate dominator of each theorem: the nearest lemma that every chain of
        citations from the target to it passes through. Everything a lemma dominates is
        used *only* through it, so the dominator tree is the proof's natural outline."""
        if self._idom is not None:
            return self._idom
        root = self.target
        succ = {n: [u for u in node.uses if u in self.nodes] for n, node in self.nodes.items()}
        post: list[str] = []
        seen = {root}
        stack: list[tuple[str, int]] = [(root, 0)]
        while stack:
            n, i = stack.pop()
            if i < len(succ[n]):
                stack.append((n, i + 1))
                m = succ[n][i]
                if m not in seen:
                    seen.add(m)
                    stack.append((m, 0))
            else:
                post.append(n)
        order = {n: k for k, n in enumerate(post)}
        preds: dict[str, list[str]] = {n: [] for n in post}
        for n in post:
            for m in succ[n]:
                preds[m].append(n)
        idom: dict[str, str] = {root: root}

        def meet(a: str, b: str) -> str:
            while a != b:
                while order[a] < order[b]:
                    a = idom[a]
                while order[b] < order[a]:
                    b = idom[b]
            return a

        changed = True
        while changed:
            changed = False
            for n in reversed(post):
                if n == root:
                    continue
                ps = [p for p in preds[n] if p in idom]
                if not ps:
                    continue
                new = ps[0]
                for p in ps[1:]:
                    new = meet(p, new)
                if idom.get(n) != new:
                    idom[n] = new
                    changed = True
        self._idom = idom
        return idom

    def dominator_children(self) -> dict[str, list[str]]:
        """The dominator tree, as each theorem's children."""
        kids: dict[str, list[str]] = {}
        for n, d in self.dominators().items():
            if n != d:
                kids.setdefault(d, []).append(n)
        return kids

    def weights(self) -> dict[str, int]:
        """For each theorem reached from the target, the lines of the part of the
        development only it carries: itself and everything it dominates."""
        if self._weights is None:
            kids = self.dominator_children()
            order: list[str] = []
            stack = [self.target]
            while stack:
                n = stack.pop()
                order.append(n)
                stack.extend(kids.get(n, []))
            weight: dict[str, int] = {}
            for n in reversed(order):     # children before parents
                weight[n] = self.nodes[n].decl.size + sum(weight[c] for c in kids.get(n, []))
            self._weights = weight
        return self._weights

    def outline(self, depth: int = 3, min_share: float = 0.01, collapse: float = 0.9
                ) -> list[OutlineItem]:
        """The proof's outline from the dominator tree, pre-order, largest parts first.

        Each item is a theorem with the lines of the part of the development it alone
        carries (it and everything it dominates). A theorem whose one sub-part carries at
        least ``collapse`` of its weight is merged with it into one item (a ``via`` chain),
        so levels are spent on real branchings. Parts below ``min_share`` are left out."""
        kids = self.dominator_children()
        weight = self.weights()

        def w(n: str) -> int:
            return weight[n]

        total = w(self.target) or 1
        out: list[OutlineItem] = []

        def visit(n: str, level: int) -> None:
            via = [n]
            while True:
                cs = sorted(kids.get(via[-1], []), key=lambda c: -w(c))
                if cs and w(cs[0]) >= collapse * w(via[-1]) and len(via) < 8:
                    via.append(cs[0])
                    continue
                break
            out.append(OutlineItem(level, n, w(n), tuple(via[1:]),
                                   round(w(n) / total, 4)))
            if level >= depth:
                return
            for c in sorted(kids.get(via[-1], []), key=lambda c: -w(c)):
                if w(c) / total >= min_share:
                    visit(c, level + 1)

        visit(self.target, 0)
        return out

    def chain(self, start: str, end: str) -> list[str]:
        """A shortest chain of citations from ``start`` down to ``end`` ([] if none)."""
        a, b = self.index.find(start), self.index.find(end)
        prev: dict[str, str | None] = {a: None}
        frontier = [a]
        while frontier and b not in prev:
            nxt = []
            for n in frontier:
                for t in self.index.uses(n).proof:
                    if t not in prev:
                        prev[t] = n
                        nxt.append(t)
            frontier = nxt
        if b not in prev:
            return []
        out = [b]
        while prev[out[-1]] is not None:
            out.append(prev[out[-1]])  # type: ignore[arg-type]
        return out[::-1]

    def definitions(self, names: Iterable[str] | None = None, depth: int = 1) -> list[str]:
        """Definitions used by the statements of ``names`` (default: the target), and
        the definitions *those* use, ``depth`` levels down."""
        todo = list(names) if names is not None else list(self.targets)
        out: list[str] = []
        level = 0
        while todo and level <= depth:
            nxt: list[str] = []
            for n in todo:
                u = self.index.uses(n)
                cands = u.statement if self.index.decls[n].kind == "theorem" else (
                    *u.statement, *u.proof)
                for t in cands:
                    if self.index.decls[t].kind in _STRUCTURAL and t not in out:
                        out.append(t)
                        nxt.append(t)
            todo, level = nxt, level + 1
        return out

    # ---- the paper
    def link(self, links: Mapping[str, str]) -> None:
        """Record author-given correspondences ``{lean name: paper label}``; both sides
        must exist (the Lean name in the development, the label in the paper)."""
        labels = {b.label for b in self.paper.blocks} if self.paper else None
        for name, label in links.items():
            full = self.index.find(name)
            if labels is not None and label not in labels:
                raise KeyError(f"label {label!r} is not in the paper")
            self.links[full] = label
            if full in self.nodes:
                self.nodes[full].link = label

    def _ensure_suggestions(self, names: Iterable[str]) -> None:
        if self.paper is None or not self._suggest:
            return
        for n in names:
            node = self.nodes.get(n)
            if node is None or node.suggestions:
                continue
            d = node.decl
            node.suggestions = self.paper.connect(
                _Described(d.name, f"{d.binders} {d.statement} {d.doc}",
                           tuple(node.uses)), top=self._suggest)

    def block(self, label: str) -> Any:
        if self.paper is None:
            return None
        for b in self.paper.blocks:
            if b.label == label:
                return b
        return None

    def paper_map(self, top: int = 3, kinds: tuple[str, ...] = ("theorem", "proposition",
                                                                 "lemma", "corollary")
                  ) -> list[tuple[Any, list[tuple[str, float]]]]:
        """For each statement of the paper, the blueprint theorems most like it (by shared
        vocabulary; suggestions only), and the author's links first."""
        if self.paper is None:
            return []
        by_label: dict[str, list[str]] = {}
        for n, lbl in self.links.items():
            by_label.setdefault(lbl, []).append(n)
        out = []
        idf = self.paper.idf()
        from .paper import _words, weighted_description

        vecs: dict[str, dict[str, float]] = {}
        for node in self.nodes.values():
            q: dict[str, float] = {}
            d = node.decl
            for text, w in weighted_description(_Described(d.name, f"{d.binders} "
                                                                   f"{d.statement}",
                                                           node.uses)):
                for word in _words(text):
                    q[word] = q.get(word, 0.0) + w
            vecs[node.name] = {w: c * idf.get(w, 0.0) for w, c in q.items() if w in idf}
        import math as _m

        for b in self.paper.blocks:
            if b.kind not in kinds:
                continue
            words = Counter(_words(b.title + " " + b.text))
            bv = {w: c * idf.get(w, 0.0) for w, c in words.items()}
            bn = _m.sqrt(sum(v * v for v in bv.values())) or 1.0
            scored = []
            for name, qv in vecs.items():
                qn = _m.sqrt(sum(v * v for v in qv.values())) or 1.0
                dot = sum(v * bv.get(w, 0.0) for w, v in qv.items())
                if dot > 0:
                    scored.append((name, round(dot / (qn * bn), 3)))
            scored.sort(key=lambda x: -x[1])
            linked = [(n, 1.0) for n in by_label.get(b.label, [])]
            out.append((b, linked + [s for s in scored if s[0] not in dict(linked)][:top]))
        return out

    # ---- readings
    def attach(self, readings: Mapping[str, Any] | Iterable[Any]) -> int:
        """Attach Lean-elaborated readings (:class:`~pyleanx.reading.LeanProof`, e.g. from
        :func:`~pyleanx.reading.read_lean`): their prose replaces the source sketch.
        Returns how many were attached."""
        items: Iterable[Any] = readings.values() if isinstance(readings, Mapping) else readings
        k = 0
        for p in items:
            if p.name in self.nodes:
                self.nodes[p.name].reading = p
                k += 1
        return k

    # ---- output
    def stats(self) -> dict[str, Any]:
        mods = Counter(n.decl.module for n in self.nodes.values() if n.decl.module)
        lines = sum(n.decl.size for n in self.nodes.values())
        needed: set[str] = set()
        for t in self.targets:
            needed |= set(self.index.closure(t, statements=True))
        theorems = len(self.nodes) - self.virtual
        return {"target": self.target, "targets": list(self.targets), "theorems": theorems,
                "definitions": len(needed) - theorems,
                "files": len(mods), "lines": lines,
                "depth": max((n.depth for n in self.nodes.values()), default=0),
                "linked": len(self.links), "readings": sum(n.reading is not None
                                                           for n in self.nodes.values())}

    def explain(self, name: str, steps: bool = True) -> str:
        """One theorem, in words: statement, paper, proof steps, what it uses."""
        n = self[name]
        self._ensure_suggestions([n.name])
        out = [f"{n.short}: {n.words()}"]
        if n.link:
            out.append(f"  paper: {n.link} (link given by the blueprint's author)")
        for c in n.suggestions:
            out.append(f"  paper (suggested, score {c.score}): {c.block.where} "
                       f"{c.block.title}")
        if steps and n.decl.kind != RESULTS:
            if n.reading is not None:
                out.append(n.reading.prose(level="detail"))
            else:
                out.append(sketch_text(sketch(n.decl, self.index)))
        if n.uses:
            out.append("  uses: " + ", ".join(short_name(u) for u in n.uses))
        return "\n".join(out)

    def to_markdown(self, depth: int = 2, *, steps: bool = True, max_sections: int = 40,
                    min_share: float = 0.015, max_lines: int = 30, title: str = "") -> str:
        """The development's proof, top-down, as a page (see the module docstring).

        Its chapters follow :meth:`outline` (``depth`` levels, parts carrying at least
        ``min_share`` of the development); each chapter states its theorem in words, links
        it to the paper and gives its proof as steps."""
        tgt = self.nodes[self.target]
        items = self.outline(depth, min_share)
        chapter_names = [n for it in items for n in (it.name, *it.via)][:max_sections]
        self._ensure_suggestions(chapter_names)
        st = self.stats()
        title = title or self.title
        md: list[str] = [f"# {title or 'Blueprint of ' + tgt.short}", ""]
        md.append(
            f"*Read from the Lean source by PyLeanX: {st['theorems']} theorems in "
            f"{st['files']} files ({st['lines']} lines) are needed for `{tgt.short}`; the "
            f"longest chain of citations is {st['depth']} deep. Statements and proofs are "
            f"put in words from the source text. Lean checked the development; this page is "
            f"a map of what it checked, not a verification.*")
        if self.virtual:
            md += ["", "## The main theorems", ""]
            weight = self.weights()
            for t in self.targets:
                node = self.nodes[t]
                md += [f"### {node.short}", "", node.words(), "", "```lean",
                       _lean_signature(node.decl), "```", "",
                       f"*{len(self.index.closure(t))} declarations are needed for it; "
                       f"{weight.get(t, 0)} lines are needed for it alone.*", ""]
                md += self._paper_lines(node)
        else:
            md += ["", "## The theorem", "", tgt.words(), "", "```lean",
                   _lean_signature(tgt.decl), "```", ""]
            md += self._paper_lines(tgt)
        defs = [d for d in self.definitions(self.targets, depth=1)
                if self.index.decls[d].kind != "field"]
        if defs:
            md += ["## What the statement means", ""]
            for dn in defs:
                d = self.index.decls[dn]
                words = definition_words(d)
                if words:
                    md.append(f"- **{short_name(dn)}** ({d.kind}, `{d.module.split('.')[-1]}`"
                              f" line {d.line}): {words}")
            md.append("")
        md += ["## The structure of the proof", "",
               "Each lemma below carries the part of the development that is used *only* "
               "through it (its share of all lines in brackets); a chain `A ⇐ B` means `A` "
               "is proved essentially from `B`.", ""]
        numbers: dict[str, str] = {}
        counters: list[int] = []
        self._anchors = {}
        for it in items:
            if it.level == 0:
                continue
            while len(counters) < it.level:
                counters.append(0)
            counters = counters[:it.level]
            counters[-1] += 1
            num = ".".join(map(str, counters))
            numbers[it.name] = num
            node = self.nodes[it.name]
            anchor = f"{_anchor(num)}-{_anchor(node.short)}"
            for v in (it.name, *it.via):
                self._anchors.setdefault(v, anchor)
            via = "".join(f" ⇐ `{self.nodes[v].short}`" for v in it.via)
            md.append(f"{'    ' * (it.level - 1)}- **{num}** [{node.short}](#{_anchor(num)}"
                      f"-{_anchor(node.short)}){via} — {100 * it.share:.0f}% "
                      f"({it.lines} lines){self._paper_note(node)}")
        if not self.virtual:
            md += ["", "## The proof at a glance", ""]
            md += self._steps_md(tgt, max_lines)
        if self.paper is not None:
            md += ["", "## The paper, statement by statement", "",
                   "For each statement of the paper, the theorems of the development that "
                   "correspond to it: *links* given by the blueprint's author, then "
                   "*suggestions* by shared vocabulary (score), which a reader must judge.",
                   "", "| paper | Lean |", "|---|---|"]
            for b, cands in self.paper_map(top=2):
                cells = []
                for name, score in cands:
                    sh = self.nodes[name].short
                    ref = (f"[{sh}](#{self._anchors[name]})" if name in self._anchors
                           else f"`{sh}`")
                    cells.append(f"{ref} (link)" if name in self.links and
                                 self.links[name] == b.label else f"{ref} ({score})")
                title = f" {b.title}" if b.title else ""
                md.append(f"| {b.kind} `{b.label}`{title} | {'; '.join(cells)} |")
        for it in items:
            if it.level == 0 or it.name not in chapter_names:
                continue
            num = numbers[it.name]
            md += ["", f"{'#' * min(2 + it.level, 6)} {num} {self.nodes[it.name].short}", ""]
            for k, name in enumerate((it.name, *it.via)):
                if name not in chapter_names:
                    break
                n = self.nodes[name]
                if k:
                    md += ["", f"*which is proved from* **{n.short}**:", ""]
                md.append(f"*{n.decl.kind} in `{n.decl.module}`, line {n.decl.line}; "
                          f"{n.decl.size} lines; needed by {n.support} theorem"
                          f"{'s' if n.support != 1 else ''}*")
                md += ["", n.words(), "", "```lean", _lean_signature(n.decl), "```", ""]
                md += self._paper_lines(n)
                if steps:
                    md += self._steps_md(n, max_lines if k == 0 else max_lines // 3)
        key = self.key_lemmas(12)
        md += ["", "## Foundations", "",
               "The lemmas cited by the largest part of the development:", "",
               "| lemma | statement | needed by |", "|---|---|---|"]
        for n in key:
            md.append(f"| `{n.short}` | {n.words().replace('|', '∣')} | {n.support} |")
        unused = [d for d in self.index if d.kind == "theorem" and d.name not in self.nodes]
        md += ["", "## Layers", "", "| distance from the theorem | theorems |", "|---|---|"]
        for k, layer in enumerate(self.layers()):
            md.append(f"| {k} | {len(layer)} |")
        if unused:
            md += ["", f"*{len(unused)} theorems of the indexed files are not needed for "
                       f"`{tgt.short}` (e.g. "
                   + ", ".join(f"`{short_name(d.name)}`" for d in unused[:5]) + ").*"]
        md += ["", "*Any theorem can be explained on its own: `Blueprint.explain(name)`; "
               "for Lean's own account of a proof (the goals at every step), elaborate it "
               "with `pyleanx.reading.read_lean` and `Blueprint.attach` the reading.*", ""]
        return "\n".join(md)

    def _paper_note(self, n: Node) -> str:
        if n.link:
            return f" — paper `{n.link}`"
        return ""

    def _paper_cell(self, n: Node) -> str:
        if n.link:
            return f"`{n.link}` (link)"
        if n.suggestions:
            c = n.suggestions[0]
            return f"{c.block.kind} `{c.block.label or c.block.title}`? ({c.score})"
        return ""

    def _paper_lines(self, n: Node) -> list[str]:
        out: list[str] = []
        if n.link:
            b = self.block(n.link)
            where = f" ({b.where}{': ' + b.title if b and b.title else ''})" if b else ""
            out.append(f"**In the paper:** `{n.link}`{where}, a link given by the "
                       f"blueprint's author.")
            if b is not None:
                out += ["", "> " + _tex_excerpt(b.text)]
            out.append("")
        sug = [c for c in n.suggestions if c.block.label != n.link]
        if sug:
            out.append("**Suggested passages** (shared vocabulary, not checked): " + "; ".join(
                f"{c.block.where}{' ' + c.block.title if c.block.title else ''} "
                f"(score {c.score}; {', '.join(c.shared[:4])})" for c in sug))
            out.append("")
        return out

    def _steps_md(self, n: Node, max_lines: int = 40) -> list[str]:
        if n.reading is not None:
            return ["*The proof as Lean elaborated it (goals and certificates checked by "
                    "Lean):*", "", "```text", n.reading.prose(level="detail"), "```"]
        steps = sketch(n.decl, self.index)
        lines = _steps_lines(steps, self, max_depth=1)
        total = sum(len(s.walk()) for s in steps)
        more = len(lines) - max_lines
        lines = lines[:max_lines]
        out = ["*The proof, step by step (read from the source):*", "", *lines]
        if more > 0 or total > len(lines):
            out += ["", f"*({total} steps in all; all of them: `Blueprint.explain"
                        f"(\"{n.short}\")`.)*"]
        return out

    def to_json(self) -> dict[str, Any]:
        return {"stats": self.stats(), "target": self.target, "targets": self.targets,
                "links": self.links,
                "nodes": {n.name: {"depth": n.depth, "uses": list(n.uses),
                                   "definitions": list(n.definitions),
                                   "used_by": n.used_by, "support": n.support,
                                   "words": n.words(), "link": n.link,
                                   "module": n.decl.module, "line": n.decl.line,
                                   "statement": n.decl.statement,
                                   "binders": n.decl.binders}
                          for n in self.nodes.values()}}

    def restructure(self, name: str, **kw: Any) -> Any:
        """The proof of ``name`` with its top-level structure in PyLeanX
        (:func:`~pyleanx.reading.structure.restructure`)."""
        from .structure import restructure

        return restructure(self[name].decl, self.index, **kw)

    def to_html(self, path: str | Path | None = None, *, title: str = "",
                scripts: bool = True, sources: bool = True, steps: bool = True,
                detail: int | None = None) -> str:
        """An interactive page for exploring the development (:mod:`.explorer`): the
        outline, a map to scale, each theorem's neighbourhood in the citation graph, its
        statement and proof in words, its proof rewritten in PyLeanX and its Lean source.
        Written to ``path`` when given; the HTML is returned. For a very large development,
        ``detail=500`` keeps the proofs, rewrites and sources of the 500 theorems carrying
        the largest parts only (every theorem stays in the graph)."""
        from .explorer import explorer_html

        page = explorer_html(self, title=title, scripts=scripts, sources=sources,
                             steps=steps, detail=detail)
        if path is not None:
            Path(path).write_text(page, encoding="utf-8")
        return page

    def to_mermaid(self, depth: int = 2, max_nodes: int = 40, *, around: str = "") -> str:
        """The top of the dependency graph as a Mermaid flowchart; with ``around``, the
        theorems that use ``around`` and those it uses."""
        if around:
            c = self[around].name
            names = [c, *self.nodes[c].used_by[:max_nodes // 2],
                     *[u for u in self.nodes[c].uses if u in self.nodes][:max_nodes // 2]]
            names = list(dict.fromkeys(names))
        else:
            names = [n.name for n in sorted(self.nodes.values(),
                                            key=lambda n: (n.depth, -n.support))
                     if n.depth <= depth][:max_nodes]
        ids = {n: f"n{k}" for k, n in enumerate(names)}
        out = ["flowchart TD"]
        for n in names:
            node = self.nodes[n]
            label = node.short + (f"<br/>[{node.link}]" if node.link else "")
            out.append(f'  {ids[n]}["{label}"]')
        for n in names:
            for u in self.nodes[n].uses:
                if u in ids:
                    out.append(f"  {ids[n]} --> {ids[u]}")
        return "\n".join(out)

    def save(self, path: str | Path) -> None:
        Path(path).write_text(json.dumps(self.to_json(), ensure_ascii=False, indent=1),
                              encoding="utf-8")


def _steps_lines(steps: list[SketchStep], bp: Blueprint, depth: int = 0,
                 max_depth: int = 9) -> list[str]:
    out = []
    for s in steps:
        if not s.words:
            continue
        words = s.words
        for c in s.cites:
            tag = f"[{c.split('.')[-1]}]"
            if tag in words:
                sh = short_name(c)
                link = f"[{sh}](#{bp._anchors[c]})" if c in bp._anchors else f"`{sh}`"
                words = words.replace(tag, link, 1)
        out.append(f"{'    ' * depth}1. {words} <sub>line {s.line}</sub>")
        if depth < max_depth:
            out += _steps_lines(s.children, bp, depth + 1, max_depth)
    return out


def _anchor(text: str) -> str:
    return re.sub(r"[^\w\- ]", "", text.lower()).replace(" ", "-")


def _lean_signature(d: Declaration) -> str:
    kw = "theorem" if d.kind == "theorem" else d.kind
    b = " ".join(d.binders.split())
    s = " ".join(d.statement.split())
    head = f"{kw} {short_name(d.name, 3)}"
    out = f"{head} {b}" if b else head
    return f"{out} :\n    {s}" if s else out


def _tex_excerpt(text: str, n: int = 600) -> str:
    t = re.sub(r"\\label\{[^}]*\}", "", text)
    t = " ".join(t.split())
    return t if len(t) <= n else t[: n - 1] + "…"


__all__ = ["Blueprint", "Node", "OutlineItem", "short_name"]
