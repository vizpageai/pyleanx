"""A Lean proof, read: its steps in words, its derivation graph, its connections.

    import pyleanx as pl
    p = pl.read_proof("Complex.sin_sq_add_cos_sq")      # a library proof (via pl.explain)
    p = pl.read_lean("MyFile.lean", "my_theorem")        # any Lean file (see session.py)
    print(p.prose())                # numbered steps in words, sub-proofs nested
    print(p.prose(level="outline")) # the top-level steps only
    p.derivation()                  # the same graph PyLeanX's own written proofs have
    p.steps[3].before               # the goal Lean showed (hypotheses, target)

Every sentence is generated from what Lean reported for one step (its text, the goals
before and after it, the lemmas it used) and names the step's source line; the Lean text
is always available next to it (``p.prose(lean=True)``). A sentence never says more than
the step does: an automation step says which procedure closed the goal and, when a
certificate was found and replayed by Lean (session.py), what the certificate is.
"""

from __future__ import annotations

import json
import re
from collections.abc import Iterable
from dataclasses import dataclass, field
from typing import Any

from .goals import GoalState, Hyp
from .notation import math
from .steps import AUTOMATION, COMBINATORS, Step, is_fact, read_steps

#: kinds shown in the outline (a step's sub-proof is folded into it)
_LEVELS = ("outline", "detail", "full")


@dataclass(frozen=True)
class LemmaUse:
    """A library fact a proof used, and how it connects to PyLeanX."""

    name: str
    statement: str = ""          # as Lean states it
    kind: str = ""               # theorem / def / ...
    module: str = ""
    pyleanx: str = ""            # PyLeanX catalog name (``alg.sq_nonneg``), if any
    label: str = ""              # what it says, in words (from the catalog), if any
    doc: str = ""                # Lean docstring, if known


@dataclass
class LeanProof:
    """One Lean proof, read (see the module docstring)."""

    name: str
    statement: str                       # Lean's statement of the theorem
    source: str                          # the exact source text of the declaration
    steps: list[Step]
    exact: bool = False                  # is this the proof Lean checked? (see evidence)
    evidence: dict[str, Any] = field(default_factory=dict)
    lemmas: dict[str, LemmaUse] = field(default_factory=dict)
    file: str = ""
    first_line: int = 0
    explanations: dict[int, str] = field(default_factory=dict)   # step -> automation detail

    # ------------------------------------------------------------------ structure
    def children(self, index: int | None) -> list[Step]:
        return [s for s in self.steps if s.parent == index]

    @property
    def top(self) -> list[Step]:
        return self.children(None)

    @property
    def initial(self) -> GoalState | None:
        """The goal at the start of the proof (hypotheses and conclusion)."""
        for s in self.steps:
            if s.before is not None:
                return s.before
        return None

    def kinds(self) -> dict[str, int]:
        out: dict[str, int] = {}
        for s in self.steps:
            out[s.kind] = out.get(s.kind, 0) + 1
        return out

    @property
    def used(self) -> tuple[str, ...]:
        """Library facts the proof used (theorems; definitions and types left out)."""
        seen: list[str] = []
        for s in self.steps:
            for u in s.uses:
                info = self.lemmas.get(u)
                if u not in seen and (info is None or info.kind in ("", "theorem")) \
                        and not _internal(u):
                    seen.append(u)
        return tuple(seen)

    # ------------------------------------------------------------------ words
    def sentence(self, s: Step) -> str:
        """One step in words (without its sub-steps)."""
        return _sentence(self, s)

    def prose(self, *, level: str = "detail", lean: bool = False, lines: bool = True) -> str:
        """The proof in words: ``level`` is "outline" (top-level steps), "detail" (sub-proofs
        too) or "full" (every rewrite rule as well). ``lean=True`` adds each step's Lean
        text; ``lines`` the source line of each step."""
        if level not in _LEVELS:
            raise ValueError(f"level must be one of {_LEVELS}")
        g = self.initial if self.tactic_proof else None
        out = [f"Theorem {self.name}."]
        if g is None and self.statement:
            out.append("  " + math(self.statement) + ".")
        if g is not None:
            given = [h for h in g.hyps if not h.is_definition]
            variables = [h for h in given if not all(is_fact(n, h.type) for n in h.names)]
            facts = [h for h in given if all(is_fact(n, h.type) for n in h.names)]
            if variables:
                out.append("  Let " + "; ".join(f"{', '.join(h.names)} : {math(h.type)}"
                                                 for h in variables) + ".")
            if facts:
                out.append("  Assume " + "; ".join(f"{', '.join(h.names)} : {math(h.type)}"
                                                    for h in facts) + ".")
            out.append(f"  Then {math(g.target)}.")
        term = self.proof_term
        if term is not None:
            out.append(f"Proof (a term): `{_short(term, 150)}`.")
            if self.steps:
                out.append("  Its tactic parts:")
        else:
            out.append("Proof.")
        self._walk(None, out, level, lean, lines, prefix="", indent=1)
        out.append("∎" + ("  (Lean checked this proof: " + _exactness(self) + ")"
                          if self.exact else ""))
        return "\n".join(out)

    @property
    def tactic_proof(self) -> bool:
        """Is the proof a tactic block (``:= by …``) rather than a term?"""
        return self.proof_term is None

    @property
    def proof_term(self) -> str | None:
        """The proof's text after ``:=`` when it is a term, not ``by …`` (else None)."""
        if not self.source:
            return None
        body = _after_text(_declaration_tail(self.source))
        if not body or body.startswith("by") or not body.strip():
            return None
        return body

    def _walk(self, parent: int | None, out: list[str], level: str, lean: bool, lines: bool,
              prefix: str, indent: int) -> None:
        shown = [s for s in self.children(parent) if _visible(s, level)]
        case: str | None = None
        for k, s in enumerate(shown, 1):
            num = f"{prefix}{k}."
            label = ""
            c = s.before.case if s.before is not None else None
            if c and c != case and len(shown) > 1:
                label = f"Case {c}: "
            case = c
            words = self.sentence(s)
            if label:
                words = words[:1].lower() + words[1:]
            line = f"{'  ' * indent}{num} {label}{words}"
            if lines and s.line:
                line += f"   [line {s.line}]"
            out.append(line)
            if lean:
                out.append(f"{'  ' * indent}   Lean: {' '.join(s.text.split())[:160]}")
            if level != "outline" and not _folded(self, s, level):
                self._walk(s.index, out, level, lean, lines, prefix=num, indent=indent + 1)

    def outline(self) -> str:
        return self.prose(level="outline")

    def __str__(self) -> str:
        return self.prose()

    def _repr_markdown_(self) -> str:  # Jupyter
        body = self.prose().replace("\n", "  \n")
        return f"**`{self.name}`**  \n{body}"

    # ------------------------------------------------------------------ graph
    def derivation(self) -> Any:
        """The proof as a :class:`pyleanx.derivation.Derivation`: hypotheses and the facts
        each step introduces, with what each step cites (its local facts) and uses (library
        facts). The same object, table and queries as for PyLeanX's own written proofs."""
        from ..derivation import Derivation, Node

        nodes: list[Node] = []
        g = self.initial
        if g is not None:
            for h in g.hyps:
                for n in h.names:
                    if is_fact(n, h.type):
                        nodes.append(Node(n, "hypothesis", _Text(h.type), (), (), (), (n,), None))
        for s in self.steps:
            if s.kind in ("rule", "noise"):
                continue
            scope = s.before.names if s.before else ()
            intro = tuple(n for h in s.introduced for n in h.names)
            stmt: Any = None
            if len(s.introduced) == 1 and s.introduced[0].type:
                stmt = _Text(s.introduced[0].type)
            elif s.closes and s.before is not None:
                stmt = _Text(s.before.target)
            used = set(self.used)
            facts = tuple(u for u in s.uses if u in used)
            nodes.append(Node(intro[0] if len(intro) == 1 else "", s.kind, stmt,
                              _cites_with_children(self, s), facts, scope, intro, None,
                              tuple((n, _Text(h.type)) for h in s.introduced for n in h.names)))
        return Derivation(self.name, tuple(nodes))

    # ------------------------------------------------------------------ data
    def to_json(self) -> dict[str, Any]:
        return {
            "name": self.name, "statement": self.statement, "file": self.file,
            "first_line": self.first_line, "exact": self.exact, "evidence": self.evidence,
            "steps": [{"index": s.index, "line": s.line, "depth": s.depth, "kind": s.kind,
                       "tactic": s.tactic, "text": s.text, "sentence": self.sentence(s),
                       "parent": s.parent, "cites": list(s.cites), "uses": list(s.uses),
                       "introduced": [str(h) for h in s.introduced],
                       "before": str(s.before) if s.before else None,
                       "after": [str(a) for a in s.after]} for s in self.steps],
            "explanations": {str(k): v for k, v in self.explanations.items()},
            "lemmas": {k: vars(v) for k, v in self.lemmas.items()},
        }

    def connections(self, paper: Any, top: int = 3) -> list[Any]:
        """Passages of a paper (:class:`pyleanx.reading.paper.Paper`) that share the most
        informative vocabulary with this proof: suggestions for a reader, not checked."""
        return list(paper.connect(self, top=top))

    def to_markdown(self, *, level: str = "detail", paper: Any = None) -> str:
        """A page: the statement, the proof in words, each step's Lean text and goal (and,
        with ``paper``, the passages of the paper it most likely corresponds to)."""
        page = self._markdown(level)
        if paper is None:
            return page
        found = self.connections(paper)
        lines = ["", "## In the paper (suggested by shared vocabulary, not checked)", ""]
        if not found:
            lines.append("No passage shares enough vocabulary with this proof.")
        for c in found:
            lines.append(f"- **{c.block.where}** {c.block.title} (score {c.score}; shared: "
                         f"{', '.join(c.shared)})  \n  {c.block.excerpt(300)}")
        return page + "\n" + "\n".join(lines)

    def _markdown(self, level: str) -> str:
        out = [f"# `{self.name}`", ""]
        if self.file:
            out.append(f"*{self.file}*, line {self.first_line}" +
                       (f" · {_exactness(self)}" if self.exact else " · not shown to be exact"))
            out.append("")
        out += ["```text", self.prose(level=level), "```", "", "## Steps", "",
                "| # | line | kind | in words | Lean |", "|---|---|---|---|---|"]
        for s in self.steps:
            if not _visible(s, level):
                continue
            words = self.sentence(s).replace("|", "\\|")
            lean = " ".join(s.text.split())[:90].replace("|", "\\|")
            out.append(f"| {s.index} | {s.line} | {s.kind} | {words} | `{lean}` |")
        if self.used:
            out += ["", "## Library facts used", ""]
            for u in self.used:
                info = self.lemmas.get(u)
                st = f": `{' '.join(info.statement.split())[:160]}`" if info and info.statement \
                    else ""
                py = f" (PyLeanX `{info.pyleanx}`: {info.label})" if info and info.pyleanx else ""
                doc = ""
                if info and info.doc:
                    first = " ".join(info.doc.split()).split(". ")[0].rstrip(".")
                    doc = f"  \n  {first[:200]}."
                out.append(f"- `{u}`{st}{py}{doc}")
        return "\n".join(out)


class _Text(str):
    """A statement kept as Lean text (printed in reading notation)."""

    def __str__(self) -> str:
        return math(str.__str__(self))


def _internal(name: str) -> bool:
    from ..explain import is_automation

    return is_automation(name) or name.endswith(("._simp_1", "._simp_2")) or \
        bool(re.search(r"\._(?:proof|match|lambda)_\d+$", name))


def _cites_with_children(p: LeanProof, s: Step) -> tuple[str, ...]:
    out = list(s.cites)
    for c in p.steps:
        anc = c.parent
        while anc is not None and anc != s.index:
            anc = p.steps[anc].parent
        if anc == s.index:
            out += [x for x in c.cites if x not in out]
    return tuple(x for x in out if x not in {n for h in s.introduced for n in h.names})


def _visible(s: Step, level: str) -> bool:
    if s.kind == "noise":
        return False
    if s.kind == "rule":
        return level == "full"
    return True


def _folded(p: LeanProof, s: Step, level: str) -> bool:
    """Whether the sub-steps of ``s`` are already said by its own sentence."""
    kids = [c for c in p.children(s.index) if _visible(c, level)]
    if not kids:
        return True
    if level == "full":
        return False
    if s.kind == "assume" or s.tactic == "calc":
        return True          # intro's per-name records; calc's links are in its sentence
    # `have h : P := by tac` with one closing step: the sentence says "by tac" (the steps
    # inside tac's arguments, such as `by linarith` in an nlinarith hint, show at "full")
    return s.kind in ("have", "close") and len(kids) == 1 and kids[0].closes


def _exactness(p: LeanProof) -> str:
    ev = p.evidence
    if ev.get("axioms") is not None:
        return f"axioms {', '.join(ev['axioms']) or 'none'}"
    return "the proof term matches the compiled library"


def _names(hs: Iterable[Hyp]) -> str:
    return ", ".join(n for h in hs for n in h.names)


def _after_text(text: str, sep: str = ":=") -> str:
    """The part of a tactic after its first top-level ``:=`` (the justification)."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(sep, i):
            return text[i + len(sep):].strip()
    return ""


def _top_level_split(text: str, sep: str = ",") -> list[str]:
    """``a, f (b, c), d`` -> ``["a", "f (b, c)", "d"]`` (separators at bracket depth 0)."""
    out, depth, cur = [], 0, ""
    for ch in text:
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        if ch == sep and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    out.append(cur.strip())
    return out


def _declaration_tail(source: str) -> str:
    """The declaration from its statement's ``:=`` on (skips attributes and binders)."""
    text = re.sub(r"^\s*@\[[^\]]*\]\s*", "", source)
    m = re.search(r"\b(?:theorem|lemma|example|def|instance)\b", text)
    return text[m.start():] if m else text


def _short(text: str, n: int = 80) -> str:
    t = " ".join(text.split())
    return t if len(t) <= n else t[:n - 1] + "…"


def _rules(p: LeanProof, s: Step) -> list[str]:
    rules = [c.text.strip().rstrip(",").strip() for c in p.children(s.index) if c.kind == "rule"
             and not c.text.startswith("rfl (attempted")]
    if rules:
        return rules
    m = re.search(r"\[(.*)\]", s.text, re.S)
    return [r.strip() for r in m.group(1).split(",")] if m else []


def _winner(p: LeanProof, s: Step) -> Step | None:
    """For a combinator (``first | a | b``, ``(a; b)``, ``all_goals t``): the part that
    did the work, i.e. the first sub-step that closes the goal (failed alternatives are in
    Lean's record too, and do not close it)."""
    kids = [c for c in p.children(s.index) if c.kind not in ("noise", "rule")]
    for c in kids:
        if c.closes and c.kind != "other":
            return c
    return None


def _composite(p: LeanProof, s: Step) -> str | None:
    """``(apply L; all_goals (first | assumption | …))``: "applying L, its side goals by …"."""
    kids = [c for c in p.children(s.index) if c.kind not in ("noise", "rule")]
    main = next((c for c in kids if c.kind != "other" and c.tactic in (
        "apply", "refine", "exact", "rw", "simp", "convert", "gcongr")), None)
    if main is None:
        return None
    side: list[str] = []

    def leaves(x: Step) -> None:
        sub = [c for c in p.children(x.index) if c.kind not in ("noise", "rule")]
        win = _winner(p, x) if x.tactic in COMBINATORS or x.text.lstrip().startswith("(") \
            else None
        if win is not None:
            leaves(win)
        elif not sub and x.closes and x is not main:
            side.append(x.tactic)
        else:
            for c in sub:
                if c.closes:
                    leaves(c)

    for c in kids:
        if c is not main:
            leaves(c)
    term = main.text.split(None, 1)[1] if len(main.text.split(None, 1)) > 1 else main.text
    verb = {"apply": "applying", "refine": "refining with", "exact": "using",
            "rw": "rewriting with", "simp": "simplifying with"}.get(main.tactic, main.tactic)
    tail = (f", its side goals by {', '.join(f'`{t}`' for t in dict.fromkeys(side))}"
            if side else "")
    return f"by {verb} `{_short(term, 60)}`{tail}"


def _justify(p: LeanProof, s: Step) -> str:
    """How a step that closes a goal does it, in words."""
    if s.index in p.explanations:
        return re.sub(r"`\[apply\]\s*", "`", p.explanations[s.index])
    t = s.tactic
    if t == "first":
        win = _winner(p, s)
        if win is not None:
            return _justify(p, win)
    if t in COMBINATORS or s.text.lstrip().startswith("("):
        comp = _composite(p, s)
        if comp is not None:
            return comp
        win = _winner(p, s)
        if win is not None:
            return _justify(p, win)
    cites = f" from {', '.join(s.cites)}" if s.cites else ""
    if t in ("exact", "exact_mod_cast", "apply") and s.closes:
        term = s.text.split(None, 1)[1] if len(s.text.split(None, 1)) > 1 else ""
        return f"this is `{_short(term, 70)}`"
    if t in ("rw", "rewrite", "rwa", "simp_rw", "erw"):
        rules = _rules(p, s)
        return f"rewriting with {', '.join(f'`{r}`' for r in rules)}" if rules else "rewriting"
    if t == "rfl":
        return "by definition (both sides are the same, `rfl`)"
    if t == "calc":
        return f"by the chain {_calc_chain(s.text)}"
    if t in AUTOMATION:
        args = re.search(r"\[(.*)\]", s.text, re.S)
        extra = f" using {_short(args.group(1), 60)}" if args and t in (
            "simp", "norm_num", "nlinarith", "linarith", "positivity", "field_simp",
            "simp_all", "simpa", "aesop") else ""
        return f"by {AUTOMATION[t]} (`{t}`){extra}{cites if not extra else ''}"
    if t == "calc":
        return "by the chain of (in)equalities below"
    return f"by `{_short(s.text, 70)}`"


def _sentence(p: LeanProof, s: Step) -> str:
    k = s.kind
    new = s.introduced
    nxt = s.after[0] if s.after else None
    if k == "close":
        if s.tactic in ("rw", "rewrite", "rwa") and s.before is not None:
            return f"{math(s.before.target)}, {_justify(p, s)}."
        if s.tactic in ("exact", "exact_mod_cast") and s.index not in p.explanations:
            term = s.text.split(None, 1)[1] if len(s.text.split(None, 1)) > 1 else ""
            return f"This is exactly `{_short(term, 80)}`."
        return f"This holds {_justify(p, s)}."
    if k == "have":
        h = new[0] if new else None
        what = f"{_names(new)} : {math(h.type)}" if h else _short(s.text, 60)
        how = _after_text(s.text)
        kids = [c for c in p.children(s.index) if c.kind not in ("noise", "rule")]
        if how.startswith("by") and len(kids) == 1 and kids[0].closes:
            return f"We have {what}, {_justify(p, kids[0])}."
        if how and not how.startswith("by"):
            via = f" from {', '.join(s.cites)}" if s.cites else ""
            return f"We have {what}{via}, as `{_short(how, 70)}`."
        if s.tactic == "specialize":
            return f"Specialise: {what}."
        return f"We have {what}:"
    if k == "assume":
        variables = [h for h in new if not all(is_fact(n, h.type) for n in h.names)]
        facts = [h for h in new if all(is_fact(n, h.type) for n in h.names)]
        parts = []
        if variables:
            parts.append("let " + "; ".join(f"{', '.join(h.names)} : {math(h.type)}"
                                            for h in variables))
        if facts:
            parts.append("assume " + "; ".join(f"{', '.join(h.names)} : {math(h.type)}"
                                               for h in facts))
        return (", and ".join(parts) or "Introduce the variables").capitalize() + "."
    if k == "define":
        defs = "; ".join(f"{', '.join(h.names)} := {math(h.value or '')}" if h.value else
                         f"{', '.join(h.names)} : {math(h.type)}" for h in new)
        return f"Define {defs}."
    if k == "obtain":
        src = f" from {', '.join(s.cites)}" if s.cites else ""
        got = "; ".join(f"{', '.join(h.names)} : {math(h.type)}" for h in new)
        return f"Obtain{src}: {got}."
    if k in ("rewrite", "rewrite_hyp") and s.tactic in ("rw", "rewrite", "rwa", "simp_rw",
                                                          "erw", "nth_rewrite", "nth_rw"):
        rules = _rules(p, s)
        by = ", ".join(f"`{r}`" for r in rules) if rules else "the given rules"
        if k == "rewrite_hyp":
            ch = "; ".join(f"{n} : {math(new_t)}" for n, _, new_t in s.changed)
            return f"Rewrite with {by}: now {ch}."
        return f"Rewrite with {by}: it remains to show {math(nxt.target) if nxt else '…'}."
    if k == "rewrite_hyp":
        ch = "; ".join(f"{n} : {math(new_t)}" for n, _, new_t in s.changed)
        return f"Transform the hypotheses (`{s.tactic}`): now {ch}."
    if k == "rewrite":
        how = AUTOMATION.get(s.tactic, f"`{s.tactic}`")
        return f"By {how}, it remains to show {math(nxt.target) if nxt else '…'}."
    if k == "reduce":
        term = s.text.split(None, 1)[1] if len(s.text.split(None, 1)) > 1 else s.text
        goals = "; ".join(math(a.target) for a in s.after)
        return f"By `{_short(term, 60)}`, it suffices to show {goals}."
    if k == "split":
        listed = "; ".join(f"({i}) {('case ' + a.case + ': ') if a.case else ''}"
                           f"{math(a.target)}" for i, a in enumerate(s.after, 1))
        return f"Split the goal (`{s.tactic}`) into {len(s.after)}: {listed}."
    if k == "witness":
        term = s.text.split(None, 1)[1].strip() if len(s.text.split(None, 1)) > 1 else ""
        rest = f"it remains to show {math(nxt.target) if nxt else '…'}"
        if term.startswith("⟨") and term.endswith("⟩"):
            parts = _top_level_split(term[1:-1])
            witness, proofs = parts[0], [x for x in parts[1:] if x.strip() != "?_"]
            by = f"; the next parts hold by {', '.join(f'`{x.strip()}`' for x in proofs)}" \
                if proofs else ""
            return f"Take {math(witness)}{by}; {rest}."
        return f"Take {math(term) or 'the witness'}; {rest}."
    if k == "contradiction":
        got = "; ".join(f"{', '.join(h.names)} : {math(h.type)}" for h in new)
        return f"Suppose not{(' (' + got + ')') if got else ''}; we derive a contradiction."
    if k == "calc":
        return f"Compute: {_calc_chain(s.text)}."
    if k == "rule":
        if s.tactic == "rfl":
            return "both sides now agree (rfl)" if s.closes else "rfl does not close it yet"
        return f"rewrite with `{s.text.strip().rstrip(',')}`: {math(nxt.target) if nxt else ''}"
    return f"Lean: `{_short(s.text, 90)}`."


def _calc_chain(text: str) -> str:
    """``calc a ≤ b := p  _ = c := q`` -> ``a ≤ b (p) = c (q)`` (in reading notation)."""
    body = text.split("calc", 1)[1] if "calc" in text else text
    out: list[str] = []
    for line in body.splitlines():
        line = line.strip()
        if not line:
            continue
        rel = line
        just = ""
        j = _after_text(line)
        if j:
            rel = line[:line.index(":=")].strip()
            just = j
        if rel.startswith("_"):
            rel = rel[1:].strip()
        # source text may be written without spaces (`C*(1+H u)≤C*x`): space the operators
        rel = re.sub(r"\s*([*≤≥<>=+]|/)\s*", r" \1 ", rel).replace("  ", " ").strip()
        if not rel:
            if out:
                out[-1] += " " + line
            continue
        out.append(math(rel) + (f"  (by `{_short(just, 40)}`)" if just else ""))
    return " ".join(out)


def from_explanation(e: Any) -> LeanProof:
    """Read a :class:`pyleanx.explain.Explanation` (a library or PyLeanX proof)."""
    steps = read_steps([vars(s) if not isinstance(s, dict) else s for s in e.steps])
    lemmas = {n: LemmaUse(n, i.statement, i.kind, i.module) for n, i in e.lemmas.items()}
    p = LeanProof(e.name, e.statement, e.source, steps, e.exact, dict(e.evidence), lemmas,
                  e.file, e.first_line)
    connect(p)
    return p


def from_json(raw: dict[str, Any]) -> LeanProof:
    """Read an explanation record (``Explanation.to_json()`` or its cache file)."""
    from ..explain import from_json as explanation_from_json

    return from_explanation(explanation_from_json(raw))


def connect(p: LeanProof) -> None:
    """Fill in, for each library fact the proof used, its PyLeanX catalog name and words."""
    index = catalog_index()
    for name in p.used:
        info = p.lemmas.get(name) or LemmaUse(name)
        if name in index:
            key, label = index[name]
            info = LemmaUse(info.name, info.statement, info.kind, info.module, key, label,
                            info.doc)
        p.lemmas[name] = info


_CATALOG: dict[str, tuple[str, str]] | None = None


def catalog_index() -> dict[str, tuple[str, str]]:
    """Lean name -> (PyLeanX catalog name, label) over every registered catalog."""
    global _CATALOG
    if _CATALOG is None:
        from .._domain import all_catalogs

        out: dict[str, tuple[str, str]] = {}
        for cat, facts in all_catalogs().items():
            for key, ref in facts.items():
                out.setdefault(ref.name, (f"{cat}.{key}", getattr(ref, "label", "") or ""))
        _CATALOG = out
    return _CATALOG


def load(path: str) -> LeanProof:
    """A reading saved with ``json.dump(p.to_json(), …)`` is a record, not a LeanProof;
    explanation caches (``.pyleanx/explain/*.json``) are read with :func:`from_json`."""
    with open(path, encoding="utf-8") as f:
        return from_json(json.load(f))


__all__ = ["LeanProof", "LemmaUse", "catalog_index", "connect", "from_explanation",
           "from_json", "load"]
