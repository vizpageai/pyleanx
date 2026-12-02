"""A Lean proof's structure, rewritten as a PyLeanX proof, from its source text.

    idx = SourceIndex.load("lean/OAI/Analysis/VlasovMaxwell", root="lean")
    s = restructure(idx["no_bounded_doubling_times"], idx)
    print(s.script)          # the PyLeanX theorem: statement + the proof's top-level steps
    print(s.outline())       # the steps, one line each, with what they cite
    s.verify()               # Lean checks the rewritten proof (the library must be built)
    s.same_statement()       # ... and that the statement is the library's, by `rfl`

:func:`.restate` cites a library theorem; this rewrites its *proof*. The statement is
built as in :func:`.restate`; the proof becomes ``pl.proof(…)`` with one PyLeanX step per
top-level Lean step:

==========================================  ==================================================
Lean (top level)                             PyLeanX
==========================================  ==================================================
``intro x h``                                ``pl.intro("x", "h")``
``obtain ⟨x, hx⟩ := lemma a b``              ``pl.obtain("x hx", pl.ref("NS.lemma")(a, b))``
``have h : P := proof``                      ``pl.claim(P, because=[cited lemmas], name="h",
                                             proof=<proof as Lean text>)``
``exact lemma a b`` / ``apply lemma``        ``pl.exact(pl.ref("NS.lemma")(a, b))`` / ``pl.apply``
``· …`` (one bullet per goal)                ``pl.branches(<each bullet, rewritten>)``
anything else (the last step)                ``pl.raw_tactic(<Lean>)`` (``pl.conclude(proof=…)``)
==========================================  ==================================================

Cited declarations of the project are written by their full names (``pl.ref``), so the
script shows exactly which results each step rests on. Statements PyLeanX can read become
PyLeanX expressions, the rest stays Lean text (``pl.lean_prop``). The proofs *inside* a
step (the tactic block of a ``have``) are kept as Lean text, comments removed: the
rewrite changes how the proof is organised for reading, not what Lean checks.

Nothing is claimed without Lean. :meth:`Restructured.verify` lets Lean check the rewritten
proof against the compiled library (raw tactic text allowed for this theorem only; the
axiom audit applies as always), :meth:`Restructured.same_statement` that the statement is
the library's. A proof that uses what only its file provides (``private`` lemmas, section
``variable``s, local notation) does not check outside its file; the notes say so.
"""

from __future__ import annotations

import dataclasses
import re
import textwrap
from dataclasses import dataclass, field
from typing import Any

from .restate import StatementParts, statement_parts
from .rewrite import _Local, _py, _statement
from .sketch import SketchStep, sketch
from .source import Declaration, SourceIndex, body_local_types, local_types, mask

_IDENT = r"[^\W\d][\w'₀-₉!?]*"
_UNSUPPORTED = re.compile(r"(?<![\w.])(termination_by|decreasing_by|where)(?![\w'])")


@dataclass
class StructuredStep:
    """One top-level step of the rewritten proof."""

    number: str
    kind: str                    # the sketch's kind (obtain, claim, conclude, …)
    code: str                    # the PyLeanX step (Python source)
    lean: str                    # the step's Lean text
    words: str                   # the step in words (from the sketch)
    line: int
    cites: tuple[str, ...] = ()  # project declarations the step cites
    structured: bool = False     # a PyLeanX construct, not Lean text
    children: list[StructuredStep] = field(default_factory=list)   # bullets

    def walk(self) -> list[StructuredStep]:
        out = [self]
        for c in self.children:
            out.extend(c.walk())
        return out


@dataclass
class Restructured:
    """A library theorem whose proof's structure is rewritten in PyLeanX."""

    decl: Declaration
    script: str
    steps: list[StructuredStep]
    imports: tuple[str, ...]
    opens: tuple[str, ...]
    notes: list[str] = field(default_factory=list)
    name: str = ""
    _theorem: Any = None

    @property
    def theorem(self) -> Any:
        """The PyLeanX theorem, built by running :attr:`script`."""
        if self._theorem is None:
            ns: dict[str, Any] = {}
            exec(compile(self.script, f"<structure of {self.decl.name}>", "exec"), ns)  # noqa: S102
            self._theorem = ns["theorem"]
        return self._theorem

    @property
    def citations(self) -> list[str]:
        """The project declarations the proof cites, in order of first use."""
        return list(dict.fromkeys(c for s in self.steps for t in s.walk() for c in t.cites))

    def coverage(self) -> tuple[int, int]:
        """(steps written as PyLeanX constructs, all steps); a group of cases counts as
        its steps."""
        every = [t for s in self.steps for t in s.walk() if not t.children]
        return sum(t.structured for t in every), len(every)

    def outline(self) -> str:
        """The proof's steps, one per line: number, PyLeanX construct, words."""
        out = []
        for s in self.steps:
            for t in s.walk():
                if t.children and t.code.startswith("pl.branches"):
                    continue          # the group; its cases follow
                depth = t.number.count(".")
                head = t.code.split("(", 1)[0] if t.structured else "lean"
                out.append(f"{'  ' * depth}{t.number}. [{head}] {t.words}  (line {t.line})")
        return "\n".join(out)

    def verify(self, project: object = None, **kw: Any) -> Any:
        """Lean checks the rewritten proof (raw tactic text allowed for it alone)."""
        import dataclasses

        from ..project import find_project

        proj = find_project(project)  # type: ignore[arg-type]
        if not proj.policy.allow_raw_tactics:
            proj = proj.with_(policy=dataclasses.replace(proj.policy, allow_raw_tactics=True))
        return self.theorem.verify(proj, **kw)

    def same_statement(self, project: object = None, **kw: Any) -> Any:
        """Lean checks that the PyLeanX statement is the library's, by ``rfl``."""
        return self.theorem.same_statement_as(self.decl.name, imports=self.imports,
                                              project=project, **kw)


def strip_comments(text: str) -> str:
    """``text`` without ``--`` and ``/- -/`` comments (string literals kept)."""
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            out.append("\n" * text.count("\n", i, j))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    lines = [ln.rstrip() for ln in "".join(out).split("\n")]
    return "\n".join(ln for ln in lines if ln.strip())


def _split_args(text: str) -> list[str] | None:
    """``f a (g b) ⟨c, d⟩`` -> ``["f", "a", "(g b)", "⟨c, d⟩"]``; None when the term is not
    a plain application (``fun``, ``by``, operators, named arguments at the top level)."""
    parts: list[str] = []
    depth, cur = 0, ""
    for ch in text:
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
            if depth < 0:
                return None
        if ch.isspace() and depth == 0:
            if cur:
                parts.append(cur)
            cur = ""
        else:
            cur += ch
    if cur:
        parts.append(cur)
    if depth or not parts:
        return None
    for p in parts:
        if not (re.fullmatch(_IDENT + r"(\." + _IDENT + r")*", p) or p[0] in "([{⟨‹"):
            return None
        if p[0] == "(" and re.search(r"^\(\s*" + _IDENT + r"\s*:=", p):
            return None                # a named argument `(h := …)`
        if p[0] == "{":
            return None                # structure instance / implicit argument syntax
    return parts


class _Writer:
    """Rewrites the steps of one declaration."""

    def __init__(self, decl: Declaration, index: SourceIndex, st: StatementParts) -> None:
        self.decl = decl
        self.index = index
        self.st = st
        self.local = local_types(decl)
        self.local.update(body_local_types(decl.body))
        self.notes: list[str] = []
        self.plain = False        # statements inside the proof as Lean text only

    def builds(self, code: str) -> bool:
        """Does the PyLeanX step ``code`` build (names, Lean text accepted by PyLeanX)?"""
        import pyleanx as pl

        ns: dict[str, Any] = {"pl": pl, "Fraction": __import__("fractions").Fraction}
        ns.update({self.st.names[id(v)]: v for v in self.st.bound.values()})
        try:
            eval(compile(code, "<step>", "eval"), ns)  # noqa: S307 - our own text
        except Exception:  # noqa: BLE001 - kept as Lean text
            return False
        return True

    # ---- terms
    def project_theorem(self, head: str) -> str | None:
        """The full name of a project theorem ``head`` refers to (not by dot notation on a
        local), if any."""
        if head.split(".")[0] in self.local:
            return None
        hits = self.index.resolve(head, self.decl, None)
        # `lemma.to_comp.comp a b` applies what the lemma gives, not the lemma: only a name
        # that is the theorem itself (nothing projected from it) becomes a citation
        if len(hits) != 1 or hits[0].split(".")[-1] != head.split(".")[-1]:
            return None
        d = self.index.decls.get(hits[0])
        if d is not None and d.kind == "theorem" and not d.private and hits[0] != \
                self.decl.name:
            return hits[0]
        return None

    def term(self, text: str) -> str:
        """Python source for a Lean term: a citation ``pl.ref(full name)(args)`` when it
        applies a project theorem, else Lean text."""
        text = " ".join(text.split())
        parts = _split_args(text)
        if parts:
            full = self.project_theorem(parts[0])
            if full is not None:
                mod = self.index.decls[full].module
                ref = f"pl.ref({full!r}, imports={[mod]!r})"
                if len(parts) == 1:
                    return ref
                return f"{ref}({', '.join(self.arg(a) for a in parts[1:])})"
        return f"pl.lean_term({text!r})"

    def arg(self, a: str) -> str:
        from ..errors import PyLeanXError
        from ..names import validate_identifier

        if re.fullmatch(_IDENT, a):
            try:
                validate_identifier(a)
                return f"pl.hyp({a!r})"
            except PyLeanXError:
                pass
        # `(by simp)` and `(fun x => by …)` are terms only in their brackets
        if a.startswith("(") and a.endswith(")") and _balanced(a[1:-1]) and not _top_by(
                a[1:-1]):
            a = a[1:-1]
        return f"pl.lean_term({a!r})"

    def prop(self, text: str) -> str:
        from ..terms import lean_prop
        from .restate import _as_written

        if self.plain:
            return f"pl.lean_prop({' '.join(text.split())!r})"
        try:
            e = _as_written(_statement(text, _Local(None, self.st.bound)), text, lean_prop)
            return _py(e, self.st.names)
        except Exception:  # noqa: BLE001 - kept as Lean text
            return f"pl.lean_prop({' '.join(text.split())!r})"

    # ---- steps
    def steps(self, steps: list[SketchStep], last_concludes: bool = True
              ) -> list[StructuredStep]:
        out: list[StructuredStep] = []
        k = 0
        while k < len(steps):
            s = steps[k]
            if s.tactic == "·":
                group = []
                while k < len(steps) and steps[k].tactic == "·":
                    group.append(steps[k])
                    k += 1
                branches = [self.steps(b.children) for b in group]
                codes = [_block_code(b, "        ") for b in branches]
                kids = [StructuredStep(b.number, "cases", c, strip_comments(b.source),
                                       f"Case {b.number}.", b.line, (), True, bs)
                        for b, c, bs in zip(group, codes, branches, strict=True)]
                code = "pl.branches(\n        " + ",\n        ".join(codes) + ")"
                out.append(StructuredStep(group[0].number, "cases", code, "", "One proof per "
                                          "remaining goal.", group[0].line, (), True, kids))
                continue
            arms = self.arms(steps, k)
            if arms is not None:
                out.append(arms)
                k += 1 + len(arms.children)
                continue
            out.append(self.step(s, last=last_concludes and k == len(steps) - 1))
            k += 1
        return out

    def arms(self, steps: list[SketchStep], k: int) -> StructuredStep | None:
        """``cases x with`` (or ``induction``) and the ``| ctor names => proof`` steps after
        it, as one ``pl.cases_with``: each arm's proof is structured in turn. ``None`` when
        the steps at ``k`` are not of that form (the caller keeps them as they are)."""
        s = steps[k]
        head = " ".join(strip_comments(s.source).split())
        m = re.fullmatch(r"(cases|induction) (.+?)(?: using ([^\W\d][\w'.]*))?"
                         r"(?: generalizing((?: [^\W\d][\w']*)+))? with", head)
        if m is None or s.tactic not in ("cases", "induction"):
            return None
        target = m.group(2)
        if re.search(r"(?<![\w.])(using|generalizing)(?![\w'])|:", target) or \
                len(_split_commas(target)) != 1:
            return None
        group: list[SketchStep] = []
        j = k + 1
        while j < len(steps) and steps[j].tactic == "|":
            group.append(steps[j])
            j += 1
        if not group:
            return None
        kids: list[StructuredStep] = []
        codes: list[str] = []
        for g in group:
            src = strip_comments(g.source)
            am = re.match(r"\|\s*(@?[^\W\d][\w'.]*|_)((?:[ \t]+(?:[^\W\d][\w']*|_))*)[ \t]*=>",
                          src)
            if am is None:
                return None
            names = am.group(2).split()
            if not all(_ok_name(n) for n in names):
                return None
            first, _, more = src[am.end():].partition("\n")
            body = textwrap.dedent(more)
            if first.strip():
                body = (first.strip() + "\n" + body).strip()
            if not body.strip():
                return None
            branch = self.steps(self.inner(body, g))
            if not branch:
                return None
            code = _block_code(branch, "            ")
            pattern = " ".join([am.group(1), *names])
            codes.append(f"({pattern!r}, {code})")
            kids.append(StructuredStep(g.number, "cases", code, src, f"Case {pattern}.",
                                       g.line, (), True, branch))
        extra = "" if m.group(1) == "cases" else f",\n            tactic={m.group(1)!r}"
        extra += f", using={m.group(3)!r}" if m.group(3) else ""
        extra += f", generalizing={m.group(4).split()!r}" if m.group(4) else ""
        code = (f"pl.cases_with({self.term(target)},\n            "
                + ",\n            ".join(codes) + extra + ")")
        if not self.builds(code):
            return None
        return StructuredStep(s.number, "cases", code, head, s.words, s.line, s.cites, True,
                              kids)

    def step(self, s: SketchStep, last: bool) -> StructuredStep:
        lean = strip_comments(s.source)
        one_line = "\n" not in lean

        def done(code: str, structured: bool = True) -> StructuredStep:
            if structured and not self.builds(code):
                code, structured = f"pl.raw_tactic({lean!r})", False
                if last:
                    code = f"pl.conclude(proof={code})"
            cites = tuple(dict.fromkeys(c for t in s.walk() for c in t.cites))
            return StructuredStep(s.number, s.kind, code, lean, s.words, s.line, cites,
                                  structured)

        rest = lean[len(s.tactic):].strip() if lean.startswith(s.tactic) else ""
        flat = " ".join(lean.split())
        several = len(_split_top(flat, ";")) > 1 or len(_split_top(flat, "<;>")) > 1
        if several and not _top_by(flat):
            # several tactics in one step: all of them PyLeanX, or the step as written
            # (never `exact (t <;> s)`: the combinator is not part of the term)
            joined = None if re.search(r"(?<![\w.])by(?![\w'])", mask(lean)[0]) and \
                not one_line else self.one_line(s.tactic, flat)
            if joined is not None:
                return done(joined)
            raw = f"pl.raw_tactic({lean!r})"
            return done(f"pl.conclude(proof={raw})" if last else raw, False)
        if s.tactic == "intro" and one_line:
            names = rest.split()
            if names and all(_ok_name(n) for n in names):
                return done(f"pl.intro({', '.join(map(repr, names))})")
        no_by = one_line or not re.search(r"(?<![\w.])by(?![\w'])", mask(rest)[0])
        if s.tactic == "obtain" and no_by:
            m = re.fullmatch(r"⟨([^⟨⟩()]*)⟩\s*:=\s*([\s\S]+)", rest)
            if m:
                names = [x.strip() for x in m.group(1).split(",")]
                if all(_ok_name(n) for n in names):
                    return done(f"pl.obtain({' '.join(names)!r}, {self.term(m.group(2))})")
        if s.tactic == "have" and s.claim and \
                s.label and _ok_name(s.label, allow_this=True):
            masked, _ = mask(lean)
            head, proof = _split_assign(lean, masked)
            # `have h : P := …` with no arguments before the colon
            if proof is not None and re.fullmatch(r"have\s+" + re.escape(s.label) + r"\s*:"
                                                  r"[\s\S]*", head.strip()):
                because = ", ".join(self.term(c) for c in s.cites)
                extra = (f", because=[{because}]" if because else "") + (
                    "" if s.label == "this" else f", name={s.label!r}")
                head_code = f"pl.claim({self.prop(s.claim)}{extra},\n                 proof="
                return self.with_proof(s, head_code, proof, done)
        if s.tactic == "have":
            lemma = self.local_lemma(lean)
            if lemma is not None:
                return self.with_proof(s, lemma[0], lemma[1], done)
        # `apply f at h` works on a hypothesis: `at h` is not part of the term
        located = len(_split_top(" ".join(rest.split()), " at ")) > 1
        if s.tactic in ("exact", "apply") and rest and not located and (one_line or not re.search(
                r"(?<![\w.])by(?![\w'])", mask(rest)[0])):
            code = f"pl.{s.tactic}({self.term(rest)})"
            return done(code)
        # a step over several lines that holds a tactic block keeps its lines
        same = self.one_line(s.tactic, " ".join(lean.split())) if no_by else None
        if same is not None:
            return done(same)
        raw = f"pl.raw_tactic({lean!r})"
        if last:
            return done(f"pl.conclude(proof={raw})", False)
        return done(raw, False)

    def transparent(self, tactic: str, lean: str) -> str | None:
        """A PyLeanX tactic that renders back to ``lean`` itself (up to spaces and
        parentheses): ``ring``, ``linarith [h, lemma x]``, ``simp only [a, b] at h``,
        ``rw [lemma x, ← h] at h'``, ``unfold f``. The lemmas it lists become citations.
        ``None`` when PyLeanX has no such tactic, or it would render differently."""
        m = _TRANSPARENT.fullmatch(lean)
        if not m or m.group("t") != tactic:
            return None
        t, only, items, at = m.group("t"), m.group("only"), m.group("items"), m.group("at")
        if (only and t != "simp") or (at and t not in ("simp", "rw")) or \
                (t == "rw" and items is None) or (t in _BARE and (items is not None or at)):
            return None
        if t == "unfold":
            names = (m.group("names") or "").split()
            return self.round_trip(f"pl.unfold({', '.join(map(repr, names))})", None, lean) \
                if names else None
        if m.group("names"):
            return None
        rules = _split_commas(items) if items is not None else []
        if items is not None and not rules:
            return None

        def args(term: Any) -> str:
            out = []
            for r in rules:
                back = re.match(r"(←|<-)\s*", r)
                src = term(r[back.end():] if back else r)
                out.append(f"pl.rev({src})" if back else src)
            if only:
                out.append("only=True")
            if at:
                out.append(f"at={at.split()!r}")
            return ", ".join(out)

        def plain(text: str) -> str:
            return f"pl.lean_term({text!r})"

        return self.round_trip(f"pl.{t}({args(self.term)})", f"pl.{t}({args(plain)})", lean)

    def inner(self, block: str, parent: SketchStep) -> list[SketchStep]:
        """The steps of a tactic block nested in ``parent`` (an arm's proof, a claim's
        proof), numbered under it; lines are counted from the block's place in the
        parent's text."""
        src = strip_comments(parent.source)
        first = block.strip().split("\n", 1)[0].strip()
        at = src.find(first) if first else -1
        line = parent.line + (src[:at].count("\n") if at >= 0 else 0)
        kids = sketch(dataclasses.replace(
            self.decl, body="by\n" + textwrap.indent(block, "  "),
            body_line=max(line - 1, 0)), self.index)

        def number(steps: list[SketchStep], prefix: str) -> None:
            for i, k in enumerate(steps, 1):
                k.number = f"{prefix}.{i}"
                number(k.children, k.number)

        number(kids, parent.number)
        return kids

    def with_proof(self, s: SketchStep, head: str, proof: str, done: Any) -> StructuredStep:
        """The claim ``head`` + its proof + ``)``: the proof's own steps rewritten in turn
        (a block of PyLeanX steps), or kept as Lean text when that does not build."""
        from .source import top_level

        # `have h : P := term` in the source: the term is the proof, read with `P`
        masked, _ = mask(strip_comments(s.source))
        at = top_level(masked, re.compile(r":="))
        given_as_term = at >= 0 and not masked[at + 2:].lstrip().startswith("by")
        # a term holding a tactic block over several lines (`f (by ⏎ rw … ⏎ simp)`) is one
        # step: its lines are not steps of the claim's proof
        whole = given_as_term and "\n" in masked[at + 2:].strip() and re.search(
            r"(?<![\w.])by(?![\w'])", masked[at + 2:]) is not None
        try:
            kids = [] if whole else (s.children or self.inner(proof, s))
            branch = self.steps(kids) if kids else []
        except Exception:  # noqa: BLE001 - kept as Lean text
            branch = []
        if branch and any(t.structured for b in branch for t in b.walk()):
            code = head + _block_code(branch, "                 ") + ")"
            if given_as_term and len(branch) == 1 and branch[0].code.startswith("pl.exact("):
                code = code[:-1] + ", term=True)"
            if self.builds(code):
                step: StructuredStep = done(code)
                step.children = branch
                return step
        return done(f"{head}pl.raw_tactic({proof!r}))")

    def one_line(self, tactic: str, lean: str) -> str | None:
        """A step on one line as PyLeanX: a tactic PyLeanX writes itself, or several of
        them joined by ``<;>`` (``pl.then_all``) or ``;`` (one after the other)."""
        for sep, make in ((";", "pl.steps"), ("<;>", "pl.then_all")):
            parts = _split_top(lean, sep)
            if len(parts) > 1:
                if _top_by(lean):       # `have h : P := by a; b`: both belong to the `by`
                    return None
                codes = []
                for part in parts:
                    word = re.match(r"[^\W\d][\w'?!]*|·", part)
                    code = self.one_line(word.group(0), part) if word else None
                    if code is None:
                        return None
                    codes.append(code)
                return f"{make}({', '.join(codes)})"
        code = self.transparent(tactic, lean) or self.written(tactic, lean)
        plain_term = len(lean) > len(tactic) + 1 and len(_split_top(lean, " at ")) == 1
        if code is None and tactic in ("exact", "apply") and plain_term:
            code = self.round_trip(
                f"pl.{tactic}({self.term(lean[len(tactic):].strip())})",
                f"pl.{tactic}(pl.lean_term({lean[len(tactic):].strip()!r}))", lean)
        return code

    def local_lemma(self, lean: str) -> tuple[str, str] | None:
        """``have h (x : T) (hx : P x) : Q x := proof``, a claim with its own arguments:
        ``pl.claim(Q x, name="h", given="(x : T) (hx : P x)", proof=…)``; returned as the
        code up to ``proof=`` and the proof's Lean text."""
        masked, _ = mask(lean)
        head, proof = _split_assign(lean, masked)
        m = re.match(r"have\s+([^\W\d][\w'₀-₉]*)\s*(?=[({\[⦃])", head)
        if proof is None or m is None or not _ok_name(m.group(1)):
            return None
        text, hm = head[m.end():], masked[m.end():len(head)]
        depth, colon = 0, -1
        for k, ch in enumerate(hm):
            if ch in "([{⦃⟨":
                depth += 1
            elif ch in ")]}⦄⟩":
                depth -= 1
            elif ch == ":" and depth == 0 and hm[k + 1:k + 2] != "=":
                colon = k
                break
        if colon < 0:
            return None
        binders = " ".join(text[:colon].split())
        prop = " ".join(text[colon + 1:].split())
        if not binders or not prop:
            return None
        code = (f"pl.claim({self.prop(prop)}, name={m.group(1)!r}, given={binders!r},\n"
                f"                 proof=")
        return (code, proof) if self.builds(f"{code}pl.raw_tactic({proof!r}))") else None

    def written(self, tactic: str, lean: str) -> str | None:
        """More steps PyLeanX writes itself, again only when the PyLeanX step renders back
        to ``lean``: ``have h := term`` (:func:`pyleanx.note`), ``let x : T := v``,
        ``refine``, ``change P at h``, ``simpa [..] using term``, ``dsimp``, ``simp_rw``,
        ``by_cases h : P``, and the keyword tactics (``funext x``, ``ext i``, ``subst h``,
        ``by_contra h``, ``push_cast``, ``fun_prop``, ``congr 1``)."""
        name = r"[^\W\d][\w'₀-₉]*"
        rest = lean[len(tactic):].strip() if lean.startswith(tactic) else ""

        def plain(text: str) -> str:
            return f"pl.lean_term({text!r})"

        def both(make: Any) -> str | None:
            try:
                return self.round_trip(make(self.term), make(plain), lean)
            except ValueError:          # a list PyLeanX cannot split: kept as Lean text
                return None

        def listed(items: str | None, term: Any) -> list[str] | None:
            if items is None:
                return []
            rules = _split_commas(items)
            if not rules:
                return None
            out = []
            for r in rules:
                back = re.match(r"(←|<-)\s*", r)
                src = term(r[back.end():] if back else r)
                out.append(f"pl.rev({src})" if back else src)
            return out

        if tactic == "have":
            m = re.fullmatch(rf"have (?:({name}) )?:= (.+)", lean)
            if m and (m.group(1) is None or _ok_name(m.group(1))):
                label, value = m.group(1) or "", m.group(2)
                return both(lambda t: f"pl.note({label!r}, {t(value)})")
            return None
        if tactic == "let":
            m = re.fullmatch(rf"let ({name})(?: : (.+?))? := (.+)", lean)
            if m and _ok_name(m.group(1)):
                typ = f", type={m.group(2)!r}" if m.group(2) else ""
                return self.round_trip(
                    f"pl.local_def({m.group(1)!r}, pl.lean_term({m.group(3)!r}){typ})", None,
                    lean)
            return None
        if tactic == "refine" and rest:
            return both(lambda t: f"pl.refine({t(rest)})")
        if tactic == "change" and rest:
            m = re.fullmatch(rf"(.+?)(?: at((?: {name})+))?", rest)
            if m is None:
                return None
            at = f", at={m.group(2).split()!r}" if m.group(2) else ""
            for prop in (self.prop(m.group(1)), f"pl.lean_prop({m.group(1)!r})"):
                code = self.round_trip(f"pl.change({prop}{at})", None, lean)
                if code is not None:
                    return code
            return None
        if tactic == "by_cases":
            m = re.fullmatch(rf"by_cases ({name}) : (.+)", lean)
            if m is None or not _ok_name(m.group(1)):
                return None
            for prop in (self.prop(m.group(2)), f"pl.lean_prop({m.group(2)!r})"):
                code = self.round_trip(f"pl.by_cases({m.group(1)!r}, {prop})", None, lean)
                if code is not None:
                    return code
            return None
        if tactic == "simpa":
            m = re.fullmatch(r"simpa( only)?(?: \[(.*?)\])?(?: using (.+))?", lean)
            if m is None:
                return None
            only, items, using = m.groups()

            def simpa(t: Any) -> str:
                args = listed(items, t)
                if args is None:
                    raise ValueError("items")
                if using:
                    args.append(f"using={t(using)}")
                if only:
                    args.append("only=True")
                return f"pl.simpa({', '.join(args)})"

            return both(simpa)
        if tactic in ("dsimp", "simp_rw"):
            m = re.fullmatch(rf"{tactic}( only)?(?: \[(.*)\])?(?: at((?: {name})+))?", lean)
            if m is None or (tactic == "simp_rw" and (m.group(1) or m.group(2) is None)):
                return None
            only, items, at_ = m.groups()

            def simp(t: Any) -> str:
                args = listed(items, t)
                if args is None:
                    raise ValueError("items")
                if only:
                    args.append("only=True")
                if at_:
                    args.append(f"at={at_.split()!r}")
                return f"pl.{tactic}({', '.join(args)})"

            return both(simp)
        if tactic in ("funext", "ext", "subst", "by_contra", "fin_cases"):
            names = rest.split()
            if all(_ok_name(n) for n in names) and (names or tactic == "by_contra"):
                return self.round_trip(f"pl.{tactic}({', '.join(map(repr, names))})", None, lean)
            return None
        if tactic == "split_ifs":
            m = re.fullmatch(rf"split_ifs(?: with((?: {name})+))?", lean)
            if m is None:
                return None
            names = (m.group(1) or "").split()
            return self.round_trip(f"pl.split_ifs({', '.join(map(repr, names))})", None, lean)
        if tactic in ("classical", "field_simp") and not rest:
            return self.round_trip(f"pl.{tactic}()", None, lean)
        if tactic == "exact_mod_cast" and rest:
            return both(lambda t: f"pl.exact_mod_cast({t(rest)})")
        if tactic == "filter_upwards":
            m = re.fullmatch(rf"filter_upwards \[(.*?)\](?: with((?: (?:{name}|_))+))?", lean)
            if m is None:
                return None
            facts, with_ = m.group(1), (m.group(2) or "").split()

            def upwards(t: Any) -> str:
                args = listed(facts, t) if facts.strip() else []
                if args is None:
                    raise ValueError("items")
                if with_:
                    args.append(f"names={with_!r}")
                return f"pl.filter_upwards({', '.join(args)})"

            return both(upwards)
        if tactic == "rintro" and rest:
            pats = re.findall(r"⟨[^⟨⟩()]*⟩|\S+", rest)
            try:
                return self.round_trip(f"pl.rintro({', '.join(map(repr, pats))})", None, lean)
            except Exception:  # noqa: BLE001 - a pattern PyLeanX does not write
                return None
        if tactic == "rcases":
            # `rcases h with ⟨a, b⟩` and `rcases h with a | b`: names only, one level
            m = re.fullmatch(r"rcases (.+) with (.+)", lean)
            if m is None:
                return None
            alts = []
            for alt in m.group(2).split("|"):
                alt = alt.strip()
                inner = re.fullmatch(r"⟨([^⟨⟩|]*)⟩", alt)
                names = [x.strip() for x in inner.group(1).split(",")] if inner else [alt]
                if not all(re.fullmatch(name, n) and _ok_name(n) for n in names) or \
                        (inner and len(names) < 2):
                    return None
                alts.append(" ".join(names))
            return both(lambda t: f"pl.cases({t(m.group(1))}, "
                                  f"{', '.join(map(repr, alts))})")
        if tactic in ("push_cast", "fun_prop") and not rest:
            return self.round_trip(f"pl.{tactic}()", None, lean)
        if tactic == "congr" and re.fullmatch(r"\d*", rest):
            return self.round_trip(f"pl.congr({rest})", None, lean)
        return None

    def round_trip(self, code: str, plain: str | None, lean: str) -> str | None:
        """``code`` if its Lean-text-only form ``plain`` renders as ``lean``."""
        import pyleanx as pl

        def key(text: str) -> str:
            return "".join(ch for ch in text.replace("<-", "←")
                           if not ch.isspace() and ch not in "()")

        try:
            built = eval(compile(plain or code, "<step>", "eval"), {"pl": pl})  # noqa: S307
        except Exception:  # noqa: BLE001 - kept as Lean text
            return None
        return code if key(str(built)) == key(lean) else None


def verify_rewrites(rewrites: list[Restructured], project: object = None, **kw: Any
                    ) -> list[Any]:
    """Lean checks many rewritten proofs in one process (:func:`pyleanx.verify_all`), raw
    Lean text allowed for these theorems only; one result per rewrite, in order."""
    import dataclasses

    from ..backend.subprocess_backend import verify_all
    from ..project import find_project

    proj = find_project(project)  # type: ignore[arg-type]
    if not proj.policy.allow_raw_tactics:
        proj = proj.with_(policy=dataclasses.replace(proj.policy, allow_raw_tactics=True))
    # two lemmas `A.congr` and `B.congr` are both `congr_rewritten`: one Lean file each
    batches: list[list[int]] = []
    for k, r in enumerate(rewrites):
        for batch in batches:
            if all(rewrites[j].name != r.name for j in batch):
                batch.append(k)
                break
        else:
            batches.append([k])
    results: list[Any] = [None] * len(rewrites)
    for batch in batches:
        for k, v in zip(batch, verify_all([rewrites[k].theorem for k in batch], proj, **kw),
                        strict=True):
            results[k] = v
    return results


_BARE = ("ring", "omega", "positivity", "rfl", "decide", "constructor", "assumption")
_TRANSPARENT = re.compile(
    r"(?P<t>ring|omega|positivity|rfl|decide|constructor|assumption|linarith|nlinarith|"
    r"norm_num|simp_all|simp|grind|rw|unfold)(?P<only> only)?(?: \[(?P<items>.*)\])?"
    r"(?P<names>(?: [^\W\d][\w'.₀-₉]*)+)??(?: at(?P<at>(?: [^\W\d][\w'₀-₉]*)+))?")


def _top_by(text: str) -> bool:
    """Does ``text`` have a ``by`` outside brackets (a tactic block that takes the rest)?"""
    depth = 0
    for m in re.finditer(r"[(\[{⟨]|[)\]}⟩]|(?<![\w.'])by(?![\w'])", text):
        tok = m.group(0)
        if tok in "([{⟨":
            depth += 1
        elif tok in ")]}⟩":
            depth -= 1
        elif depth == 0:
            return True
    return False


def _split_top(text: str, sep: str) -> list[str]:
    """``text`` split at ``sep`` outside brackets (``[text]`` if a part would be empty or
    the brackets do not balance). ``;`` does not split inside ``<;>``."""
    out, depth, start, k = [], 0, 0, 0
    while k < len(text):
        ch = text[k]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and text.startswith(sep, k) and not (
                sep == ";" and (text[k - 1:k] == "<" and text[k + 1:k + 2] == ">")):
            out.append(text[start:k].strip())
            start = k + len(sep)
            k += len(sep)
            continue
        k += 1
    out.append(text[start:].strip())
    return out if depth == 0 and all(out) else [text]


def _split_commas(text: str) -> list[str]:
    """The items of a comma-separated list, split outside brackets ([] if unbalanced, or
    if an item may hold a comma of its own: ``show ∀ x : ℝ, P x``, ``fun x => (a, b)``)."""
    depth = 0
    for m in re.finditer(r"[(\[{⟨]|[)\]}⟩]|(?<![\w.'])(?:show|fun|by)(?![\w'])|[∀∃λ]", text):
        tok = m.group(0)
        if tok in "([{⟨":
            depth += 1
        elif tok in ")]}⟩":
            depth -= 1
        elif depth == 0:
            return []
    out, depth, start = [], 0, 0
    for k, ch in enumerate(text):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
            if depth < 0:
                return []
        elif ch == "," and depth == 0:
            out.append(text[start:k].strip())
            start = k + 1
    out.append(text[start:].strip())
    return out if depth == 0 and all(out) else []


def _balanced(t: str) -> bool:
    depth = 0
    for ch in t:
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def _ok_name(n: str, allow_this: bool = False) -> bool:
    from ..errors import PyLeanXError
    from ..names import validate_identifier

    if n == "this":
        return allow_this
    if n == "_":
        return True
    try:
        validate_identifier(n)
    except PyLeanXError:
        return False
    return True


def _split_assign(lean: str, masked: str) -> tuple[str, str | None]:
    """``have h : P := by tac`` -> (``have h : P``, ``tac``); ``:= term`` -> ``exact term``."""
    from .source import top_level

    k = top_level(masked, re.compile(r":="))
    if k < 0:
        return lean, None
    head, after = lean[:k], lean[k + 2:]
    a = after.strip()
    if a.startswith("by") and (len(a) == 2 or not (a[2].isalnum() or a[2] in "_'")):
        body = a[2:]
        first, _, more = body.partition("\n")
        text = (first.strip() + "\n" + textwrap.dedent(more)).strip() if first.strip() else \
            textwrap.dedent(more).strip()
        return head, text or None
    first, _, more = a.partition("\n")
    return head, ("exact " + first + ("\n" + textwrap.indent(textwrap.dedent(more), "  ")
                                      if more.strip() else "")).rstrip()


def _block_code(steps: list[StructuredStep], indent: str) -> str:
    if len(steps) == 1:
        return steps[0].code
    inner = (",\n" + indent + "    ").join(s.code for s in steps)
    return f"pl.proof(\n{indent}    {inner})"


def restructure(decl: Declaration | str, index: SourceIndex, *, name: str = "",
                imports: tuple[str, ...] | list[str] = (), _plainer: int = 0) -> Restructured:
    """The proof of ``decl`` with its top-level structure in PyLeanX (module docstring).

    The result always builds as a PyLeanX theorem: if the structured form does not (a
    statement inside the proof binds a name the theorem already uses, say), the
    statements inside the proof are kept as Lean text, and failing that the proof is one
    Lean block; a note says so."""
    if isinstance(decl, str):
        decl = index[decl]
    st = statement_parts(decl, imports, verbatim=True)
    w = _Writer(decl, index, st)
    w.plain = _plainer >= 1
    label = name or decl.short.replace(".", "_") + "_rewritten"
    masked_body, _ = mask(decl.body)
    notes: list[str] = []
    steps_: list[StructuredStep]
    if _plainer == 1:
        notes.append("the statements inside the proof are kept as Lean text (as PyLeanX "
                     "expressions they did not build)")
    if _UNSUPPORTED.search(masked_body) or _plainer >= 2 or decl.fields:
        found = _UNSUPPORTED.search(masked_body)
        notes.append("the proof gives the fields after `where`: kept as one Lean block"
                     if decl.fields and not found
                     else f"the proof uses `{found.group(1)}`: kept as one Lean block" if found
                     else "the structured proof did not build: kept as one Lean block")
        steps_ = [StructuredStep("1", "other", "", strip_comments(decl.body.strip()),
                                 "The proof, as written in Lean.", decl.body_line)]
        body = strip_comments(decl.body.strip())
        if decl.fields:
            # `where` and its fields are the structure `{ field := value ... }`
            tac = "exact {\n" + textwrap.indent(textwrap.dedent(
                strip_comments(decl.body).strip("\n")), "    ").rstrip() + " }"
        elif body.startswith("by"):
            # the block's first line may follow `by`; the others share an indentation
            first, _, more = body[2:].partition("\n")
            tac = textwrap.dedent(more).strip("\n")
            if first.strip():
                tac = (first.strip() + "\n" + tac).strip()
        else:
            tac = "exact " + body
        steps_[0].code = f"pl.conclude(proof=pl.raw_tactic({tac!r}))"
    else:
        sk = sketch(decl, index)
        if masked_body.lstrip().startswith("by"):
            steps_ = w.steps(sk)
        else:
            body = " ".join(strip_comments(decl.body).split())
            parts = _split_args(body)
            laid = strip_comments(decl.body).strip("\n")
            first, _, more = laid.strip().partition("\n")
            if more.strip() and re.search(r"(?<![\w.])by(?![\w'])", masked_body):
                # a tactic block inside the term: its lines must stay lines
                laid = "exact " + first.strip() + "\n" + textwrap.indent(
                    textwrap.dedent(more), "  ")
            else:
                laid = "exact " + body
            code = f"pl.conclude(proof=pl.raw_tactic({laid!r}))"
            if parts and w.project_theorem(parts[0]):
                code = f"pl.exact({w.term(body)})"
            elif not re.search(r"(?<![\w.])by(?![\w'])", masked_body) and w.builds(
                    f"pl.exact(pl.lean_term({body!r}))"):
                code = f"pl.exact(pl.lean_term({body!r}))"     # a term with no tactic block
            steps_ = [StructuredStep("1", "conclude", code, body, sk[0].words if sk else "",
                                     decl.body_line, sk[0].cites if sk else (),
                                     code.startswith("pl.exact"))]
    if decl.private:
        notes.append("the theorem is private to its file: Lean can check the rewrite only "
                     "inside that file")
    used_private = [c for s in steps_ for t in s.walk() for c in t.cites
                    if c in index.decls and index.decls[c].private]
    if used_private:
        notes.append("cites private lemmas (" + ", ".join(sorted(set(used_private))[:3])
                     + "): Lean can check the rewrite only inside its file")
    notes += w.notes
    if len(steps_) == 1 and not steps_[0].children:
        proof = steps_[0].code
    else:
        proof = "pl.proof(\n        " + ",\n        ".join(
            _with_comment(s) for s in steps_) + ")"
    leaves = [t for s in steps_ for t in s.walk() if not t.children]
    done_, total = sum(t.structured for t in leaves), len(leaves)
    comment = (f"{decl.name} ({decl.module}, line {decl.line}): its proof's top-level "
               f"structure in PyLeanX\n(pyleanx.reading.structure; {done_} of {total} "
               f"steps as PyLeanX constructs, the rest and each step's own proof as Lean)")
    script = st.script(label, comment, proof)
    out = Restructured(decl, script, steps_, tuple(st.imports), tuple(st.opens), notes, label)
    if _plainer < 2:
        try:
            out.theorem.to_lean()
        except Exception:  # noqa: BLE001 - a plainer form is tried
            if _NO_LADDER:
                raise
            return restructure(decl, index, name=name, imports=imports, _plainer=_plainer + 1)
    return out


def _with_comment(s: StructuredStep) -> str:
    words = " ".join(s.words.split())
    if len(words) > 90:
        words = words[:89] + "…"
    return f"# {s.number}. {words} (line {s.line})\n        {s.code}" if words else s.code


#: debugging: let the error of a structured form that does not build escape
_NO_LADDER = False

__all__ = ["Restructured", "StructuredStep", "restructure", "strip_comments", "verify_rewrites"]
