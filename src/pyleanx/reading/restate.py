"""A theorem of a Lean library, restated as a PyLeanX theorem that cites it.

    idx = SourceIndex.load("lean/OAI/Analysis/VlasovMaxwell", root="lean")
    r = restate(idx["no_bounded_doubling_times"], name="paper_no_blowup")
    print(r.script)              # the PyLeanX theorem: variables, hypotheses, conclusion
    r.verify()                   # Lean checks the citation (the library must be built)
    r.same_statement()           # ... and that the statement is the library's, by `rfl`

The statement is rebuilt from the declaration's source (its binders and type), the way
:mod:`.rewrite` rebuilds it from an elaborated goal: numbers, arithmetic and relations
become PyLeanX expressions, everything else stays Lean text (``pl.lean_prop``). It is
written in the library's own terms, so the theorem opens the declaration's namespaces
(``pl.Theorem(..., opens=[...])``). The proof does not repeat the library's proof: it is
``exact <declaration> <explicit arguments>``, which Lean checks against the compiled
library (vendor it with ``pyleanx add``; ``narrow_imports=True`` keeps it loadable without
all of Mathlib).

Two checks, both by Lean: :meth:`Restatement.verify` (the citation proves the PyLeanX
statement, axioms audited as always) and :meth:`Restatement.same_statement` (the PyLeanX
statement *is* the library's statement, by ``rfl``). Without a built library neither can
run, and nothing is claimed.
"""

from __future__ import annotations

import dataclasses
import re
from dataclasses import dataclass, field
from typing import Any

from .goals import GoalState, Hyp
from .rewrite import _ident, _py, statement_script
from .sketch import statement_words
from .source import Declaration, SourceIndex, binder_groups
from .steps import is_fact


@dataclass
class Restatement:
    """A library theorem as a PyLeanX theorem that cites it."""

    decl: Declaration
    script: str
    theorem: Any
    citation: str                    # the Lean declaration the proof cites
    imports: tuple[str, ...]
    opens: tuple[str, ...]
    paper: str = ""                  # a paper label, when given
    notes: list[str] = field(default_factory=list)

    @property
    def words(self) -> str:
        return statement_words(self.decl.binders, self.decl.statement)

    def verify(self, project: object = None, **kw: Any) -> Any:
        """Lean checks the PyLeanX theorem (its proof cites the library)."""
        return self.theorem.verify(project, **kw)

    def same_statement(self, project: object = None, **kw: Any) -> Any:
        """Lean checks that the PyLeanX statement is the library's, by ``rfl``."""
        return self.theorem.same_statement_as(self.citation, imports=self.imports,
                                              project=project, **kw)


def goal_of(decl: Declaration) -> GoalState:
    """The declaration's binders and type as a goal (hypotheses ⊢ statement)."""
    hyps: list[Hyp] = []
    k = 0
    groups = [*section_variables(decl), *binder_groups(decl.binders)]
    used = {n for names, _, _ in groups for n in names.split()}
    anon = 0
    for names, typ, bracket in groups:
        if bracket == "[":
            k += 1
            hyps.append(Hyp((f"inst✝{'' if k == 1 else k}",), typ))
            continue
        named = []
        for n in names.split():
            if n == "_":       # an anonymous hypothesis: any fresh name states the same
                anon += 1
                while (n := f"h_anon{anon if anon > 1 else ''}") in used:
                    anon += 1
                used.add(n)
            named.append(n)
        hyps.append(Hyp(tuple(named), typ))
    return GoalState(None, tuple(hyps), " ".join(decl.statement.split()))


def section_variables(decl: Declaration) -> list[tuple[str, str, str]]:
    """The section ``variable`` binders that are part of ``decl``'s statement, as Lean 4
    includes them: those its arguments or type mention (and those their types mention),
    and the instance arguments on them."""
    groups = binder_groups(decl.variables) if decl.variables else []
    if not groups:
        return []

    def mentions(text: str, name: str) -> bool:
        return re.search(rf"(?<![\w.']){re.escape(name)}(?![\w'₀-₉])", text) is not None

    text = f"{decl.binders} {decl.statement}"
    keep = [False] * len(groups)
    changed = True
    while changed:
        changed = False
        for k, (names, typ, bracket) in enumerate(groups):
            if keep[k] or bracket == "[":
                continue
            if any(mentions(text, n) for n in names.split()):
                keep[k] = True
                text += " " + typ
                changed = True
    kept = {n for k, (names, _, _) in enumerate(groups) if keep[k] for n in names.split()}
    every = {n for names, _, b in groups if b != "[" for n in names.split()}
    for k, (_, typ, bracket) in enumerate(groups):
        if bracket == "[":
            used = {n for n in every if mentions(typ, n)}
            keep[k] = bool(used) and used <= kept
    return [g for k, g in enumerate(groups) if keep[k]]


def namespaces(decl: Declaration) -> list[str]:
    """The namespaces a declaration's statement is written in: the enclosing namespaces
    (outermost first) and the ones its file opens."""
    parts = decl.namespace.split(".") if decl.namespace else []
    out = [".".join(parts[:k]) for k in range(1, len(parts) + 1)]
    own = decl.name.rsplit(".", 1)[0] if "." in decl.name else ""
    if own and own not in out and own != decl.namespace:
        out.append(own)
    for o in decl.opens:
        if o not in out:
            out.append(o)
    out += [f"scoped {o}" for o in decl.scoped if o not in out]
    return out


def restate(decl: Declaration | str, index: SourceIndex | None = None, *, name: str = "",
            paper: str = "", imports: tuple[str, ...] | list[str] = ()) -> Restatement:
    """``decl`` as a PyLeanX theorem citing it (see the module docstring)."""
    if isinstance(decl, str):
        if index is None:
            raise ValueError("give the SourceIndex to look the name up in")
        decl = index[decl]
    st = statement_parts(decl, imports)
    cite = f"pl.ref({decl.name!r}, imports={[decl.module]!r})"
    proof = f"pl.exact({cite}({', '.join(st.args)}))" if st.args else f"pl.exact({cite})"
    label = name or f"{decl.short}_restated"
    script = st.script(label, f"{decl.name} ({decl.module}, line {decl.line}), restated by "
                              f"pyleanx.reading.restate: the proof cites it", proof)
    ns: dict[str, Any] = {}
    exec(compile(script, f"<restatement of {decl.name}>", "exec"), ns)  # noqa: S102
    return Restatement(decl, script, ns["theorem"], decl.name, tuple(st.imports),
                       tuple(st.opens), paper)


@dataclass
class StatementParts:
    """A theorem's statement as PyLeanX script parts (see :func:`statement_parts`)."""

    variable_lines: list[str]      # ``x = pl.var('x', pl.Real)`` …
    variables: list[str]           # their Python identifiers, in order
    assumptions: str               # the ``assumptions={…}`` dictionary's items
    conclusion: str                # Python source of the conclusion
    args: list[str]                # Python sources of the explicit arguments, in order
    imports: list[str]
    opens: list[str]
    names: dict[int, str]          # variable object id -> identifier
    bound: dict[str, Any]          # Lean name -> variable
    instances: list[str] = field(default_factory=list)   # ``[NeZero d]`` arguments, as text

    def script(self, label: str, comment: str, proof: str) -> str:
        """The whole script: ``theorem = pl.Theorem(label, …, proof=<proof>)``."""
        head = ["import pyleanx as pl", "from fractions import Fraction", "",
                *(f"# {c}" if c else "#" for c in comment.split("\n")), ""]
        return "\n".join([
            *head, *self.variable_lines, "", "theorem = pl.Theorem(",
            f"    {label!r}, [{', '.join(self.variables)}],",
            f"    assumptions={{{self.assumptions}}},", f"    conclusion={self.conclusion},",
            f"    imports={self.imports!r},", f"    opens={self.opens!r},",
            *([f"    instances={self.instances!r},"] if self.instances else []),
            f"    proof={proof})", ""])


def statement_parts(decl: Declaration, imports: tuple[str, ...] | list[str] = (), *,
                    verbatim: bool = False) -> StatementParts:
    """The statement of ``decl`` (a theorem) as PyLeanX script parts: its variables,
    hypotheses and conclusion, the imports (its module) and the namespaces it opens.

    ``verbatim=True`` keeps each hypothesis and the conclusion as written in the source
    unless the PyLeanX expression renders back to the same text (up to spaces and
    parentheses): a proof kept as Lean text may depend on how its goal is written
    (``x⁻¹`` and ``1 / x`` are equal, but ``apply`` and ``rw`` see different terms)."""
    from ..terms import lean_prop

    if decl.kind != "theorem":
        raise ValueError(f"{decl.name} is a {decl.kind}, not a theorem")
    g = goal_of(decl)
    taken: set[str] = set()
    names: dict[int, str] = {}
    bound: dict[str, Any] = {}
    lines: list[str] = []
    instances: list[str] = []
    variables, assumptions, conclusion = statement_script(g, decl.name, lines, taken, names,
                                                          bound, instances)
    if verbatim:
        types = {n: h.type for h in g.hyps for n in h.names}
        assumptions = [(n, _as_written(e, types.get(n, ""), lean_prop))
                       for n, e in assumptions]
        conclusion = _as_written(conclusion, g.target, lean_prop)
    # the explicit arguments of the declaration, in order, for `exact decl args`
    args: list[str] = []
    for names_, typ, bracket in [*section_variables(decl), *binder_groups(decl.binders)]:
        if bracket != "(":
            continue
        for n in names_.split():
            if n in bound:
                args.append(names[id(bound[n])])
            elif is_fact(n, typ):
                args.append(f"pl.hyp({n!r})")
            else:
                args.append(f"pl.lean_term({n!r})")
    mods = list(dict.fromkeys([*imports, decl.module]))
    hyp_src = ", ".join(f"{n!r}: {_py(e, names)}" for n, e in assumptions)
    return StatementParts(lines, variables, hyp_src, _py(conclusion, names), args, mods,
                          namespaces(decl), names, bound, instances)


def _as_written(e: Any, text: str, lean_prop: Any) -> Any:
    """``e`` if it renders as ``text`` (up to spaces and parentheses), else ``text``."""
    from ..render.lean import render_expr

    def key(s: str) -> str:
        return "".join(ch for ch in s if not ch.isspace() and ch not in "()")

    if not text.strip():
        return e
    try:
        if key(render_expr(e)) == key(text):
            return e
    except Exception:  # noqa: BLE001 - kept as written
        pass
    return lean_prop(" ".join(text.split()))


def with_name(r: Restatement, name: str) -> Restatement:
    """The same restatement under another theorem name."""
    return restate(r.decl, name=name, paper=r.paper, imports=r.imports)


__all__ = ["Restatement", "StatementParts", "goal_of", "namespaces", "restate",
           "statement_parts", "with_name"]
del dataclasses, _ident
