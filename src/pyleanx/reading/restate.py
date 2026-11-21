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
    for names, typ, bracket in binder_groups(decl.binders):
        if bracket == "[":
            k += 1
            hyps.append(Hyp((f"inst✝{'' if k == 1 else k}",), typ))
            continue
        hyps.append(Hyp(tuple(names.split()), typ))
    return GoalState(None, tuple(hyps), " ".join(decl.statement.split()))


def namespaces(decl: Declaration) -> list[str]:
    """The namespaces a declaration's statement is written in: the enclosing namespaces
    (outermost first) and the ones its file opens."""
    parts = decl.namespace.split(".") if decl.namespace else []
    out = [".".join(parts[:k]) for k in range(1, len(parts) + 1)]
    own = decl.name.rsplit(".", 1)[0]
    if own and own not in out and own != decl.namespace:
        out.append(own)
    for o in decl.opens:
        if o not in out:
            out.append(o)
    return out


def restate(decl: Declaration | str, index: SourceIndex | None = None, *, name: str = "",
            paper: str = "", imports: tuple[str, ...] | list[str] = ()) -> Restatement:
    """``decl`` as a PyLeanX theorem citing it (see the module docstring)."""
    if isinstance(decl, str):
        if index is None:
            raise ValueError("give the SourceIndex to look the name up in")
        decl = index[decl]
    if decl.kind != "theorem":
        raise ValueError(f"{decl.name} is a {decl.kind}, not a theorem")
    g = goal_of(decl)
    taken: set[str] = set()
    names: dict[int, str] = {}
    bound: dict[str, Any] = {}
    label = name or f"{decl.short}_restated"
    lines = ["import pyleanx as pl", "from fractions import Fraction", "",
             f"# {decl.name} ({decl.module}, line {decl.line}), restated by "
             f"pyleanx.reading.restate: the proof cites it", ""]
    variables, assumptions, conclusion = statement_script(g, decl.name, lines, taken, names,
                                                          bound)
    # the explicit arguments of the declaration, in order, for `exact decl args`
    args: list[str] = []
    for names_, typ, bracket in binder_groups(decl.binders):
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
    opens = namespaces(decl)
    hyp_src = ", ".join(f"{n!r}: {_py(e, names)}" for n, e in assumptions)
    cite = f"pl.ref({decl.name!r}, imports={[decl.module]!r})"
    proof = f"pl.exact({cite}({', '.join(args)}))" if args else f"pl.exact({cite})"
    lines += ["", "theorem = pl.Theorem(", f"    {label!r}, [{', '.join(variables)}],",
              f"    assumptions={{{hyp_src}}},", f"    conclusion={_py(conclusion, names)},",
              f"    imports={mods!r},", f"    opens={opens!r},",
              f"    proof={proof})", ""]
    script = "\n".join(lines)
    ns: dict[str, Any] = {}
    exec(compile(script, f"<restatement of {decl.name}>", "exec"), ns)  # noqa: S102
    return Restatement(decl, script, ns["theorem"], decl.name, tuple(mods), tuple(opens),
                       paper)


def with_name(r: Restatement, name: str) -> Restatement:
    """The same restatement under another theorem name."""
    return restate(r.decl, name=name, paper=r.paper, imports=r.imports)


__all__ = ["Restatement", "goal_of", "namespaces", "restate", "with_name"]
del dataclasses, _ident
