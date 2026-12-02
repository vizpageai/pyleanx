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

``restate(decl, index, unfold=True)`` writes the statement out when its conclusion is a
definition of the development applied to arguments (``MainConclusion ν``): the
definition's body takes its place, so the theorem says what is proved, not only what it
is called. Lean accepts the same citation for it (unfolding a definition), which
:meth:`Restatement.verify` checks; :meth:`Restatement.definitions` lists the
definitions the statement is written in, to read next.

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
    unfolded: tuple[str, ...] = ()   # definitions written out in the statement
    statement: str = ""              # the conclusion as stated here (Lean text)
    context: Declaration | None = None   # the definition written out, if any

    def definitions(self, index: SourceIndex) -> list[Declaration]:
        """The definitions of ``index`` that the statement mentions, in order of first
        mention: what to read to understand it."""
        text = " ".join([self.decl.binders, self.statement or self.decl.statement])
        return mentioned(text, self.context or self.decl, index)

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
    own = binder_groups(decl.binders, untyped=True)
    # an argument of the theorem hides a section variable of the same name
    hidden = {n for names, _, _ in own for n in names.split()}
    gone = {n for names, _, _ in section_variables(decl) for n in names.split()
            if n in hidden}
    section = [(" ".join(n for n in names.split() if n not in hidden), typ, bracket)
               for names, typ, bracket in section_variables(decl)]

    def about_hidden(typ: str) -> bool:      # `[Group F]` for the section's `F`
        return any(re.search(rf"(?<![\w.']){re.escape(n)}(?![\w'])", typ) for n in gone)

    groups = [*[g for g in section
                if (g[0] or g[2] == "[") and not (g[2] == "[" and about_hidden(g[1]))], *own]
    used = {n for names, _, _ in groups for n in names.split()}
    anon = 0
    for names, typ, bracket in groups:
        if not typ and bracket != "[":
            # `{α β}`: Lean infers the type. A type variable when it is plainly one (an
            # argument of an arrow, the type of a binder, the subject of an instance);
            # otherwise a hole `(i : _)`, which Lean fills in as it did for the source.
            typ = "Type*" if all(_used_as_type(n, groups) for n in names.split()) else "_"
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


def _used_as_type(name: str, groups: list[tuple[str, str, str]]) -> bool:
    """Is ``name`` used as a type in the other binders: ``(x : α)``, ``f : α → β``,
    ``[Primcodable α]``, ``Set α``?"""
    word = re.compile(r"(?<![\w.'])" + re.escape(name) + r"(?![\w.'])")
    for _, typ, bracket in groups:
        if not typ or not word.search(typ):
            continue
        parts = [x.strip(" ()") for x in re.split(r"→|×|->", typ)]
        if name in parts or (bracket == "[" and typ.split()[-1].strip("()") == name) or \
                re.search(rf"(?:Set|Finset|List|Option|Multiset) \(?{re.escape(name)}\b", typ):
            return True
    return False


def section_variables(decl: Declaration) -> list[tuple[str, str, str]]:
    """The section ``variable`` binders that are part of ``decl``'s statement, as Lean 4
    includes them: those its arguments or type mention (and those their types mention),
    and the instance arguments on them."""
    groups = binder_groups(decl.variables, untyped=True) if decl.variables else []
    if not groups:
        return []

    def mentions(text: str, name: str) -> bool:
        return re.search(rf"(?<![\w.']){re.escape(name)}(?![\w'₀-₉])", text) is not None

    # `include h`: an argument although the statement does not mention it
    text = f"{decl.binders} {decl.statement} " + " ".join(decl.included)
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
            keep[k] = bool(used) and used <= kept and typ not in decl.omitted
    out = []
    for k, (names, typ, bracket) in enumerate(groups):
        left = " ".join(n for n in names.split() if n not in decl.omitted)
        if keep[k] and (left or bracket == "["):
            out.append((left, typ, bracket))
    return out


def namespaces(decl: Declaration, enclosing: bool = True) -> list[str]:
    """The namespaces a declaration's statement is written in: the enclosing namespaces
    (outermost first; left out with ``enclosing=False``, for a theorem that is itself
    stated in ``decl.namespace``) and the ones its file opens."""
    parts = decl.namespace.split(".") if decl.namespace else []
    out = [".".join(parts[:k]) for k in range(1, len(parts) + 1)] if enclosing else []
    own = decl.name.rsplit(".", 1)[0] if "." in decl.name else ""
    if own and own not in out and own != decl.namespace:
        out.append(own)
    for o in decl.opens:
        if o not in out:
            out.append(o)
    out += [f"scoped {o}" for o in decl.scoped if o not in out]
    return out


_WORD = r"[^\W\d][\w'₀-₉]*(?:\.[^\W\d][\w'₀-₉]*)*"
_KINDS = ("def", "abbrev", "structure", "inductive", "class")


def _top_words(text: str) -> list[str]:
    """``text`` split at spaces outside brackets."""
    out, depth, cur = [], 0, ""
    for ch in text.strip():
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        if ch.isspace() and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += ch
    return [*out, cur] if cur else out


def unfold_definition(text: str, decl: Declaration, index: SourceIndex
                      ) -> tuple[str, Declaration] | None:
    """``D a₁ … aₙ``, where ``D`` is a definition of ``index`` with ``n`` explicit
    arguments and a body: the body with the arguments in place of the parameters, and the
    definition. ``None`` when ``text`` is not of that form (or a substitution could
    capture a variable the body binds)."""
    words = _top_words(text)
    if not words or not re.fullmatch(_WORD, words[0]):
        return None
    hit = next((n for n in index.resolve(words[0], decl) if n in index.decls
                and index.decls[n].kind in ("def", "abbrev")), None)
    if hit is None:
        return None
    d = index.decls[hit]
    params = [n for names, _, br in binder_groups(d.binders) if br == "("
              for n in names.split()]
    body = " ".join(d.body.split())
    if len(params) != len(words) - 1 or not body or body.startswith(("by ", "match ")):
        return None
    pairs = [(q, a) for q, a in zip(params, words[1:], strict=True) if q != a]
    if pairs:
        bound = set(re.findall(r"(?:∀|∃|fun|λ)\s*\(?\s*((?:[^\W\d][\w'₀-₉]*\s*)+)", body))
        binders = {w for group in bound for w in group.split()}
        free = {w for _, a in pairs for w in re.findall(_WORD, a)}
        if binders & free or {q for q, _ in pairs} & free:
            return None
        for q, a in pairs:
            atom = re.fullmatch(_WORD, a) or re.fullmatch(r"\d+(?:\.\d+)?", a)
            arg = a if atom or a[:1] in "(⟨" else f"({a})"
            body = arg.join(re.split(rf"(?<![\w.'₀-₉]){re.escape(q)}(?![\w'₀-₉])", body))
    return body, d


def mentioned(text: str, decl: Declaration, index: SourceIndex) -> list[Declaration]:
    """The definitions, structures and inductive types of ``index`` named in ``text`` (as
    read from ``decl``'s namespaces), in order of first mention."""
    out: dict[str, Declaration] = {}
    for tok in re.findall(_WORD, text):
        for n in index.resolve(tok, decl):
            d = index.decls.get(n)
            if d is not None and d.kind in _KINDS and n not in out:
                out[n] = d
    return list(out.values())


def restate(decl: Declaration | str, index: SourceIndex | None = None, *, name: str = "",
            paper: str = "", imports: tuple[str, ...] | list[str] = (),
            unfold: bool = False) -> Restatement:
    """``decl`` as a PyLeanX theorem citing it (see the module docstring).

    ``unfold=True`` (needs ``index``): a conclusion that is a definition of the
    development applied to arguments is replaced by the definition's body."""
    if isinstance(decl, str):
        if index is None:
            raise ValueError("give the SourceIndex to look the name up in")
        decl = index[decl]
    st = statement_parts(decl, imports)
    unfolded: tuple[str, ...] = ()
    stated, context = " ".join(decl.statement.split()), None
    if unfold:
        if index is None:
            raise ValueError("unfold=True needs the SourceIndex the definition is in")
        hit = unfold_definition(stated, decl, index)
        if hit is not None:
            stated, context = hit
            unfolded = (context.name,)
            st.conclusion = f"pl.lean_prop({stated!r})"
            st.imports = list(dict.fromkeys([*st.imports, context.module]))
            st.opens = list(dict.fromkeys([*st.opens, *namespaces(context)]))
    cite = f"pl.ref({decl.name!r}, imports={[decl.module]!r})"
    proof = f"pl.exact({cite}({', '.join(st.args)}))" if st.args else f"pl.exact({cite})"
    label = name or f"{decl.short}_restated"
    comment = (f"{decl.name} ({decl.module}, line {decl.line}), restated by "
               "pyleanx.reading.restate: the proof cites it")
    if context is not None:
        comment += (f"\nits conclusion `{' '.join(decl.statement.split())}` is written out: "
                    f"the body of {context.name} ({context.module}, line {context.line})")
    script = st.script(label, comment, proof)
    ns: dict[str, Any] = {}
    exec(compile(script, f"<restatement of {decl.name}>", "exec"), ns)  # noqa: S102
    return Restatement(decl, script, ns["theorem"], decl.name, tuple(st.imports),
                       tuple(st.opens), paper, unfolded=unfolded, statement=stated,
                       context=context)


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
    implicit: list[str] = field(default_factory=list)    # variables written ``{x : T}``
    namespace: str = ""                                  # the namespace it is stated in
    type_params: list[str] = field(default_factory=list)  # ones no variable's type names
    order: list[str] = field(default_factory=list)       # the arguments in source order
    local_instances: list[str] = field(default_factory=list)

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
            *([f"    implicit={self.implicit!r},"] if self.implicit else []),
            *([f"    type_params=[{', '.join(self.type_params)}],"] if self.type_params
              else []),
            *([f"    order={self.order!r},"] if self.order else []),
            *([f"    namespace={self.namespace!r},"] if self.namespace else []),
            *([f"    local_instances={self.local_instances!r},"] if self.local_instances
              else []),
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
    hidden = [n for names_, _, bracket in [*section_variables(decl),
                                           *binder_groups(decl.binders, untyped=True)]
              if bracket in "{⦃" for n in names_.split() if n in bound]
    declared = [m.group(1) for ln in lines
                if (m := re.match(r"(\w+) = pl\.type_param\(", ln))]
    used = " ".join(ln for ln in lines if " = pl.var(" in ln)
    loose = [t for t in declared if not re.search(rf"(?<![\w.]){re.escape(t)}(?![\w])", used)]
    # the arguments in the order of the source, when it is not the order PyLeanX writes
    # (variables, instances, hypotheses): Lean reads each argument after the ones before it
    hyp_names = [n for n, _ in assumptions]
    source: list[str] = []
    for h in g.hyps:
        if any("✝" in n for n in h.names):
            if h.type.strip() in instances:
                source.append(f"[{h.type.strip()}]")
            continue
        source.extend(n for n in h.names if n in bound or n in hyp_names)
    usual = [*[n for n in bound if n in source], *[f"[{i}]" for i in instances],
             *hyp_names]
    order = source if source != [x for x in usual if x in source] else []
    return StatementParts(lines, variables, hyp_src, _py(conclusion, names), args, mods,
                          namespaces(decl, enclosing=False), names, bound, instances, hidden,
                          decl.namespace, loose, order, list(decl.local_instances))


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
