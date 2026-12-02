"""A Lean proof, rewritten as a PyLeanX written proof (and checked by Lean again).

    p = pl.read_lean("File.lean", "my_lemma")
    rw = pyleanx.reading.rewrite.rewrite(p)            # faithful: keeps Lean's tactics
    print(rw.script)                                   # a Python script, claims with reasons
    rw.theorem.prose()                                 # the written proof, read back
    rw.verify()                                        # Lean checks it; then
    rw.theorem.same_statement_as(p.name, imports=…)    # ... and that it states the same

The theorem's variables and hypotheses come from the proof's first goal, its statement
from that goal's target. Each top-level ``have h : P`` becomes ``pl.claim(P, because=[…],
name="h")``: the facts it cites and the library lemmas it used are its reasons. The rest of
the proof becomes the conclusion.

* ``mode="faithful"`` (default): each claim and the conclusion keep the Lean tactics that
  proved them (``pl.raw_tactic``; ``verify`` allows raw tactics for this theorem only, and
  the axiom audit applies as always). The rewrite then verifies whenever the original did.
* ``mode="natural"``: the claims and the conclusion are justified by PyLeanX's own gap
  filler from their reasons. Shorter and closer to a textbook, but not every step closes.

Statements PyLeanX can read become PyLeanX expressions; everything else (an integral, an
unknown function) stays Lean text inside them (``pl.lean_term``, ``pl.lean_prop``), which
Lean elaborates. The script is the source of truth: :attr:`Rewrite.theorem` is built by
running it.
"""

from __future__ import annotations

import keyword
import re
import textwrap
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any

from .goals import GoalState
from .proof import LeanProof
from .steps import Step, is_fact
from .terms import _LEAN, ParseError, _balanced_outer, _Converter, _needs_parens, parse

_SORTS = {"ℕ": "Nat", "ℤ": "Int", "ℚ": "Rat", "ℝ": "Real"}


@dataclass
class Rewrite:
    source: LeanProof
    script: str
    mode: str
    notes: list[str] = field(default_factory=list)
    theorem: Any = None
    imports: tuple[str, ...] = ()

    def verify(self, project: object = None, **kw: Any) -> Any:
        """Verify the rewritten theorem with Lean (raw tactics allowed for it alone)."""
        import dataclasses

        from ..project import find_project

        proj = find_project(project)  # type: ignore[arg-type]
        if self.mode == "faithful" and not proj.policy.allow_raw_tactics:
            proj = proj.with_(policy=dataclasses.replace(proj.policy, allow_raw_tactics=True))
        return self.theorem.verify(proj, **kw)


class _Bound(_Converter):
    """Statements over the rewritten theorem's variables; other parts as Lean text."""

    def __init__(self, context: GoalState | None, bound: dict[str, Any]) -> None:
        super().__init__(context)
        self.bound = bound

    def var(self, name: str, sort: str) -> Any:
        from .. import types
        from ..terms import LeanTerm

        v = self.bound.get(name)
        if v is not None and getattr(v.sort, "name", None) == sort:
            return v
        text = f"({name})" if _needs_parens(name) else name
        return LeanTerm(text, getattr(types, sort))

    def cast_atom(self, name: str, sort: str) -> Any:
        from .. import types
        from ..terms import LeanTerm

        return LeanTerm(f"(↑{name} : {_LEAN[sort]})", getattr(types, sort))


class _Local(_Bound):
    """Statements inside a proof: a name that is not a variable of the theorem (one a
    step obtained or a pattern bound) has a type the statement does not give, so it is
    Lean text of unknown sort, not a real number."""

    def var(self, name: str, sort: str) -> Any:
        from ..terms import LeanTerm
        from ..types import UNKNOWN

        if name in self.bound:
            return super().var(name, sort)
        return LeanTerm(f"({name})" if _needs_parens(name) else name, UNKNOWN)


def _ident(name: str, taken: set[str]) -> str:
    """A Python identifier for a Lean name (θ stays θ; h₁ becomes h_1)."""
    sub = str.maketrans("₀₁₂₃₄₅₆₇₈₉'", "0123456789_")
    py = re.sub(r"\W", "_", name.translate(sub))
    if not py or py[0].isdigit() or keyword.iskeyword(py) or py in ("pl", "Fraction"):
        py = "v_" + py
    base, k = py, 1
    while py in taken:
        k += 1
        py = f"{base}_{k}"
    taken.add(py)
    return py


def _py(e: Any, names: dict[int, str]) -> str:
    """Python source building the PyLeanX expression ``e``."""
    from ..expr import BinOp, Compare, Lit, Logic, Neg, NotP, PropConst, Var
    from ..terms import LeanTerm

    if isinstance(e, Var):
        return names[id(e)]
    if isinstance(e, Lit):
        v: Fraction = e.value
        if v.denominator == 1:
            return str(v.numerator)       # takes the sort of what it is compared/added to
        sort = f", sort=pl.{e.sort.name}" if e.sort is not None else ""
        return f"pl.rat({v.numerator}, {v.denominator}{sort})"
    if isinstance(e, LeanTerm):
        if e.sort.name == "Prop":
            return f"pl.lean_prop({e.text!r})"
        if e.sort.name == "_":         # a name whose type the source does not state here
            return f"pl.lean_term({e.text!r})"
        return f"pl.lean_term({e.text!r}, pl.{e.sort.name})"
    if isinstance(e, PropConst):
        return "pl.TRUE" if e.value else "pl.FALSE"
    if isinstance(e, Neg):
        return f"(-{_py(e.arg, names)})"
    if isinstance(e, BinOp):
        op = {"add": "+", "sub": "-", "mul": "*", "div": "/", "mod": "%", "pow": "**"}[e.op]
        lhs = _py(e.lhs, names)
        if isinstance(e.lhs, Lit) and isinstance(e.rhs, Lit):
            # two Python numbers would be combined by Python (1 / 2 -> 0.5, 1024 ** 2 ->
            # 1048576); a PyLeanX literal on the left keeps the operation as written
            v = e.lhs.value
            sort = f", sort=pl.{e.lhs.sort.name}" if e.lhs.sort is not None else ""
            lhs = f"pl.rat({v.numerator}, {v.denominator}{sort})"
        return f"({lhs} {op} {_py(e.rhs, names)})"
    if isinstance(e, Compare):
        fn = {"eq": "Eq", "ne": "Ne", "lt": "Lt", "le": "Le", "gt": "Gt", "ge": "Ge"}[e.op]
        return f"pl.{fn}({_py(e.lhs, names)}, {_py(e.rhs, names)})"
    if isinstance(e, NotP):
        return f"pl.Not({_py(e.arg, names)})"
    if isinstance(e, Logic):
        fn = {"and": "And", "or": "Or", "implies": "Implies", "iff": "Iff"}[e.op]
        return f"pl.{fn}({_py(e.lhs, names)}, {_py(e.rhs, names)})"
    from ..render.lean import render_expr

    return f"pl.lean_prop({render_expr(e)!r})"


def _statement(text: str, conv: _Bound) -> Any:
    from ..terms import lean_prop

    try:
        return conv.prop(parse(text))
    except (ParseError, Exception):  # noqa: BLE001 - kept as Lean text
        return lean_prop(" ".join(text.split()))


#: what follows `→` in Mathlib's bundled-map notations (`E →L[ℝ] F`, `→ₗ[R]`, `→+`, `→*`,
#: `→ᵇ`, `→₀`, `→ₘ[μ]`, …), which are types of their own, not function arrows
_NOTATION_ARROW = re.compile(r"[.ₗₐₘₛᵤ+*ᵇ₀ᵃᵈ⋆∞]|[Lo]\[|o\s")


def _top_arrows(typ: str) -> list[str]:
    """``A → (B → C) → D`` -> ``[A, (B → C), D]`` (arrows at bracket depth 0)."""
    out, depth, cur = [], 0, ""
    k = 0
    while k < len(typ):
        ch = typ[k]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        if ch == "→" and depth == 0 and not _NOTATION_ARROW.match(typ, k + 1):
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
        k += 1
    out.append(cur.strip())
    return out


def _block(s: Step) -> str:
    """The step's source text with its own indentation removed (a tactic block)."""
    lines = s.text.split("\n")
    rest = [ln[s.column:] if ln[:s.column].strip() == "" else ln.lstrip() for ln in lines[1:]]
    return "\n".join([lines[0], *rest]).rstrip()


def _proof_part(s: Step) -> str:
    """``have h : P := by tac`` -> ``tac``; ``have h : P := term`` -> ``exact term``."""
    from .proof import _after_text

    text = _block(s)
    after = _after_text(text)
    if after.startswith("by"):
        body = after[2:]
        return textwrap.dedent(body.lstrip("\n") if body.startswith("\n") else body.strip()
                               ).strip()
    return f"exact {after}" if after else text


def rewrite(p: LeanProof, *, mode: str = "faithful", imports: tuple[str, ...] | list[str] = ()
            ) -> Rewrite:
    """Rewrite ``p`` as a PyLeanX written proof (see the module docstring)."""
    if mode not in ("faithful", "natural"):
        raise ValueError("mode must be 'faithful' or 'natural'")
    g = p.initial if p.tactic_proof else None
    if g is None:
        raise ValueError(f"{p.name}: only tactic proofs (`:= by …`) can be rewritten")
    notes: list[str] = []
    taken: set[str] = set()
    names: dict[int, str] = {}
    bound: dict[str, Any] = {}
    lines = ["import pyleanx as pl", "from fractions import Fraction", "",
             f"# {p.name}, read from {p.file or 'Lean source'}"
             f"{f' (line {p.first_line})' if p.first_line else ''} and rewritten by "
             f"pyleanx.reading.rewrite ({mode})", ""]
    variables, assumptions, conclusion = statement_script(g, p.name, lines, taken, names,
                                                          bound)

    def stmt(e: Any) -> str:
        return _py(e, names)

    proof: list[str] = []
    top = p.top
    k = 0
    while k < len(top) and top[k].kind == "have" and len(top[k].introduced) == 1:
        s = top[k]
        h = s.introduced[0]
        reasons = [*s.cites, *(f"pl.ref({u!r})" for u in s.uses if u in set(p.used))]
        because = "[" + ", ".join(r if r.startswith("pl.ref") else repr(r) for r in reasons) \
            + "]"
        claim = _statement(h.type, _Bound(s.before, bound))
        extra = ""
        if mode == "faithful":
            extra = f",\n             proof=pl.raw_tactic({_proof_part(s)!r})"
        proof.append(f"    pl.claim({stmt(claim)},\n             because={because}, "
                     f"name={h.names[0]!r}{extra}),")
        k += 1
    rest = top[k:]
    if rest:
        if mode == "faithful":
            block = "\n".join(_block(s) for s in rest)
            proof.append(f"    pl.conclude(proof=pl.raw_tactic({block!r})),")
        else:
            cites = sorted({c for s in rest for c in s.cites})
            proof.append(f"    pl.conclude(because={cites!r}),")
        if len(rest) > 1 or rest[0].kind != "close":
            notes.append(f"steps after the last top-level `have` ({len(rest)}) form the "
                         "conclusion")
    hyp_src = ", ".join(f"{n!r}: {stmt(e)}" for n, e in assumptions)
    short = p.name.split(".")[-1]
    if not imports:     # the source's own imports (or those it was read with)
        used = (p.evidence.get("imports") or {}).get("used") if isinstance(
            p.evidence.get("imports"), dict) else None
        imports = used or p.evidence.get("file_imports") or ()
    imps = [m for m in dict.fromkeys(imports) if m != "Mathlib" or len(imports) == 1]
    lines += ["", "theorem = pl.Theorem(", f"    {short!r}, [{', '.join(variables)}],",
              f"    assumptions={{{hyp_src}}},", f"    conclusion={stmt(conclusion)},",
              *([f"    imports={imps!r},"] if imps else []),
              "    proof=pl.proof(", *proof, "    ))", ""]
    script = "\n".join(lines)
    ns: dict[str, Any] = {}
    exec(compile(script, f"<rewrite of {p.name}>", "exec"), ns)  # noqa: S102 - our own text
    return Rewrite(p, script, mode, notes, ns["theorem"], tuple(imps))


def statement_script(g: GoalState, label: str, lines: list[str], taken: set[str],
                     names: dict[int, str], bound: dict[str, Any],
                     instances: list[str] | None = None
                     ) -> tuple[list[str], list[tuple[str, Any]], Any]:
    """Script lines declaring the variables of a goal (appended to ``lines``), and its
    hypotheses and target as PyLeanX statements: (variable identifiers, [(name, prop)],
    conclusion). ``names`` maps each variable object to its identifier, ``bound`` each Lean
    name to its variable. Instance arguments that are not a structure on a type variable
    (``[NeZero d]``) are appended to ``instances`` when it is given (for
    ``Theorem(instances=…)``), and refused otherwise."""
    from .. import expr as E
    from .. import types

    # type variables {W : Type*} and their anonymous instances [NormedSpace ℝ W]
    tvars = [n for h in g.hyps for n in h.names
             if h.type.strip().startswith(("Type", "Sort")) and "✝" not in n]
    classes: dict[str, list[str]] = {t: [] for t in tvars}
    for h in g.hyps:
        if not any("✝" in n for n in h.names):
            continue
        typ = h.type.strip()
        last = typ.rsplit(" ", 1)
        if len(last) != 2 or last[1] not in classes:
            if instances is not None:      # `[NeZero d]`: kept as the theorem's own
                instances.append(typ)
                continue
            raise ValueError(f"{label}: the instance argument `{typ}` is not a structure on "
                             "a type variable; not expressible as a PyLeanX type parameter")
        classes[last[1]].append(last[0])
    params: dict[str, Any] = {}
    for t in tvars:
        py = _ident(t, taken)
        args = "".join(f", {c!r}" for c in classes[t])
        lines.append(f"{py} = pl.type_param({t!r}{args})")
        params[t] = (py, types.type_param(t, *classes[t]))

    def sort_of(typ: str) -> tuple[str, Any]:
        """(Python source, Sort) of a Lean type over ℕ ℤ ℚ ℝ, the type variables, → ."""
        parts = _top_arrows(typ)
        if len(parts) > 1:
            srcs = [sort_of(x) for x in parts]
            return (f"pl.Fn({', '.join(s for s, _ in srcs)})",
                    types.Fn(*(o for _, o in srcs)))
        t = parts[0].strip()
        if t.startswith("(") and t.endswith(")") and _balanced_outer(t):
            return sort_of(t[1:-1])
        if t in _SORTS:
            return f"pl.{_SORTS[t]}", getattr(types, _SORTS[t])
        if t in params:
            return params[t]
        deps = [v for v in params if re.search(rf"(?<![\w.]){re.escape(v)}(?![\w.'])", t)]
        if deps:       # `Set V`, `Measure α`: Lean text that mentions type parameters
            src = f"pl.Type({t!r}, depends_on=[{', '.join(params[v][0] for v in deps)}])"
            return src, types.lean_type(t, depends_on=[params[v][1] for v in deps])
        return f"pl.Type({t!r})", types.lean_type(t)

    variables: list[str] = []
    for h in g.hyps:
        if h.value is not None or all(is_fact(n, h.type) for n in h.names) or \
                any("✝" in n for n in h.names) or set(h.names) <= set(tvars):
            continue
        sort_src, sort_obj = sort_of(h.type)
        for n in h.names:
            py = _ident(n, taken)
            lines.append(f"{py} = pl.var({n!r}, {sort_src})")
            v = E.Var(n, sort_obj)
            names[id(v)] = py
            bound[n] = v
            variables.append(py)
    conv = _Bound(g, bound)
    assumptions: list[tuple[str, Any]] = []
    for h in g.hyps:
        if h.value is not None or not all(is_fact(n, h.type) for n in h.names):
            continue
        for n in h.names:
            assumptions.append((n, _statement(h.type, conv)))
    conclusion = _statement(g.target, conv)
    return variables, assumptions, conclusion


@dataclass(frozen=True)
class ContextCheck:
    """A rewrite checked by Lean inside its source file (see :func:`check_in_context`)."""

    name: str                 # the rewrite's name in the file
    ok: bool                  # no errors in the rewrite, and axioms within the policy
    errors: tuple[str, ...]
    axioms: tuple[str, ...] | None


def check_in_context(rewrites: list[Rewrite], source: str | Any, *, project: object = None,
                     imports: list[str] | None = None, timeout: float | None = None,
                     suffix: str = "_pyleanx") -> list[ContextCheck]:
    """Check rewrites of theorems of ``source`` (a Lean file or its text) where they can
    use everything the file defines: each rewritten theorem is rendered by PyLeanX, renamed
    ``<name><suffix>``, and appended to the file inside the theorem's namespaces and the
    file's ``open``s; Lean elaborates the result once and reports errors and ``#print
    axioms`` for each rewrite. ``imports`` replaces the file's imports (e.g. the minimal
    list a reading used)."""
    from pathlib import Path

    from ..backend.audit import parse_axiom_report
    from ..backend.leaninteract import LeanRepl
    from ..project import find_project
    from ..render.lean import render_module
    from .imports import _opens, with_imports

    proj = find_project(project)  # type: ignore[arg-type]
    text = Path(source).read_text(encoding="utf-8") if isinstance(source, Path) or (
        "\n" not in str(source) and str(source).endswith(".lean")) else str(source)
    if imports is not None:
        text = with_imports(text, imports)
    opens = [o for o in _opens(text)]
    blocks: list[str] = []
    names: list[str] = []
    for rw in rewrites:
        full = rw.source.name
        ns, short = (full.rsplit(".", 1) if "." in full else ("", full))
        src = render_module([rw.theorem], audit=False).source
        start = src.index(f"theorem {rw.theorem.name}")
        body = src[start:].replace(f"theorem {rw.theorem.name}",
                                   f"theorem {short}{suffix}", 1).rstrip()
        prefix = [f"namespace {part}" for part in ns.split(".")] if ns else []
        suffix_lines = [f"end {part}" for part in reversed(ns.split("."))] if ns else []
        opened = [f"open {o}" for o in opens if not ns.startswith(o)]
        blocks.append("\n".join([*prefix, "noncomputable section", *opened, body, "end",
                                 *suffix_lines]))
        names.append(f"{ns}.{short}{suffix}" if ns else f"{short}{suffix}")
    combined = text.rstrip() + "\n\n" + "\n\n".join(blocks) + "\n"
    first_new = len(text.rstrip().splitlines()) + 1
    work = Path(proj.path) / ".pyleanx" / "build" / "rewrite_check"
    work.mkdir(parents=True, exist_ok=True)
    path = work / "PyLeanXRewriteCheck.lean"
    path.write_text(combined, encoding="utf-8", newline="\n")
    limit = timeout or max(proj.timeout, 3600)
    repl = LeanRepl(proj)
    li = repl._li
    out: list[ContextCheck] = []
    try:
        r = repl._run(li.FileCommand(path=str(path.resolve())), limit)
        msgs = list(getattr(r, "messages", None) or [])
        lines = combined.splitlines()
        starts = [i + 1 for i, ln in enumerate(lines) if i + 1 >= first_new and
                  any(ln.startswith(f"theorem {n.split('.')[-1]}") for n in names)]
        starts.append(len(lines) + 1)
        for k, name in enumerate(names):
            lo, hi = starts[k], starts[k + 1]
            errs = tuple(m.data for m in msgs if m.severity == "error" and m.start_pos
                         and lo <= m.start_pos.line < hi)
            axioms = None
            if getattr(r, "env", None) is not None:
                ax = repl._run(li.Command(cmd=f"#print axioms {name}", env=r.env), limit)
                reps = [rep for m in getattr(ax, "messages", None) or []
                        if (rep := parse_axiom_report(m.data)) is not None]
                axioms = tuple(reps[0].axioms) if reps else None
            problems = list(proj.policy.check(axioms)) if axioms is not None else ["no audit"]
            out.append(ContextCheck(name, not errs and not problems, errs, axioms))
    finally:
        repl.close()
    return out


__all__ = ["ContextCheck", "Rewrite", "check_in_context", "rewrite"]
