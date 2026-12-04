"""IR -> Lean 4 source.

Rendering is pure and deterministic: identical IR (and import settings) always
yields byte-identical Lean text. Parenthesisation follows Lean 4 notation
precedences, erring on the side of extra parentheses.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import TYPE_CHECKING, Any

from ..errors import UnsupportedConstructError
from ..expr import (
    App,
    BinOp,
    Cast,
    Compare,
    Expr,
    Lit,
    Logic,
    Neg,
    NotP,
    PropConst,
    Quant,
    Var,
)
from ..imports import resolve_imports
from ..proofs import (
    Apply,
    Branches,
    Exact,
    ExactModCast,
    FilterUpwards,
    Intro,
    Name,
    RawTactic,
    Rewrite,
    Rintro,
    Simp,
    Simpa,
    SimpRw,
    Steps,
    Tactic,
    Term,
    TermApp,
    Use,
    _Simple,
    _WithLemmas,
)
from ..types import Nat, Sort
from .sourcemap import SourceMap, SourceSpan

if TYPE_CHECKING:
    from ..theorem import Theorem

MAX = 1024  # atoms / applications

_ARITH = {
    # op: (symbol, precedence, lhs_min, rhs_min)
    "add": ("+", 65, 65, 66),
    "sub": ("-", 65, 65, 66),
    "mul": ("*", 70, 70, 71),
    "div": ("/", 70, 70, 71),
    "mod": ("%", 70, 70, 71),
    "pow": ("^", 75, 76, 75),
    "smul": ("•", 73, 74, 73),
}
_CMP = {"eq": "=", "ne": "≠", "lt": "<", "le": "≤", "gt": ">", "ge": "≥", "subset": "⊆"}
_LOGIC = {
    "iff": ("↔", 20, 21, 21),
    "implies": ("→", 25, 26, 25),
    "or": ("∨", 30, 31, 30),
    "and": ("∧", 35, 36, 35),
}


def _paren(text: str, prec: int, need: int) -> str:
    return f"({text})" if prec < need else text


def _has_anchor(e: Expr) -> bool:
    """Does this arithmetic group contain a leaf that fixes its type for Lean?"""
    from ..terms import Apply, Ascribe, BigOp, Const, Field, LeanTerm, Norm

    if isinstance(e, (Var, Cast, App, Const, Apply, Ascribe, BigOp, Field, Norm, LeanTerm)):
        return True
    if isinstance(e, BinOp):
        if e.op == "pow":
            return _has_anchor(e.lhs)
        return _has_anchor(e.lhs) or _has_anchor(e.rhs)
    if isinstance(e, Neg):
        return _has_anchor(e.arg)
    return False


def _needs_ascription(sort: Sort | None, *group: Expr) -> bool:
    if sort is None or sort is Nat or sort.opaque:
        return False
    return not any(_has_anchor(g) for g in group)


def _lit_text(value: Fraction) -> tuple[str, int]:
    if value.denominator == 1:
        n = value.numerator
        return (str(n), MAX) if n >= 0 else (f"-{-n}", 75)
    num, den = value.numerator, value.denominator
    text = f"{num} / {den}" if num >= 0 else f"-{-num} / {den}"
    return text, 70


class _ExprRenderer:
    def __init__(self, unicode_types: bool = False) -> None:
        self.unicode_types = unicode_types

    def render(self, e: Expr, ascribe: bool = False) -> tuple[str, int]:
        """Return (text, precedence) for ``e``."""
        if isinstance(e, Var):
            return e.name, MAX
        if isinstance(e, Lit):
            text, prec = _lit_text(e.value)
            if ascribe and e.sort is not None:
                return f"({text} : {e.sort.lean_name(self.unicode_types)})", MAX
            return text, prec
        if isinstance(e, PropConst):
            return ("True" if e.value else "False"), MAX
        if isinstance(e, BinOp):
            sym, prec, lmin, rmin = _ARITH[e.op]
            lt = self.sub(e.lhs, lmin, ascribe)
            if e.op == "pow":
                rt = self.sub(e.rhs, rmin, _needs_ascription(e.rhs.sort, e.rhs))
                if isinstance(e.rhs, Neg) and not rt.startswith("("):
                    rt = f"({rt})"  # Lean does not parse `x ^ -y`
            else:
                rt = self.sub(e.rhs, rmin, ascribe)
            return f"{lt} {sym} {rt}", prec
        if isinstance(e, Neg):
            inner, iprec = self.render(e.arg, ascribe)
            return "-" + (inner if iprec >= MAX else f"({inner})"), 75
        if isinstance(e, Cast):
            inner, iprec = self.render(e.arg, _needs_ascription(e.arg.sort, e.arg))
            if iprec < MAX:
                inner = f"({inner})"
            return f"(↑{inner} : {e.sort.lean_name(self.unicode_types)})", MAX
        if isinstance(e, App):
            if not e.args:  # a constant such as Real.pi
                return e.func.lean_name, MAX
            parts = [e.func.lean_name]
            for a in e.args:
                parts.append(self.sub(a, MAX, _needs_ascription(a.sort, a)))
            return " ".join(parts), MAX - 1
        if isinstance(e, Compare):
            asc = _needs_ascription(e.lhs.sort, e.lhs, e.rhs)
            lt = self.sub(e.lhs, 51, asc)
            rt = self.sub(e.rhs, 51, asc)
            return f"{lt} {_CMP[e.op]} {rt}", 50
        if isinstance(e, NotP):
            return f"¬{self.sub(e.arg, 40)}", 40
        if isinstance(e, Logic):
            sym, prec, lmin, rmin = _LOGIC[e.op]
            return f"{self.sub(e.lhs, lmin)} {sym} {self.sub(e.rhs, rmin)}", prec
        if isinstance(e, Quant):
            q = "∀" if e.kind == "forall" else "∃"
            return f"{q} {binder_groups(e.vars, self.unicode_types)}, {self.sub(e.body, 0)}", 0
        return self.render_term(e)

    def type_text(self, s: Sort) -> str:
        return s.lean_name(self.unicode_types)

    def render_term(self, e: Expr) -> tuple[str, int]:
        from ..terms import Apply, Ascribe, BigOp, Const, Field, Lam, Norm, Pair, TypeTerm

        if isinstance(e, Const):
            return e.name, MAX
        from ..terms import LeanTerm

        if isinstance(e, LeanTerm):
            t = e.text
            bracketed = t[:1] in "(⟨[{" and t[-1:] in ")⟩]}"
            binder = t.startswith(("∀", "∃", "∫", "∑")) or (
                t.startswith("fun") and not (t[3:4].isalnum() or t[3:4] in "_.'"))
            simple = (" " not in t or bracketed) and not binder
            return (t if simple else f"({t})"), MAX
        if isinstance(e, TypeTerm):
            text = self.type_text(e.type)
            simple = " " not in text or (text.startswith("(") and text.endswith(")"))
            return (text if simple else f"({text})"), MAX
        if isinstance(e, Apply):
            parts = [self.sub(e.fn, MAX)]
            parts.extend(self.sub(a, MAX) for a in e.args)
            return " ".join(parts), MAX - 1
        if isinstance(e, Lam):
            return (f"fun {binder_groups(e.vars, self.unicode_types)} => "
                    f"{self.sub(e.body, 0)}"), 0
        if isinstance(e, BigOp):
            sym = {"sum": "∑", "prod": "∏", "integral": "∫", "union": "⋃"}[e.kind]
            v = e.var
            if e.bounds is not None:
                lo, hi = (self.sub(b, MAX) for b in e.bounds)
                head = f"{sym} {v.name} in {lo}..{hi}"
            elif e.over is not None and e.kind == "integral":
                head = f"∫ {v.name} in {self.sub(e.over, MAX)}"
            elif e.over is not None:
                head = f"{sym} {v.name} ∈ {self.sub(e.over, MAX)}"
            else:
                head = f"{sym} {v.name} : {self.type_text(v.sort)}"
            # Mathlib parses the body of ∑/∏/∫ at precedence 67: `∑ i, f i + 1` would mean
            # `(∑ i, f i) + 1`, so lower-precedence bodies are parenthesized.
            return f"{head}, {self.sub(e.body, 67)}", 0
        if isinstance(e, Pair):
            return f"({self.sub(e.fst, 0)}, {self.sub(e.snd, 0)})", MAX
        if isinstance(e, Field):
            return f"{self.sub(e.arg, MAX)}.{e.name}", MAX
        if isinstance(e, Ascribe):
            return f"({self.sub(e.arg, 0)} : {self.type_text(e.sort)})", MAX
        if isinstance(e, Norm):
            return f"‖{self.sub(e.arg, 0)}‖", MAX
        from ..terms import StructLit

        if isinstance(e, StructLit):
            vals = ", ".join(f"{n} := {self.sub(v, 0)}" for n, v in e.values)
            return f"({{ {vals} }} : {self.type_text(e.sort)})", MAX
        raise UnsupportedConstructError(f"cannot render {type(e).__name__}")  # pragma: no cover

    def sub(self, e: Expr, need: int, ascribe: bool = False) -> str:
        text, prec = self.render(e, ascribe)
        if prec < need:
            return f"({text})"
        # Arguments in application position must be atoms.
        if need >= MAX and prec < MAX:
            return f"({text})"
        return text


def render_expr(e: Expr, unicode_types: bool = False) -> str:
    asc = _needs_ascription(e.sort, e) if e.sort is not None and e.sort.numeric else False
    return _ExprRenderer(unicode_types).render(e, asc)[0]


def binder_groups(variables: Sequence[Var], unicode_types: bool = False,
                  implicit: Sequence[str] = ()) -> str:
    """``(x y : Real) {n : Nat}`` grouping consecutive variables of the same sort (and the
    same kind: the names in ``implicit`` are written in braces)."""
    groups: list[tuple[Sort, bool, list[str]]] = []
    for v in variables:
        hidden = v.name in implicit
        if groups and groups[-1][0] is v.sort and groups[-1][1] == hidden:
            groups[-1][2].append(v.name)
        else:
            groups.append((v.sort, hidden, [v.name]))
    return " ".join(("{%s : %s}" if hidden else "(%s : %s)")
                    % (" ".join(ns), s.lean_name(unicode_types)) for s, hidden, ns in groups)


# =====================================================================================
# Tactics
# =====================================================================================


def render_term(t: Term) -> str:
    if isinstance(t, Name):
        return t.name
    if isinstance(t, TermApp):
        args = []
        for a in t.args:
            text = render_term(a)
            atomic = isinstance(a, Name) or (isinstance(a, Var))
            args.append(text if atomic else f"({text})")
        return " ".join([t.fn.name, *args])
    if isinstance(t, Expr):
        return render_expr(t)
    raise UnsupportedConstructError(f"cannot render term {t!r}")  # pragma: no cover


def _lemma_list(lemmas: Sequence[Term]) -> str:
    return "[" + ", ".join(render_term(t) for t in lemmas) + "]"


def _at(names: Sequence[str]) -> str:
    return (" at " + " ".join(names)) if names else ""


def render_tactic_lines(t: Tactic) -> list[str]:
    """Lines (without base indentation) for one tactic node."""
    if isinstance(t, Steps):
        return [line for s in t.tactics for line in render_tactic_lines(s)]
    if isinstance(t, Branches):
        out: list[str] = []
        for b in t.branches:
            lines = render_tactic_lines(b)
            out.append("· " + lines[0])
            out.extend("  " + ln for ln in lines[1:])
        return out
    if isinstance(t, Simpa):
        head = "simpa only" if t.only else "simpa"
        lem = (" " + _lemma_list(t.lemmas)) if (t.lemmas or t.only) else ""
        return [head + lem + (f" using {render_term(t.using)}" if t.using is not None else "")]
    if isinstance(t, FilterUpwards):
        return ["filter_upwards " + _lemma_list(t.lemmas)
                + ((" with " + " ".join(t.names)) if t.names else "")]
    if isinstance(t, SimpRw):
        return ["simp_rw " + _lemma_list(t.lemmas) + _at(t.at)]
    if isinstance(t, Simp):
        head = f"{t.keyword} only" if t.only else t.keyword
        # `simp only []` states that no lemma is used; `dsimp only` is written bare
        listed = t.lemmas or (t.only and t.keyword == "simp")
        lem = (" " + _lemma_list(t.lemmas)) if listed else ""
        return [head + lem + _at(t.at)]
    if isinstance(t, _WithLemmas):
        return [t.keyword + ((" " + _lemma_list(t.lemmas)) if t.lemmas else "")]
    if isinstance(t, _Simple):
        return [t.keyword]
    if isinstance(t, Intro):
        return ["intro " + " ".join(t.names)]
    if isinstance(t, Exact):
        return ["exact " + render_term(t.term)]
    if isinstance(t, Apply):
        return ["apply " + render_term(t.term)]
    if isinstance(t, Rewrite):
        rules = ", ".join(("← " if r else "") + render_term(x) for x, r in t.rules)
        return [f"rw [{rules}]" + _at(t.at)]
    if isinstance(t, Use):
        ws = []
        for w in t.witnesses:
            text = render_expr(w)
            ws.append(text)
        return ["use " + ", ".join(ws)]
    if isinstance(t, RawTactic):
        return t.text.splitlines()
    return _structured_lines(t)


def _by(t: Tactic | None, indent: str = "  ") -> list[str]:
    """``by <tactic>`` on one line when short, else ``by`` + an indented block."""
    from ..proofs import Auto

    lines = render_tactic_lines(t if t is not None else Auto())
    if len(lines) == 1:
        return ["by " + lines[0]]
    return ["by", *(indent + ln for ln in lines)]


def _attach(head: str, block: list[str], indent: str = "  ") -> list[str]:
    """``head`` followed by a ``by`` block (continuation lines indented under it)."""
    return [head + " " + block[0], *(indent + ln for ln in block[1:])]


def _structured_lines(t: Tactic) -> list[str]:
    from ..proofs import (
        Auto,
        ByCases,
        Calc,
        Cases,
        CasesWith,
        Change,
        Claim,
        Conclude,
        Ext,
        Have,
        Induction,
        Justify,
        Let,
        LocalDef,
        Named,
        Note,
        Obtain,
        Refine,
        Show,
        ThenAll,
        Unfold,
    )

    if isinstance(t, (Auto, Justify)):
        from ..justify import pinned

        return pinned(t.alternatives())
    if isinstance(t, Claim):
        head = (t.name or "this") + (f" {t.binders}" if t.binders else "")
        if t.as_term and isinstance(t.proof, Exact):
            return [f"have {head} : {render_expr(t.prop)} := {render_term(t.proof.term)}"]
        return _attach(f"have {head} : {render_expr(t.prop)} :=", _by(t.justification()))
    if isinstance(t, Conclude):
        return render_tactic_lines(t.justification())
    if isinstance(t, Let):
        sort = t.var.sort.lean_name() if t.var.sort is not None else None
        typ = f" : {sort}" if sort else ""
        return [f"set {t.var.name}{typ} := {render_expr(t.value)} with {t.eq_name}"]
    written = _written_lines(t)
    if written is not None:
        return written
    if isinstance(t, Have):
        return _attach(f"have {t.name} : {render_expr(t.prop)} :=", _by(t.proof))
    if isinstance(t, Show):
        return [f"show {render_expr(t.prop)}"]
    if isinstance(t, Calc):
        out = [f"calc {render_expr(t.first)}"]
        for rel, rhs, proof in t.links:
            out.extend("  " + ln for ln in _attach(f"_ {rel} {render_expr(rhs)} :=", _by(proof)))
        return out
    if isinstance(t, Obtain):
        return [f"obtain ⟨{', '.join(t.names)}⟩ := {render_term(t.source)}"]
    if isinstance(t, Cases):
        alts = " | ".join(
            (f"⟨{', '.join(a)}⟩" if len(a) > 1 else a[0]) for a in t.alternatives)
        return [f"rcases {render_term(t.source)} with {alts}"]
    if isinstance(t, Rintro):
        return ["rintro " + " ".join(t.patterns)]
    if isinstance(t, ExactModCast):
        return [f"exact_mod_cast {render_term(t.term)}"]
    if isinstance(t, ThenAll):
        return [" <;> ".join(ln for x in t.tactics for ln in render_tactic_lines(x))]
    if isinstance(t, Note):
        return [f"have {t.name + ' ' if t.name else ''}:= {render_term(t.term)}"]
    if isinstance(t, LocalDef):
        return [f"let {t.name}{' : ' + t.type if t.type else ''} := {render_term(t.value)}"]
    if isinstance(t, Refine):
        return [f"refine {render_term(t.term)}"]
    if isinstance(t, Change):
        return [f"change {render_expr(t.prop)}" + _at(t.at)]
    if isinstance(t, Named):
        return [" ".join([t.keyword, *t.names])]
    if isinstance(t, ByCases):
        return [f"by_cases {t.name} : {render_expr(t.prop)}"]
    if isinstance(t, CasesWith):
        head = f"{t.tactic} {render_term(t.target)}"
        head += f" using {t.using}" if t.using else ""
        head += (" generalizing " + " ".join(t.generalizing)) if t.generalizing else ""
        return [head + " with",
                *(ln for c, ns, p in t.arms
                  for ln in _alternative("| " + " ".join([c, *ns]) + " =>", p))]
    if isinstance(t, Induction):
        k, ih = t.succ_names
        return [f"induction {t.var} with",
                *_alternative("| zero =>", t.zero),
                *_alternative(f"| succ {k} {ih} =>", t.succ)]
    if isinstance(t, Unfold):
        return ["unfold " + " ".join(t.names)]
    if isinstance(t, Ext):
        return ["ext" + ("".join(" " + n for n in t.names))]
    raise UnsupportedConstructError(f"cannot render tactic {type(t).__name__}")


def _bullet(lines: list[str]) -> list[str]:
    return ["· " + lines[0], *("  " + ln for ln in lines[1:])]


def _written_lines(t: Tactic) -> list[str] | None:
    """Lean for the written-proof moves (fix, take, choose, cases, induction, …)."""
    from ..proofs import CaseSplit, Chain, Choose, Fix, InductionOn, Suffices, SupposeNot, Take

    if isinstance(t, Fix):
        parts = [v.name for v in t.vars] + [f"({n} : {render_expr(p)})" for n, p in t.hyps]
        return ["intro " + " ".join(parts)]
    if isinstance(t, Take):
        ws = ", ".join(render_expr(w) for w in t.witnesses)
        if t.such_that is None:
            return [f"refine ⟨{ws}, ?_⟩"]
        side = render_tactic_lines(t.justification())
        return [f"refine ⟨{ws}, ?_, ?_⟩", f"· show {render_expr(t.such_that)}",
                *("  " + ln for ln in side)]
    if isinstance(t, Choose):
        pat = ", ".join([*(v.name for v in t.vars), *t.names])
        return _attach(f"obtain ⟨{pat}⟩ : {render_expr(t.statement())} :=",
                       _by(t.justification()))
    if isinstance(t, SupposeNot):
        if t.prop is None:
            return [f"by_contra {t.name}"]
        neg = f"{t.name}_neg"
        get = f"first | exact {neg} | linarith | omega"
        return [f"by_contra {neg}",
                f"have {t.name} : {render_expr(t.prop)} := by",
                "  first",
                f"    | exact {neg}",
                f"    | (push Not at {neg}; {get})",
                f"    | (simp only [not_lt, not_le, not_not, ne_eq] at {neg}; {get})",
                "    | omega",
                "    | linarith",
                "    | (simp_all; done)"]
    if isinstance(t, CaseSplit):
        out = _attach(f"have {t.name} : {render_expr(t.disjunction())} :=",
                      _by(t.justification()))
        out.append(f"rcases {t.name} with " + " | ".join(c.name for c in t.cases))
        for c in t.cases:
            out.extend(_bullet(render_tactic_lines(c.body)))
        return out
    if isinstance(t, InductionOn):
        return [f"induction {t.var.name} with",
                *_alternative("| zero =>", t.base),
                *_alternative(f"| succ {t.k.name} {t.ih} =>", t.step)]
    if isinstance(t, Chain):
        return _attach(f"have {t.name or 'this'} : {render_expr(t.statement())} :=",
                       _by(t.as_calc()))
    if isinstance(t, Suffices):
        return _attach(f"suffices {t.name} : {render_expr(t.prop)}", _by(t.justification()))
    return None


def _alternative(head: str, t: Tactic | None) -> list[str]:
    """``| case => tac`` (one line) or the block on its own, deeper-indented lines."""
    from ..proofs import Auto

    lines = render_tactic_lines(t if t is not None else Auto())
    if len(lines) == 1:
        return [f"{head} {lines[0]}"]
    return [head, *("    " + ln for ln in lines)]


# =====================================================================================
# Modules
# =====================================================================================


def theorem_type_params(thm: Theorem) -> list:
    """Type parameters (``pl.type_param``) used anywhere in the statement or proof."""
    from ..defs import proof_exprs
    from ..expr import iter_subexprs
    from ..types import type_params

    sorts: list = [*getattr(thm, "type_params", ()), *(v.sort for v in thm.variables)]
    exprs = [thm.conclusion, *(h.prop for h in thm.assumptions)]
    if thm.proof is not None:
        exprs.extend(proof_exprs(thm.proof))
    for e in exprs:
        for sub in iter_subexprs(e):
            sorts.append(sub.sort)
            for v in getattr(sub, "vars", ()):
                sorts.append(v.sort)
    return type_params([s for s in sorts if s is not None])


def theorem_packs(thm: Theorem) -> frozenset[str]:
    """The domain packs whose vocabulary the theorem uses (their justification rules apply
    to its steps; see :mod:`pyleanx.justify`)."""
    from ..justify import packs_using
    from ..ops import vocabulary

    return packs_using(*vocabulary(thm))


def type_param_binders(thm: Theorem) -> str:
    """``{G : Type*} [Group G]`` for each type parameter."""
    out = []
    for t in theorem_type_params(thm):
        out.append(f"{{{t.lean} : Type*}}")
        out.extend(f"[{c} {t.lean}]" for c in t.classes)
    return " ".join(out)


def theorem_binders(thm: Theorem, r: _ExprRenderer) -> list[str]:
    """The theorem's arguments as Lean binders: type parameters, variables, instances,
    hypotheses, or in ``thm.order`` where it says otherwise."""
    implicit = getattr(thm, "implicit", ())
    tparams = theorem_type_params(thm)
    order = getattr(thm, "order", ())
    if not order:
        out = [type_param_binders(thm)] if tparams else []
        if thm.variables:
            out.append(binder_groups(thm.variables, r.unicode_types, implicit))
        out.extend(f"[{i}]" for i in getattr(thm, "instances", ()))
        out.extend(f"({h.name} : {r.render(h.prop)[0]})" for h in thm.assumptions)
        return out
    variables = {v.name: v for v in thm.variables}
    hyps = {h.name: h for h in thm.assumptions}
    params = {t.lean: t for t in tparams}

    def param(t: Any) -> str:
        return " ".join([f"{{{t.lean} : Type*}}", *(f"[{c} {t.lean}]" for c in t.classes)])

    out = [param(t) for t in tparams if t.lean not in order]
    run: list[Var] = []           # consecutive variables share binders

    def flush() -> None:
        if run:
            out.append(binder_groups(run, r.unicode_types, implicit))
            run.clear()

    done: set[str] = set()
    for item in order:
        if item in done:
            continue
        done.add(item)
        if item in variables:
            run.append(variables[item])
            continue
        flush()
        if item in params:
            out.append(param(params[item]))
        elif item in hyps:
            out.append(f"({item} : {r.render(hyps[item].prop)[0]})")
        elif item.startswith("["):
            out.append(item)
    flush()
    rest = [v for v in thm.variables if v.name not in done]
    if rest:
        out.append(binder_groups(rest, r.unicode_types, implicit))
    out.extend(f"[{i}]" for i in getattr(thm, "instances", ()) if f"[{i}]" not in done)
    out.extend(f"({h.name} : {r.render(h.prop)[0]})" for h in thm.assumptions
               if h.name not in done)
    return out


def _statement_parts(thm: Theorem, r: _ExprRenderer) -> tuple[str, str]:
    """(``theorem name binders :``, rendered conclusion)."""
    binders = theorem_binders(thm, r)
    namespace = getattr(thm, "namespace", "")
    # inside `namespace A.B` the theorem keeps its own name
    head = f"theorem {'_root_.' if namespace else ''}{thm.name}" + (
        (" " + " ".join(binders)) if binders else "") + " :"
    if getattr(thm, "opens", ()):
        # `open … in` scopes the namespaces to this one theorem
        from ..theorem import open_lines

        head = "\n".join([*open_lines(thm.opens), head])
    if getattr(thm, "local_instances", ()):
        head = f"attribute [local instance] {' '.join(thm.local_instances)} in\n" + head
    if namespace:
        head = f"namespace {namespace}\n" + head
    return head, r.render(thm.conclusion)[0]


def _closing_lines(thm: Theorem) -> list[str]:
    """What closes the theorem's surroundings (its ``namespace``), after its proof."""
    namespace = getattr(thm, "namespace", "")
    return [f"end {namespace}"] if namespace else []


def render_statement(thm: Theorem, unicode_types: bool = False) -> str:
    """``theorem name binders :\\n    conclusion`` with no proof (for hashing/display)."""
    head, concl = _statement_parts(thm, _ExprRenderer(unicode_types))
    return f"{head}\n    {concl}"


def render_open_statement(thm: Theorem, unicode_types: bool = False) -> str:
    """The statement with a ``sorry`` placeholder, used ONLY to open an interactive
    proof state. Never part of anything that is verified."""
    from ..defs import theorem_definitions

    head, concl = _statement_parts(thm, _ExprRenderer(unicode_types))
    defs = [ln for d in theorem_definitions(thm) for ln in (*d.render(unicode_types), "")]
    return "\n".join(defs) + f"{head}\n    {concl} := by\n  sorry" + "".join(
        "\n" + ln for ln in _closing_lines(thm))


@dataclass(frozen=True)
class RenderedModule:
    source: str
    source_map: SourceMap
    imports: tuple[str, ...]
    theorem_names: tuple[str, ...]


class _Builder:
    def __init__(self) -> None:
        self.lines: list[str] = []
        self.spans: list[SourceSpan] = []

    @property
    def next_line(self) -> int:
        return len(self.lines) + 1

    def add(self, *lines: str) -> tuple[int, int]:
        start = self.next_line
        self.lines.extend(lines)
        return start, self.next_line - 1


def _uses_auto(t: Tactic | None) -> bool:
    from ..proofs import Auto

    if t is None:
        return False
    if isinstance(t, Auto) or _auto_default(t):
        return True
    return any(_uses_auto(s) for s in t.sub_tactics())


def _auto_default(t: Tactic) -> bool:
    """Structured steps without an explicit proof are closed by ``auto``."""
    name = type(t).__name__
    if name == "Justify":
        return True
    if name in ("Claim", "Conclude"):
        return getattr(t, "proof", None) is None
    if name in ("Choose", "Suffices", "CaseSplit", "Chain"):
        return True
    if name == "Take":
        return getattr(t, "such_that", None) is not None
    if name == "Have":
        return getattr(t, "proof", None) is None
    if name == "Calc":
        return any(p is None for _, _, p in getattr(t, "links", ()))
    if name == "Induction":
        return getattr(t, "zero", None) is None or getattr(t, "succ", None) is None
    return False


def avoid_check_lines(name: str, avoid: Sequence[str]) -> list[str]:
    """A Lean command that fails if the proof of ``name`` (with its auxiliary
    declarations) refers to any of ``avoid``. Silent when the check passes."""
    names = ", ".join(f"`{a}" for a in avoid)
    return [
        "open Lean in",
        "#eval show MetaM Unit from do  -- PyLeanX: lemmas this proof must not use",
        "  let env ← getEnv",
        f"  let root := `{name}",
        f"  let avoid : Array Name := #[{names}]",
        "  let mut seen : NameSet := {}",
        "  let mut todo : List Name := [root]",
        "  let mut hit : Array Name := #[]",
        "  while !todo.isEmpty do",
        "    let c := todo.head!",
        "    todo := todo.tail!",
        "    if seen.contains c then continue",
        "    seen := seen.insert c",
        "    let some ci := env.find? c | continue",
        "    let used := match ci with",
        "      | .thmInfo v => v.value.getUsedConstants",
        "      | .defnInfo v => v.value.getUsedConstants",
        "      | _ => #[]",
        "    for u in used do",
        "      if avoid.contains u && !hit.contains u then hit := hit.push u",
        "      -- look inside auxiliary declarations and everything declared in this file",
        "      if root.isPrefixOf u || u.isInternal || (env.getModuleIdxFor? u).isNone then",
        "        todo := u :: todo",
        "  unless hit.isEmpty do",
        '    throwError m!"the proof of {root} uses {hit}, which it was asked not to use"',
    ]


def _citation_order(theorems: Sequence[Theorem]) -> list[Theorem]:
    """The batch in the given order, except that a cited theorem comes before its citers."""
    from ..proofs import TheoremRef, iter_terms

    by_name = {t.name: t for t in theorems}
    out: list[Theorem] = []
    placed: set[str] = set()

    def place(t: Theorem) -> None:
        if t.name in placed:
            return
        placed.add(t.name)
        for term in iter_terms(t.proof):
            if isinstance(term, TheoremRef) and term.name in by_name:
                place(by_name[term.name])
        out.append(t)

    for t in theorems:
        place(t)
    return out


def render_module(
    theorems: Sequence[Theorem],
    *,
    import_mode: str = "minimal",
    extra_imports: Sequence[str] = (),
    audit: bool = True,
    unicode_types: bool = False,
) -> RenderedModule:
    """Render one Lean file containing ``theorems`` in order (later ones may cite earlier)."""
    names = [t.name for t in theorems]
    if len(set(names)) != len(names):
        from ..errors import ScopeError

        raise ScopeError(f"duplicate theorem names in one module: {names}")
    from ..proofs import cited_theorems

    # Theorems the proofs cite are emitted first, with their proofs (Lean re-checks them).
    deps = [t for t in cited_theorems(theorems) if t.name not in names]
    emitted = [*deps, *_citation_order(theorems)]
    imports = resolve_imports(emitted, extra_imports, import_mode, unicode_types)
    b = _Builder()
    header_lines = [f"import {m}" for m in imports]
    if header_lines:
        header_lines.append("")
    header_lines.append("set_option autoImplicit false")
    if any(_uses_auto(t.proof) for t in emitted):
        # `first | …` alternatives that are never tried would each produce linter warnings.
        header_lines += ["set_option linter.unusedTactic false",
                         "set_option linter.unreachableTactic false",
                         "set_option linter.unusedSimpArgs false"]
    s, e = b.add(*header_lines)
    b.spans.append(SourceSpan(s, e, "header", None, "imports and options"))
    from ..defs import module_definitions

    for d in module_definitions(emitted):
        b.add("")
        s, e = b.add(*d.render(unicode_types))
        b.spans.append(SourceSpan(s, e, "definition", None, f"definition {d.name}", d.origin))
    from ..proofs import library_facts

    for fact in library_facts(emitted):
        b.add("")
        s, e = b.add(f"-- PyLeanX library fact: {fact.label or fact.name}",
                     *fact.lean.splitlines())
        b.spans.append(SourceSpan(s, e, "library_fact", None, f"library fact {fact.name}"))
    r = _ExprRenderer(unicode_types)
    dep_lines: dict[str, tuple[int, int]] = {}
    from ..justify import active_packs, collecting_macros, known_statements, pin_scope

    defined: set[str] = set()  # justification macros already in the file
    for thm in emitted:
        b.add("")
        if thm in deps:
            b.add(f"-- PyLeanX: theorem {thm.name}, cited by a proof below (re-checked here)")
        thm_start = b.next_line
        # The steps are rendered first: they name the closer macros they call, which are
        # written before the theorem (inside its span, so that the fast checker's cached
        # preamble does not change when a proof does).
        rendered: list[tuple[Tactic, list[str]]] = []
        if thm.proof is not None:
            from ..derivation import derivation

            given = derivation(thm).contexts()
            with active_packs(theorem_packs(thm)), collecting_macros() as macros, \
                    known_statements(given), \
                    pin_scope(thm.name, getattr(thm, "pins", None)):
                rendered = [(step, render_tactic_lines(step)) for step in thm.proof.flat()]
            # (a macro no rendered step calls, as when its steps are pinned, is left out)
            text = "\n".join(ln for _, lines in rendered for ln in lines)
            for name, definition in macros.items():
                if name not in defined and name in text:
                    defined.add(name)
                    b.add(*definition)
                    b.add("")
        head, concl = _statement_parts(thm, r)
        s, e = b.add(*head.split("\n"))
        b.spans.append(SourceSpan(s, e, "binders", thm.name, "variables and hypotheses",
                                  thm.origin))
        for h in thm.assumptions:
            b.spans.append(SourceSpan(s, e, "hypothesis", thm.name, f"hypothesis {h.name}",
                                      h.origin or thm.origin))
        if thm.proof is None:
            # Statement-only rendering (compile/show-lean). Never verified.
            s, e = b.add(f"    {concl} := by")
            b.spans.append(SourceSpan(s, e, "statement", thm.name, "conclusion", thm.origin))
            s, e = b.add("  fail \"pyleanx: no proof supplied\"")
            b.spans.append(SourceSpan(s, e, "tactic", thm.name, "missing proof", thm.origin))
        else:
            s, e = b.add(f"    {concl} := by")
            b.spans.append(SourceSpan(s, e, "statement", thm.name, "conclusion", thm.origin))
            for idx, (step, lines) in enumerate(rendered, start=1):
                s, e = b.add(*("  " + ln for ln in lines))
                label = f"step {idx}: {lines[0].strip()}"
                b.spans.append(SourceSpan(s, e, "tactic", thm.name, label, step.origin))
        if _closing_lines(thm):
            b.add(*_closing_lines(thm))
        thm_end = b.next_line - 1
        b.spans.append(SourceSpan(thm_start, thm_end, "theorem", thm.name, thm.name, thm.origin))
        if getattr(thm, "avoid", ()) and thm.proof is not None:
            b.add("")
            s, e = b.add(*avoid_check_lines(thm.name, thm.avoid))
            b.spans.append(SourceSpan(s, e, "avoid_check", thm.name,
                                      "check: the proof does not use " + ", ".join(thm.avoid),
                                      thm.origin))
        if audit:
            b.add("")
            s, e = b.add(f"#print axioms {thm.name}")
            b.spans.append(SourceSpan(s, e, "axiom_audit", thm.name, "axiom audit"))
        if thm in deps:
            dep_lines[thm.name] = (thm_start, b.next_line - 1)
    # An error anywhere in a cited theorem rejects exactly the theorems that cite it.
    for thm in theorems:
        for dep in cited_theorems([thm]):
            if dep.name in dep_lines:
                s, e = dep_lines[dep.name]
                b.spans.append(SourceSpan(s, e, "cited_theorem", thm.name,
                                          f"cited theorem {dep.name}", dep.origin))
    source = "\n".join(b.lines) + "\n"
    return RenderedModule(source, SourceMap(b.spans), imports, tuple(names))
