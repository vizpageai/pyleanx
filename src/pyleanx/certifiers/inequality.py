"""``P ≤ Q`` / ``P < Q`` (and ``≥``, ``>``): a Positivstellensatz certificate by linear programming.

The gap ``Q - P`` is written as

    Σ λᵢ·aᵢ  +  Σ μⱼ·(cited equality)ⱼ  +  c,        λᵢ ≥ 0, c ≥ 0 numbers, μⱼ polynomials,

where the ``aᵢ`` are known to be nonnegative: the cited inequalities, their pairwise
products, a cited inequality times a square, squares ``m²`` and ``(m ± m')²`` of monomials
(a *diagonally dominant* sum of squares, which a linear program can search), and terms
known to be nonnegative (``√x``, ``|x|``, ``exp x``, ``↑n``). For ``<`` some strict part
must be used. Lean receives ``linear_combination λ₁ * h₁ + λ₂ * mul_nonneg … + …`` and
checks it with one ring normalisation, instead of ``nlinarith``'s search over products of
hypotheses within the time budget.

Terms that are not ring arithmetic are atoms (see ``_algebra``), so the search applies to
inequalities between, e.g., trigonometric or exponential terms when the step is algebraic
in them.
"""

from __future__ import annotations

from math import ceil
from typing import Any

from ..justify import Goal, nonneg_heads
from ._algebra import Translator, Unsupported, degree, monomials, nonneg_combination
from .polynomial import equalities, inverse_facts, ring_sort

NAME = "inequality"
#: the largest number of candidate nonnegative terms offered to the linear program
MAX_ATOMS = 900
_ORDERED = ("Int", "Rat", "Real")
_LEAN_SORT = {"Int": "ℤ", "Rat": "ℚ", "Real": "ℝ"}


def register_nonneg(lean_head: str, *, positive: bool = False) -> None:
    """Declare that ``positivity`` proves terms ``lean_head …`` nonnegative (or positive).
    The table lives in the core (:func:`pyleanx.justify.register_nonneg`), so a domain pack
    can declare its terms without importing the certifiers."""
    from ..justify import register_nonneg as core

    core(lean_head, positive=positive)


def _relation(stmt: Any) -> tuple[str, Any, Any] | None:
    """``("le" | "lt", smaller, larger)`` for an inequality."""
    from ..expr import Compare

    if not isinstance(stmt, Compare):
        return None
    if stmt.op in ("le", "lt"):
        return stmt.op, stmt.lhs, stmt.rhs
    if stmt.op in ("ge", "gt"):
        return ("le" if stmt.op == "ge" else "lt"), stmt.rhs, stmt.lhs
    return None


def _hypotheses(goal: Goal, tr: Translator) -> list[tuple[str, Any, bool]]:
    """``(proof of smaller ≤/< larger, larger - smaller, strict)`` for usable inequalities."""
    from ..expr import Compare, NotP
    from . import facts

    out = []
    for proof, stmt in facts(goal):
        negated = isinstance(stmt, NotP)
        rel = _relation(stmt.arg if negated else stmt)
        if rel is None or ring_sort(rel[1], rel[2]) != tr.sort:
            continue
        a, b = tr.try_poly(rel[1]), tr.try_poly(rel[2])
        if a is None or b is None:
            continue
        if negated:   # ¬(a ≤ b): b < a;  ¬(a < b): b ≤ a
            lemma = "not_le" if rel[0] == "le" else "not_lt"
            out.append((f"({lemma}.mp {proof})", a - b, rel[0] == "le"))
            continue
        if isinstance(stmt, Compare) and stmt.op == "ge":
            proof = f"(ge_iff_le.mp {proof})"
        elif isinstance(stmt, Compare) and stmt.op == "gt":
            proof = f"(gt_iff_lt.mp {proof})"
        out.append((proof, b - a, rel[0] == "lt"))
    return out


def _nonneg_atoms(tr: Translator) -> list[tuple[str, Any, bool]]:
    from ..expr import App, Cast

    out = []
    for text, (sym, e) in tr.atoms.items():
        positive = None
        heads = nonneg_heads()
        if isinstance(e, App) and e.func.lean_name in heads:
            positive = heads[e.func.lean_name]
        elif isinstance(e, Cast) and getattr(e.arg.sort, "name", None) == "Nat":
            positive = False
        if positive is None:
            continue
        rel = "<" if positive else "≤"
        out.append((f"(show (0 : {_LEAN_SORT[tr.sort]}) {rel} {text} by positivity)", sym,
                    positive))
    return out


def candidates(target: Any, hyps: list[tuple[str, Any, bool]], tr: Translator,
               eq_polys: list[Any]) -> list[tuple[str, Any, bool]]:
    """The nonnegative terms offered to the linear program: ``(proof, poly, strict)``."""
    import sympy as sp

    syms = tr.symbols
    top = max([degree(target, syms), *(degree(g, syms) for _, g, _ in hyps),
               *(degree(g, syms) for g in eq_polys)], default=0)
    half = max(1, ceil(top / 2))
    atoms = _nonneg_atoms(tr)
    out: list[tuple[str, Any, bool]] = list(hyps) + atoms

    def le(proof: str, strict: bool) -> str:
        return f"(le_of_lt {proof})" if strict else proof

    # products of two hypotheses (a nonnegative atom such as √x counts as one: P·√I ≥ 0)
    factors = list(hyps) + atoms
    for i, (p1, g1, s1) in enumerate(factors):
        for p2, g2, s2 in factors[i:]:
            if degree(g1 * g2, syms) > top:
                continue
            if s1 and s2:
                out.append((f"(mul_pos (sub_pos.mpr {p1}) (sub_pos.mpr {p2}))", g1 * g2, True))
            else:
                out.append((f"(mul_nonneg (sub_nonneg.mpr {le(p1, s1)}) "
                            f"(sub_nonneg.mpr {le(p2, s2)}))", g1 * g2, False))
    # squares: m², (m ± m')² for monomials m, m' (a diagonally dominant sum of squares)
    basis = [m for m in monomials(syms, half) if m != 1] + [sp.Integer(1)]
    squares: list[Any] = [m for m in basis if m != 1]
    for i, m in enumerate(basis):
        for m2 in basis[i + 1:]:
            squares.extend((m - m2, m + m2))
    squares = [q for q in squares if 2 * degree(q, syms) <= top or top <= 1]
    for q in squares:
        out.append((f"(sq_nonneg ({tr.lean(q)}))", sp.expand(q ** 2), False))
    # a hypothesis times a square
    for p, g, s in hyps:
        dg = degree(g, syms)
        for q in squares:
            if dg + 2 * degree(q, syms) <= top:
                out.append((f"(mul_nonneg (sub_nonneg.mpr {le(p, s)}) "
                            f"(sq_nonneg ({tr.lean(q)})))", sp.expand(g * q ** 2), False))
    # two hypotheses times a square of a difference of variables (x/y + y/x ≥ 2 needs
    # (x - y)²·x⁻¹·y⁻¹ ≥ 0), allowed two degrees more when the goal has inverses
    extra = 2 if tr.inverses else 0
    linear = [q for q in squares if degree(q, syms) == 1]
    if len(hyps) <= 8:
        for i, (p1, g1, s1) in enumerate(hyps):
            for p2, g2, s2 in hyps[i + 1:]:
                for q in linear:
                    if degree(g1 * g2, syms) + 2 <= top + extra:
                        out.append((f"(mul_nonneg (mul_nonneg (sub_nonneg.mpr {le(p1, s1)}) "
                                    f"(sub_nonneg.mpr {le(p2, s2)})) (sq_nonneg ({tr.lean(q)})))",
                                    sp.expand(g1 * g2 * q ** 2), False))
    # no duplicates (by polynomial), at most MAX_ATOMS
    seen: set[Any] = set()
    unique = []
    for proof, poly, strict in out:
        key = (sp.expand(poly), strict)
        if key[0] == 0 or key in seen:
            continue
        seen.add(key)
        unique.append((proof, key[0], strict))
    return unique[:MAX_ATOMS]


def _search(goal: Goal, tr: Translator, target: Any, strict: bool) -> str | None:
    """The ``linear_combination`` argument proving ``target ≥ 0`` (``> 0`` if strict)."""
    hyps = _hypotheses(goal, tr)
    eqs = equalities(goal, tr)
    inv_eqs, inv_pos = inverse_facts(goal, tr)
    eqs += inv_eqs
    eqs += root_facts(tr)
    hyps += [(p, g, s) for p, g, s in inv_pos]
    atoms = candidates(target, hyps, tr, [g for _, g in eqs])
    if not atoms and not eqs:
        return None
    try:
        found = nonneg_combination(target, [(p, s) for _, p, s in atoms],
                                   [g for _, g in eqs], tr.symbols,
                                   strict=strict, integral=not tr.field)
    except Unsupported:
        return None
    if found is None:
        return None
    lam, mus, _ = found
    try:
        terms = [(lv, proof) for lv, (proof, _, _) in zip(lam, atoms, strict=True) if lv != 0]
        # The search writes the gap as Σ λ·(r - l) + Σ μ·(a - b) for inequalities l ≤ r and
        # equalities a = b; linear_combination counts an equality, like an inequality, as
        # b - a. So the equalities enter with -μ.
        terms += [(-mu, proof) for mu, (proof, _) in zip(mus, eqs, strict=True)]
        return tr.combination(terms)
    except Unsupported:
        return None


#: root functions: Lean head -> (lemma ``0 ≤ x → f x ^ k = x``, k). A root atom ``f x``
#: then enters the search with the equation ``(f x)^k = x`` (when Lean can show ``0 ≤ x``:
#: by positivity, a hypothesis, or linear arithmetic). A domain pack adds its own.
ROOTS: dict[str, tuple[str, int]] = {}


def register_root(lean_head: str, lemma: str, power: int = 2) -> None:
    """Let the inequality search use ``lemma : 0 ≤ x → lean_head x ^ power = x``."""
    ROOTS[lean_head] = (lemma, power)


def root_facts(tr: Translator) -> list[tuple[str, Any]]:
    """``(proof, (f x)^k - x)`` for the root atoms of ``tr`` (see :data:`ROOTS`)."""
    from ..expr import App
    from ..render.lean import render_expr

    out = []
    for _, (sym, e) in list(tr.atoms.items()):
        if not (isinstance(e, App) and e.func.lean_name in ROOTS and len(e.args) == 1):
            continue
        lemma, k = ROOTS[e.func.lean_name]
        arg = tr.try_poly(e.args[0])
        if arg is None:
            continue
        ty = _LEAN_SORT[tr.sort]
        nonneg = (f"(show (0 : {ty}) ≤ {render_expr(e.args[0])} by first | positivity | "
                  f"assumption | linarith)")
        out.append((f"({lemma} {nonneg})", sym ** k - arg))
    return out


def _by_negation(goal: Goal, kind: str, small: Any, large: Any) -> str | None:
    """``small ≤ large`` (``<``) by contradiction: from ``large < small`` (``≤``) and the
    facts, a combination proving ``0 < 0``. This multiplies the negated goal by the
    hypotheses, which a direct combination cannot do (``16·C ≤ √A`` from
    ``256·C² ≤ A``)."""
    import dataclasses

    import sympy as sp

    from ..expr import Compare

    neg = Compare("lt" if kind == "le" else "le", large, small)
    sort = ring_sort(small, large)
    if sort is None:
        return None
    sub = dataclasses.replace(goal, statement=neg, given=(("hneg", neg), *goal.usable))
    try:
        tr = Translator(sort)
        text = _search(sub, tr, sp.Integer(0), strict=True)
    except Unsupported:
        return None
    if text is None:
        return None
    lemma = "not_lt" if kind == "le" else "not_le"
    return (f"exact {lemma}.mp (fun hneg => absurd (show (0 : {_LEAN_SORT[sort]}) < 0 by "
            f"linear_combination {text}) (lt_irrefl _))")


def _contradiction(goal: Goal) -> str | None:
    """``False`` from the statements in scope: a combination proving ``0 < 0``."""
    import sympy as sp

    from ..expr import NotP
    from . import facts

    sorts: list[str] = []
    for _, stmt in facts(goal):
        rel = _relation(stmt.arg if isinstance(stmt, NotP) else stmt)
        s = ring_sort(rel[1], rel[2]) if rel else None
        if s in _ORDERED and s not in sorts:
            sorts.append(s)
    for sort in sorts:
        tr = Translator(sort)
        text = _search(goal, tr, sp.Integer(0), strict=True)
        if text is not None:
            return (f"exact absurd (show (0 : {_LEAN_SORT[sort]}) < 0 by "
                    f"linear_combination {text}) (lt_irrefl _)")
    return None


def certify(goal: Goal) -> str | None:
    from ..expr import PropConst

    if isinstance(goal.statement, PropConst) and goal.statement.value is False:
        return _contradiction(goal)
    rel = _relation(goal.statement)
    if rel is None:
        return None
    kind, small, large = rel
    sort = ring_sort(small, large)
    if sort not in _ORDERED:
        return None
    import sympy as sp

    try:
        tr = Translator(sort)
        target = sp.expand(tr.poly(large) - tr.poly(small))
    except Unsupported:
        return None
    text = _search(goal, tr, target, strict=kind == "lt")
    if text is None:
        return _by_negation(goal, kind, small, large)
    tactic = f"linear_combination {text}" if text else "linear_combination"
    if goal.statement.op in ("ge", "gt"):
        from ..expr import Compare
        from ..render.lean import render_expr

        flipped = Compare("le" if kind == "le" else "lt", small, large)
        tactic = f"(show {render_expr(flipped)}; {tactic})"
    return tactic


__all__ = ["MAX_ATOMS", "NAME", "ROOTS", "candidates", "certify", "register_nonneg",
           "register_root", "root_facts"]
