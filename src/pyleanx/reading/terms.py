"""Lean's display of a statement, as a PyLeanX expression.

    goal = parse_goal(step.goals_before[0])
    e = to_expr(goal.target, goal)          # e.g. 2 * x * y ≤ x ^ 2 + y ^ 2  (an Expr)

The arithmetic, comparisons and logic of the statement become PyLeanX operations on
variables of the right sort (ℕ, ℤ, ℚ, ℝ, read from the context). Every other part (a
function application ``Real.log (t / θ)``, an integral, a norm, a coercion ``↑n``) becomes
an *atom*: a variable whose name is its exact Lean text, so that anything built from the
expression (a certificate, a LaTeX rendering) refers to the same Lean term. Lean checks
whatever is built from it; this module never decides anything.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from .goals import GoalState

_SORTS = {"ℕ": "Nat", "Nat": "Nat", "ℤ": "Int", "Int": "Int", "ℚ": "Rat", "Rat": "Rat",
          "ℝ": "Real", "Real": "Real"}
_TOKEN = re.compile(r"""
    (?P<num>\d+(?:\.\d+)?)
  | (?P<op>[=≤]ᶠ|[=≤]ᵐ|⁻¹|≤|≥|≠|↔|→|∧|∨|¬|∣|∈|∉|⊆|=>|↦|[-+*/^%<>=(),:|‖↑√∀∃⟨⟩\[\]{}·•∘])
  | (?P<id>[^\s\d⁻≤≥≠↔→∧∨¬∣∈∉⊆+*/^%<>=(),:|‖↑√∀∃⟨⟩\[\]{}·•∘-]
           [^\s⁻≤≥≠↔→∧∨¬∣∈∉⊆+*/^%<>=(),:|‖↑√∀∃⟨⟩\[\]{}·•∘-]*)
  | (?P<sp>\s+)
""", re.X)
_BINDERS = ("∫", "∫⁻", "∑", "∑'", "∏", "∏'", "⨆", "⨅", "fun", "λ", "∀", "∃", "∃!")
_RELATIONS_AND_LOGIC = ("=", "≠", "<", ">", "≤", "≥", "∈", "∉", "⊆", "∣", "∧", "∨", "→", "↔")
#: tokens that end a binder's body at depth 0 (from the notations' declared precedences)
_BODY_STOPS: dict[str, tuple[str, ...]] = {
    "∫": _RELATIONS_AND_LOGIC, "∫⁻": _RELATIONS_AND_LOGIC, "⨆": _RELATIONS_AND_LOGIC,
    "⨅": _RELATIONS_AND_LOGIC,
    "∑": (*_RELATIONS_AND_LOGIC, "+", "-"), "∏": (*_RELATIONS_AND_LOGIC, "+", "-"),
    "∑'": (*_RELATIONS_AND_LOGIC, "+", "-"), "∏'": (*_RELATIONS_AND_LOGIC, "+", "-"),
}


def alpha_key(text: str) -> str:
    """``text`` with the variables bound by its leading binders renamed (``∫ (u : ℝ) in s,
    f u`` and ``∫ (a : ℝ) in s, f a`` get the same key): equal terms up to bound names."""
    t = " ".join(text.split())
    names: list[str] = []
    for m in re.finditer(r"(?:∫⁻?|∑'?|∏'?|⨆|⨅|fun|λ)\s*\(?\s*([^\s:(),]+)", t):
        names.append(m.group(1))
    for k, n in enumerate(dict.fromkeys(names)):
        t = re.sub(rf"(?<![\w.']){re.escape(n)}(?![\w.'])", f"⟪{k}⟫", t)
    return t


#: Lean text of a term that Lean's positivity proves nonnegative (True: positive)
_NONNEG_TEXT = (
    (re.compile(r"^‖.*‖$"), False), (re.compile(r"^\|.*\|$"), False),
    (re.compile(r"^(Real\.)?exp\b"), True), (re.compile(r"^(Real\.)?sqrt\b|^√"), False),
    (re.compile(r"\.factorial$|^Nat\.factorial\b"), True),
    (re.compile(r"^\(?\d+(\.\d+)?\)? \^ "), True),
)


class ParseError(Exception):
    pass


@dataclass(frozen=True)
class Tok:
    kind: str
    text: str
    start: int


def tokens(text: str) -> list[Tok]:
    out: list[Tok] = []
    pos = 0
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if m is None:
            raise ParseError(f"cannot read {text[pos:pos + 10]!r}")
        if m.lastgroup != "sp":
            out.append(Tok(m.lastgroup or "", m.group(0), pos))
        pos = m.end()
    return out


# ------------------------------------------------------------------------------------ AST
# ("num", Fraction) | ("var", name) | ("atom", text) | ("bin", op, a, b) | ("neg", a)
# | ("pow", a, b) | ("cmp", op, a, b) | ("not", a) | ("logic", op, a, b) | ("inv", a)


class _Parser:
    def __init__(self, text: str) -> None:
        self.text = text
        self.toks = tokens(text)
        self.i = 0

    def peek(self, k: int = 0) -> Tok | None:
        j = self.i + k
        return self.toks[j] if j < len(self.toks) else None

    def take(self, text: str | None = None) -> Tok:
        t = self.peek()
        if t is None or (text is not None and t.text != text):
            raise ParseError(f"expected {text!r} in {self.text!r}")
        self.i += 1
        return t

    def at(self, *texts: str) -> bool:
        t = self.peek()
        return t is not None and t.text in texts

    def span(self, a: int, b: int) -> str:
        """Source text of tokens a..b-1."""
        if a >= b:
            return ""
        end = self.toks[b - 1].start + len(self.toks[b - 1].text)
        return self.text[self.toks[a].start:end]

    def parse(self) -> Any:
        e = self.iff()
        if self.peek() is not None:
            raise ParseError(f"unexpected {self.peek().text!r} in {self.text!r}")  # type: ignore[union-attr]
        return e

    def iff(self) -> Any:
        a = self.imp()
        if self.at("↔"):
            self.take()
            return ("logic", "iff", a, self.imp())
        return a

    def imp(self) -> Any:
        a = self.disj()
        if self.at("→"):
            self.take()
            return ("logic", "implies", a, self.imp())
        return a

    def disj(self) -> Any:
        a = self.conj()
        if self.at("∨"):
            self.take()
            return ("logic", "or", a, self.disj())
        return a

    def conj(self) -> Any:
        a = self.neg()
        if self.at("∧"):
            self.take()
            return ("logic", "and", a, self.conj())
        return a

    def neg(self) -> Any:
        if self.at("¬"):
            self.take()
            return ("not", self.neg())
        nxt = self.peek()
        if nxt is not None and nxt.text in _BINDERS and nxt.text not in _BODY_STOPS:
            return self.binder()            # ∀, ∃, fun: the rest of the statement
        return self.rel()                   # ∫, ∑, …: terms, parsed where terms are

    def binder(self) -> Any:
        start = self.i
        depth = 0
        kind = self.peek().text if self.peek() is not None else ""  # type: ignore[union-attr]
        # where the body ends, as Mathlib's notations declare it: ∫ (body precedence 60)
        # ends at a relation or connective, ∑/∏ (67) also at + and -, ∀/∃/fun extend
        stops = _BODY_STOPS.get(kind, ())
        seen_comma = False
        while self.peek() is not None:
            nxt = self.peek()
            if depth == 0 and nxt is not None and nxt.text in ("|", "‖") and \
                    getattr(self, "_bars", 0) > 0 and self.i > start:
                break                           # ... or to the bar that closes |…| / ‖…‖
            stop = depth == 0 and seen_comma and nxt is not None and nxt.text in stops
            if stop and self.toks[self.i - 1].text != ",":
                break                        # (a sign right after the comma is the body's)
            seen_comma = seen_comma or (depth == 0 and nxt is not None and nxt.text == ",")
            t = self.take()
            depth += t.text in "([{⟨"
            depth -= t.text in ")]}⟩"
            if depth < 0:
                self.i -= 1
                break
        return ("atom", self.span(start, self.i))

    def rel(self) -> Any:
        a = self.sum()
        t = self.peek()
        if t is not None and t.text in ("=", "≠", "<", ">", "≤", "≥", "∣", "∈", "∉", "⊆"):
            self.take()
            b = self.sum()
            return ("cmp", t.text, a, b)
        return a

    def sum(self) -> Any:
        a = self.prod()
        while self.at("+", "-"):
            op = self.take().text
            a = ("bin", "add" if op == "+" else "sub", a, self.prod())
        return a

    def prod(self) -> Any:
        a = self.unary()
        while self.at("*", "/", "%", "•", "·"):
            op = self.take().text
            if op in ("•",):
                a = ("atom_bin", "•", a, self.unary())
                continue
            a = ("bin", {"*": "mul", "·": "mul", "/": "div", "%": "mod"}[op], a, self.unary())
        return a

    def unary(self) -> Any:
        if self.at("-"):
            self.take()
            return ("neg", self.unary())
        return self.power()

    def power(self) -> Any:
        start = self.i
        a = self.app()
        if self.at("^"):
            self.take()
            b = self.unary()
            return ("pow", a, b, self.span(start, self.i))
        return a

    def app(self) -> Any:
        start = self.i
        head = self.postfix()
        args = []
        while self.peek() is not None and self._starts_atom():
            args.append(self.postfix())
        if args:
            return ("atom", self.span(start, self.i))
        return head

    def _starts_atom(self) -> bool:
        t = self.peek()
        if t is None:
            return False
        return t.kind in ("num", "id") or t.text in ("(", "↑", "√", "⟨", "[", "{") or \
            (t.text in ("|", "‖") and not self._closing_bar())

    def _closing_bar(self) -> bool:
        # inside |…| a further `|` closes it; tracked by _bars
        return getattr(self, "_bars", 0) > 0

    def postfix(self) -> Any:
        a = self.atom()
        while self.at("⁻¹"):
            self.take()
            a = ("inv", a)
        return a

    def atom(self) -> Any:
        t = self.peek()
        if t is None:
            raise ParseError(f"unexpected end of {self.text!r}")
        start = self.i
        if t.kind == "num":
            self.take()
            return ("num", Fraction(t.text))
        if t.kind == "id":
            self.take()
            if t.text in _BINDERS:
                self.i -= 1
                return self.binder()
            return ("var", t.text)
        if t.text == "(":
            self.take()
            e = self.iff()
            if self.at(":"):                     # (e : T): a type ascription
                self.take()
                tstart = self.i
                depth = 0
                while not (depth == 0 and self.at(")")):
                    tt = self.take()
                    depth += tt.text in "([{⟨"
                    depth -= tt.text in ")]}⟩"
                typ = self.span(tstart, self.i)
                self.take(")")
                return ("ascribe", e, typ, self.span(start, self.i))
            self.take(")")
            return e
        if t.text in ("↑", "√"):
            self.take()
            inner = self.postfix()
            return ("atom", self.span(start, self.i)) if t.text == "↑" else \
                ("sqrt", inner, self.span(start, self.i))
        if t.text in ("|", "‖"):
            self.take()
            self._bars = getattr(self, "_bars", 0) + 1
            self.iff()
            self._bars -= 1
            self.take(t.text)
            return ("atom", self.span(start, self.i))
        if t.text in ("⟨", "[", "{"):
            close = {"⟨": "⟩", "[": "]", "{": "}"}[t.text]
            depth = 0
            while True:
                tt = self.take()
                depth += tt.text == t.text
                depth -= tt.text == close
                if depth == 0:
                    break
            return ("atom", self.span(start, self.i))
        raise ParseError(f"unexpected {t.text!r} in {self.text!r}")


def parse(text: str) -> Any:
    """The AST of a Lean display string (raises :class:`ParseError`)."""
    return _Parser(" ".join(text.split())).parse()


# ------------------------------------------------------------------------- to PyLeanX
def _sort_of_type(typ: str) -> str | None:
    return _SORTS.get(typ.strip())


_PLAIN = re.compile(r"[\w.'!?⁻¹]+")


def _needs_parens(text: str) -> bool:
    """Must Lean text standing for one operand be parenthesised? Yes unless it is a plain
    name or number (``x``, ``h.le``, ``x⁻¹``) or one bracketed group (``(a+b)``, ``|x|``):
    ``b-a`` written without spaces is still a subtraction."""
    t = text.strip()
    if t[:1] in "(|‖⟨[{" and _balanced_outer(t):
        return False
    return not _PLAIN.fullmatch(t)


def _balanced_outer(t: str) -> bool:
    pairs = {"(": ")", "|": "|", "‖": "‖", "⟨": "⟩", "[": "]", "{": "}"}
    close = pairs.get(t[:1])
    if close is None or not t.endswith(close):
        return False
    depth = 0
    for k, ch in enumerate(t):
        if ch == t[0] and t[0] not in "|‖":
            depth += 1
        elif ch == close and t[0] not in "|‖":
            depth -= 1
            if depth == 0 and k != len(t) - 1:
                return False
    return True


class _Converter:
    def __init__(self, context: GoalState | None) -> None:
        self.types = context.types() if context is not None else {}
        self.defs = {n: h.value for h in (context.hyps if context else ()) for n in h.names
                     if h.value is not None}
        self.vars: dict[tuple[str, str], Any] = {}
        #: casts of natural numbers met: proof term of 0 ≤ ↑n -> the cast atom
        self.casts: dict[str, Any] = {}
        #: atoms positivity proves nonnegative: proof term -> (atom, strictly positive)
        self.positives: dict[str, tuple[Any, bool]] = {}

    def cast_atom(self, name: str, sort: str) -> Any:
        """``↑name`` in ``sort``; remembers ``0 ≤ ↑name`` when ``name`` is a natural number."""
        v = self.var(f"(↑{name} : {_LEAN[sort]})", sort)
        if _sort_of_type(self.types.get(name, "")) == "Nat" and sort != "Nat":
            self.casts[f"(Nat.cast_nonneg (α := {_LEAN[sort]}) {name})"] = v
        return v

    def sort_hint(self, node: Any) -> str | None:
        """The sort an arithmetic expression lives in: the largest of its parts' sorts
        (ℕ < ℤ < ℚ < ℝ, as Lean casts upward), with real-valued atoms (``Real.…``, norms,
        integrals, square roots) counting as ℝ."""
        found = [s for s in self._leaf_sorts(node) if s]
        return max(found, key=_RANK.__getitem__) if found else None

    def _leaf_sorts(self, node: Any) -> list[str | None]:
        k = node[0]
        if k == "var":
            return [_sort_of_type(self.types.get(node[1], ""))]
        if k == "ascribe":
            return [_sort_of_type(node[2])]
        if k == "atom":
            t = node[1]
            real = t.startswith(("‖", "√", "∫", "Real.")) or "Real." in t.split("(")[0]
            return ["Real" if real else None]
        if k == "sqrt":
            return ["Real"]
        if k in ("bin", "cmp", "atom_bin"):
            return [*self._leaf_sorts(node[2]), *self._leaf_sorts(node[3])]
        if k in ("neg", "inv"):
            return self._leaf_sorts(node[1])
        if k == "pow":
            return self._leaf_sorts(node[1])
        return []

    def var(self, name: str, sort: str) -> Any:
        from .. import types
        from ..expr import Var

        key = (alpha_key(name), sort)
        if key not in self.vars:
            shown = f"({name})" if _needs_parens(name) else name
            self.vars[key] = Var(shown, getattr(types, sort))
            if name not in self.types:          # an atom, not a variable of the context
                self.atom_facts(name, self.vars[key], sort)
        return self.vars[key]

    def atom_facts(self, text: str, v: Any, sort: str) -> None:
        """Remember ``0 ≤ atom`` (or ``0 < atom``) when Lean's positivity proves it from the
        shape of the term alone (a norm, an absolute value, exp, a factorial, 2 ^ n)."""
        t = text.strip()
        for pat, positive in _NONNEG_TEXT:
            if pat.search(t):
                rel = "<" if positive else "≤"
                shown = f"({t})" if _needs_parens(t) else t
                proof = f"(show (0 : {_LEAN[sort]}) {rel} {shown} by positivity)"
                self.positives[proof] = (v, positive)
                return

    def term(self, node: Any, sort: str) -> Any:
        from .. import types
        from ..expr import Lit

        k = node[0]
        if k == "num":
            return Lit(node[1], getattr(types, sort))
        if k == "var":
            name = node[1]
            own = _sort_of_type(self.types.get(name, ""))
            if own is not None and own != sort:
                return self.cast_atom(name, sort)
            return self.var(name, sort)
        if k == "atom":
            text = node[1]
            if text.startswith("↑"):
                inner = text[1:].strip()
                if re.fullmatch(r"[^\s()]+", inner):
                    return self.cast_atom(inner, sort)
                return self.var(f"({text} : {_LEAN[sort]})", sort)
            return self.var(text, sort)
        if k == "ascribe":
            inner_sort = _sort_of_type(node[2]) or sort
            return self.term(node[1], inner_sort) if inner_sort == sort else \
                self.var(node[3], sort)
        if k == "sqrt":
            return self.var(node[2], sort)
        if k == "atom_bin":
            raise ParseError("scalar multiplication")
        if k == "neg":
            return -self.term(node[1], sort)
        if k == "inv":
            return Lit(Fraction(1), getattr(types, sort)) / self.term(node[1], sort)
        if k == "pow":
            b = node[2]
            if b[0] == "num" and b[1].denominator == 1:
                return self.term(node[1], sort) ** int(b[1])
            if len(node) > 3:                   # x ^ n, x ^ (i + 1): an atom
                return self.var(node[3], sort)
            raise ParseError("power with a non-numeral exponent")
        if k == "bin":
            a, b = self.term(node[2], sort), self.term(node[3], sort)
            return {"add": a + b, "sub": a - b, "mul": a * b}.get(node[1]) \
                if node[1] in ("add", "sub", "mul") else (a / b if node[1] == "div" else a % b)
        raise ParseError(f"not a term: {k}")

    def prop(self, node: Any) -> Any:
        from .. import expr as E

        k = node[0]
        if k == "cmp":
            op = node[1]
            if op in ("∈", "∉", "⊆"):
                raise ParseError("set relation")
            sort = self.sort_hint(node) or "Real"
            a, b = self.term(node[2], sort), self.term(node[3], sort)
            if op == "∣":
                from ..numbers import divides

                return divides(a, b)
            return E._compare({"=": "eq", "≠": "ne", "<": "lt", ">": "gt", "≤": "le",
                               "≥": "ge"}[op], a, b)
        if k == "not":
            return E.Not(self.prop(node[1]))
        if k == "logic":
            a, b = self.prop(node[2]), self.prop(node[3])
            connective: Any = {"and": E.And, "or": E.Or, "implies": E.Implies,
                               "iff": E.Iff}[node[1]]
            return connective(a, b)
        if k == "var" and node[1] in ("False", "True"):
            return E.FALSE if node[1] == "False" else E.TRUE
        raise ParseError(f"not a proposition: {k}")


_LEAN = {"Nat": "ℕ", "Int": "ℤ", "Rat": "ℚ", "Real": "ℝ"}
_RANK = {"Nat": 0, "Int": 1, "Rat": 2, "Real": 3}


def to_expr(text: str, context: GoalState | None = None) -> Any:
    """A proposition as Lean displays it -> a PyLeanX expression (raises ParseError)."""
    try:
        return _Converter(context).prop(parse(text))
    except ParseError:
        raise
    except Exception as exc:  # noqa: BLE001 - a construction PyLeanX refuses: not readable
        raise ParseError(f"{type(exc).__name__}: {exc}") from exc


def statements(goal: GoalState) -> tuple[Any, list[tuple[str, Any]]]:
    """(target, [(name, statement)]) of a goal: what a certifier needs. Hypotheses that do
    not read as propositions PyLeanX knows are left out; the target must read."""
    conv = _Converter(goal)
    target = conv.prop(parse(goal.target))
    hyps: list[tuple[str, Any]] = []
    for h in goal.hyps:
        if h.value is not None:
            continue
        for n in h.names:
            try:
                hyps.append((n, conv.prop(parse(h.type))))
            except (ParseError, Exception):  # noqa: BLE001 - a hypothesis we cannot read
                continue
    # natural numbers cast into a ring are nonnegative: offered as facts (proof terms)
    from ..expr import Lit, _compare

    for proof, atom in conv.casts.items():
        hyps.append((proof, _compare("le", Lit(Fraction(0), atom.sort), atom)))
    for proof, (atom, positive) in conv.positives.items():
        hyps.append((proof, _compare("lt" if positive else "le", Lit(Fraction(0), atom.sort),
                                     atom)))
    return target, hyps


def to_latex(text: str, context: GoalState | None = None) -> str:
    """A Lean display string as LaTeX (through PyLeanX's renderer when it reads; else the
    reading notation)."""
    from .notation import math

    try:
        e = to_expr(text, context)
        from ..render.latex import expr_to_latex

        return expr_to_latex(e)
    except Exception:  # noqa: BLE001 - not readable: plain notation
        return math(text)


__all__ = ["ParseError", "parse", "statements", "to_expr", "to_latex", "tokens"]
