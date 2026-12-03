"""Lean's display of a term, as mathematical text.

``math("Real.sqrt (1 + ‖v‖ ^ 2) ≤ ↑n * Real.exp (ell * t)")`` gives
``√(1 + ‖v‖²) ≤ n · exp(ell t)``-like text: namespaces of standard functions dropped,
coercion arrows dropped, small powers as superscripts, numerals without type ascriptions,
intervals in interval notation. The result is for reading; the Lean text it came from is
always kept next to it. A domain package registers notation for its own names with
:func:`register_notation`.
"""

from __future__ import annotations

import re

#: Lean name -> how it is written (for reading)
_NAMES: dict[str, str] = {
    "Real.sqrt": "√", "Real.exp": "exp", "Real.log": "log", "Real.sin": "sin",
    "Real.cos": "cos", "Real.tan": "tan", "Real.arctan": "arctan", "Real.pi": "π",
    "Real.cosh": "cosh", "Real.sinh": "sinh", "Complex.exp": "exp", "Complex.sin": "sin",
    "Complex.cos": "cos", "Complex.I": "i", "Complex.abs": "abs", "Int.fract": "fract",
    "Int.floor": "⌊·⌋", "Nat.factorial": "factorial", "Finset.range": "range",
    "MeasureTheory.volume": "volume", "intervalIntegral": "∫",
}
_SUPER = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")


def register_notation(lean_name: str, text: str) -> None:
    """How ``lean_name`` is written when a Lean proof is read (a domain pack's hook)."""
    _NAMES[lean_name] = text


def notation() -> dict[str, str]:
    return dict(_NAMES)


def _interval(m: re.Match[str]) -> str:
    left = "[" if m.group(1) == "c" else "("
    right = "]" if m.group(2) == "c" else ")"
    return f"{left}{m.group(3)}, {m.group(4)}{right}"


def _fun_power(m: re.Match[str]) -> str:
    f, x, k = m.group(1), m.group(2), m.group(3).translate(_SUPER)
    short = _NAMES.get(f, f)
    if short in _FUNCTIONS:
        return f"{short}{k} {x}"
    return f"({f} {x}){k}"


#: written f² x (as in sin² x) rather than (f x)²
_FUNCTIONS = {"sin", "cos", "tan", "sinh", "cosh", "log", "exp", "arctan"}

_ATOM = r"(?:\([^()]*\)|[\w.'₀-₉]+)"


def math(text: str) -> str:
    """Lean display text -> mathematical reading text (see the module docstring)."""
    s = " ".join(text.split())
    # numerals with a type ascription: (0 : ℝ) -> 0
    s = re.sub(r"\((-?\d+(?:\.\d+)?)\s*:\s*[^()]+\)", r"\1", s)
    # coercions: ↑n, ↑(a + b)
    s = re.sub(r"↑(?=[\w(])", "", s)
    # intervals with simple endpoints: Icc a b -> [a, b], Ioc a b -> (a, b]
    s = re.sub(rf"(?:\bSet\.)?\bI([co])([co]) ({_ATOM}) ({_ATOM})", _interval, s)
    # a power of a function value: Lean's `sin x ^ 2` is (sin x)², written sin² x for the
    # named functions and (f x)² otherwise
    s = re.sub(r"(?<![\w.'])([A-Za-z][\w.']*) ([\w'₀-₉]+) \^ (\d)\b(?![.\d])", _fun_power, s)
    for name, short in sorted(_NAMES.items(), key=lambda kv: -len(kv[0])):
        if short == "√":
            s = re.sub(rf"\b{re.escape(name)} ", "√", s)
        else:
            s = re.sub(rf"\b{re.escape(name)}\b", short, s)
    # powers: x ^ 2 -> x², (a + b) ^ 3 -> (a + b)³ (one digit only)
    s = re.sub(r"(?<=[\w)‖|])\s*\^\s*(\d)\b(?![.\d])", lambda m: m.group(1).translate(_SUPER), s)
    s = re.sub(r"\bfun (\S+) =>", r"\1 ↦", s)
    s = s.replace(" * ", " · ")
    return s


__all__ = ["math", "notation", "register_notation"]
