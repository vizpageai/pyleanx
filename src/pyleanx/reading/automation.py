"""Why an automation step worked: a certificate found in Python, replayed by Lean.

When ``linarith``, ``nlinarith``, ``positivity`` or ``polyrith`` closes a goal, Lean has
searched and found a proof, but the proof does not say *which* combination of hypotheses
it is. Here the step's goal (as Lean displayed it) is read into PyLeanX
(:mod:`.terms`), the certifiers search for a certificate (``linear_combination 2 * h1 +
h2 + …``), and Lean runs that certificate on **the step's own proof state**. Only a
certificate Lean accepts is reported, as "replayed by Lean"; a step for which none is found
or none replays keeps its plain description.

For ``simp`` (and ``simp_all``, ``norm_num`` with arguments), Lean's own ``simp?`` is run on
the step's proof state: it prints the simp lemmas the simplification used.
"""

from __future__ import annotations

import re
from typing import Any

from .steps import AUTOMATION, read_steps

#: closing tactics explained by a certificate
CERTIFIED = ("linarith", "nlinarith", "positivity", "polyrith", "linear_combination")


def certify_goal(before: Any, cites: tuple[str, ...] = ()) -> list[tuple[str, str]]:
    """``(certifier, tactic)`` for a goal (a :class:`GoalState`), from the shipped
    certifiers, without registering them. Empty if sympy is missing or nothing is found."""
    try:
        from ..certifiers import divisibility, inequality, polynomial, witness
        from ..certifiers._algebra import Unsupported
    except ImportError:
        return []
    from ..justify import Goal
    from .terms import ParseError, statements

    try:
        target, hyps = statements(before)
    except (ParseError, Exception):  # noqa: BLE001 - a goal PyLeanX cannot read
        return []
    known = dict(hyps)
    given = tuple((n, known[n]) for n in cites if n in known)
    goal = Goal(target, given, tuple(cites), tuple(hyps))
    out: list[tuple[str, str]] = []
    for mod in (polynomial, inequality, divisibility, witness):
        try:
            found = mod.certify(goal)
        except (Unsupported, Exception):  # noqa: BLE001 - no certificate from this one
            continue
        if found:
            out.append((mod.NAME, found))
    return out


def _simp_query(text: str) -> str | None:
    """``simp [a, b]`` -> ``simp? [a, b]`` (Lean then prints what it used)."""
    t = text.strip()
    m = re.match(r"(simp_all|simp|norm_num)\b(?!\?)(.*)$", t, re.S)
    if m is None or m.group(2).lstrip().startswith("only"):
        return None
    if m.group(1) == "norm_num":
        return None
    return f"{m.group(1)}?{m.group(2)}"


def _try_this(messages: list[Any]) -> str | None:
    for msg in messages:
        data = getattr(msg, "text", None) or getattr(msg, "data", None) or \
            (msg if isinstance(msg, str) else "")
        m = re.search(r"Try this:\s*(.+)", str(data), re.S)
        if m:
            text = " ".join(m.group(1).split())
            return re.sub(r"^\[apply\]\s*", "", text)
    return None


def explain_steps(rec: dict[str, Any], repl: Any, timeout: float) -> dict[str, str]:
    """index -> explanation, for the steps of a theorem record (session.read_lean)."""
    out: dict[str, str] = {}
    steps = read_steps(rec.get("steps", []))
    for s in steps:
        if s.proof_state is None or s.before is None:
            continue
        if s.closes and s.tactic in CERTIFIED:
            for name, cert in certify_goal(s.before, s.cites):
                try:
                    res = repl.step(s.proof_state, cert, min(timeout, 300))
                except Exception:  # noqa: BLE001 - the replay failed: not shown
                    continue
                if res.ok and not res.goals:
                    out[str(s.index)] = (
                        f"by {AUTOMATION[s.tactic]} (`{s.tactic}`); the certificate, found by "
                        f"PyLeanX ({name}) and replayed by Lean on this step: `{cert}`")
                    break
        elif s.tactic in ("simp", "simp_all"):
            q = _simp_query(s.text)
            if q is None:
                continue
            try:
                res = repl.step(s.proof_state, q, min(timeout, 300))
            except Exception:  # noqa: BLE001
                continue
            used = _try_this(list(getattr(res, "messages", ()) or ()))
            if used:
                out[str(s.index)] = (f"by simplification (`{s.tactic}`); Lean's simp? on this "
                                     f"step: `{used}`")
    return out


__all__ = ["CERTIFIED", "certify_goal", "explain_steps"]
