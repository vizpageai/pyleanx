"""A repository's declared main theorems, read from its comparator configurations.

Projects checked with the ``comparator`` tool keep, for each main result, a *challenge*:
a Lean file that states the theorem from Mathlib alone (its proof is ``sorry``) and a JSON
file naming the theorem, the module of the development that proves it and the axioms the
proof may use::

    {"challenge_module": "ComparatorChallenges.NavierStokesVelocity",
     "solution_module": "OAI.….VelocityDetection.Main",
     "theorem_names": ["OAI.VelocityDetection.main_result"],
     "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}

These are the author's own answer to "what does this development prove?", so they are the
natural targets of a blueprint::

    challenges = read_challenges("lean/ComparatorChallenges")
    bp = Blueprint(idx, [t for c in challenges for t in c.theorems])

:func:`compare_statements` reports whether the development states each theorem with the
same text as its challenge. That is a reading aid: whether the two statements *are* the
same, and which axioms the proof uses, is what the comparator tool and Lean check.
"""

from __future__ import annotations

import json
from dataclasses import dataclass
from pathlib import Path

from .source import SourceFile, SourceIndex, parse_source


@dataclass(frozen=True)
class Challenge:
    """One comparator configuration."""

    name: str                           # the configuration file's name, without .json
    challenge_module: str
    solution_module: str
    theorems: tuple[str, ...]
    definitions: tuple[str, ...] = ()
    permitted_axioms: tuple[str, ...] = ()
    path: str = ""                      # the JSON file
    statement_file: str = ""            # the challenge's .lean file, when it is there


@dataclass(frozen=True)
class StatementComparison:
    theorem: str
    challenge: str            # the challenge's name
    found: bool               # the development has a theorem of this name
    stated: bool              # the challenge file states it
    same_text: bool           # binders and statement agree up to spacing
    in_solution_module: bool  # … and the solution module is, or imports, where it is proved


def read_challenges(directory: str | Path) -> list[Challenge]:
    """Every comparator configuration (``*.json`` with ``theorem_names``) in ``directory``."""
    out: list[Challenge] = []
    for p in sorted(Path(directory).glob("*.json")):
        try:
            data = json.loads(p.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if not isinstance(data, dict) or "theorem_names" not in data:
            continue
        lean = p.with_suffix(".lean")
        out.append(Challenge(
            p.stem, str(data.get("challenge_module", "")),
            str(data.get("solution_module", "")),
            tuple(map(str, data.get("theorem_names") or ())),
            tuple(map(str, data.get("definition_names") or ())),
            tuple(map(str, data.get("permitted_axioms") or ())),
            str(p), str(lean) if lean.exists() else ""))
    return out


def _normal(text: str) -> str:
    return "".join(text.split())


def _imports(index: SourceIndex, module: str) -> set[str]:
    seen, todo = {module}, [module]
    while todo:
        f = index.files.get(todo.pop())
        for m in (f.imports if f else ()):
            if m not in seen:
                seen.add(m)
                todo.append(m)
    return seen


def compare_statements(challenges: list[Challenge], index: SourceIndex
                       ) -> list[StatementComparison]:
    """For each declared theorem: is it in the development, and does the development state
    it with the same text as the challenge (up to spacing)? See the module docstring for
    what this does not check."""
    out: list[StatementComparison] = []
    for c in challenges:
        stated: SourceFile | None = None
        if c.statement_file:
            stated = parse_source(Path(c.statement_file).read_text(encoding="utf-8"),
                                  c.challenge_module, c.statement_file)
        by_name = {d.name: d for d in stated.declarations} if stated else {}
        reach = _imports(index, c.solution_module) if c.solution_module in index.files \
            else set()
        for t in c.theorems:
            d = index.decls.get(t)
            s = by_name.get(t)
            same = bool(d and s and _normal(d.binders) == _normal(s.binders)
                        and _normal(d.statement) == _normal(s.statement))
            out.append(StatementComparison(t, c.name, d is not None, s is not None, same,
                                           bool(d and d.module in reach)))
    return out


__all__ = ["Challenge", "StatementComparison", "compare_statements", "read_challenges"]
