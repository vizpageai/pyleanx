"""Lean's goal display, parsed: a case tag, the hypotheses, the target.

Lean prints a goal as

    case inl                       (optional)
    u N z h : ℕ                    several names share a type
    hh : h < u
    ell : ℝ := 2 * C * (F + 2) + 1 a local definition
    ⊢ ↑h / ↑u = Int.fract (-↑N / ↑u)

with long types continued on indented lines. This module only splits that text; every
type stays exactly as Lean printed it.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

_HYP = re.compile(r"^(?P<names>[^\s:][^:]*?) : (?P<rest>.*)$", re.S)


@dataclass(frozen=True)
class Hyp:
    """One line of the local context: ``names : type`` (``:= value`` for a definition)."""

    names: tuple[str, ...]
    type: str
    value: str | None = None

    @property
    def is_definition(self) -> bool:
        return self.value is not None

    def __str__(self) -> str:
        v = f" := {self.value}" if self.value is not None else ""
        return f"{' '.join(self.names)} : {self.type}{v}"


@dataclass(frozen=True)
class GoalState:
    case: str | None
    hyps: tuple[Hyp, ...]
    target: str

    def hyp(self, name: str) -> Hyp | None:
        for h in self.hyps:
            if name in h.names:
                return h
        return None

    def types(self) -> dict[str, str]:
        """name -> type, the last binding of a name winning (as in Lean's context)."""
        return {n: h.type for h in self.hyps for n in h.names}

    @property
    def names(self) -> tuple[str, ...]:
        return tuple(n for h in self.hyps for n in h.names)

    def __str__(self) -> str:
        head = [f"case {self.case}"] if self.case else []
        return "\n".join([*head, *(str(h) for h in self.hyps), f"⊢ {self.target}"])


def _logical_lines(text: str) -> list[str]:
    """Join continuation lines (indented) to the line they continue."""
    out: list[str] = []
    for raw in text.splitlines():
        if not raw.strip():
            continue
        if raw[:1].isspace() and out:
            out[-1] += " " + raw.strip()
        else:
            out.append(raw.rstrip())
    return out


def _split_value(rest: str) -> tuple[str, str | None]:
    """``T := v`` -> (T, v), the ``:=`` at bracket depth 0."""
    depth = 0
    for i, ch in enumerate(rest):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and rest.startswith(":=", i) and i > 0 and rest[i - 1] == " ":
            return rest[:i].rstrip(), rest[i + 2:].strip()
    return rest, None


def parse_goal(text: str) -> GoalState:
    """Parse one goal as Lean prints it (``goals_before``/``goals_after`` entries)."""
    case: str | None = None
    hyps: list[Hyp] = []
    target_lines: list[str] = []
    in_target = False
    for line in _logical_lines(text):
        if in_target:
            target_lines.append(line.strip())
            continue
        if line.startswith("⊢"):
            in_target = True
            target_lines.append(line[1:].strip())
            continue
        if line.startswith("case ") and not hyps and case is None:
            case = line[5:].strip()
            continue
        m = _HYP.match(line)
        if m is None:            # not a context line (should not happen): keep it visible
            hyps.append(Hyp((line.strip(),), ""))
            continue
        typ, value = _split_value(m.group("rest").strip())
        hyps.append(Hyp(tuple(m.group("names").split()), typ, value))
    return GoalState(case, tuple(hyps), " ".join(target_lines))


def parse_goals(texts: tuple[str, ...] | list[str]) -> tuple[GoalState, ...]:
    return tuple(parse_goal(t) for t in texts)


__all__ = ["GoalState", "Hyp", "parse_goal", "parse_goals"]
