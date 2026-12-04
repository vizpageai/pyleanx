"""Search once, then check only what was found.

A step of a written proof that has no explicit proof is checked by a search: Lean tries
the step's alternatives (certificates, the cited facts in several shapes, automation) in
order, at every check. :func:`pin` runs Lean once with every alternative reporting itself
when it succeeds, and records the result on the theorem (``thm.pins``). A pinned theorem
is rendered with the recorded alternatives only::

    report = thm.pin(project)        # one Lean run; prints which alternative closed each step
    result = thm.verify(project)     # Lean checks the pinned proof: no search

What is and is not claimed:

* The tracing run is not a verification of the theorem: its Lean source differs from the
  pinned source (it has the reporting calls). ``verify()`` checks the pinned source, with
  the axiom audit, as for any theorem.
* Pins are part of the theorem's canonical form and fingerprint.
* A pin never makes Lean accept something else: a step whose alternatives changed is not
  affected by an old pin, and a pin that no longer closes its step makes Lean reject the
  proof (``thm.unpin()`` and check again).
"""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .justify import PIN_MARK, tracing_pins

if TYPE_CHECKING:
    from .backend.interface import VerificationResult
    from .project import LeanProject
    from .theorem import Theorem

_REPORT = re.compile(re.escape(PIN_MARK) + r" (\S+) (\d+)")


@dataclass(frozen=True)
class PinnedStep:
    """One searched step: where it is, what Lean used, out of how many alternatives."""

    tag: str
    step: str                     # the label of the proof step ("step 3: have h2 : …")
    chosen: tuple[str, ...]       # the alternatives that succeeded (usually one)
    indices: tuple[int, ...]
    alternatives: int             # how many the step had

    def __str__(self) -> str:
        first = self.indices[0] + 1 if self.indices else 0
        how = " | ".join(c if len(c) <= 100 else c[:97] + "…" for c in self.chosen)
        # a tag with "/" is the search repeated inside a later alternative of its step
        where = "  inside it" if "/" in self.tag else self.step.removesuffix(" := by")
        return f"{where}\n      by {how}   (alternative {first} of {self.alternatives})"


@dataclass
class PinReport:
    """The outcome of :func:`pin` for one theorem."""

    theorem: str
    pinned: bool
    steps: list[PinnedStep] = field(default_factory=list)
    #: Lean's result for the *tracing* run (diagnostics when the proof was not accepted)
    trace_result: VerificationResult | None = None

    @property
    def skipped(self) -> int:
        """Alternatives Lean no longer has to try before the one that works."""
        return sum(s.indices[0] for s in self.steps if s.indices)

    def __str__(self) -> str:
        if not self.pinned:
            why = self.trace_result.summary() if self.trace_result is not None else ""
            return f"{self.theorem}: not pinned (Lean did not accept the proof)\n{why}".rstrip()
        if not self.steps:
            return f"{self.theorem}: nothing to pin (every step has an explicit proof)"
        head = (f"{self.theorem}: {len(self.steps)} searched steps pinned; "
                f"{self.skipped} failing alternatives no longer tried")
        return "\n".join([head, *(f"  {s}" for s in self.steps)])

    def to_dict(self) -> dict[str, Any]:
        return {"theorem": self.theorem, "pinned": self.pinned, "skipped": self.skipped,
                "steps": [{"tag": s.tag, "step": s.step, "chosen": list(s.chosen),
                           "indices": list(s.indices), "alternatives": s.alternatives}
                          for s in self.steps]}


def pins_from(result: VerificationResult,
              seen: dict[str, list[str]]) -> tuple[dict[str, tuple[int, ...]], list[PinnedStep]]:
    """The pins a tracing run's messages give, with one :class:`PinnedStep` per step.

    A step inside a repeated block (``all_goals``, cases checked alike) can report more
    than once; every alternative it used is kept, in the step's order.
    """
    found: dict[str, set[int]] = {}
    labels: dict[str, str] = {}
    for d in result.diagnostics:
        for tag, index in _REPORT.findall(d.message):
            if tag in seen and int(index) < len(seen[tag]):
                found.setdefault(tag, set()).add(int(index))
                labels.setdefault(tag, d.span_label or "")
    pins = {tag: tuple(sorted(ix)) for tag, ix in found.items()}
    steps = [PinnedStep(tag, labels[tag], tuple(seen[tag][i] for i in ix), ix, len(seen[tag]))
             for tag, ix in pins.items()]
    return pins, steps


def pin(theorems: Sequence[Theorem], project: LeanProject | str | None = None, *,
        fast: bool = False, timeout: float | None = None) -> list[PinReport]:
    """Pin the searched steps of ``theorems`` with one tracing Lean run (see the module).

    Theorems Lean accepts are pinned; the others are left without pins and their report
    carries Lean's diagnostics. ``fast=True`` runs in the persistent REPL.
    """
    from .backend.interface import get_checker

    theorems = list(theorems)
    for t in theorems:
        t.pins = {}
    with tracing_pins() as traced:
        if fast:
            results = get_checker("repl")(theorems, project=project, timeout=timeout)
        else:
            results = get_checker("batch")(theorems, project=project, use_cache=False,
                                           timeout=timeout)
    reports = []
    for thm, res in zip(theorems, results, strict=True):
        if not res.verified:
            reports.append(PinReport(thm.name, False, trace_result=res))
            continue
        pins, steps = pins_from(res, traced.get(thm.name, {}))
        thm.pins = pins
        reports.append(PinReport(thm.name, True, steps, res))
    return reports
