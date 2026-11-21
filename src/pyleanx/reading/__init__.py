"""Reading Lean proofs: what each step does, in words, with its connections.

    import pyleanx as pl
    p = pl.read_proof("Complex.sin_sq_add_cos_sq")   # a library proof, exactly as verified
    p = pl.read_lean("File.lean", "my_theorem")       # any Lean file or text
    print(p.prose())                                  # the proof in words
    p.derivation()                                    # its derivation graph
    p.to_markdown()                                   # a page with every step and lemma

See :mod:`pyleanx.reading.proof` (the reading), :mod:`.steps` (what each step does),
:mod:`.session` (running Lean on a source), :mod:`.automation` (why automation worked:
certificates replayed by Lean), :mod:`.terms` (Lean statements as PyLeanX expressions),
:mod:`.rewrite` (a Lean proof as a PyLeanX written proof).
"""

from __future__ import annotations

from typing import Any

from .goals import GoalState, Hyp, parse_goal
from .notation import math, register_notation
from .proof import LeanProof, LemmaUse, from_explanation
from .session import declarations, read_lean
from .steps import Step, read_steps


def read_proof(item: Any, **kw: Any) -> LeanProof:
    """Read a library proof (a name such as ``"Real.add_pow_le_pow_mul_pow_of_sq_le_sq"``,
    a catalog fact) or a PyLeanX theorem, through :func:`pyleanx.explain` (which shows that
    the proof read is the one Lean verified)."""
    from ..explain import explain

    return from_explanation(explain(item, **kw))


__all__ = ["GoalState", "Hyp", "LeanProof", "LemmaUse", "Step", "declarations",
           "from_explanation", "math", "parse_goal", "read_lean", "read_proof", "read_steps",
           "register_notation"]
