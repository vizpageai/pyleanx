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

Whole developments, from their source text (no Lean run): :mod:`.source` (declarations and
what uses what), :mod:`.sketch` (statements and proofs in words), :mod:`.blueprint` (the
development explained top-down from its main theorem, with the paper), :mod:`.restate` (a
library theorem as a PyLeanX theorem that cites it), :mod:`.structure` (its proof's
structure rewritten in PyLeanX), :mod:`.explorer` (an interactive page: the proof graph,
dependencies, each theorem explained and rewritten).
"""

from __future__ import annotations

from typing import Any

from .blueprint import Blueprint
from .goals import GoalState, Hyp, parse_goal
from .notation import math, register_notation
from .proof import LeanProof, LemmaUse, from_explanation
from .restate import Restatement, restate
from .session import declarations, read_lean
from .sketch import sketch, statement_words
from .source import Declaration, SourceIndex
from .steps import Step, read_steps
from .structure import Restructured, restructure


def read_proof(item: Any, **kw: Any) -> LeanProof:
    """Read a library proof (a name such as ``"Real.add_pow_le_pow_mul_pow_of_sq_le_sq"``,
    a catalog fact) or a PyLeanX theorem, through :func:`pyleanx.explain` (which shows that
    the proof read is the one Lean verified)."""
    from ..explain import explain

    return from_explanation(explain(item, **kw))


__all__ = ["Blueprint", "Declaration", "GoalState", "Hyp", "LeanProof", "LemmaUse",
           "Restatement", "Restructured", "SourceIndex", "Step", "declarations",
           "from_explanation", "math", "parse_goal", "read_lean", "read_proof", "read_steps",
           "register_notation", "restate", "restructure", "sketch", "statement_words"]
