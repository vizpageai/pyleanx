"""Real Lean: ``pl.pin`` records which alternative closed each searched step, and the pinned
proof (no search left) is verified with the axiom audit."""

from __future__ import annotations

import pytest

import pyleanx as pl
from pyleanx.justify import PIN_MARK

pytestmark = pytest.mark.lean


def test_pin_then_verify(lean_project):
    a, b = pl.symbols("a b", pl.Real)
    good = pl.Theorem(
        "pinned_sum_nonneg", [a, b], assumptions={"ha": a >= 0, "hb": b >= 0},
        conclusion=a * b + a >= 0,
        proof=pl.proof(pl.claim(a * b >= 0, because=["ha", "hb"], name="hab"),
                       pl.conclude(because=["hab", "ha"])))
    bad = pl.Theorem("pinned_false", [a], conclusion=a + 1 <= a,
                     proof=pl.proof(pl.conclude()))
    unpinned_source = good.to_lean()
    reports = pl.pin([good, bad], lean_project, timeout=3600)

    assert reports[0].pinned and len(reports[0].steps) == 2
    assert all(len(s.chosen) >= 1 for s in reports[0].steps)
    assert good.pins and PIN_MARK not in good.to_lean()
    assert len(good.to_lean()) < len(unpinned_source)
    # the proof Lean rejected is left alone, with Lean's diagnostics in the report
    assert not reports[1].pinned and bad.pins == {}
    assert reports[1].trace_result is not None and reports[1].trace_result.errors

    result = good.verify(lean_project, use_cache=False, timeout=3600)
    assert result.verified, result.summary()
    assert set(result.axioms or ()) <= set(pl.STANDARD_AXIOMS)
    assert PIN_MARK not in result.lean_source

    # a pin that does not close its step makes Lean reject the proof; it never accepts more
    tag, indices = next(iter(good.pins.items()))
    alternatives = next(s.alternatives for s in reports[0].steps if s.tag == tag)
    wrong = next(i for i in range(alternatives) if i not in indices)
    good.pins = {**good.pins, tag: (wrong,)}
    again = good.verify(lean_project, use_cache=False, timeout=3600)
    if again.verified:          # the other alternative also proves the step: still a proof
        assert set(again.axioms or ()) <= set(pl.STANDARD_AXIOMS)
    else:
        assert again.status is pl.Status.REJECTED
