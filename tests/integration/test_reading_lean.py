"""Reading Lean proofs with real Lean: steps, exactness, replayed certificates, rewrite."""

from __future__ import annotations

import pytest

import pyleanx as pl
from pyleanx.reading.rewrite import rewrite

pytestmark = pytest.mark.lean

SOURCE = """
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

theorem read_square_bound (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : x * x ≤ y * y := by
  have hy : 0 ≤ y := le_trans hx hxy
  have h1 : x * x ≤ x * y := by nlinarith
  have h2 : x * y ≤ y * y := by nlinarith
  linarith

theorem read_cases (x : ℝ) (h : x ≤ 0 ∨ 1 ≤ x) : 0 ≤ x * (x - 1) := by
  rcases h with h0 | h1
  · nlinarith
  · nlinarith

theorem read_broken (x : ℝ) : x ≤ x + 1 := by
  linarith [this_does_not_exist]
"""


@pytest.fixture(scope="module")
def proofs(lean_project):
    return pl.read_lean(SOURCE, project=lean_project, timeout=1800)


def test_a_lean_file_is_read_theorem_by_theorem(proofs):
    assert set(proofs) == {"read_square_bound", "read_cases", "read_broken"}
    p = proofs["read_square_bound"]
    assert p.exact and set(p.evidence["axioms"]) <= {"propext", "Classical.choice",
                                                      "Quot.sound"}
    assert [s.kind for s in p.top] == ["have", "have", "have", "close"]
    assert "We have hy : 0 ≤ y from hx, hxy" in p.prose()
    assert not proofs["read_broken"].exact
    assert "this_does_not_exist" in proofs["read_broken"].evidence["reason"]


def test_case_splits_are_read(proofs):
    p = proofs["read_cases"]
    assert p.exact and p.top[0].kind in ("split", "obtain")
    assert "Case inl" in p.prose() and "Case inr" in p.prose()


def test_automation_is_explained_by_a_replayed_certificate(proofs):
    pytest.importorskip("sympy")
    pytest.importorskip("scipy")
    p = proofs["read_square_bound"]
    texts = list(p.explanations.values())
    assert texts, "no automation step was explained"
    assert all("replayed by Lean on this step" in t or "simp?" in t for t in texts)


def test_the_faithful_rewrite_verifies(proofs, lean_project):
    rw = rewrite(proofs["read_square_bound"])
    assert "pl.claim(" in rw.script and "name='h1'" in rw.script
    r = rw.verify(lean_project, use_cache=False, timeout=1800)
    assert r.verified, [e.message for e in r.errors][:2]
