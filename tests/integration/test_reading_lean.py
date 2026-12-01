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
    if not texts:           # say why: which steps could have been certified, and by what
        from pyleanx.reading.automation import CERTIFIED, certify_goal

        why = [(s.tactic, s.closes, s.proof_state is not None,
                certify_goal(s.before, s.cites) if s.before is not None else None)
               for s in p.steps if s.tactic in CERTIFIED or s.tactic.startswith("simp")]
        pytest.fail(f"no automation step was explained; (tactic, closes, has state, "
                    f"certificates) per step: {why}")
    assert all("replayed by Lean on this step" in t or "simp?" in t for t in texts)


def test_the_faithful_rewrite_verifies(proofs, lean_project):
    rw = rewrite(proofs["read_square_bound"])
    assert "pl.claim(" in rw.script and "name='h1'" in rw.script
    r = rw.verify(lean_project, use_cache=False, timeout=1800)
    assert r.verified, [e.message for e in r.errors][:2]


STRUCTURED = """
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.NeZero

theorem st_pair (a b : ℝ) (h : 0 ≤ a ∧ a ≤ b) (hb : a ≤ b) : 0 ≤ b ∧ a ≤ b := by
  obtain ⟨h0, _⟩ := h
  constructor
  · linarith [h0, hb]
  · rw [← sub_nonneg]
    linarith [hb]

theorem st_inst (d : ℕ) [NeZero d] (f : Fin d → ℝ) (h : ∀ i, 0 ≤ f i) (i : Fin d) :
    0 ≤ f i ∧ d ≠ 0 := by
  constructor
  · exact h i
  · exact NeZero.ne d

theorem st_cases (n : ℕ) : n = 0 ∨ 0 < n := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    have hk : 0 < k + 1 := Nat.succ_pos k
    exact Or.inr hk

theorem st_more (a b : ℝ) (f g : ℝ → ℝ) (h : a ≤ b) (hfg : ∀ x, f x = g x) :
    f = g ∧ a - b ≤ 0 := by
  have h1 := sub_nonpos.mpr h
  let c : ℝ := a + b
  refine ⟨?_, ?_⟩
  · funext x
    change f x = g x
    simpa using hfg x
  · by_cases hab : a = b
    · subst hab
      simpa only [sub_self] using le_refl (0 : ℝ)
    · by_contra hc
      exact hc h1

theorem st_deep (a b : ℝ) (h : a ≤ b) : a - b ≤ 0 := by
  have hc (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ x + x := by
    have h2 := hx
    linarith
  have hd : 0 ≤ b - a := by
    have h3 : a ≤ b := by
      have h4 := h
      exact h4
    linarith
  have he := hc (b - a) hd
  linarith
"""


def test_restructured_proofs_verify(lean_project):
    """Rewrites from the source text (pyleanx.reading.structure): an instance argument
    (``[NeZero d]``), a ``_`` in a pattern, and tactics rewritten as PyLeanX's own
    (``constructor``, ``linarith […]``, ``rw […]``) and a pattern match
    (``cases n with | zero => … | succ k => …``) are accepted by Lean."""
    from pyleanx.reading import SourceIndex, restructure
    from pyleanx.reading.structure import verify_rewrites

    idx = SourceIndex.from_text(STRUCTURED, "Structured")
    imports = ["Mathlib.Tactic.Linarith", "Mathlib.Data.Real.Basic", "Mathlib.Algebra.NeZero"]
    rewrites = []
    for name in ("st_pair", "st_inst", "st_cases", "st_more", "st_deep"):
        r = restructure(idx[name], idx)
        # the source is not a module Lean can import: state the theorem from Mathlib alone
        script = r.script.replace("imports=['Structured']", f"imports={imports!r}")
        ns: dict = {}
        exec(compile(script, f"<{name}>", "exec"), ns)  # noqa: S102 - our own text
        rewrites.append(type(r)(r.decl, script, r.steps, tuple(imports), r.opens, r.notes,
                                r.name, ns["theorem"]))
    assert "instances=['NeZero d']" in rewrites[1].script
    assert "pl.obtain('h0 _', pl.lean_term('h'))" in rewrites[0].script
    assert "pl.constructor()" in rewrites[0].script
    assert "pl.cases_with(pl.lean_term('n')," in rewrites[2].script    # a pattern match
    for construct in ("pl.note('h1'", "pl.local_def('c'", "pl.refine(", "pl.funext('x')",
                      "pl.change(", "pl.simpa(using=", "pl.by_cases('hab'", "pl.subst('hab')",
                      "pl.by_contra('hc')"):
        assert construct in rewrites[3].script
    assert "given='(x : ℝ) (hx : 0 ≤ x)'" in rewrites[4].script     # a claim with arguments
    assert "pl.note('h4', pl.lean_term('h'))" in rewrites[4].script  # a proof two levels down
    assert "pl.rw(pl.rev(pl.lean_term('sub_nonneg')))" in rewrites[0].script
    assert all(a == b for a, b in (r.coverage() for r in rewrites))   # no raw Lean text
    results = verify_rewrites(rewrites, lean_project, timeout=1800)
    assert [r.verified for r in results] == [True] * 5, [r.diagnostics for r in results]
