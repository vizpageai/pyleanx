"""A development's proofs rewritten in PyLeanX, and the explorer page (no Lean run).

The rewritten theorems are checked by Lean in the Vlasov–Maxwell example (all 154 theorems
of the vendored modules); here the rewriting itself is tested."""

from __future__ import annotations

import json
import re

import pytest

from pyleanx.reading.blueprint import Blueprint
from pyleanx.reading.explorer import explorer_data
from pyleanx.reading.restate import goal_of, section_variables
from pyleanx.reading.rewrite import _top_arrows
from pyleanx.reading.source import SourceIndex
from pyleanx.reading.structure import restructure, strip_comments
from pyleanx.reading.terms import to_expr
from pyleanx.render.lean import render_expr, render_module

DEV = """import Mathlib

namespace Demo

noncomputable section
open Set
open scoped Topology

def q (v : ℝ) : ℝ := Real.sqrt (1 + v ^ 2)

lemma one_le_q (v : ℝ) : 1 ≤ q v := by
  unfold q
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg v])

lemma two_parts (a b : ℝ) (h : a ≤ b) : ∃ c : ℝ, a ≤ c ∧ 1 ≤ q c := by
  sorry

theorem main (a b : ℝ) (h : a ≤ b) (hb : 0 ≤ b) : ∃ c : ℝ, a ≤ c ∧ 1 ≤ q c := by
  -- the witness comes from a lemma
  obtain ⟨c, hc, hq⟩ := two_parts a b h
  have hq' : 1 ≤ q c := by
    exact one_le_q c
  constructor
  · exact ⟨c, hc, hq'⟩

theorem abs_stmt (x : ℝ) (hx : |x| ≤ 1) :
    |x|≤1 := hx

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] E)

theorem uses_section (x : E) : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x

end

end

end Demo
"""


@pytest.fixture(scope="module")
def idx() -> SourceIndex:
    return SourceIndex.from_text(DEV, "Demo.Dev")


def test_restructure_top_level_steps(idx: SourceIndex) -> None:
    r = restructure(idx["main"], idx)
    kinds = [s.code.split("(", 1)[0] for s in r.steps]
    assert kinds == ["pl.obtain", "pl.claim", "pl.constructor", "pl.branches"]
    # the cited lemma by its full name, with its module; arguments as hypotheses
    assert "pl.obtain('c hc hq', pl.ref('Demo.two_parts', imports=['Demo.Dev'])(pl.hyp('a'), " \
           "pl.hyp('b'), pl.hyp('h')))" in r.script
    assert r.citations == ["Demo.two_parts", "Demo.one_le_q"]
    assert r.coverage() == (4, 4)                       # `constructor` is PyLeanX's too
    assert "-- the witness" not in r.script            # comments removed
    assert r.theorem.name == "main_rewritten"
    lean = render_module([r.theorem], audit=False).source
    assert ("namespace Demo\nopen Set in\nopen scoped Topology in\n"
            "theorem _root_.main_rewritten") in lean
    assert "  obtain ⟨c, hc, hq⟩ := Demo.two_parts a b h" in lean
    assert "  · exact ⟨c, hc, hq'⟩" in lean
    assert "1. [pl.obtain]" in r.outline()


def test_restructure_term_proof_and_section_variables(idx: SourceIndex) -> None:
    r = restructure(idx["uses_section"], idx)
    # the section variables the statement mentions, and the instances on them
    assert [g[0] for g in section_variables(idx["uses_section"])] == ["E", "", "", "L"]
    assert "E = pl.type_param('E', 'NormedAddCommGroup', 'NormedSpace ℝ')" in r.script
    assert "pl.Type('E →L[ℝ] E'" in r.script           # a bundled map, not a function
    assert [h.names for h in goal_of(idx["uses_section"]).hyps][-2:] == [("L",), ("x",)]
    assert "proof=pl.exact(pl.lean_term('L.le_opNorm x'))" in r.script    # a term proof


def test_statement_parsing_fixes() -> None:
    # `b-a` without spaces is a subtraction, inside products too; `t-s` is not one name
    assert render_expr(to_expr("2*A*(b-a)*P ≤ e")) == "2 * A * (b - a) * P ≤ e"
    assert render_expr(to_expr("0 < 2 * t-s")) == "0 < 2 * t - s"
    assert _top_arrows("E → ℝ → E →L[ℝ] E") == ["E", "ℝ", "E →L[ℝ] E"]
    assert _top_arrows("ℝ→Vec") == ["ℝ", "Vec"]
    with pytest.raises(Exception):  # noqa: B017 - filter notation stays Lean text
        to_expr("F =ᶠ[𝓝 x] G")


def test_absolute_value_statement_is_not_a_match_arm(idx: SourceIndex) -> None:
    assert idx["abs_stmt"].statement == "|x|≤1"


def test_strip_comments_keeps_strings() -> None:
    assert strip_comments('simp -- why\n/- block\n -/ trace "a -- b"') == 'simp\n trace "a -- b"'


def test_index_overview_and_roots(idx: SourceIndex) -> None:
    ov = idx.overview()
    assert ov["sorry"] == ["Demo.two_parts"] and ov["axioms"] == []
    roots = dict(idx.roots(None))
    assert roots["Demo.main"] == 3 and "Demo.one_le_q" not in roots


def test_explorer_page(idx: SourceIndex) -> None:
    bp = Blueprint(idx, "main")
    data = explorer_data(bp)
    first = data["nodes"][0]
    assert first["n"] == "Demo.main" and first["dom"] == -1 and first["share"] == 1.0
    assert "pl.obtain" in first["py"] and first["steps"][0][3] == "obtain"
    assert first["src"].startswith("theorem Demo.main (a b : ℝ)")
    small = explorer_data(bp, detail=1)
    assert "py" in small["nodes"][0] and "py" not in small["nodes"][1]
    page = bp.to_html()
    blob = re.search(r'<script id="data" type="application/json">(.*?)</script>', page,
                     re.S).group(1)  # type: ignore[union-attr]
    assert json.loads(blob)["stats"]["theorems"] == 3
    assert "<title>Proof of Demo.main</title>" in page and "http" not in page.split("<script")[0]
    assert "n0 --> n1" in bp.to_mermaid(around="main")
