"""Reading a Lean development from its source: declarations, uses, sketches, blueprint,
restatements (no Lean run)."""

from __future__ import annotations

import pytest

from pyleanx.reading.blueprint import Blueprint, short_name
from pyleanx.reading.paper import Paper
from pyleanx.reading.restate import namespaces, restate
from pyleanx.reading.sketch import definition_words, prop_words, sketch, statement_words
from pyleanx.reading.source import SourceIndex, conclusion, mask, parse_source

MODEL = """import Mathlib

namespace Demo

/-! A toy development: a main theorem from two lemmas. -/

noncomputable section
open Set

def q (v : ℝ) : ℝ := Real.sqrt (1 + v ^ 2)

structure Datum where
  a : ℝ
  b : ℝ

def Good (d : Datum) : Prop := 0 ≤ d.a ∧ d.a ≤ d.b

/-- `q` is at least one. -/
lemma one_le_q (v : ℝ) : 1 ≤ q v := by
  unfold q
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg v])

lemma Good.le {d : Datum} (hd : Good d) : d.a ≤ d.b := hd.2

theorem Good.bound {d : Datum} (hd : Good d) (v : ℝ) :
    ∃ C : ℝ, d.a ≤ C ∧ 1 ≤ q v := by
  obtain ⟨h0, h1⟩ := hd
  have hle : d.a ≤ d.b := hd.le
  refine ⟨d.b, hle, ?_⟩
  -- the second part is a lemma
  exact one_le_q v

theorem main (d : Datum) (hd : Good d) : ∃ C : ℝ, d.a ≤ C ∧ 1 ≤ q 0 := by
  exact hd.bound 0

lemma unused_fact : (1 : ℝ) ≤ 2 := by norm_num

end

end Demo
"""


@pytest.fixture(scope="module")
def idx() -> SourceIndex:
    return SourceIndex.from_text(MODEL, "Demo.Model")


def test_mask_keeps_positions_and_finds_docs() -> None:
    text = "a -- c\n/-- doc -/\nb /- x /- nested -/ y -/ \"s--\""
    masked, docs = mask(text)
    assert len(masked) == len(text) and masked.count("\n") == text.count("\n")
    assert "--" not in masked.split("\n")[0] and "nested" not in masked
    assert [d.text for d in docs] == ["doc"]


def test_declarations_namespaces_and_fields(idx: SourceIndex) -> None:
    names = set(idx.decls)
    assert {"Demo.q", "Demo.Datum", "Demo.Datum.a", "Demo.Datum.b", "Demo.Good",
            "Demo.one_le_q", "Demo.Good.le", "Demo.Good.bound", "Demo.main"} <= names
    d = idx["one_le_q"]
    assert d.kind == "theorem" and d.statement == "1 ≤ q v" and d.binders == "(v : ℝ)"
    assert d.doc == "`q` is at least one." and d.opens == ("Set",)
    assert idx["Demo.Datum"].kind == "structure" and idx["Datum.a"].statement == "ℝ"
    assert idx.files["Demo.Model"].doc.startswith("A toy development")


def test_uses_resolve_namespaces_and_dot_notation(idx: SourceIndex) -> None:
    u = idx.uses("Demo.Good.bound")
    # `hd.le` on `hd : Good d` is Good.le; `one_le_q` in the current namespace
    assert set(u.proof) >= {"Demo.Good.le", "Demo.one_le_q"}
    assert set(u.statement) >= {"Demo.Datum", "Demo.Good", "Demo.q"}
    assert "Demo.Good.bound" in idx.uses("main").proof     # hd.bound
    assert idx.used_by("one_le_q") == ["Demo.Good.bound"]
    assert idx.closure("main") == {"Demo.main": 0, "Demo.Good.bound": 1, "Demo.Good.le": 2,
                                   "Demo.one_le_q": 2, "Demo.q": 2} or \
        set(idx.closure("main")) >= {"Demo.main", "Demo.Good.bound", "Demo.one_le_q"}


def test_find_and_search(idx: SourceIndex) -> None:
    assert idx.find("Good.bound") == "Demo.Good.bound"
    assert idx.search("one q") == ["Demo.one_le_q"]
    with pytest.raises(KeyError, match="did you mean"):
        idx.find("bound_x")


def test_conclusion_and_words() -> None:
    assert conclusion("∀ x : ℝ, 0 < x → x ≤ 1 → f x = 0") == "f x = 0"
    assert prop_words("∃ C : ℝ, 0 < C ∧ C ≤ 1") == \
        "there is C : ℝ such that `0 < C` and `C ≤ 1`"
    assert prop_words("∀ t ∈ Icc 0 T, Q t ≤ R") == "for every t ∈ [0, T], `Q t ≤ R`"
    assert prop_words("A → B ∨ C") == "if `A`, then either `B` or `C`"
    s = statement_words("{d : Datum} (hd : Good d) (v : ℝ)", "∃ C : ℝ, d.a ≤ C")
    assert s == "For every d : Datum; v : ℝ with `Good d` (hd): there is C : ℝ such that " \
                "`d.a ≤ C`."


def test_definitions_in_words(idx: SourceIndex) -> None:
    assert definition_words(idx["Demo.Good"]) == \
        "`Good d` holds when `0 ≤ d.a` and `d.a ≤ d.b`."
    assert definition_words(idx["Demo.q"]) == "`q v := √(1 + v²)`."
    assert definition_words(idx["Demo.Datum"]) == "A Datum consists of: a : ℝ, b : ℝ."


def test_sketch_steps(idx: SourceIndex) -> None:
    steps = sketch(idx["Good.bound"], idx)
    kinds = [s.kind for s in steps]
    assert kinds == ["obtain", "claim", "take", "conclude"]
    assert steps[0].words == "From `hd`, obtain h0, h1."
    assert steps[1].label == "hle" and steps[1].claim == "d.a ≤ d.b"
    assert steps[1].cites == ("Demo.Good.le",)
    assert "1 part (?_) remain" in steps[2].words
    assert steps[3].cites == ("Demo.one_le_q",) and steps[3].line == 31
    term = sketch(idx["main"], idx)
    assert len(term) == 1 and term[0].cites == ("Demo.Good.bound",)
    nested = sketch(idx["one_le_q"], idx)
    assert [s.kind for s in nested] == ["rewrite", "conclude"]


def test_blueprint_outline_and_markdown(idx: SourceIndex) -> None:
    paper = Paper.from_text(r"""\section{Main}
\begin{theorem}\label{thm:main} Every good datum has a bound and $q \ge 1$.\end{theorem}
\begin{lemma}\label{lem:q} The function $q$ is at least one.\end{lemma}""")
    bp = Blueprint(idx, "main", paper=paper, links={"main": "thm:main"})
    assert set(bp.nodes) == {"Demo.main", "Demo.Good.bound", "Demo.Good.le", "Demo.one_le_q"}
    assert bp["one_le_q"].support == 2 and bp["main"].link == "thm:main"
    assert bp.dominators()["Demo.one_le_q"] == "Demo.Good.bound"
    items = bp.outline(depth=3, min_share=0.0)
    assert [(i.level, i.name) for i in items[:2]] == [(0, "Demo.main"), (1, "Demo.Good.bound")]
    assert items[0].lines == 13 and items[1].lines == 11   # what only Good.bound needs
    assert bp.outline(depth=3, min_share=0.0, collapse=0.8)[0].via == ("Demo.Good.bound",)
    assert bp.chain("main", "one_le_q") == ["Demo.main", "Demo.Good.bound", "Demo.one_le_q"]
    md = bp.to_markdown(depth=2, min_share=0.0)
    assert "## The structure of the proof" in md and "thm:main" in md
    assert "## What the statement means" in md and "`Good d` holds when" in md
    assert "unused_fact" in md            # reported as not needed
    with pytest.raises(KeyError):
        bp.link({"main": "thm:missing"})
    assert "flowchart TD" in bp.to_mermaid()
    assert bp.to_json()["stats"]["theorems"] == 4


def test_short_names() -> None:
    assert short_name("OAI.RVM.Admissible.population_increment") == \
        "Admissible.population_increment"
    assert short_name("OAI.RVM.global_classical_solution") == "global_classical_solution"


def test_restate_cites_the_declaration(idx: SourceIndex) -> None:
    r = restate(idx["Good.bound"], name="demo_bound")
    assert r.citation == "Demo.Good.bound" and r.imports == ("Demo.Model",)
    assert namespaces(idx["Good.bound"]) == ["Demo", "Demo.Good", "Set"]
    lean = r.theorem.to_lean() if hasattr(r.theorem, "to_lean") else r.theorem.lean()
    # stated in the declaration's namespace, where it keeps its own name
    assert ("namespace Demo\nopen Demo.Good Set in\n"
            "theorem _root_.demo_bound {d : Datum} (hd : (Good d)) (v : Real) :") in lean
    assert "order=['d', 'hd', 'v']" in r.script      # the arguments in the source's order
    assert "  exact Demo.Good.bound hd v\nend Demo\n\n#print axioms demo_bound" in lean
    assert "exact Demo.Good.bound hd v" in lean
    with pytest.raises(ValueError, match="not a theorem"):
        restate(idx["Demo.q"])


def test_parse_source_open_in_and_attributes() -> None:
    sf = parse_source("namespace A\n@[simp]\nlemma x : True := trivial\nopen B in\n"
                      "theorem y : True := trivial\nend A\n", "M")
    assert [(d.name, d.attributes, d.opens) for d in sf.declarations] == [
        ("A.x", ("simp",), ()), ("A.y", (), ("B",))]


def test_dot_notation_and_instance_candidates_for_narrowed_imports() -> None:
    from pyleanx.reading.imports import (
        _declared_namespaces,
        dot_candidates,
        field_modules,
        instance_modules,
    )

    text = ("namespace A.B\nlemma x {f : ℝ → ℝ} (hf : HasDerivAt f 1 0) (hD : Convex ℝ D) :"
            " True := by\n  have he := (hasDerivAt_const 0 (1 : ℝ)).sub hf\n"
            "  have h := he.div hf\n  exact hD.foo_bar\nend A.B\n")
    c = dot_candidates(text)
    assert {"HasDerivAt.div", "HasDerivAt.sub", "Convex.foo_bar"} <= c
    assert _declared_namespaces(text) == {"A", "A.B"}
    assert instance_modules("failed to synthesize instance of type class\n  MeasureSpace V")
    index = {"names": {"HasDerivAt.div": ["Mathlib.Analysis.Calculus.Deriv.Mul", "theorem"]}}
    assert field_modules("error: Invalid field `div`: …", text, index) == {
        "Mathlib.Analysis.Calculus.Deriv.Mul"}


def test_restated_literals_keep_their_form() -> None:
    idx = SourceIndex.from_text("namespace N\nlemma half {x : ℝ} (h : (1 : ℝ)/2 ≤ x) :"
                                " 1024^2 * x ≥ 0 := by positivity\nend N\n", "N.M")
    r = restate(idx["half"])
    assert "pl.rat(1, 1, sort=pl.Real) / 2" in r.script or "pl.rat(1, 1" in r.script
    lean = r.theorem.to_lean() if hasattr(r.theorem, "to_lean") else r.theorem.lean()
    assert "0.5" not in lean and "1048576" not in lean
