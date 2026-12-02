"""A development with several main theorems: dependencies read from the source, the
theorems that cover it, comparator challenges, and their joint blueprint (no Lean run).

What these features found on a real repository (OpenAI's forced Navier–Stokes
computation, 9,728 theorems) is in ``docs/case-studies/navier-stokes.md``."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import pyleanx as pl
from pyleanx.errors import IdentifierError
from pyleanx.reading.blueprint import Blueprint
from pyleanx.reading.comparator import compare_statements, read_challenges
from pyleanx.reading.explorer import explorer_data
from pyleanx.reading.restate import restate
from pyleanx.reading.source import SourceIndex, body_local_types
from pyleanx.reading.structure import restructure
from pyleanx.render.lean import render_module
from pyleanx.types import validate_type_text

DEV = """import Mathlib

namespace Demo

structure Data where
  K : ℝ
  K_nonneg : 0 ≤ K

namespace Shared
theorem base (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x
theorem bound (x : ℝ) : 0 ≤ x ^ 2 + 1 := by
  have := base x
  linarith
end Shared

noncomputable def force (x : ℝ) : ℝ := Classical.choose ⟨x, Shared.base x⟩

section
variable (A : Data)

theorem uses_field : 0 ≤ A.K + 0 := by
  have h := A.K_nonneg
  linarith
end

namespace First
theorem helper (x : ℝ) : 0 ≤ x ^ 2 + 1 := Shared.bound x
theorem main (x : ℝ) : ∃ y : ℝ, 0 ≤ y ∧ 0 ≤ x ^ 2 + 1 := by
  intro
  exact ⟨force x, Shared.base _, First.helper x⟩
end First

namespace Second
theorem main (d : ℕ) [NeZero d] (f : Fin d → ℝ) (h : ∀ i, 0 ≤ f i) :
    0 ≤ f (Fin.ofNat d (n := 0)) ∧ 0 ≤ (2 : ℝ) ^ 2 + 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = d := ⟨d, rfl⟩
  exact ⟨h _, Shared.bound 2⟩
end Second

end Demo
"""


@pytest.fixture(scope="module")
def idx() -> SourceIndex:
    return SourceIndex.from_text(DEV, "Demo")


def test_anonymous_constructor_in_a_term_cites(idx: SourceIndex) -> None:
    # `exact ⟨force x, Shared.base _, First.helper x⟩` cites three declarations; only a
    # pattern (`obtain ⟨k, hk⟩`) binds names
    uses = idx.uses("Demo.First.main").proof
    assert {"Demo.force", "Demo.Shared.base", "Demo.First.helper"} <= set(uses)
    assert set(body_local_types("obtain ⟨k, hk⟩ := foo\nexact ⟨Foo.bar, baz⟩")) == {"k", "hk"}
    assert "foo_lemma" not in body_local_types("intro x; exact foo_lemma x")
    assert set(body_local_types("rcases h with ⟨a, b⟩ | c")) >= {"a", "b", "c"}


def test_section_variable_types_resolve_fields(idx: SourceIndex) -> None:
    assert "Demo.Data.K_nonneg" in idx.uses("Demo.uses_field").proof


def test_cover_and_roots_within(idx: SourceIndex) -> None:
    roots = dict(idx.roots(None))
    assert {"Demo.First.main", "Demo.Second.main", "Demo.uses_field"} == set(roots)
    assert [n for n, _ in idx.roots(None, within="Second")] == ["Demo.Second.main"]
    cover = idx.cover(share=1.0)
    assert cover[0] == ("Demo.First.main", 4, 4)          # main, helper, bound, base
    assert ("Demo.Second.main", 3, 1) in cover
    assert sum(add for _, _, add in cover) == 6


def test_blueprint_of_several_theorems(idx: SourceIndex) -> None:
    bp = Blueprint(idx, ["First.main", "Second.main"], title="Demo results")
    assert bp.virtual and bp.target == "Demo results"
    assert bp.targets == ["Demo.First.main", "Demo.Second.main"]
    st = bp.stats()
    assert st["theorems"] == 5 and st["files"] == 1
    # `base` is needed through the definition `force` as well as through `bound`
    assert "Demo.Shared.base" in bp["First.main"].uses
    # what both main theorems need hangs from the top, not from either of them
    idom = bp.dominators()
    assert idom["Demo.Shared.bound"] == "Demo results"
    assert idom["Demo.First.helper"] == "Demo.First.main"
    w = bp.weights()
    assert w["Demo results"] == sum(n.decl.size for n in bp.nodes.values())
    md = bp.to_markdown()
    assert "# Demo results" in md and "## The main theorems" in md and "### First.main" in md
    data = explorer_data(bp)
    top = data["nodes"][0]
    assert top["virtual"] == 1 and len(top["steps"]) == 2 and "py" not in top
    assert {data["nodes"][k]["n"] for k in top["u"]} == set(bp.targets)
    assert Blueprint(idx, "First.main").virtual is False


def test_instance_and_named_arguments(idx: SourceIndex) -> None:
    r = restructure(idx["Demo.Second.main"], idx)
    assert "instances=['NeZero d']" in r.script
    d = pl.var("d", pl.Nat)
    src = render_module([pl.Theorem("t", [d], instances=["NeZero d"],
                                    conclusion=pl.Ne(d, 0))]).source
    assert "(d : ℕ) [NeZero d] :" in src or "(d : Nat) [NeZero d] :" in src
    assert "(n := 0)" in r.script                       # a named argument, kept
    assert validate_type_text("f (K := K) x") == "f (K := K) x"
    with pytest.raises(IdentifierError):
        validate_type_text("True := trivial")           # `:=` outside brackets ends a binder
    with pytest.raises(IdentifierError):
        pl.Theorem("t", [], instances=["Foo := sorry"], conclusion=pl.lean_prop("True"))


def test_comparator_challenges(idx: SourceIndex, tmp_path: Path) -> None:
    (tmp_path / "Second.json").write_text(json.dumps({
        "challenge_module": "Challenges.Second", "solution_module": "Demo",
        "theorem_names": ["Demo.Second.main", "Demo.Missing.main"],
        "permitted_axioms": ["propext"]}), encoding="utf-8")
    (tmp_path / "Second.lean").write_text(
        "import Mathlib\nnamespace Demo.Second\n"
        "theorem main (d : ℕ) [NeZero d] (f : Fin d → ℝ)\n    (h : ∀ i, 0 ≤ f i) :\n"
        "    0 ≤ f (Fin.ofNat d (n := 0)) ∧ 0 ≤ (2 : ℝ) ^ 2 + 1 := by\n  sorry\n"
        "end Demo.Second\n", encoding="utf-8")
    (tmp_path / "other.json").write_text("[1, 2]", encoding="utf-8")
    ch = read_challenges(tmp_path)
    assert [c.name for c in ch] == ["Second"] and ch[0].permitted_axioms == ("propext",)
    a, b = compare_statements(ch, idx)
    assert a.found and a.stated and a.same_text and a.in_solution_module
    assert not b.found and not b.same_text


def test_tactics_rewritten_as_pyleanx_render_back_to_the_source() -> None:
    src = """
namespace T
theorem lem (a b : ℝ) (h : a ≤ b) : a - b ≤ 0 := by linarith
theorem main (a b : ℝ) (h : 0 ≤ a ∧ a ≤ b) (hb : a ≤ b) : 0 ≤ b ∧ a - b ≤ 0 := by
  obtain ⟨h0, _⟩ :=
    h
  constructor
  · linarith [h0, hb, lem a b hb]
  · rw [← sub_nonneg, lem] at hb
    simp only [sub_nonneg] at hb ⊢
    norm_num at hb
    nlinarith [sq_nonneg (a - b)]
end T
"""
    idx = SourceIndex.from_text(src, "T")
    r = restructure(idx["T.main"], idx)
    s = r.script
    assert "pl.obtain('h0 _', pl.lean_term('h'))" in s          # two lines; `_` kept
    assert "pl.constructor()" in s
    # the lemmas a tactic lists are citations of the development
    assert "pl.linarith(pl.lean_term('h0'), pl.lean_term('hb'), pl.ref('T.lem'" in s
    assert ("pl.rw(pl.rev(pl.lean_term('sub_nonneg')), pl.ref('T.lem', imports=['T']), "
            "at=['hb'])") in s
    assert "pl.nlinarith(pl.lean_term('sq_nonneg (a - b)'))" in s
    # what PyLeanX would render differently stays Lean text
    assert "pl.raw_tactic('simp only [sub_nonneg] at hb ⊢')" in s
    assert "pl.raw_tactic('norm_num at hb')" in s
    assert r.coverage() == (5, 7)
    lean = render_module([r.theorem]).source
    assert "obtain ⟨h0, _⟩ := h" in lean and "rw [← sub_nonneg, T.lem] at hb" in lean
    assert "T.lem" in r.citations


def test_restate_writes_out_the_definition_in_the_conclusion() -> None:
    src = """
namespace W
def Small (x : ℝ) : Prop := |x| ≤ 1
def Conclusion (a : ℝ) (b : ℝ) : Prop :=
  ∃ c : ℝ, Small c ∧
    a ≤ c ∧ c ≤ b
theorem main (ν : ℝ) (hν : 0 ≤ ν) : Conclusion 0 (ν + 1) := sorry
theorem captured (c : ℝ) : Conclusion c c := sorry
theorem plain (x : ℝ) : 0 ≤ x ^ 2 := sorry
end W
"""
    idx = SourceIndex.from_text(src, "W")
    r = restate("W.main", idx, unfold=True, name="main_stated")
    assert r.unfolded == ("W.Conclusion",)
    # the body, with the arguments in place of the parameters (a compound one in brackets)
    assert r.statement == "∃ c : ℝ, Small c ∧ 0 ≤ c ∧ c ≤ (ν + 1)"
    assert "pl.lean_prop('∃ c : ℝ, Small c ∧ 0 ≤ c ∧ c ≤ (ν + 1)')" in r.script
    assert "written out: the body of W.Conclusion" in r.script
    assert "exact W.main ν hν" in r.theorem.to_lean()          # the same citation proves it
    assert [d.name for d in r.definitions(idx)] == ["W.Small"]    # what to read next
    # an argument named like a variable the body binds would be captured: left as it is
    assert restate("W.captured", idx, unfold=True).unfolded == ()
    # nothing to write out; and without unfold the statement is the declaration's
    assert restate("W.plain", idx, unfold=True).unfolded == ()
    plain = restate("W.main", idx)
    assert plain.unfolded == () and "Conclusion 0 (ν + 1)" in plain.script
    with pytest.raises(ValueError, match="needs the SourceIndex"):
        restate(idx["W.main"], unfold=True)


def test_cases_with_renders_one_proof_per_constructor() -> None:
    from pyleanx.errors import TacticError
    from pyleanx.serialize import theorem_from_canonical

    n = pl.var("n", pl.Nat)
    proof = pl.cases_with(
        pl.hyp("n"),
        ("zero", pl.rfl()),
        ("succ k", pl.proof(pl.raw_tactic("show k + 1 = k + 1"), pl.rfl())))
    thm = pl.Theorem("t", [n], conclusion=pl.Eq(n, n), proof=proof)
    lean = thm.to_lean()
    assert "  cases n with\n  | zero => rfl\n  | succ k =>\n      show k + 1 = k + 1\n" in lean
    again = theorem_from_canonical(thm.canonical())
    assert again.to_lean() == lean                       # stored and read back unchanged
    ind = pl.cases_with(pl.hyp("n"), ("zero", pl.rfl()), ("succ k ih", pl.rfl()),
                        tactic="induction")
    assert "induction n with" in pl.Theorem("u", [n], conclusion=pl.Eq(n, n),
                                            proof=ind).to_lean()
    with pytest.raises(TacticError, match="at least one arm"):
        pl.cases_with(pl.hyp("n"))
    with pytest.raises(TacticError, match="'cases' or 'induction'"):
        pl.cases_with(pl.hyp("n"), ("zero", pl.rfl()), tactic="match")
    with pytest.raises(IdentifierError):
        pl.cases_with(pl.hyp("n"), ("succ k;", pl.rfl()))


def test_a_pattern_match_is_rewritten_arm_by_arm() -> None:
    src = """
namespace P
theorem base (n : ℕ) : n = n := rfl
theorem main (N : ℕ) (h : 0 < N) : N = N := by
  cases N with
  | zero => exact rfl
  | succ n =>
    have h2 : n = n := base n
    induction n with
    | zero => rfl
    | succ k ih => exact base (k + 1 + 1)
theorem general (n m : ℕ) : n = n := by
  induction n generalizing m with
  | zero => rfl
  | succ k ih => rfl
end P
"""
    idx = SourceIndex.from_text(src, "P")
    r = restructure(idx["P.main"], idx)
    assert r.coverage() == (4, 4)                       # every arm's steps are constructs
    assert "pl.cases_with(pl.lean_term('N')," in r.script
    assert "('zero', pl.exact(pl.lean_term('rfl')))" in r.script
    assert "tactic='induction')" in r.script            # the nested induction, in its arm
    assert "pl.ref('P.base', imports=['P'])" in r.script and "P.base" in r.citations
    lean = render_module([r.theorem]).source
    assert "  cases N with\n  | zero => exact rfl\n  | succ n =>\n" in lean
    assert "      induction n with\n      | zero => rfl\n" in lean
    # the induction principle and the generalized variables are part of the construct
    g = restructure(idx["P.general"], idx)
    assert "tactic='induction', generalizing=['m'])" in g.script
    assert "induction n generalizing m with" in render_module([g.theorem]).source


def test_combinators_and_patterns_are_rewritten() -> None:
    src = """
theorem main (a b : ℝ) (s : Finset ℕ) (h : a ≤ b ∧ 0 ≤ a) (hor : a = b ∨ a < b) :
    (a ≤ b ∧ 0 ≤ b) ∧ True := by
  classical
  rcases h with ⟨h1, h2⟩
  rcases hor with he | hlt
  · constructor <;> simp
  · constructor <;> first | linarith | trivial
  split_ifs with hx <;> omega
  unfold foo; positivity
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih => exact ih
"""
    idx = SourceIndex.from_text(src, "C")
    r = restructure(idx["main"], idx)
    s = r.script
    assert "pl.classical()" in s
    assert "pl.cases(pl.lean_term('h'), 'h1 h2')" in s          # ⟨h1, h2⟩: one alternative
    assert "pl.cases(pl.lean_term('hor'), 'he', 'hlt')" in s    # he | hlt: two
    assert "pl.then_all(pl.constructor(), pl.simp())" in s
    assert "pl.then_all(pl.split_ifs('hx'), pl.omega())" in s
    assert "pl.steps(pl.unfold('foo'), pl.positivity())" in s   # `a; b`: one after the other
    assert "('@insert x t hx ih', pl.exact(pl.lean_term('ih')))" in s
    assert "tactic='induction', using='Finset.induction_on')" in s
    # a combinator with a part PyLeanX does not write stays whole, as Lean text
    assert "pl.raw_tactic('constructor <;> first | linarith | trivial')" in s
    lean = render_module([r.theorem]).source
    assert "  rcases h with ⟨h1, h2⟩\n  rcases hor with he | hlt\n  · constructor <;> simp\n" in lean
    assert "  induction s using Finset.induction_on with\n  | empty => simp\n" in lean
    both = pl.then_all(pl.constructor(), pl.linarith(), pl.simp())
    assert str(both) == "constructor <;> linarith <;> simp"
    with pytest.raises(pl.errors.TacticError, match="one line"):
        pl.then_all(pl.constructor(), pl.proof(pl.simp(), pl.rfl()))


def test_more_steps_have_their_own_constructs() -> None:
    from pyleanx.errors import TacticError
    from pyleanx.serialize import theorem_from_canonical

    a, b = pl.var("a", pl.Real), pl.var("b", pl.Real)
    steps = [
        (pl.note("h1", pl.hyp("h")), "have h1 := h"),
        (pl.note("", pl.hyp("h")), "have := h"),
        (pl.local_def("c", pl.hyp("a"), type="ℝ"), "let c : ℝ := a"),
        (pl.local_def("d", pl.hyp("c")), "let d := c"),
        (pl.refine(pl.hyp("h")), "refine h"),
        (pl.change(pl.Le(a, b)), "change a ≤ b"),
        (pl.change(pl.Le(a, b), at="h"), "change a ≤ b at h"),
        (pl.simpa(using=pl.hyp("h")), "simpa using h"),
        (pl.simpa(pl.hyp("h1"), using=pl.hyp("h"), only=True), "simpa only [h1] using h"),
        (pl.simpa(), "simpa"),
        (pl.dsimp(only=True), "dsimp only"),
        (pl.dsimp(pl.hyp("h1"), at="h"), "dsimp [h1] at h"),
        (pl.simp_rw(pl.hyp("h1"), at="h"), "simp_rw [h1] at h"),
        (pl.funext("x", "y"), "funext x y"),
        (pl.subst("h"), "subst h"),
        (pl.by_contra("hn"), "by_contra hn"),
        (pl.by_contra(), "by_contra"),
        (pl.push_cast(), "push_cast"),
        (pl.fun_prop(), "fun_prop"),
        (pl.congr(1), "congr 1"),
        (pl.congr(), "congr"),
        (pl.by_cases("hab", pl.Eq(a, b)), "by_cases hab : a = b"),
    ]
    for tactic, lean in steps:
        assert str(tactic) == lean
    thm = pl.Theorem("t", [a, b], assumptions={"h": pl.Le(a, b)}, conclusion=pl.Le(a, b),
                     proof=pl.proof(*(t for t, _ in steps), pl.exact("h")))
    assert theorem_from_canonical(thm.canonical()).to_lean() == thm.to_lean()
    for bad in (lambda: pl.simp_rw(), lambda: pl.funext(), lambda: pl.congr(-1),
                lambda: pl.subst()):
        with pytest.raises(TacticError):
            bad()
    with pytest.raises(IdentifierError):
        pl.note("h 1", pl.hyp("h"))


def test_those_steps_are_rewritten_when_they_render_back() -> None:
    src = """
namespace Q
theorem lem (a b : ℝ) (h : a ≤ b) : a - b ≤ 0 := by linarith
theorem main (a b : ℝ) (f g : ℝ → ℝ) (h : a ≤ b) (hfg : ∀ x, f x = g x) :
    f = g ∧ a - b ≤ 0 := by
  have h1 := lem a b h
  let c : ℝ := a + b
  refine ⟨?_, ?_⟩
  · funext x
    change f x = g x
    simpa using hfg x
  · by_cases hab : a = b
    · subst hab
      simp_rw [sub_self]
      simpa only [sub_self] using le_refl (0 : ℝ)
    · by_contra hc
      have h2 := lem a b
        (by exact h)
      exact hc h1
end Q
"""
    idx = SourceIndex.from_text(src, "Q")
    r = restructure(idx["Q.main"], idx)
    s = r.script
    # what a lemma gives is named, and the lemma is a citation of the development
    assert "pl.note('h1', pl.ref('Q.lem', imports=['Q'])(pl.hyp('a'), pl.hyp('b'), " in s
    assert "pl.local_def('c', pl.lean_term('a + b'), type='ℝ')" in s
    assert "pl.refine(pl.lean_term('⟨?_, ?_⟩'))" in s
    assert "pl.funext('x')" in s and "pl.subst('hab')" in s and "pl.by_contra('hc')" in s
    assert "pl.simpa(using=pl.lean_term('hfg x'))" in s
    assert "pl.simpa(pl.lean_term('sub_self'), using=pl.lean_term('le_refl (0 : ℝ)'), " in s
    assert "pl.by_cases('hab', " in s and "pl.simp_rw(pl.lean_term('sub_self'))" in s
    # a term with a tactic block on a later line keeps its layout: Lean text
    assert "pl.raw_tactic('have h2 := lem a b\\n  (by exact h)')" in s
    assert r.coverage() == (12, 13)
    lean = render_module([r.theorem]).source
    assert "  have h1 := Q.lem a b h\n  let c : ℝ := (a + b)\n  refine ⟨?_, ?_⟩\n" in lean
    assert "    · subst hab\n      simp_rw [sub_self]\n" in lean


def test_claims_with_arguments_and_proofs_rewritten_at_every_depth() -> None:
    from pyleanx.errors import TacticError
    from pyleanx.serialize import theorem_from_canonical

    c = pl.claim(pl.lean_prop("0 ≤ x + x"), name="hc", given="(x : ℝ)  (hx : 0 ≤ x)",
                 proof=pl.linarith())
    assert str(c) == "have hc (x : ℝ) (hx : 0 ≤ x) : (0 ≤ x + x) := by linarith"
    with pytest.raises(TacticError, match="needs proof"):
        pl.claim(pl.lean_prop("0 ≤ x"), name="h", given="(x : ℝ)")
    with pytest.raises(TacticError, match="Lean binders"):
        pl.claim(pl.lean_prop("0 ≤ x"), name="h", given="x : ℝ", proof=pl.linarith())
    a = pl.var("a", pl.Real)
    plain = pl.claim(pl.Le(a, a), name="h", proof=pl.rfl())
    given = pl.claim(pl.Le(a, a), name="h", given="(n : ℕ)", proof=pl.rfl())
    assert len(plain.canonical()) == 7 and given.canonical()[7] == "(n : ℕ)"   # old hashes kept
    thm = pl.Theorem("t", [a], conclusion=pl.Le(a, a), proof=pl.proof(given, pl.exact("h")))
    assert theorem_from_canonical(thm.canonical()).to_lean() == thm.to_lean()

    src = """
theorem main (a b : ℝ) (h : a ≤ b) : a - b ≤ 0 := by
  have hc (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ x + x := by
    have h2 := hx
    linarith
  have hd : 0 ≤ b - a := by
    have h3 : a ≤ b := by
      have h4 := h
      exact h4
    linarith
  have he : 0 ≤ b - a := sub_nonneg.mpr h
  linarith
"""
    idx = SourceIndex.from_text(src, "D")
    r = restructure(idx["main"], idx)
    assert "name='hc', given='(x : ℝ) (hx : 0 ≤ x)'," in r.script
    assert "pl.note('h4', pl.lean_term('h'))" in r.script           # two levels down
    assert "pl.raw_tactic" not in r.script and r.coverage() == (7, 7)
    assert [ln.split(" [")[0].strip() for ln in r.outline().splitlines()] == [
        "1.", "1.1.", "1.2.", "2.", "2.1.", "2.1.1.", "2.1.2.", "2.2.", "3.", "3.1.", "4."]
    assert "(line 9)" in r.outline().splitlines()[5]               # where the step is written
    lean = render_module([r.theorem]).source
    assert "  have hc (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x + x := by\n      have h2 := hx\n" in lean
    assert "      have h3 : a ≤ b := by\n          have h4 := h\n          exact h4\n" in lean


def test_what_lean_rejected_in_whole_module_checks() -> None:
    """Four defects found by having Lean check every rewrite of a built module."""
    src = """
namespace R
open Nat.Partrec (Code)
theorem base (f : ℕ → ℕ) : Computable f := sorry
theorem ite {α β} [Primcodable α] [Primcodable β] {p : α → Prop} {f g : α → β} {i}
    (hf : Computable f) (hi : i < 3) : Computable f := by
  apply And.left <;> exact hf
theorem proj : Computable fun n : ℕ => n := (base id).to₂.comp Computable.fst
theorem direct : Computable fun n : ℕ => n := base id
end R
"""
    idx = SourceIndex.from_text(src, "R")
    r = restructure(idx["R.ite"], idx)
    lean = render_module([r.theorem]).source
    # a binder with no type: a type variable when plainly one, else a hole Lean fills in
    assert "{α : Type*} [Primcodable α] {β : Type*} [Primcodable β]" in lean
    assert "{i : _}" in lean                       # and its braces: Lean infers it
    assert "{p : α → Prop} {f g : α → β}" in lean
    # `open A (x)` opens x only (opening all of A made `none` ambiguous)
    assert "'Nat.Partrec (Code)'" in r.script and "open Nat.Partrec (Code) in" in lean
    assert "namespace R\n" in lean and "\nend R\n" in lean
    # the combinator is not part of the term
    assert "  apply And.left <;> exact hf\n" in lean
    # what a lemma gives, projected and applied, is not the lemma applied
    proj = restructure(idx["R.proj"], idx).script
    assert "pl.exact(pl.lean_term('(base id).to₂.comp Computable.fst'))" in proj
    direct = restructure(idx["R.direct"], idx).script
    assert "pl.exact(pl.ref('R.base', imports=['R'])(pl.hyp('id')))" in direct
    with pytest.raises(ValueError, match="list the names"):
        pl.Theorem("t", [], conclusion=pl.TRUE, opens=["A ()"])


def test_notation_brings_its_module() -> None:
    from pyleanx.reading.imports import notation_modules

    assert notation_modules("def v : Fin 2 → ℕ := ![1, 2]") == {"Mathlib.Data.Fin.VecNotation"}
    assert "Mathlib.LinearAlgebra.Matrix.Notation" in notation_modules("!![1, 2; 3, 4]")
    assert notation_modules("-- ![1, 2] in a comment\ndef x := 1") == set()


def test_filter_upwards_rintro_and_casts() -> None:
    from pyleanx.errors import TacticError
    from pyleanx.serialize import theorem_from_canonical

    steps = [
        (pl.filter_upwards(pl.hyp("h1"), pl.hyp("h2"), names="x hx _"),
         "filter_upwards [h1, h2] with x hx _"),
        (pl.filter_upwards(names="x"), "filter_upwards [] with x"),
        (pl.rintro("x", "⟨a, b⟩", "rfl"), "rintro x ⟨a, b⟩ rfl"),
        (pl.rintro("⟨a | b, _⟩"), "rintro ⟨a | b, _⟩"),
        (pl.exact_mod_cast(pl.hyp("h")), "exact_mod_cast h"),
        (pl.field_simp(), "field_simp"),
    ]
    for tactic, lean in steps:
        assert str(tactic) == lean
    a = pl.var("a", pl.Real)
    thm = pl.Theorem("t", [a], conclusion=pl.Le(a, a),
                     proof=pl.proof(*(t for t, _ in steps), pl.rfl()))
    assert theorem_from_canonical(thm.canonical()).to_lean() == thm.to_lean()
    for bad in ("⟨a, (b : ℕ)⟩", "x y", "h.1"):
        with pytest.raises(TacticError):
            pl.rintro(bad)

    src = """
theorem main (f : ℕ → ℝ) (h : ∀ᶠ n in Filter.atTop, 0 ≤ f n) (k : ℕ) (hk : (k : ℝ) ≤ 2) :
    (∀ᶠ n in Filter.atTop, 0 ≤ f n + 0) ∧ ∀ p : ℕ × ℕ, p = p := by
  constructor
  · filter_upwards [h] with n hn
    field_simp
    exact_mod_cast hn
  · rintro ⟨a, b⟩
    rfl
"""
    idx = SourceIndex.from_text(src, "F")
    s = restructure(idx["main"], idx).script
    assert "pl.filter_upwards(pl.lean_term('h'), names=['n', 'hn'])" in s
    assert "pl.field_simp()" in s and "pl.exact_mod_cast(pl.lean_term('hn'))" in s
    assert "pl.rintro('⟨a, b⟩')" in s and "raw_tactic" not in s


def test_a_let_inside_a_statement() -> None:
    src = """
theorem main (g : ℝ → ℝ) : ∀ ν : ℝ, 0 < ν →
    let f := g ν
    f = g ν ∧ True := by
  intro ν hν
  exact ⟨rfl, trivial⟩
"""
    idx = SourceIndex.from_text(src, "L")
    d = idx["main"]
    # the `:=` of the `let` is part of the statement; the proof starts at the next one
    assert d.statement.splitlines()[1].strip() == "let f := g ν;"
    assert d.body.strip().startswith("by")
    r = restructure(d, idx)
    assert "pl.intro('ν', 'hν')" in r.script
    lean = render_module([r.theorem]).source
    assert "(∀ ν : ℝ, 0 < ν → let f := g ν; f = g ν ∧ True) := by" in lean
    # Lean text may hold a local definition closed by `;`, never a `:=` that ends the binder
    assert pl.lean_prop("∀ ν : ℝ, let f := g ν; P f").text
    for bad in ("True := by trivial", "let f := 1"):
        with pytest.raises(IdentifierError):
            pl.lean_prop(bad)


def test_names_in_a_namespace_opened_inside_another() -> None:
    from pyleanx.reading.imports import nested_opens

    index = {"names": {"Turing.PartrecToTM2.K'.main": ["Mathlib.Computability.X", "def"],
                       "Turing.Tape.mk": ["Mathlib.Computability.Tape", "def"]}}
    # `open Turing PartrecToTM2`: the second is found inside the first
    assert nested_opens(["Turing", "PartrecToTM2"], index) == [
        "Turing", "PartrecToTM2", "Turing.PartrecToTM2"]
    assert nested_opens(["Turing"], index) == ["Turing"]


def test_names_generated_by_to_additive() -> None:
    from pyleanx.reading.imports import multiplicative_names

    # declared nowhere in Mathlib's source: found through the lemma it was generated from
    got = multiplicative_names("MeasureTheory.integral_add_right_eq_self")
    assert "MeasureTheory.integral_mul_right_eq_self" in got
    assert "neg_add_cancel" not in multiplicative_names("neg_add_cancel")
    want = {"inv_mul_cancel", "inv_add_cancel", "neg_mul_cancel"}
    assert multiplicative_names("neg_add_cancel") == want
    assert multiplicative_names("foo_bar") == set()


def test_cli_prints_a_rewrite_and_a_statement_written_out(tmp_path, capsys) -> None:
    from pyleanx.cli import main

    (tmp_path / "W.lean").write_text(
        "namespace W\n"
        "def Small (x : ℝ) : Prop := |x| ≤ 1\n"
        "def Conclusion (a : ℝ) : Prop := ∃ c : ℝ, Small c ∧ a ≤ c\n"
        "theorem aux (a : ℝ) : Conclusion a := sorry\n"
        "theorem main (a : ℝ) : Conclusion a := by\n"
        "  have h := aux a\n"
        "  exact h\n"
        "end W\n", encoding="utf-8")
    code = main(["blueprint", str(tmp_path), "--root", str(tmp_path), "--target", "W.main",
                 "--restructure", "W.main", "--restate", "W.main"])
    out = capsys.readouterr().out
    assert code == 0
    assert "pl.note('h', pl.ref('W.aux', imports=['W'])(pl.hyp('a')))" in out
    assert "# 2 of 2 steps as PyLeanX constructs" in out
    assert "conclusion=pl.lean_prop('∃ c : ℝ, Small c ∧ a ≤ c')" in out      # written out
    assert "# def Small (x : ℝ) := |x| ≤ 1" in out                           # and what it uses


def test_more_of_what_lean_rejected_in_whole_module_checks() -> None:
    """Implicit variables, `apply … at h`, and claims proved by a term."""
    from pyleanx.errors import SortError, TacticError
    from pyleanx.serialize import theorem_from_canonical

    src = """
theorem sep {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (he : a i - 1 = 0) :
    a i = 1 := by
  have hd : HasFDerivAt id _ (a i) := hasFDerivAt_id (a i)
  apply sub_eq_iff_eq_add.mp at he
  exact he
"""
    idx = SourceIndex.from_text(src, "S")
    r = restructure(idx["sep"], idx)
    lean = render_module([r.theorem]).source
    # braces are kept: what `wlog … generalizing i j` or a later lemma gives depends on them
    assert "implicit=['n', 'i', 'j']" in r.script
    head = next(ln for ln in lean.splitlines() if ln.startswith("theorem"))
    assert head.startswith("theorem sep_rewritten {n : Nat} (a : ")
    assert "{i j : Fin n} (hij : i ≠ j)" in head
    # `at he` is not part of the term
    assert "  apply sub_eq_iff_eq_add.mp at he\n" in lean and "pl.apply(" not in r.script
    # a term proof stays a term: `by exact t` would read `HasFDerivAt id _ (a i)` first
    assert "proof=pl.exact(pl.lean_term('hasFDerivAt_id (a i)')), term=True)" in r.script
    assert "  have hd : (HasFDerivAt id _ (a i)) := (hasFDerivAt_id (a i))\n" in lean

    x, y = pl.var("x", pl.Real), pl.var("y", pl.Real)
    thm = pl.Theorem("t", [x, y], assumptions={"h": pl.Le(x, y)}, conclusion=pl.Le(x, y),
                     implicit=[x], proof=pl.proof(
                         pl.claim(pl.Le(x, y), name="k", proof=pl.exact("h"), term=True),
                         pl.exact("k")))
    assert "theorem t {x : Real} (y : Real) (h : x ≤ y)" in thm.to_lean()
    assert "  have k : x ≤ y := h\n" in thm.to_lean()
    assert theorem_from_canonical(thm.canonical()).to_lean() == thm.to_lean()
    with pytest.raises(SortError, match="not variables"):
        pl.Theorem("t", [x], conclusion=pl.Le(x, x), implicit=["z"])
    with pytest.raises(TacticError, match="needs proof=pl.exact"):
        pl.claim(pl.Le(x, y), name="k", proof=pl.linarith(), term=True)


def test_statements_are_read_where_the_source_reads_them() -> None:
    """In the declaration's namespace, with the file's local instances and the type
    parameters its text mentions (found by Lean-checking whole modules)."""
    from pyleanx.serialize import theorem_from_canonical

    src = """
namespace N
def Field (E : Type) : Type := ℝ → E
def coding : Primcodable ℚ := sorry
attribute [local instance] coding
theorem smooth {E : Type} (f : Field E) : f = f := rfl
theorem member {α : Type*} [Primcodable α] : PrimrecRel (fun l : List α => fun a => a ∈ l) :=
  sorry
end N
theorem outside (x : ℝ) : x = x := rfl
"""
    idx = SourceIndex.from_text(src, "N")
    r = restructure(idx["N.smooth"], idx)
    lean = render_module([r.theorem]).source
    # `Field` is N.Field inside the namespace; `open N` would leave it ambiguous with the
    # root's `Field`
    assert "namespace='N'" in r.script and "opens=[]" in r.script
    assert "namespace N\nattribute [local instance] coding in\ntheorem _root_.smooth_rewritten" \
        in lean
    assert "\nend N\n\n#print axioms smooth_rewritten" in lean
    assert "local_instances=['coding']" in r.script
    # a type parameter that only the statement's text mentions is still declared
    m = restructure(idx["N.member"], idx)
    assert "type_params=[α]" in m.script
    assert "theorem _root_.member_rewritten {α : Type*} [Primcodable α] :" in \
        render_module([m.theorem]).source
    assert theorem_from_canonical(m.theorem.canonical()).to_lean() == m.theorem.to_lean()
    # a theorem at the root is rendered as before
    out = render_module([restructure(idx["outside"], idx).theorem]).source
    assert "namespace" not in out and "theorem outside_rewritten (x : Real)" in out


def test_instances_are_found_in_the_source_tree(tmp_path) -> None:
    from pyleanx import libs as L
    from pyleanx.reading import imports as I

    root = tmp_path / "mathlib"
    files = {
        "Mathlib/Data/Pi/Interval.lean":
            "instance Pi.instLocallyFiniteOrder : LocallyFiniteOrder (∀ i, α i) := sorry\n",
        "Mathlib/Data/Int/Interval.lean": "instance : LocallyFiniteOrder ℤ := sorry\n",
        "Mathlib/Data/Holor.lean": "instance : Neg (Holor α ds) := sorry\n",
        "Mathlib/Algebra/Module/Submodule/Defs.lean":
            "instance addCommGroup : AddCommGroup p := sorry\n",
        "Mathlib/Order/Unrelated.lean": "theorem LocallyFiniteOrder.foo : True := trivial\n",
    }
    for rel, text in files.items():
        (root / rel).parent.mkdir(parents=True, exist_ok=True)
        (root / rel).write_text(text, encoding="utf-8")
    out = ("error: failed to synthesize instance of type class\n"
           "  LocallyFiniteOrder (Fin n → ℤ)\n\nHint: …")
    assert I.missing_instances(out) == [("LocallyFiniteOrder", "(Fin n → ℤ)")]
    # the files that declare an instance of the class and are about a type in the goal
    assert sorted(I.search_instances("LocallyFiniteOrder", "(Fin n → ℤ)", root)) == [
        "Mathlib.Data.Int.Interval", "Mathlib.Data.Pi.Interval"]
    # `Data`, `Algebra`, … say nothing about the type: no match through them
    assert I.search_instances("Neg", "Submodule ℝ (Data n a)", root) == []
    # `-x` in a submodule comes from its AddCommGroup
    assert "AddCommGroup" in I.STRONGER_CLASSES["Neg"]
    assert I.search_instances("AddCommGroup", "Submodule", root) == [
        "Mathlib.Algebra.Module.Submodule.Defs"]
    assert I.search_instances("Neg", "ℤ", tmp_path / "nowhere") == []
    # what a vendored library declares a name as
    lib = tmp_path / "lib"
    lib.mkdir()
    (lib / "J.lean").write_text(
        "def compatibleJets (n a : ℕ) : Submodule ℝ (Data n a) where\n  carrier := sorry\n",
        encoding="utf-8")
    assert L._declared_type("compatibleJets", lib) == "Submodule ℝ (Data n a)"
    assert L._declared_type("nothingHere", lib) == ""


def test_every_rewrite_of_the_built_modules_is_checked(tmp_path, monkeypatch) -> None:
    from pyleanx.reading import audit

    src = """
namespace V
theorem good (x : ℝ) : x = x := rfl
theorem bad (x : ℝ) : x = x := rfl
private theorem hidden (x : ℝ) : x = x := rfl
end V
"""
    idx = SourceIndex.from_text(src, "V")

    class Result:
        def __init__(self, ok: bool) -> None:
            self.verified, self.axioms, self.diagnostics = ok, ("propext",), []
            self.status = type("S", (), {"value": "verified" if ok else "rejected"})()

    calls = []

    def fake(rewrites, project=None, **kw):         # stands for Lean
        calls.append([r.decl.short for r in rewrites])
        return [Result(r.decl.short != "bad") for r in rewrites]

    monkeypatch.setattr(audit, "verify_rewrites", fake)
    log = tmp_path / "rows.jsonl"
    rows = audit.verify_modules(idx, modules=["V"], log=log, progress=None)
    assert calls == [["good", "bad"]]               # the private theorem is not sent
    got = audit.summary(rows)
    assert (got["theorems"], got["verified"], got["skipped_private"]) == (2, 1, 1)
    assert got["rejected"] == ["V.bad"] and got["axioms"] == ["propext"]
    # a second run resumes from the log: the module is not checked again
    again = audit.verify_modules(idx, modules=["V"], log=log, progress=None)
    assert len(calls) == 1 and audit.summary(again) == got


def test_rewrites_always_assemble() -> None:
    """Causes found when every rewrite is built as a theorem, not only written as text."""
    src = """
namespace A
open Real Set

 theorem indented (x : ℝ) : x = x := rfl
theorem second (x : ℝ) : x = x := indented x
section
variable (f : ℕ → ℕ) (n : ℕ)
theorem shadow (f : ℝ → ℝ) (h : ∀ x, f x = 0) : f 1 = 0 + n - n := by
  have h2 := h 1
  simpa using h2
end
theorem aux (y : ℝ) (hy : 0 ≤ y) : y = y := rfl
theorem bracket (x : ℝ) : x ^ 2 = x ^ 2 := by
  have h := aux (x ^ 2) (by positivity)
  exact h
end A
"""
    idx = SourceIndex.from_text(src, "A")
    # a declaration indented after `open` is still a declaration (its words are not opened)
    assert "A.indented" in idx.decls and idx["A.second"].opens == ("Real", "Set")
    for name in ("A.indented", "A.second", "A.shadow", "A.bracket"):
        r = restructure(idx[name], idx)
        assert not r.notes, (name, r.notes)        # the structured form itself builds
        assert r.theorem.to_lean()
    # `open Real` is not the keyword check's business
    assert "open Real Set in" in restructure(idx["A.second"], idx).theorem.to_lean()
    # the theorem's own `f` hides the section's
    lean = restructure(idx["A.shadow"], idx).theorem.to_lean()
    assert "(n : Nat) (f : Real → Real)" in lean and "ℕ → ℕ" not in lean
    # `(by positivity)` keeps its brackets as an argument of a cited lemma
    assert ("pl.note('h', pl.ref('A.aux', imports=['A'])(pl.lean_term('x ^ 2'), "
            "pl.lean_term('(by positivity)')))") in restructure(idx["A.bracket"], idx).script
    with pytest.raises(IdentifierError):
        pl.Theorem("t", [], conclusion=pl.TRUE, opens=["theorem"])


def test_a_rewrite_that_cannot_be_structured_is_still_returned(monkeypatch) -> None:
    src = """
theorem t (a b : ℝ) (h : a ≤ b) : a - b ≤ 0 := by
  have h1 : a ≤ b := h
  linarith
"""
    idx = SourceIndex.from_text(src, "T")
    real = pl.Theorem.to_lean
    calls = []

    def fails_twice(self, *args, **kw):     # the structured forms do not build
        calls.append(self.name)
        if len(calls) <= 2:
            raise pl.errors.ScopeError("variable 'a' declared twice")
        return real(self, *args, **kw)

    monkeypatch.setattr(pl.Theorem, "to_lean", fails_twice)
    r = restructure(idx["t"], idx)
    # first the statements inside the proof as Lean text, then the proof as one block
    assert any("kept as one Lean block" in n for n in r.notes)
    assert "pl.conclude(proof=pl.raw_tactic('have h1 : a ≤ b := h\\nlinarith'))" in r.script
    assert "  have h1 : a ≤ b := h\n  linarith\n" in real(r.theorem)


def test_arguments_keep_the_order_of_the_source() -> None:
    """A variable whose type mentions a hypothesis, an instance a later variable needs, and
    `induction` generalizing in context order: all need the source's order of arguments."""
    from pyleanx.errors import SortError
    from pyleanx.serialize import theorem_from_canonical

    src = """
namespace O
section
variable {b : ℕ} [NeZero b] (hb : 0 < b)
theorem dep (c : Fin b) (k : ℕ) (hk : k ≤ b) (w : Fin k → Fin b) : hb = hb := rfl
end
theorem usual (x y : ℝ) (h : x ≤ y) : x ≤ y := h
end O
"""
    idx = SourceIndex.from_text(src, "O")
    r = restructure(idx["O.dep"], idx)
    assert "order=['b', '[NeZero b]', 'hb', 'c', 'k', 'hk', 'w']" in r.script
    head = next(ln for ln in r.theorem.to_lean().splitlines() if ln.startswith("theorem"))
    # the instance before the variable that needs it; `hk` between `k` and `w`
    assert ("{b : Nat} [NeZero b] (hb : 0 < b) (c : Fin b) (k : Nat) (hk : k ≤ b) "
            "(w : Fin k → Fin b) :") in head
    assert theorem_from_canonical(r.theorem.canonical()).to_lean() == r.theorem.to_lean()
    # the usual order is not written out
    assert "order=" not in restructure(idx["O.usual"], idx).script

    x, y = pl.var("x", pl.Real), pl.var("y", pl.Real)
    thm = pl.Theorem("t", [x, y], assumptions={"h": pl.Le(0, x)}, conclusion=pl.Le(0, x),
                     order=["x", "h", "y"], proof=pl.exact("h"))
    assert "theorem t (x : Real) (h : 0 ≤ x) (y : Real) :" in thm.to_lean()
    with pytest.raises(SortError, match="not arguments"):
        pl.Theorem("t", [x], conclusion=pl.Le(0, x), order=["z"])


def test_statements_and_lists_read_whole() -> None:
    src = """
theorem matched (o : Option ℕ) (h : o = none) :
    match o with
    | none => True
    | some n => n = n := by
  subst h
  trivial
theorem let_value (g : ℕ → ℝ → ℝ) (v : ℝ) :
    let U : ℕ → ℝ := fun n =>
      g n v
    U 0 = g 0 v ∧ True := by
  intro U
  exact ⟨rfl, trivial⟩
theorem listed (p : ℝ) (f : ℝ → ℝ) (h : ∀ x, f (x - p) = f x) : f (0 - p) = f 0 := by
  simp_rw [show ∀ x : ℝ, f (x - p) = f x by intro x; exact h x]
"""
    idx = SourceIndex.from_text(src, "W")
    # the alternatives of a `match` in the statement are the statement, not the proof
    m = idx["matched"]
    assert m.statement.split()[:3] == ["match", "o", "with"] and "| some n => n = n" in m.statement
    assert m.body.strip().startswith("by") and "subst h" in m.body
    assert "pl.subst('h')" in restructure(m, idx).script
    # a `let` whose value goes on over the next line ends after that line
    lv = idx["let_value"]
    assert "fun n =>\n      g n v;" in lv.statement
    lean = restructure(lv, idx).theorem.to_lean()
    assert "let U : ℕ → ℝ := fun n => g n v; U 0 = g 0 v ∧ True" in lean
    # an item with a comma of its own is not cut in two
    r = restructure(idx["listed"], idx)
    want = "simp_rw [show ∀ x : ℝ, f (x - p) = f x by intro x; exact h x]"
    assert want in r.theorem.to_lean()


def test_include_and_omit_decide_the_section_arguments() -> None:
    src = """
namespace I
section
variable {b : ℕ} [NeZero b] [DecidableEq ℕ] (hb : 0 < b) (hc : 1 < b)
include hb in
theorem uses_hb (x : Fin b) : x = x := by
  have h := hb
  rfl
omit [DecidableEq ℕ] in
theorem plain (x : Fin b) : x = x := rfl
include hc
theorem after (x : Fin b) : x = x := rfl
end
end I
"""
    idx = SourceIndex.from_text(src, "I")
    assert idx["I.uses_hb"].included == ("hb",) and idx["I.plain"].included == ()
    # `include hb in`: an argument of the next theorem only, though its statement has no hb
    lean = restructure(idx["I.uses_hb"], idx).theorem.to_lean()
    assert "(hb : 0 < b) (x : Fin b) :" in lean and "hc" not in lean
    assert "hb" not in restructure(idx["I.plain"], idx).theorem.to_lean()
    # `omit [DecidableEq ℕ] in`: that instance is not an argument
    assert idx["I.plain"].omitted == ("DecidableEq ℕ",)
    # `include hc` holds to the end of the section
    assert "(hc : 1 < b)" in restructure(idx["I.after"], idx).theorem.to_lean()


def test_grind_and_simp_all() -> None:
    from pyleanx.serialize import theorem_from_canonical

    assert str(pl.grind()) == "grind"
    assert str(pl.grind("Nat.dvd_trans", pl.hyp("h"))) == "grind [Nat.dvd_trans, h]"
    assert str(pl.simp_all("IsPrime")) == "simp_all [IsPrime]"
    a = pl.var("a", pl.Real)
    thm = pl.Theorem("t", [a], conclusion=pl.Le(a, a),
                     proof=pl.proof(pl.simp_all("h"), pl.grind("le_refl")))
    assert theorem_from_canonical(thm.canonical()).to_lean() == thm.to_lean()
    src = """
theorem t (n k : ℕ) (h : k ∣ n) (hn : n ∣ 6) : k ∣ 6 := by
  simp_all [Nat.dvd_refl]
  grind [Nat.dvd_trans]
"""
    idx = SourceIndex.from_text(src, "G")
    s = restructure(idx["t"], idx).script
    assert "pl.simp_all(pl.lean_term('Nat.dvd_refl'))" in s
    assert "pl.grind(pl.lean_term('Nat.dvd_trans'))" in s and "raw_tactic" not in s


def test_theorem_proved_by_fields_after_where() -> None:
    src = """
structure P (n : Nat) : Prop where
  a : 0 ≤ n
  b : n = n

theorem t (n : Nat) : P n where
  a := Nat.zero_le n
  b := by
    rfl
"""
    idx = SourceIndex.from_text(src, "G")
    assert idx["t"].fields and not idx["P"].is_theorem
    r = restructure(idx["t"], idx)
    assert any("where" in n for n in r.notes)
    lean = r.theorem.to_lean()
    assert "exact {" in lean and "a := Nat.zero_le n" in lean and "rfl }" in lean


def test_partial_function_arrow_is_one_type() -> None:
    src = """
theorem t {α β : Type*} {f : α →. β} (h : Partrec f) : Partrec f := by
  exact h
"""
    idx = SourceIndex.from_text(src, "G")
    lean = restructure(idx["t"], idx).theorem.to_lean()
    assert "f : α →. β" in lean


def test_name_starting_with_fun_and_sign_after_binder() -> None:
    # a definition whose name starts with "fun" is a name, not a `fun` binder
    assert str(pl.norm_num(pl.lean_term("fundamentalCell"))) == "norm_num [fundamentalCell]"
    assert "(fun x => x)" in str(pl.exact(pl.lean_term("fun x => x")))
    # the body of a sum may start with a sign
    src = """
theorem t (w : Fin 3 → ℝ) : (0 : ℝ) = 0 := by
  have he : -(w 0) = ∑ i : Fin 3, ∑ j : Fin 3, -(w i * w j) := by
    simp
  rfl
"""
    idx = SourceIndex.from_text(src, "G")
    lean = restructure(idx["t"], idx).theorem.to_lean()
    assert "Fin 3,)" not in lean
    assert "∑ i : Fin 3, ∑ j : Fin 3, -(w i * w j)" in " ".join(lean.split())
