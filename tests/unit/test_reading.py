"""Reading Lean proofs (no Lean): goals, step kinds, prose, graph, terms, rewrite.

The fixtures in tests/fixtures/reading are explanations recorded from real Lean runs
(pyleanx.explain): a Mathlib proof (term mode with a rewrite chain), a PyLeanX proof with
haves, rewrites, case splits, a witness and automation, and a generated geometry proof.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import pyleanx as pl
from pyleanx.reading import parse_goal, read_steps
from pyleanx.reading.notation import math
from pyleanx.reading.proof import from_json
from pyleanx.reading.session import declarations

FIX = Path(__file__).resolve().parents[1] / "fixtures" / "reading"


def _proof(name: str):
    return from_json(json.loads((FIX / f"{name}.json").read_text(encoding="utf-8")))


# --- goals and notation ---------------------------------------------------------------

def test_goal_display_is_parsed():
    g = parse_goal("case inl\nu N z h : ℕ\nhh : h < u\nell : ℝ := 2 * C * (F + 2) + 1\n"
                   "hlong : a +\n    b = c\n⊢ ↑h / ↑u =\n  Int.fract (-↑N / ↑u)")
    assert g.case == "inl"
    assert g.hyps[0].names == ("u", "N", "z", "h") and g.hyps[0].type == "ℕ"
    assert g.hyp("ell").value == "2 * C * (F + 2) + 1" and g.hyp("ell").type == "ℝ"
    assert g.hyp("hlong").type == "a + b = c"
    assert g.target == "↑h / ↑u = Int.fract (-↑N / ↑u)"
    assert g.types()["hh"] == "h < u"


def test_reading_notation():
    assert math("Complex.sin x ^ 2 + Complex.cos x ^ 2 = 1") == "sin² x + cos² x = 1"
    assert math("Real.sqrt (1 + ‖v‖ ^ 2) ≤ ↑n * Real.exp t") == "√(1 + ‖v‖²) ≤ n · exp t"
    assert math("x ∈ Ioc 0 t ∧ y ∈ Icc (0:ℝ) T") == "x ∈ (0, t] ∧ y ∈ [0, T]"
    assert math("H u ^ 2") == "(H u)²"
    assert math("fun t => t + 1") == "t ↦ t + 1"


# --- steps ----------------------------------------------------------------------------

def test_steps_are_classified_by_their_effect():
    p = _proof("residue_div_eq_fract_neg")
    kinds = [(s.kind, s.tactic) for s in p.steps if s.parent is None]
    assert kinds == [("have", "have"), ("have", "have"), ("have", "have"),
                     ("reduce", "apply"), ("rewrite", "rw"), ("split", "constructor"),
                     ("close", "positivity"), ("split", "constructor"), ("rewrite", "rw"),
                     ("close", "exact"), ("witness", "use"), ("rewrite", "rw"),
                     ("close", "linarith")]
    rules = [s for s in p.steps if s.kind == "rule"]
    assert rules and all(p.steps[s.parent].tactic == "rw" for s in rules)
    linarith = p.steps[-1]
    assert linarith.cites == ("heqR",)          # facts named in the text, not variables
    assert p.steps[0].introduced[0].names == ("hu0",)


def test_prose_says_what_each_step_does():
    text = _proof("residue_div_eq_fract_neg").prose()
    assert "Let u, N, z, h : ℕ." in text and "Assume hh : h < u; heq : u · z = N + h." in text
    assert "1. We have hu0 : u > 0, by integer arithmetic (`omega`).   [line 21]" in text
    assert "By `Eq.symm`, it suffices to show fract (-N / u) = h / u." in text
    assert "Case left: this holds by positivity" in text
    assert "Case right.right: take -(z : Int); it remains to show" in text
    assert "This holds by linear arithmetic (`linarith`) using heqR." in text
    assert text.rstrip().endswith("axioms propext, Classical.choice, Quot.sound)")
    outline = _proof("residue_div_eq_fract_neg").prose(level="outline")
    assert outline.count("\n  ") >= 13


def test_term_mode_proofs_state_the_theorem_and_the_term():
    p = _proof("sin_sq_add_cos_sq")
    assert not p.tactic_proof and p.proof_term.startswith("Eq.trans (by rw")
    text = p.prose(level="full")
    assert "∀ (x : ℂ), sin² x + cos² x = 1." in text
    assert "1.1. rewrite with `cosh_mul_I`: sin² x + cos² x = cos² x - sinh (x · I)²" in text
    assert "both sides now agree (rfl)" in text


def test_the_alternative_that_worked_is_named():
    text = _proof("side_splitter_similar").prose(level="outline")
    assert ("by applying `PyLeanX.Geometry.corresponding_angles`, its side goals by "
            "`assumption`") in text
    assert "Assume hABC : ¬Collinear ℝ {A, B, C}; hD : Wbtw ℝ A D B" in text


def test_a_lean_proof_has_a_derivation_graph():
    d = _proof("residue_div_eq_fract_neg").derivation()
    assert isinstance(d, pl.Derivation)
    assert d["hu"].cites == ("hu0",) and "Nat.cast_pos" in d["hu"].facts
    assert d.depends_on("hu") == ("hu0",)
    assert "heqR" in d.introduced and str(d).startswith("Derivation of residue_div_eq_fract_neg")


def test_markdown_page_and_json():
    p = _proof("residue_div_eq_fract_neg")
    md = p.to_markdown()
    assert md.startswith("# `residue_div_eq_fract_neg`") and "| 29 |" in md
    rec = p.to_json()
    assert rec["steps"][0]["sentence"].startswith("We have hu0")


def test_steps_from_raw_records():
    steps = read_steps([{"text": "intro x hx", "line": 3, "column": 2, "depth": 0,
                         "goals_before": ["⊢ ∀ (x : ℝ), 0 < x → 0 < x ^ 2"],
                         "goals_after": ["x : ℝ\nhx : 0 < x\n⊢ 0 < x ^ 2"]},
                        {"text": "positivity", "line": 4, "column": 2, "depth": 0,
                         "goals_before": ["x : ℝ\nhx : 0 < x\n⊢ 0 < x ^ 2"],
                         "goals_after": []}])
    assert [s.kind for s in steps] == ["assume", "close"]
    assert [h.names for h in steps[0].introduced] == [("x",), ("hx",)]


# --- terms ----------------------------------------------------------------------------

def test_lean_statements_as_pyleanx_expressions():
    from pyleanx.reading.terms import statements, to_expr
    from pyleanx.render.lean import render_expr

    g = parse_goal("u N : ℕ\nheqR : ↑u * ↑z = ↑N\nhu : ↑u > 0\nz : ℝ\nC : ℝ := 2\n"
                   "⊢ ‖∫ r in Ioc 0 t, g r‖ ≤ N * Real.log (t / u)")
    target, hyps = statements(g)
    assert render_expr(target) == "‖∫ r in Ioc 0 t, g r‖ ≤ (↑N : ℝ) * (Real.log (t / u))"
    names = [n for n, _ in hyps]
    assert names[:2] == ["heqR", "hu"] and "C" not in names
    assert any(n.startswith("(Nat.cast_nonneg (α := ℝ) ") for n in names)
    assert render_expr(to_expr("x / y + y / x ≥ 2", parse_goal("x y : ℝ\n⊢ True"))) == \
        "x / y + y / x ≥ 2"


def test_lean_terms_are_validated():
    with pytest.raises(pl.IdentifierError):
        pl.lean_prop("x = 1\n#eval 1")
    with pytest.raises(pl.IdentifierError):
        pl.lean_term("(x + 1", pl.Real)
    t = pl.lean_term("Real.log (t / θ)", pl.Real)
    x = pl.symbols("x", pl.Real)[0]
    from pyleanx.render.lean import render_expr

    assert render_expr(x <= t) == "x ≤ (Real.log (t / θ))"     # parenthesised: safe anywhere
    assert render_expr(pl.lean_prop("Continuous H")) == "(Continuous H)"


# --- rewrite --------------------------------------------------------------------------

def test_rewrite_keeps_the_proof_and_states_the_same_theorem():
    from pyleanx.reading.rewrite import rewrite
    from pyleanx.render.lean import render_module

    p = _proof("residue_div_eq_fract_neg")
    rw = rewrite(p)
    assert "pl.claim(pl.Gt(u, 0)," in rw.script and "name='hu0'" in rw.script
    src = render_module([rw.theorem]).source
    assert "theorem residue_div_eq_fract_neg (u N z h : Nat) (hh : h < u)" in src
    assert "have hu0 : u > 0 := by omega" in src
    assert "  linarith [heqR]" in src
    natural = rewrite(p, mode="natural")
    assert "raw_tactic" not in natural.script and "because=['heqR', 'hh', 'hu']" in natural.script
    with pytest.raises(ValueError, match="only tactic proofs"):
        rewrite(_proof("sin_sq_add_cos_sq"))


# --- sources --------------------------------------------------------------------------

def test_declarations_with_namespaces():
    text = ("import Mathlib\n\nnamespace OAI\n\nnoncomputable section\nnamespace RVM\n\n"
            "lemma a (x : ℝ) : x = x := by\n  rfl\n\n@[simp] theorem b : True := trivial\n\n"
            "end RVM\nend\nend OAI\n\ntheorem c : 1 = 1 := rfl\n")
    ds = declarations(text)
    assert [(d.name, d.first, d.last) for d in ds] == [
        ("OAI.RVM.a", 8, 9), ("OAI.RVM.b", 11, 11), ("c", 17, 17)]


def test_minimal_imports_from_the_index(monkeypatch):
    from pyleanx.reading import imports as I

    index = {"names": {"Real.exp": ["Mathlib.Analysis.SpecialFunctions.Exp", "def"],
                       "MeasureTheory.setIntegral_mono_on": ["Mathlib.MeasureTheory.X", "theorem"],
                       "Continuous.mul": ["Mathlib.Topology.Algebra.Monoid", "theorem"]}}
    monkeypatch.setattr("pyleanx.mathlib_index.load_index", lambda *a, **k: index)
    text = ("import Mathlib\nopen MeasureTheory\nlemma t : True := by\n"
            "  have := setIntegral_mono_on\n  exact Real.exp 0 |>.foo\n  positivity\n")
    mods = I.minimal_imports(text)
    assert "Mathlib.MeasureTheory.X" in mods and "Mathlib.Analysis.SpecialFunctions.Exp" in mods
    assert "Mathlib.Tactic.Positivity" in mods and "Mathlib" not in mods
    out = I.with_imports(text, ["A", "B"])
    assert out.splitlines()[:2] == ["import A", "import B"] and out.endswith("positivity")
    assert I.unknown_names([{"severity": "error", "data": "unknown identifier 'foo_bar'"}]) \
        == {"foo_bar"}


def test_imports_for_errors_that_name_no_unknown_identifier():
    from pyleanx.reading import imports as I

    index = {"names": {
        "Real.contDiff_exp": ["Mathlib.Analysis.SpecialFunctions.ExpDeriv", "theorem"],
        "Real.continuous_exp": ["Mathlib.Analysis.SpecialFunctions.Exp", "theorem"],
        "Real.contDiff_sin": ["Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv", "theorem"],
        "ContDiffAt.isSymmSndFDerivAt": ["Mathlib.Analysis.Calculus.FDeriv.Symmetric", "theorem"],
    }}
    # fun_prop: the lemma named for the function and the property carries the attribute
    out = ("error: `fun_prop` was unable to prove `ContDiff ℝ ∞ fun θ => Real.exp θ`\n"
           "  No theorems found for `Real.exp` in order to prove `ContDiff ℝ ∞ fun θ0 => "
           "Real.exp θ0`")
    assert I.fun_prop_modules(out, index) == {"Mathlib.Analysis.SpecialFunctions.ExpDeriv"}
    # a class printed with dot notation on its argument
    out = "error: failed to synthesize instance of type class\n  volume.IsNegInvariant\n"
    assert "Mathlib.MeasureTheory.Measure.Haar.Unique" in I.instance_modules(out)
    assert I.instance_modules("failed to synthesize\n  BorelSpace ℝ") == {
        "Mathlib.MeasureTheory.Constructions.BorelSpace.Basic"}
    # a field of a term that is not a hypothesis: found by the field's name
    out = ("error: Invalid field `isSymmSndFDerivAt`: The environment does not contain "
           "`Function.isSymmSndFDerivAt`")
    assert I.field_modules(out, "theorem t : True := trivial", index) == {
        "Mathlib.Analysis.Calculus.FDeriv.Symmetric"}


def test_cli_read_is_registered():
    from pyleanx.cli import build_parser

    args = build_parser().parse_args(["read", "F.lean", "--theorem", "t", "--level", "outline"])
    assert args.func.__name__ == "cmd_read" and args.level == "outline"


# --- paper connections ----------------------------------------------------------------

def test_paper_blocks_and_suggested_connections(tmp_path):
    from pyleanx.reading.paper import Paper

    (tmp_path / "sections").mkdir()
    (tmp_path / "main.tex").write_text(
        r"""\begin{document}
\input{sections/one}
\end{document}
""", encoding="utf-8")
    (tmp_path / "sections" / "one.tex").write_text(r"""\section{Energy}
\begin{lemma}[Gronwall bound]\label{l:gr}
A tame Volterra majorant exists. % a comment
\end{lemma}

We record the estimate
\begin{equation}\label{eq:tame}
Y\le C\int Y
\end{equation}
which is tame.

\section{Other}
\begin{lemma}\label{l:o}
Unrelated cutoff statement about angles.
\end{lemma}
""", encoding="utf-8")
    paper = Paper.from_tex(tmp_path / "main.tex")
    assert {(b.kind, b.label) for b in paper.blocks} == {
        ("lemma", "l:gr"), ("equation", "eq:tame"), ("lemma", "l:o")}
    found = paper.connect("exists_tame_volterra_majorant")
    assert found[0].block.label == "l:gr" and "volterra" in found[0].shared
    assert found[0].block.where == "Energy: lemma (l:gr)"
    assert all(c.block.label != "l:o" for c in found)


def test_almost_everywhere_and_qualified_intervals_in_words() -> None:
    from pyleanx.reading.notation import math
    from pyleanx.reading.sketch import prop_words

    assert math("t ∈ Set.Icc 0 T") == "t ∈ [0, T]"
    assert math("t ∈ Set.Ico (k : ℝ) (k + 1)") == "t ∈ [(k : ℝ), (k + 1))"
    words = prop_words("∀ᵐ x ∂(volume : Measure Space), g x = v x - U x")
    assert words.startswith("for almost every x (volume : Measure Space), ")
    assert "ᵐ" not in words and "∂" not in words
    assert prop_words("∀ᵐ x, f x = 0").startswith("for almost every x, ")
