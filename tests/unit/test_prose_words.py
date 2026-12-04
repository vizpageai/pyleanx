"""Lean text printed in the reader's words (``pl.lean_prop(text, words=…)``), and
``pl.choose(…, proof=…)``: a written proof whose statements are Lean text."""

from __future__ import annotations

import pyleanx as pl
from pyleanx.serialize import theorem_from_canonical


def _worded() -> pl.Theorem:
    eta = pl.var("η", pl.Rat)
    return pl.Theorem(
        "boxes_readable", [],
        assumptions={"ha": pl.lean_prop("Pairwise fun i j => Disjoint (box i) (box j)",
                                        words="the boxes are pairwise disjoint")},
        conclusion=pl.lean_prop(
            "∃ U : Field, AdmissibleField U",
            words="there is a smooth, compactly supported, divergence-free velocity field that "
                  "carries each box onto its target"),
        proof=pl.proof(
            pl.choose([eta], such_that=pl.lean_prop("0 < η ∧ Padded η",
                                                    words="0 < η and the padded boxes are disjoint"),
                      names="hη hp", note="finitely many disjoint closed boxes (exists_padding)",
                      proof=pl.exact(pl.lean_term("exists_padding ha"))),
            pl.claim(pl.lean_prop("AdmissibleField (routed η)", words="The routed field is admissible"),
                     name="hU", note="routed_admissible",
                     proof=pl.exact(pl.lean_term("routed_admissible hη hp"))),
            pl.take(pl.lean_term("routed η", words="U")),
            pl.conclude(note="step 2", proof=pl.exact(pl.lean_term("hU")))))


def test_words_are_display_only() -> None:
    p = pl.lean_prop("Continuous H", words="H is continuous")
    assert p.to_lean() == pl.lean_prop("Continuous H").to_lean()
    assert p.to_latex() == r"\text{H is continuous}"
    assert pl.lean_prop("Continuous H").to_latex().startswith(r"\texttt")


def test_written_proof_reads_in_words() -> None:
    thm = _worded()
    lean = thm.to_lean()
    # Lean reads the text, never the words
    assert "pairwise disjoint" not in lean and "Pairwise fun i j" in lean
    text = str(thm.prose())
    assert "Assume\n    • the boxes are pairwise disjoint" in text
    assert "1. Choose η such that 0 < η and the padded boxes are disjoint." in text
    assert "2. The routed field is admissible.  (routed_admissible)" in text
    assert "3. Take U." in text
    # a goal stated in a long sentence is not repeated at the end
    assert "This proves the claim (step 2)." in text
    md = thm.prose().to_markdown()
    assert "- the boxes are pairwise disjoint" in md and "`ha`" not in md


def test_choose_takes_an_explicit_proof() -> None:
    lean = _worded().to_lean()
    assert "obtain ⟨η, hη, hp⟩ : ∃ (η : Rat), (0 < η ∧ Padded η) := by exact (exists_padding ha)" in lean
    assert "first" not in lean  # no gap-filling alternatives were generated


def test_words_and_choose_proof_survive_serialization() -> None:
    thm = _worded()
    again = theorem_from_canonical(thm.canonical())
    assert again.to_lean() == thm.to_lean()
    assert str(again.prose()) == str(thm.prose())


def test_let_with_words() -> None:
    d = pl.var("d", pl.Type("Collar"))
    thm = pl.Theorem(
        "collar", [], conclusion=pl.lean_prop("True"),
        proof=pl.proof(pl.let(d, pl.lean_term("(⟨δ, hδ⟩ : Collar)", words="the collar of width δ")),
                       pl.conclude(proof=pl.exact(pl.lean_term("trivial")))))
    assert "1. Let d = the collar of width δ." in str(thm.prose())
    assert "Let $d$ = the collar of width δ." in thm.prose().to_markdown()
