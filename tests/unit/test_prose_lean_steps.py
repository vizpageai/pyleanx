"""``thm.prose`` for a proof whose steps are Lean tactics (a proof rewritten from Lean)."""

from __future__ import annotations

import pyleanx as pl
from pyleanx.prose import latex_text
from pyleanx.reading.sketch import tactic_steps


def _rewritten() -> pl.Theorem:
    nu = pl.var("ν", pl.Real)
    u = pl.var("U", pl.Type("Velocity"))
    return pl.Theorem(
        "residual_rewritten", [nu, u],
        assumptions={"hU": pl.lean_prop("ContDiff ℝ ∞ (Function.uncurry U)"),
                     "h0": pl.lean_prop("∀ x, U 0 x = 0")},
        conclusion=pl.lean_prop("NavierStokes ν (residual ν U) U (fun _ _ => 0)"),
        proof=pl.proof(
            pl.refine(pl.lean_term("⟨smooth U hU, h0, fun t ht x => ?_⟩")),
            pl.claim(pl.Eq(pl.lean_term("(grad (fun _ _ => 0) t x)"), 0), name="hp",
                     proof=pl.proof(pl.ext("i"), pl.simp(pl.lean_term("grad")))),
            pl.rw(pl.lean_term("hp"), pl.lean_term("residual")),
            pl.conclude(proof=pl.ring())))


def test_lean_text_is_shown_as_written() -> None:
    # juxtaposition is application in Lean: `U 0 x` must not become `U 0x`
    text = latex_text(pl.lean_prop("∀ x, U 0 x = b ^ n_1").to_latex())
    assert text == "∀ x, U 0 x = b ^ n_1"
    assert latex_text(r"\mathrm{List\ \mathbb{N}}") == "List ℕ"


def test_prose_of_lean_steps_in_words_with_named_hypotheses() -> None:
    text = str(_rewritten().prose())
    assert "    hU: ContDiff ℝ ∞ (Function.uncurry U)" in text
    assert "    h0: ∀ x, U 0 x = 0" in text
    assert "Then NavierStokes ν (residual ν U) U (fun _ _ => 0)." in text
    assert "1. Provide `⟨smooth U hU, h0, fun t ht x => ?_⟩`; 1 part (?_) remains" in text
    assert "2. (grad (fun _ _ => 0) t x) = 0." in text
    assert "2.1. It suffices to prove the equality at each argument or component (i)." in text
    assert "3. Rewrite with `[hp, residual]`.  (hp is step 2)" in text
    assert "[Lean]" not in text


def test_prose_markdown_of_lean_steps() -> None:
    md = _rewritten().prose().to_markdown()
    assert "- `hU`: `ContDiff ℝ ∞ (Function.uncurry U)`" in md
    assert "Then `NavierStokes ν (residual ν U) U (fun _ _ => 0)`." in md
    # a sub-step starts its own line: the line before it ends with a hard break
    assert "*Proof.*  \n   2.1. It suffices" in md
    assert "(?\\_) remains" in md       # no stray emphasis outside code


def test_written_proofs_keep_their_statement_sentence() -> None:
    x = pl.var("x", pl.Real)
    thm = pl.Theorem("sq", [x], assumptions={"h": x > 0}, conclusion=x * x > 0,
                     proof=pl.proof(pl.conclude(pl.hyp("h"))))
    assert str(thm.prose()).startswith("Theorem (sq). For all x ∈ ℝ: if ")


def test_tactic_steps_reads_the_alternatives_of_cases() -> None:
    steps = tactic_steps("cases k with\n| zero => exact foo\n| succ n =>\n  change a = _\n"
                         "  rw [bar]\n  rfl")
    assert [s.words for s in steps] == ["By cases on `k`.", "Case zero:", "Case succ n:"]
    assert [c.words for c in steps[1].children] == ["This follows from `foo`."]
    assert steps[2].children[0].words.startswith("Restate the goal as `a = _`")
    assert steps[2].children[1].words == "Rewrite with `[bar]`."
    assert len(steps[2].children) == 3


def test_hidden_cast_does_not_swallow_an_earlier_parenthesis():
    rho = pl.var("ρ", pl.Fn(pl.Nat, pl.Real))
    j = pl.symbol("j", pl.Nat)
    stated = pl.Eq(rho(0), pl.cast(j, pl.Real) / 10)
    thm = pl.Theorem("cast_after_call", [rho, j], assumptions={"h": stated},
                     conclusion=stated, proof=pl.exact("h"))
    assert r"\rho\left(0\right) = \frac{j}{10}" in thm.prose()._repr_markdown_()


def test_field_simp_brings_its_import_and_negative_exponents_are_parenthesized():
    from pyleanx.realvar import rpow

    q, h = pl.symbols("q h", pl.Real)
    thm = pl.Theorem("neg_exponent", [q, h], assumptions={"hq": q > 0},
                     conclusion=pl.Eq(rpow(q, -h) * rpow(q, h), 1),
                     proof=pl.field_simp())
    lean = thm.to_lean()
    assert "import Mathlib.Tactic.FieldSimp" in lean
    assert "q ^ (-h)" in lean
