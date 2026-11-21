# Reading a Lean proof

A Lean proof is a script of tactics: `have`, `rw`, `constructor`, `linarith`. Lean shows the
goal before and after each one in its editor, but the script on the page does not say
what each step *does* mathematically, and an automation step such as `nlinarith` does not
say *why* it worked. PyLeanX reads a Lean proof back as mathematics:

* every step in words, from what Lean reported for it (the goals before and after it, the
  lemmas it used), with its source line;
* the proof's derivation graph (which fact each step rests on);
* for automation steps, a certificate found in Python and **replayed by Lean on that
  step**;
* a rewrite of the proof as a PyLeanX written proof, which Lean checks again.

Nothing here proves anything new or paraphrases beyond what a step does: each sentence
comes from Lean's record of one step, and a reading is marked exact only when Lean
accepted the source and its axioms pass the policy.

## A proof in words

```python
import pyleanx as pl

source = """
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

theorem sum_sq_bound (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : x * x ≤ y * y := by
  have hy : 0 ≤ y := le_trans hx hxy
  have h1 : x * x ≤ x * y := by nlinarith
  have h2 : x * y ≤ y * y := by nlinarith
  linarith
"""
p = pl.read_lean(source, "sum_sq_bound")
print(p.prose())
assert p.exact                                    # Lean accepted it; standard axioms only
assert [s.kind for s in p.top] == ["have", "have", "have", "close"]
```

```text
Theorem sum_sq_bound.
  Let x, y : ℝ.
  Assume hx : 0 ≤ x; hxy : x ≤ y.
  Then x · x ≤ y · y.
Proof.
  1. We have hy : 0 ≤ y from hx, hxy, as `le_trans hx hxy`.   [line 7]
  2. We have h1 : x · x ≤ x · y, by nonlinear arithmetic (`nlinarith`); the certificate,
     found by PyLeanX (inequality) and replayed by Lean on this step: `linear_combination …`
  …
```

`p.prose(level="outline")` shows only the top-level steps; `level="full"` also every rule
of every `rw`; `lean=True` adds each step's Lean text. In Jupyter, `p` displays as a page.

## What each step does

Steps are classified by their *effect* on the goals, which Lean reports:

| kind | effect | typical tactics |
|---|---|---|
| assume | new variables or hypotheses from the goal | `intro`, `rintro` |
| have | a new fact | `have`, `specialize` |
| obtain | a fact taken apart | `obtain`, `rcases`, `choose` |
| define | a local definition | `let`, `set` |
| rewrite | the goal replaced by an equivalent one | `rw`, `simp`, `norm_num` |
| reduce | the goal reduced by a lemma | `apply`, `refine`, `gcongr` |
| split | several goals | `constructor`, `cases`, `induction` |
| witness | a witness for ∃ | `use`, `refine ⟨w, ?_⟩` |
| contradiction | the goal becomes False | `by_contra`, `exfalso` |
| close | the goal is proved | automation, `exact`, `rfl` |

For `first | a | b | c`, Lean's record contains every alternative it tried; the reading
names the one that closed the goal ("by applying `L`, its side goals by `assumption`").

```python
assert p.steps[0].kind == "have" and p.steps[0].introduced[0].names == ("hy",)
print(p.steps[1].before)          # the goal Lean showed before the step
```

## Why automation worked

When `linarith`, `nlinarith`, `positivity` or `polyrith` closes a goal, the reading reads
that goal into PyLeanX, asks the [certifiers](certifiers.md) for a certificate (a
nonnegative combination of the hypotheses and squares), and runs it in Lean **on that
step's proof state**. Only a certificate Lean accepts is shown. For `simp`, Lean's own
`simp?` is run on the step's state and lists the lemmas the simplification used. This
needs `pip install 'pyleanx[certify]'`; without it the steps keep their plain description.

```python
print(p.explanations)              # step index -> explanation, when one was found
```

## The derivation graph

A Lean proof gives the same [derivation graph](../api.md) as a PyLeanX written proof:

```python
d = p.derivation()
print(d)                                   # the table of steps, what each cites and uses
assert "hy" in d.introduced
```

## A page, and the facts used

`p.to_markdown()` gives a page with the proof in words, a table of every step with its Lean
text, and the library facts the proof used with their statements; where a fact is in a
PyLeanX catalog it is also given by its PyLeanX name and its statement in words.

## Rewriting a Lean proof as a PyLeanX proof

```python
from pyleanx.reading.rewrite import rewrite

rw = rewrite(p)                 # faithful: each claim keeps the tactics that proved it
print(rw.script)                # a Python script: pl.claim(..., because=[...], name="h1")
print(rw.theorem.prose())       # the written proof, read back
```

`rewrite(p, mode="natural")` leaves the claims to PyLeanX's gap filler instead, from their
reasons: closer to a textbook, but not every step is guaranteed to close. Either way the
rewrite is a new theorem, so check it: `rw.verify()` runs Lean on it, and
`rw.theorem.same_statement_as(...)` asks Lean whether it states the same proposition as
the original declaration.

## Where it sits in the paper

When the proof formalises a paper, `Paper.from_tex("main.tex")` splits the paper's LaTeX
into its statements and labelled equations, and `p.connections(paper)` lists the passages
that share the most informative words with the proof (its name above all). These are
suggestions for the reader, with the shared words shown; nothing checks that a passage and
a Lean theorem say the same thing.

## Library proofs and big files

* `pl.read_proof("Real.add_pow_le_pow_mul_pow_of_sq_le_sq")` reads a Mathlib proof through
  [`pl.explain`](../api.md), which shows that the source read is the proof Lean compiled.
* `pl.read_lean("File.lean")` reads every theorem of a file (a dict by full name).
* A file that starts with `import Mathlib` loads all of Mathlib, which can take more memory
  than a laptop has. `pl.read_lean(path, imports="minimal")` imports only the modules the
  file needs, found in the Mathlib index (`evidence["imports"]` records the replacement;
  the proofs are unchanged).

From the command line:

```text
pyleanx read Paper.lean --theorem key_lemma --level outline
pyleanx read Paper.lean --markdown > key_lemmas.md
pyleanx read Paper.lean --rewrite natural
pyleanx read Paper.lean --paper paper/main.tex     # suggested passages of the paper
pyleanx explain Real.sin_sq_add_cos_sq --prose detail
```
