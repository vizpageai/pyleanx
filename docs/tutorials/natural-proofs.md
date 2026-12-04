# Fast feedback and natural steps

This page is about writing a proof the way it is written on paper, and finding out quickly
whether Lean accepts it. Everything below works with the written-proof style of
[Writing proofs like a mathematician](written-proofs.md).

## Check in seconds: `thm.check()`

`thm.verify()` starts a fresh Lean process every time. On a laptop that means loading
Mathlib (minutes) and re-checking every shipped fact and cited theorem. While you are
writing, use

```py
res = thm.check()            # or pl.check_all([thm1, thm2, ...])
print(thm.prose(res))
```

`check` keeps one Lean process running. The imports are loaded once; the shipped facts and
the theorems your proof cites are checked once and remembered; after that only your theorem
is re-checked. The first call costs as much as `verify`; later calls take seconds (the
Pythagoras example: about 12 minutes the first time, 20 seconds after that).

The check is the same as `verify`'s: the same Lean source, the same attribution of errors to
steps, the same `#print axioms` audit and axiom policy. The difference is bookkeeping:
`check` results say `backend="repl"` and are not archived. Run `verify()` once at the end
to record the result with its fingerprint.

Working in an editor rather than a notebook? Run

```bash
pyleanx check my_proof.py --watch
```

and save the file: each save re-runs the script, tries every step on random numbers
(below), and checks the theorems with the Lean process kept from the previous save. The
proofs are printed as numbered steps with Lean's verdict. Stop with Ctrl-C.

## Search once: `thm.pin()`

A step without an explicit proof is checked by a search: Lean tries the step's
alternatives (certificates, the cited facts in several shapes, automation) one after the
other, at every check, until one works. Once a proof is accepted, that search has an
answer, and there is no reason to repeat it:

```py
report = thm.pin(fast=True)      # one Lean run; fast=True uses the process kept by check()
print(report)
res = thm.check()                # re-checks the steps with what was found: no search
```

```text
am_gm_two: 5 searched steps pinned; 20 failing alternatives no longer tried
  step 1: have step1 : (Real.sqrt a - Real.sqrt b) ^ 2 ≥ 0
      by positivity   (alternative 7 of 20)
  step 2: have step2 : Real.sqrt a ^ 2 = a
      by ((with_reducible apply Real.sq_sqrt); all_goals (first | pyleanx_close_adb6535000ea))   (alternative 5 of 42)
  …
  step 5: first
      by linarith   (alternative 3 of 21)
```

In the pinning run every alternative reports itself when it succeeds. The alternatives
Lean used are recorded on the theorem (`thm.pins`), and from then on the theorem is
rendered, checked and fingerprinted with those alternatives only. Measured on the nine
written proofs of `examples/readable_*.py` (51 searched steps):

| | all alternatives | pinned |
|---|---|---|
| generated Lean | 398 KB | 48 KB |
| re-check in the kept process (`pl.check_all`) | 11.5 s | 2.4 s |
| check in a fresh process (`pl.verify_all`, imports in the file cache) | 18.7 s | 15.6 s |

The fresh process spends most of its time loading the imports, which pinning does not
change. `pl.pin([thm1, thm2, …])` pins several theorems in one run.

What a pin is and is not:

* The pinning run is not the verification: `thm.verify()` checks the pinned proof, with
  the axiom audit, as for any theorem. Pins are part of the theorem's canonical form.
* A pin cannot make Lean accept anything else. A step is recognised by its alternatives
  (they depend on what the step cites), so a pin does not apply to a step that cites
  something else. A pin that does not close its step makes Lean reject the proof;
  `thm.unpin()` returns to the full search, and `thm.prove(...)` drops the pins.
* A step with an explicit proof (`proof=pl.ring()`) is not searched and has nothing to pin.

### Pins that outlive the session

`pyleanx check my_proof.py --watch` does this by itself: what each search found is kept in
the Lean project (`.pyleanx/pins/`), so after a save only the steps you changed search,
and the next session starts with the answers of the last one. From the command line:

```bash
pyleanx pin my_proof.py            # search once and store what was found (--fast: kept process)
pyleanx check my_proof.py --pins   # verify, each step with what was found
pyleanx pin my_proof.py --clear    # forget
```

In Python the same round is `pl.pins.check_and_pin(theorems, store=path)`, and
`pl.pins.save_pins` / `pl.pins.load_pins` read and write the file. A stored pin that does
not fit any more costs one more Lean run for that theorem (it is checked again without
pins), never the proof.

## Catch a wrong step before Lean: `thm.sanity_check()`

```python
import pyleanx as pl

x, y = pl.symbols("x y", pl.Real)
wrong = pl.Theorem(
    "abs_sum", [x, y], assumptions={"hx": x > 0, "hy": y > 0},
    conclusion=abs(x + y) <= abs(x) + abs(y),
    proof=pl.proof(
        pl.claim(abs(x + y) <= abs(x), because="hy"),   # a slip: should be |x| + |y|
        pl.conclude()))
report = wrong.sanity_check()
print(report)
assert not report.ok
```

```text
Step 1 looks false: with x = 0.8338, y = 0.04687 (all hypotheses hold),
“|x + y| ≤ |x|” fails: the left side is 0.8807, the right side 0.8338.
```

The statement and each step are tried on random numbers (and random points of the plane)
that satisfy the hypotheses. A step that fails on such a sample cannot be proved as written.
It is instantaneous, needs no Lean, and proves nothing: when no counterexample is found it
says so, and when the hypotheses cannot be sampled (an exact right angle, a function, a
set) it says that nothing was checked.

Points the hypotheses determine are constructed the way one draws the figure: a point
strictly between A and B is placed on the segment, a hypothesis `M = midpoint(A, B)`
(any `variable = expression`) is computed, and for |AB| = |AC| the point C is placed on the
circle about A through B (an isosceles triangle); for ∠ACB = 90° the point B is placed on
the perpendicular to CA at C. A point on a line parallel to another goes on that parallel,
and a parallelogram's fourth vertex where its two parallels meet; an equilateral triangle's
apex goes where two circles meet, and for vertical angles the second line is drawn through
the common point. Parallel and perpendicular
lines and "P lies on line AB" are evaluated too. From the command line,
`pyleanx sanity script.py` checks every theorem of a script (exit status 1 if a step looks
false), and `pyleanx facts AA similarity` searches the citable facts.

## Failures in the words of the proof

When Lean rejects a proof, `thm.prose(res)` explains why under the verdict (also available
as `pl.explain_failure(thm, res)`):

```text
  ✘ Lean did not accept this proof (rejected).
    • Step 1, “xy ≥ 0” (by x > 0 (hx)): Lean could not justify it. Still to show: False.
      Hint: the step is not a linear consequence of the cited facts; cite the fact that
      supplies the missing product or inequality, or split the step in two.
```

A numeric counterexample, when there is one, comes first. A step with no reason that fails
gets suggestions: "Facts that might justify it: geo.similar_AA (AA similarity); …".

Some slips are caught before Lean runs at all. Citing a hypothesis that does not exist is
refused when the theorem is built:

```python
try:
    pl.Theorem("typo", [x], assumptions={"hx": x > 0}, conclusion=x >= 0,
               proof=pl.proof(pl.claim(x >= 0, because="hz"), pl.conclude()))
except pl.TacticError as err:
    print(err)
```

```text
typo: a step cites 'hz', but no hypothesis or step of the proof is called 'hz'. Did you
mean hx? (Names available: hx.)
```

## Cite facts by name; find them by what they say

A proof cites each fact by its precise name, the way code names a function:

```py
pl.claim(geo.similar((B, A, C), (C, A, D)), because=[geo.similar_AA, "hABC", "hA"])
pl.claim(AB == AD + DB, because=[geo.segment_addition, "hD"])
pl.claim(ang(A, B, C) + ang(B, C, A) + ang(C, A, B) == pi(),
         because=geo.angle_add_angle_add_angle_eq_pi)
```

The printed proof shows each fact in words ("AA similarity", "the angles of a triangle add
up to 180°"), so the reader sees the textbook reason and the code stays unambiguous.

Some facts come as a family under one name, as in a textbook: "by CPCTC" means whichever
corresponding part is needed. `geo.cpctc` is that family (its six parts);
`because=[geo.cpctc, "hcong"]` cites all of them, Lean uses the one that fits, and the
printed proof names the family once.

To *find* a fact, search by what it says: `pl.search_facts("similar triangles proportional
sides")` lists the best matches with their names, `pyleanx facts AA similarity` does the
same from the shell, and the [list of citable facts](../facts.md) shows every name with its
label. (`because=` also accepts a fact's description or exact label, for exploring in a
notebook; an unclear description is refused with the candidates. Proofs that are kept
should cite names.)

## "Similarly"

```py
pl.claim(AC ** 2 == AD * AB, because=[leg_rule, "hABC", "hC", "hD", "hAD"], name="h1"),
pl.similarly("h1", exchange=(A, B), name="h2"),          # 3. |BC|² = |BD|·|BA| (similarly)
```

`similarly` repeats an earlier step with variables exchanged (`exchange=(A, B)`, or a list of
pairs) or replaced (`replace=(x, -x)`, or a list of pairs): its statement, its reasons and its own proof. A cited
hypothesis is replaced by the one that states the exchanged fact (`hAD` becomes `hBD`). Lean
checks the new step in full; nothing is assumed by symmetry.

## What you do not have to write

A textbook leaves some things implicit, and so can you. When a cited fact needs one of
these as a side condition, PyLeanX supplies it (and Lean checks it):

* the vertices of a triangle are distinct;
* ∠ABC and ∠CBA are the same angle, |AB| and |BA| the same length;
* "D lies strictly between A and B" is the same as "between B and A";
* triangle ABC is triangle BAC;
* a fact may be stated the other way round (A ≠ C for C ≠ A, a = b for b = a);
* a lemma may be applied to two cited facts in either order.

## How natural are the proofs?

`python benchmarks/naturalness.py` measures the written proofs in `examples/`: steps per
proof and the share of *bookkeeping* steps (distinctness, positivity, notation, measure-theory
side conditions). With `--lean` it also checks every proof. The latest numbers are in the
[benchmark](../benchmark.md).
