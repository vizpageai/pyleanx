# Case study: relativistic Vlasov–Maxwell

**Source:** OpenAI's formalization of global classical solvability for the one-species
relativistic Vlasov–Maxwell system,
[`openai/math/lean/OAI/Analysis/VlasovMaxwell`](https://github.com/openai/math/tree/main/lean/OAI/Analysis/VlasovMaxwell)
(Apache-2.0, commit `4eaee87`). It is pinned to the same Lean (`v4.34.1`) and Mathlib
(`d13f23b723b8`) as PyLeanX, and its challenge file accepts exactly PyLeanX's default axioms
(`propext`, `Quot.sound`, `Classical.choice`).

| | OAI development |
|---|---|
| Size | 207 Lean files, ~90,000 lines, 3,422 lemmas |
| Main theorem | `OAI.RVM.global_classical_solution`: every admissible datum has a classical solution, smooth on finite horizons, unique among classical solutions |
| Model | structures `Datum`, `Solution`; unknowns are functions `f : ℝ × (ℝ³ × ℝ³) → ℝ`, `E, B : ℝ × ℝ³ → ℝ³`; `fderiv`, `derivWithin`, `∫`, `Lp`, `ContDiff`, compact support |

## What was ported

[`examples/vlasov_maxwell_kinematics.py`](https://github.com/vizpageai/pyleanx/blob/main/examples/vlasov_maxwell_kinematics.py)
restates the elementary layer in PyLeanX. A vector is three real symbols; `dot`, `cross`,
`norm` and `q(v) = √(1 + ‖v‖²)` are plain Python functions that build expressions:

```text
def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])

lagrange = pl.Theorem("vm_cross_dot_square", [*a, *b],
    conclusion=dot(cross(a, b), cross(a, b)) == dot(a, a)*dot(b, b) - dot(a, b)**2,
    proof=pl.ring())
```

| PyLeanX theorem | OAI lemma | Proof in PyLeanX |
|---|---|---|
| `vm_dot_cross_self_left`: a·(a×b) = 0 | `dot_cross_self_left` | `ring` |
| `vm_dot_cross_cycle`: a·(b×c) = b·(c×a) | `dot_cross_cycle` | `ring` |
| `vm_cross_antisymm`: a×b = −(b×a) | `cross_antisymm` | `constructor` + `ring` per component |
| `vm_cross_dot_square`: Lagrange identity | `cross_dot_square` | `ring` |
| `vm_norm_cross_le`: ‖a×b‖ ≤ ‖a‖‖b‖ | `norm_cross_le` | `rw [← Real.sqrt_mul …]`, `Real.sqrt_le_sqrt` of the squared bound |
| `vm_poynting_norm_le_energy`: ‖E×B‖ ≤ (‖E‖²+‖B‖²)/2 | `poynting_norm_le_energy` | `nlinarith`, citing the previous theorem |
| `vm_one_le_q`: 1 ≤ q(v) | `one_le_q` | `Real.one_le_sqrt.mpr` |
| `vm_q_sq`: q(v)² = 1 + ‖v‖² | `q_sq` | `Real.sq_sqrt` |
| `vm_speed_sq_lt_one`: ‖v‖²/q(v)² < 1 (speed below c) | `norm_velocity_lt_one` (squared) | `rw`, `div_lt_one`, `linarith` |

plus three helpers (‖a‖² ≥ 0, 1 ≤ 1 + ‖v‖², the squared cross bound).

**Result** (2026-11-09, real Lean, one batch run, 41 s): **12/12 verified**, axioms
`propext, Classical.choice, Quot.sound` only.

What the run showed along the way:

- The exact Mathlib statements of `Real.sqrt_mul`, `Real.sqrt_le_sqrt`, `Real.one_le_sqrt`,
  `div_lt_one` … were looked up with `pyleanx infoview` before writing the proofs.
- A first attempt proved ‖a‖² ≥ 0 with `positivity`, which cannot see through `a0 * a0`.
  Lean rejected it, **and the two theorems citing it were rejected too** (their audit showed
  `sorryAx`): a broken lemma cannot make its dependents look verified. Switching to
  `nlinarith [sq_nonneg a0, …]` fixed all three.

!!! warning "Restatements, not the OAI lemmas"
    Lean certifies the coordinate statements above. It does **not** certify that they are
    equivalent to OAI's statements about `EuclideanSpace ℝ (Fin 3)` (they are, mathematically,
    since OAI defines `dot` and `cross` by coordinates, but no Lean proof links them here).

## What PyLeanX cannot express yet

A faithful rewrite of the model and the main theorem needs features PyLeanX does not have:

| Needed | Used in OAI for | PyLeanX today |
|---|---|---|
| Vector sorts `EuclideanSpace ℝ (Fin n)` with norm, inner product, components | `Vec`, `Phase` | coordinates by hand; only `geometry.Point` (ℝ², `=`/`≠`, `dist`, `angle`) |
| Function-valued variables and `fun` | `f`, `E`, `B`, `fun y => F y i` | variables are scalars, points or propositions |
| User definitions and structures (`def`, `structure`) | `q`, `curl`, `Datum`, `Admissible`, `Classical` | Python functions can build *expressions*, but nothing becomes a named Lean definition |
| Calculus and measure theory: `fderiv`, `derivWithin`, `∫`, `∑ i : Fin 3`, `iteratedFDeriv`, `Lp`, `=ᵐ` | the equations, `rho`, `current`, energy | `sqrt`, `exp`, `log`, `sin`, `cos`, `π` only |
| Sets and predicates: `Icc`, `tsupport`, `IsCompact`, `ContDiffOn`, `HasCompactSupport`, `MemLp` | regularity and support conditions | none |
| Depending on an external Lean library | importing `OAI.…` | `pyleanx add` vendors and builds a library's modules (`--narrow-imports` for files that `import Mathlib`); see below |

## The realistic path for developments like this

Rewriting 90,000 lines of Lean in Python would not add trust (Lean already checked them) and
would lose the proof engineering. The useful integration is the other direction:

1. **Depend on the library**: let a PyLeanX project `require` an external Lake package
   (here OAI) and build or fetch it.
2. **Browse it**: `pl.infoview("OAI.RVM.global_classical_solution")` and the theorem bank
   index its declarations with the statements Lean reports.
3. **Build on it**: state consequences and special cases in PyLeanX, citing OAI lemmas with
   `pl.ref`, checked with the same audit (here: the axiom allowlist already matches).
4. **Grow the IR** where users need it most: vector sorts, function variables with
   `fun`, and named definitions are the first three.

These are recorded on the [roadmap](../roadmap.md).

## Reading the proofs (2026-11-21)

With [`pyleanx.reading`](../tutorials/reading.md), PyLeanX reads OAI's own proofs back as
mathematics. Seven files of the development at revision `4eaee87`, chosen because they depend
on no other OAI file (`Retarded/VolterraMajorant`, `Regularity/LogSingularBound`,
`Regularity/TameDerivative`, `Geometry/DensitySecondMoment`, `Maxwell/Variational`,
`Population/DyadicCut`, `Regularity/SmoothIntegral`), were read with
`pl.read_lean(path, imports="minimal")`: every file starts with `import Mathlib`, which does
not load on the 16 GB test laptop, so each was elaborated with only the Mathlib modules it
uses (25–61 modules, found in the Mathlib index; 94–148 s per file). The proofs are OAI's,
unchanged.

| measure | result |
|---|---|
| theorems read | 71 |
| exact (Lean accepted the proof, axioms `propext`, `Classical.choice`, `Quot.sound`) | 70 (the other: a namespace the minimal imports missed, since fixed) |
| steps classified by their effect on the goals | 842 of 855 (the rest are `simpa … using` shown as Lean text) |
| automation steps (`linarith`, `nlinarith`, `positivity`, `simp`) explained by a certificate or `simp?` that Lean replayed on the step | 51 of 72 |
| proofs rewritable as PyLeanX written-proof scripts | 55 of 71 |

An excerpt of `exists_tame_volterra_majorant` read back (`p.prose()`):

```text
  3. We have hell : 0 ≤ ell:   [line 16]
    3.1. By `dsimp`, it remains to show 0 ≤ 2 · C · (F + 2) + 1.
    3.2. This holds by positivity (`positivity`); the certificate, found by PyLeanX
         (inequality) and replayed by Lean on this step:
         `linear_combination 4 * hC + 2 * (mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hF))`.
  …
    10.3. We have hsecond : (F + 2) · (1 + H u) ≤ 2 · (F + 2) · H u, by nonlinear arithmetic
          (`nlinarith`); the certificate … replayed by Lean on this step:
          `linear_combination 2 * h1 + (mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr h1))`.
  …
  16. This holds by linear arithmetic (`linarith`); the certificate …: `linear_combination hi`.
∎  (Lean checked this proof: axioms propext, Classical.choice, Quot.sound)
```

**Connection to the paper.** The paper's LaTeX is in the same repository. Split into its
160 statements and labelled equations, it suggests for this lemma, first, equation
`cont:tame` of "Classical uniqueness and local Sobolev solutions": the Gronwall step that
bounds `Y_k(t) ≤ Y_k(0) + C∫…`, which the Lean lemma supplies as an explicit continuous,
monotone majorant. (A suggestion by shared vocabulary, labelled as such: nothing checks that
a passage and a Lean theorem state the same thing.)

Not done in this run (stopped for low memory): a fresh read of the other six files with the
later improvements of the term reader, and the check of the 55 rewrites inside their source
files (`pyleanx.reading.rewrite.check_in_context`).

## The whole development explained (2026-11-21)

[`examples/vlasov_maxwell_paper.py`](https://github.com/vizpageai/pyleanx/blob/main/examples/vlasov_maxwell_paper.py)
explains the development as a whole and connects it to the paper and to PyLeanX
([tutorial](../tutorials/blueprint.md)). Nothing of OpenAI's proof is re-implemented.

**1. A blueprint from the source** (`pyleanx.reading.Blueprint`; no Lean run, 8 s). The
207 files hold 3,436 theorems; `global_classical_solution` needs 1,974 of them (169 files,
46,716 lines, chains of citations up to 37 deep). The outline is the dominator tree of
citations: each part is what only that lemma needs.

| part | share of the development | paper |
|---|---|---|
| `Admissible.uniform_physical_population_increment` ⇐ `population_increment` ⇐ … ⇐ `force_bulk_retarded_uniform` | 54% | `prop:increment` (signed momentum increments) |
| ↳ `force_bulk_receiver_residual_uniform` (↳ `representative_pure_occupation` 23%, `selected_force_residual_uniform` 8%) | 33% | occupation, selection |
| ↳ `direct_remaining_source_unrestricted_uniform`, `magnetic_small_uniform`, `direct_lorentz_uniform` | 4%, 3%, 2% | direct bounds |
| `global_classical_of_uniform_physical_increment` ⇐ … ⇐ `bounded_momentum_arbitrarily_long_prefix` | 45% | `prop:continuation` (local theory and continuation) |
| ↳ `bounded_momentum_uniform_restart` (↳ field gradient bounds 13%) | 21% | continuation |
| ↳ Picard iteration, Lorentz flow, local existence | 2–3% each | continuation |

The two halves are the paper's two propositions, which is how the paper proves
Theorem 1.1. Every statement is put in words (the main theorem: *For every d : Datum
with `Admissible d`: there is s : Solution such that `Classical d s`,
`SmoothOnFiniteHorizons s` and for every s' with `Classical d s'`,
`SameNonnegativeTime s s'`*), the definitions its statement uses are spelled out
(`Admissible`, `Classical`, `Equations`, …), and the 1,974 proofs read as 15,926 steps
(claims, rewrites, case splits, citations, automation; 584 steps, 3.7%, stay Lean text).
The most-cited foundations are the kinematics: `dot_eq_inner` (needed by 831 theorems),
`q_pos` (738), `q_sq`, `norm_lt_q`, `norm_velocity_lt_one`. The paper's 24 statements and
21 proofs are matched to lemmas (suggestions, with scores, unless we linked them), e.g.
`sel:exponents` "Receiver coefficient on selected bins" ↔
`receiverCoefficient_on_selected_bins`. One finding: `momentum_bounded_of_increment`,
whose statement is the paper's dyadic argument, is not used by the final proof (the route
goes through `compact_uniform_population_bounded_of_increment`); 1,462 theorems of the
files are not needed for the main theorem.

**2. The paper's statements as PyLeanX theorems that cite OpenAI's proofs**
(`pyleanx.reading.restate`). Each is written from the Lean declaration and proved by
`exact OAI.RVM.<lemma> <arguments>`; Lean checks the citation and that the statement is
OpenAI's (`same_statement`, by `rfl`):

| paper | PyLeanX theorem | cites |
|---|---|---|
| `thm:global` | `paper_global_classical_solution` | `global_classical_solution` (206 modules: not built here) |
| `prop:increment` | `paper_signed_increments` | `Admissible.population_increment` (not built here) |
| proof of `thm:global` | `paper_no_blowup_at_doubling_times` | `no_bounded_doubling_times` |
| | `paper_doubling_interval_bound`, `paper_doubling_log_bound`, `paper_harmonic_gaps` | `doubling_interval_lower_bound`, `doubling_log_bound`, `no_bounded_harmonic_gaps` |
| | `paper_q_one_lipschitz` | `q_lipschitz` |
| `cont:tame` | `paper_tame_volterra_majorant` | `exists_tame_volterra_majorant` |

The six theorems in vendored modules are checked against OpenAI's compiled library:
`pyleanx add … --narrow-imports` vendored 11 of the 207 modules (the closure of
`Model`, `IncrementBootstrap`, `ExtendedField`, `VolterraMajorant`) and compiled each with
only the Mathlib modules it uses, 27–92 s per module (OpenAI's files `import Mathlib`,
which does not load on the 16 GB test laptop). **Result: all six citations verified (one Lean run, 27 s) and all six statements confirmed identical to OpenAI's by `rfl` (`same_statement`, 23–28 s each).** Imports a file needs but does not name were found by the build and added
automatically: instances (`MeasureSpace` on `EuclideanSpace`, `HasContDiffBump`), and lemmas reached by dot notation (`he.div` with
`he : HasDerivAt …`, i.e. `HasDerivAt.div`).

**3. The key elementary steps, proved in PyLeanX** (Mathlib only, **verified by Lean**):

* `vm_closure_improvement` (§ Closing the signed-increment bootstrap,
  `eq:closure-improvement`): with `B(I) = M·P·√I + A·I·S`, the bulk bound plus the two
  restored edges is at most `B(I)/4` once `M ≥ 8C`, `A ≥ 16CM` and `A ≥ 256C²` (η = 1/256,
  as in OpenAI's `closure_coefficient_bound`). Eight claims, each closed by a certificate
  the certifiers found: `16C ≤ √A` *by contradiction* (the negated goal squared plus
  `256C² ≤ A` and `√A² = A`), `C·√A ≤ A/16` (`√A·(√A − 16C) ≥ 0`), then the two parts
  of the bound multiplied out. Lean: verified (31 s).
* `vm_increment_dichotomy` (the proof of `thm:global`): if `X ≤ a·√Δ + b·Δ` then
  `X/2 ≤ a·√Δ` or `X/2 ≤ b·Δ`; a case split whose branches are certified disjuncts
  (`Or.inr (by linear_combination h + not_le.mp h2)`). Lean: verified (24 s).

Both proofs read back as text (`thm.prose()`):

```text
Theorem (vm_closure_improvement). For all C, M, A, P, S, I ∈ ℝ: if 0 ≤ C, …, 8C ≤ M,
16 CM ≤ A, 256C² ≤ A, then C(P √I + (M + √A) IS) + 2(MP · (√I)/16 + A · I/256S) ≤ (MP √I + AI S)/4.
Proof.
  1. 16C ≤ √A.  (256·C² ≤ A, so 16·C ≤ √A)
  2. C √A ≤ A/16.  (by step 1, 0 ≤ A (hA))
  3. C + M/8 ≤ M/4.  (8C ≤ M (hCM))
  4. C(M + √A) + A/128 ≤ A/4.  (16 CM ≤ A (hCA), by step 2, 0 ≤ A (hA))
  …
```

## The proofs rewritten in PyLeanX, and the proof graph (2026-11-21)

The notebook
[`examples/vlasov_maxwell_explorer.ipynb`](https://github.com/vizpageai/pyleanx/blob/main/examples/vlasov_maxwell_explorer.ipynb)
treats the development as an unfamiliar repository ([tutorial](../tutorials/blueprint.md#proofs-rewritten-in-pyleanx)).

**Survey.** `pyleanx blueprint … --roots`: 207 files, 4,053 declarations, 78,079 lines;
no `sorry`/`admit`, no axioms declared; the largest root is `global_classical_solution`
(1,974 theorems); the next ones (`bounded_momentum_particle_gradient_bound`, 770, …) are
results the main proof does not use.

**Proofs rewritten in PyLeanX** (`pyleanx.reading.restructure`). Each proof's top-level
steps become PyLeanX constructs (`pl.obtain`, `pl.claim`, `pl.apply`, `pl.exact`, `pl.intro`,
`pl.branches`) citing OpenAI's lemmas by full name; each step's own proof stays Lean text.
The main theorem's proof becomes
`pl.exact(pl.ref('OAI.RVM.global_classical_of_uniform_physical_increment')(pl.hyp('hd'), …))`,
which states in one line that the proof is the two halves. 3,404 of the 3,436 theorems are
rewritten. The other 32 have statements PyLeanX cannot write yet: structure-update syntax
`{s with E := …}`, or instance arguments on terms (`μ.IsAddHaarMeasure`). **Lean verified
all 154 rewrites of the theorems in the 11 vendored modules** (one Lean process, about a
minute), and `same_statement` confirmed by `rfl` that the rewritten statements of the six
key lemmas are OpenAI's.

Getting there fixed real bugs in reading Lean statements, each found by Lean rejecting a
rewrite:
- `2*A*(b-a)*P` was rendered `2 * A * b-a * P`;
- `2 * t-s` was read as `2 * (t-s)`;
- `E →L[ℝ] E` was split as a function type;
- `=ᶠ[𝓝 x]` was read as `=`;
- a statement starting with `|x|` was taken for a match arm.

Three context features also had to be tracked: section `variable`s, `open scoped` as
distinct from `open` (a plain `open NNReal` changes which `summable_nat_add_iff` a proof
gets), and continuation lines after a `·` bullet.

**The proof graph** (`bp.to_html`). One self-contained page (12 MB with every proof,
rewrite and source; 5 MB with `detail=300`). It has:
- the dominator outline;
- a map of the development to scale;
- each theorem's neighbourhood (users ← theorem → uses);
- for each theorem: its statement in words and in Lean, the dominator chain from the main
  theorem, its definitions, its paper link, its proof in words, its PyLeanX rewrite and its
  source.
