# Case study: forced Navier–Stokes computation

**Source:** OpenAI's formalization of universal computation in forced Navier–Stokes flows
(result 376 of [`openai/math`](https://github.com/openai/math), `lean/docs/376.md`,
Apache-2.0, commit `4eaee87`). The development constructs smooth forces for
three-dimensional incompressible Navier–Stokes flows, starting from rest at any positive
computable viscosity, that make the fluid compute: a fixed particle enters a fixed open
set, or the velocity field passes a fixed test, exactly when a prescribed Turing machine
halts.

This is the large-repository test of [explaining a Lean development](../tutorials/blueprint.md).
It differs from the [Vlasov–Maxwell case study](vlasov-maxwell.md) in two ways that
needed new core features: it is three times larger, and it has **no single main theorem**.

Everything in the first three sections is read from the source text. The rest was checked
by Lean on a 16 GB laptop: the rewritten proofs and the PyLeanX statements of **all five
declared main theorems**, and the rewritten proof of **every theorem of the 296 modules
they need** (4,070 of 4,070 verified; 51 more are private to their file and cannot be
checked from outside it).

```console
$ git clone --filter=blob:none --sparse https://github.com/openai/math
$ python examples/navier_stokes_explorer.py --oai math/lean --html ns.html
```

For the mathematics rather than the tooling, read `examples/navier_stokes_paper.ipynb`: it
follows the proof of `OAI.AlternatingNS.alternating` idea by idea (the force as a residual,
a configuration as a real number, records at separated scales on alternating coordinates,
one machine step as a shear, the explicit trajectory, the detector, energy uniqueness,
decay), each with its definitions, its key lemma in words and that lemma's proof rewritten
in PyLeanX. Each rewritten proof is a cell that defines `theorem`; the next cell runs
`verified_proof = theorem.verify(PROJECT)` and `theorem.prose(verified_proof)`, which
prints the proof as numbered sentences with Lean's verdict (11 proofs, all verified, axioms
`propext`, `Classical.choice`, `Quot.sound`). The explanations between the cells are a
reading of the source, not something Lean checked.

`examples/navier_stokes_main_theorems.ipynb` gives each of the five declared main theorems
a readable proof: a hand-written PyLeanX proof whose numbered steps are sentences, each
backed by Lean text and proved by citing the development's lemmas by name. Lean verified
all five (axioms `propext`, `Classical.choice`, `Quot.sound`), and each conclusion is the
original's as text (up to spacing). Lean checks the Lean text of a step, not the sentence
or the reason printed with it. The three-stack theorem does not use the box-routing
theorem: it has its own moving-box construction from elementary formulas.

A different result should not be confused with this one: OpenAI's paper *Finite time blowup
for Navier–Stokes* is not part of this Lean development. `examples/navier_stokes_blowup.ipynb`
reads that paper: its theorem stated in PyLeanX (Lean checks the statement is well formed,
not that it holds), its main calculations redone with SymPy, eleven short facts verified by
Lean, the mechanism plotted, and the construction of the singular profile (Theorem 4.6)
followed piece by piece.

## Survey

| | |
|---|---|
| Indexed | 1,006 Lean files, 13,562 declarations, 106,986 lines |
| Declarations | 9,729 theorems, 3,085 definitions, 101 structures, 86 instances, 32 inductive types |
| Left unproved | no `sorry`/`admit` in any proof; no `axiom` declared |
| Time to index | about 50 s (source text only) |

The folders are `OAI/MathematicalPhysics` (`NavierStokes`, `AlternatingFlow`,
`RapidForcing`, `SheetFlows`) and, from `OAI/Analysis`, `NavierStokes`, `BoxTransport`,
`PeriodicLattice` and `AffineBernstein`: the Navier–Stokes folders and every module of
the repository they import.

## What it proves

A repository checked with the `comparator` tool says so itself: each *challenge* states
one theorem from Mathlib alone and names the module that proves it and the axioms allowed.
`read_challenges` reads them, and `compare_statements` checks that the development states
each theorem with the same text as its challenge:

| Challenge | Theorem | Statement |
|---|---|---|
| `BalancedBoxRouting` | `OAI.BoxTransport.Routing.balanced_box_routing` | same text |
| `BalancedThreeStack`, `ForcedNavierStokesComputation` | `OAI.BalancedTransport.balanced_three_stack_realization` | same text |
| `NavierStokesAlternating` | `OAI.AlternatingNS.alternating` | same text |
| `NavierStokesVelocity` | `OAI.VelocityDetection.main_result` | same text |
| `SolenoidalSheetPrograms` | `OAI.Solenoidal.sheet_theorem` | same text |

All six challenges permit exactly `propext`, `Quot.sound` and `Classical.choice`.
(Same text is a reading aid. That the statements are the same, and which axioms the
proofs use, is what `comparator` and Lean check.)

These five theorems need 2,908 of the 9,729 theorems. The rest belongs to results that
have no challenge. `SourceIndex.cover` finds them: of the 766 theorems nothing else uses,
it takes the one needing the most theorems, then the one adding the most not yet needed,
and so on.

| Theorem | theorems it needs | adds |
|---|---|---|
| `ForcedComputation.VelocityDetector.torus_velocity_undecidable_unconditional` | 1,405 | 1,405 |
| `VelocityDetection.main_result` | 1,365 | 1,365 |
| `PeriodicLattice.RapidTorus.solenoidal_rapid_torus` | 660 | 660 |
| `ForcedComputation.VelocityDetector.plane_velocity_undecidable_unconditional` | 703 | 490 |
| `BalancedTransport.balanced_three_stack_realization` | 481 | 481 |
| `RapidForcing.compact_support_slow_decay` | 417 | 417 |
| `ForcedComputation.slow_particle_undecidable_unconditional` | 691 | 365 |
| `ForcedComputation.alternating_particle_undecidable_unconditional` | 361 | 334 |
| `ForcedComputation.PlaneScalarMild.CompatibleData.supported_solutionJetValue_smooth_time` | 348 | 320 |
| `Alternating.explicit_navierStokes_material_simulation` | 249 | 244 |

## One blueprint of thirteen theorems

`Blueprint(idx, [names…], title=…)` explains several main theorems together. They hang
from one extra node, the development; the outline is the dominator tree as before, so a
part that two main theorems share appears beside them, not under either.

The thirteen theorems (five declared, eight from the cover) need **6,827 theorems and
2,896 definitions in 829 files** (68,911 lines), with chains of citations up to 20 deep.

| Part | share of all lines | lines |
|---|---|---|
| `VelocityDetection.main_result` * | 18% | 12,217 |
| `VelocityDetector.torus_velocity_undecidable_unconditional` * | 18% | 12,130 |
| `VelocityDetector.plane_velocity_undecidable_unconditional` * | 9% | 6,206 |
| `RapidTorus.solenoidal_rapid_torus` * | 8% | 5,662 |
| `BalancedTransport.balanced_three_stack_realization` * | 7% | 4,682 |
| `ForcedComputation.slow_particle_undecidable_unconditional` * | 6% | 4,325 |
| `RapidForcing.compact_support_slow_decay` * | 6% | 4,293 |
| `CompatibleData.supported_solutionJetValue_smooth_time` * | 5% | 3,514 |
| `Solenoidal.sheet_theorem` * | 4% | 2,780 |
| `Construction.alternating_analytic` (shared) | 3% | 2,329 |
| `AlternatingNS.alternating` * | 3% | 2,092 |
| `Routing.balanced_box_routing` * | 3% | 2,029 |
| `Alternating.explicit_navierStokes_material_simulation` * | 3% | 1,895 |

\* a main theorem. A share is what *only* that part carries; the remaining lines are
lemmas that several parts use.

## Proofs rewritten in PyLeanX

All 9,729 theorems of the index are rewritten (`restructure`), in about 75 s, and every
rewrite builds as a PyLeanX theorem. 42,714 of their 46,682 proof steps (91.5%) are
PyLeanX constructs, at every depth: the proof of a claim, and of each arm of a pattern
match, is rewritten in turn. The rest stays Lean text. (For the 6,827 theorems of the
blueprint: 31,539 of 34,168 steps.)

```python
ν = pl.var('ν', pl.Real)

theorem = pl.Theorem(
    'alternating_rewritten', [ν],
    assumptions={'hν': pl.Lt(0, ν), 'hc': pl.lean_prop('ComputableReal ν')},
    conclusion=pl.lean_prop('AlternatingConclusion ν'),
    imports=['OAI.MathematicalPhysics.AlternatingFlow.Main'],
    namespace='OAI.AlternatingNS',
    proof=pl.proof(
        pl.obtain('cf hcf hf', pl.ref('OAI.AlternatingNS.Effective.Certified.programs', …)(
            pl.lean_term('Effective.force_certified ν'), pl.lean_term('Effective.force_named ν hc'))),
        pl.obtain('cu hcu hu', pl.ref('OAI.AlternatingNS.Effective.Certified.programs', …)(…)),
        pl.refine(pl.lean_term('⟨cf,cu,hcf,hcu,Spatial.box,Spatial.box_compact,?_⟩')),
        pl.intro('M', 'w', 'hM', 'hw'),
        pl.obtain('_ hfs hUs … hhalt',
                  pl.ref('OAI.AlternatingNS.Construction.alternating_analytic', …)(…)),
        pl.exact(pl.lean_term('⟨Construction.force ν M w, Construction.velocity M w, X, …⟩'))))
```

The theorem is stated in the namespace of the source (`namespace=`), with its arguments
in the source's order and its implicit arguments implicit: a rewrite has to be read by
Lean exactly where the original was, or names resolve differently and tactics such as
`wlog … generalizing` and `induction` see another context.

## What the main theorem states

The theorem's conclusion is one name, `AlternatingConclusion ν`. `restate(decl, idx,
unfold=True)` writes the definition's body in its place, so the PyLeanX theorem says
what is proved; its proof is still the citation of the development's theorem, which Lean
accepts by unfolding the definition.

```python
r = restate("OAI.AlternatingNS.alternating", idx, unfold=True, name="alternating_stated")
r.unfolded            # ('OAI.AlternatingNS.AlternatingConclusion',)
r.definitions(idx)    # the 16 definitions the statement is written in
r.verify()            # Lean checks it (the modules must be built)
```

```lean
theorem alternating_stated (ν : Real) (hν : 0 < ν) (hc : ComputableReal ν) :
    ∃ (compileForce compileVelocity : Machine × List ℕ → FieldProgram),
      Computable compileForce ∧ Computable compileVelocity ∧
      ∃ K : Set Space, IsCompact K ∧
        ∀ (M : Machine) (w : List ℕ), M.WellFormed → M.ValidInput w →
          ∃ (f U : Velocity) (X : Space → ℝ → Space),
            ProgramFor (compileForce (M, w)) f ∧ ProgramFor (compileVelocity (M, w)) U ∧
            Smooth f ∧ Smooth U ∧ SupportedIn f K ∧ SupportedIn U K ∧ Rapid f ∧ Rapid U ∧
            f = residual ν U ∧
            NavierStokes ν f U (fun _ _ => 0) ∧ EnergyClass U (fun _ _ => 0) ∧
            (∀ (v : Velocity) (p : Pressure), NavierStokes ν f v p →
              CompetitorEnergyClass v p → ∀ t, 0 ≤ t → ∀ x, v t x = U t x ∧ p t x = 0) ∧
            (∀ a, IsTrajectory U a (X a)) ∧
            (∀ a γ, IsTrajectory U a γ → ∀ t, 0 ≤ t → γ t = X a t) ∧
            ((∃ t : ℝ, 0 ≤ t ∧ 0 < X observedParticle t 0) ↔ M.Halts w) := by
  exact OAI.AlternatingNS.alternating ν hν hc
```

Read with the definitions it names (all in `AlternatingFlow/Model.lean`, 300 lines that
import nothing else of the development):

| In the statement | Its definition says |
|---|---|
| `ComputableReal ν` | rationals `a n`, computable in `n`, with `|ν - a n| ≤ 2⁻ⁿ` |
| `Machine`, `WellFormed`, `ValidInput`, `Halts` | a Turing machine given as numbers (states, alphabet, initial state, halting states, rule table), with a two-way tape; `Halts` is: some step count reaches a halting configuration |
| `Space`, `Velocity`, `Pressure` | `EuclideanSpace ℝ (Fin 3)`; fields `ℝ → Space → Space` and `ℝ → Space → ℝ` |
| `ProgramFor c F` | three programs (`Nat.Partrec.Code`): one returns rational approximations, to any dyadic accuracy, of every mixed time–space derivative of `F` at rational points; one a modulus of continuity on each ball; one an integer bound for every weighted derivative |
| `Smooth F` | `F` is `C^∞` jointly in `t ≥ 0` and `x` |
| `SupportedIn F K` | for every `t ≥ 0` the support of `F t` lies in `K` |
| `Rapid F` | every derivative, times any power of `1 + t + ‖x‖`, is bounded |
| `residual ν U` | `∂ₜU + (U·∇)U − ν ΔU`: the force that makes `U` a solution with zero pressure |
| `NavierStokes ν f u p` | classical regularity, `u = 0` at `t = 0`, `div u = 0`, and `∂ₜu + (u·∇)u = −∇p + ν Δu + f` for `t ≥ 0` |
| `EnergyClass`, `CompetitorEnergyClass` | continuity in `H²` (velocity) and `H¹` (pressure) in time, `C¹` in `L²`, bounded on each `[0, T]` (and, for `EnergyClass`, a bounded gradient) |
| `IsTrajectory U a γ` | `γ 0 = a` and `γ' = U t (γ t)` for `t ≥ 0` |
| `observedParticle` | the point `(-1, 0, 0)` |

In words: for every computable viscosity `ν > 0` there are two computable maps from
(machine, input) to programs, and one compact set `K`, such that every well-formed
machine `M` with valid input `w` gets a force `f` and a velocity `U`, both computed by
those programs, smooth, supported in `K` and rapidly decaying, where `U` solves the
Navier–Stokes equations with force `f` and zero pressure from rest, and is the only
solution in the energy class; and the particle that starts at `(-1, 0, 0)` reaches
positive first coordinate at some time exactly when `M` halts on `w`. (The table and
this paragraph are a reading of the Lean definitions, not something Lean checked.)

## Checked by Lean

```console
$ pyleanx add oai https://github.com/openai/math --rev 4eaee87548250b2682affda7d05d947c05554bae \
      --subdir lean --narrow-imports \
      --module OAI.MathematicalPhysics.AlternatingFlow.Main \
      --module OAI.Analysis.BoxTransport.Routing \
      --module OAI.MathematicalPhysics.SheetFlows.SheetProgram \
      --module OAI.MathematicalPhysics.NavierStokes.BalancedTransport.MainResult \
      --module OAI.MathematicalPhysics.NavierStokes.VelocityDetection.Main
$ python examples/navier_stokes_explorer.py --oai math/lean --verify
   Lean: OAI.AlternatingNS.alternating rewritten (6 of 6 steps as PyLeanX constructs): verified=True
   Lean: OAI.AlternatingNS.alternating stated (written out): verified=True
   Lean: OAI.BoxTransport.Routing.balanced_box_routing rewritten (2 of 2 steps …): verified=True
   Lean: OAI.BoxTransport.Routing.balanced_box_routing stated: verified=True
   Lean: OAI.BalancedTransport.balanced_three_stack_realization rewritten (22 of 26 steps …): verified=True
   Lean: OAI.BalancedTransport.balanced_three_stack_realization stated: verified=True
   Lean: OAI.VelocityDetection.main_result rewritten (3 of 3 steps …): verified=True
   Lean: OAI.VelocityDetection.main_result stated: verified=True
   Lean: OAI.Solenoidal.sheet_theorem rewritten (19 of 19 steps …): verified=True
   Lean: OAI.Solenoidal.sheet_theorem stated: verified=True
$ pyleanx blueprint math/lean/OAI --root math/lean --verify-all --log rewrites.jsonl
4,070 of 4,070 rewritten proofs verified by Lean in 288 built modules (51 private to
their file, not checked); axioms: Classical.choice, Quot.sound, propext
```

Each verdict carries the axiom audit: `propext`, `Classical.choice`, `Quot.sound`, the three
axioms the comparator challenges permit, and no `sorryAx` anywhere below.

What this establishes, and what it does not:

* **The modules.** Lean compiled the 296 modules the five theorems import from the pinned
  commit (of the development's 1,006 files). 295 had `import Mathlib` replaced by the
  Mathlib modules they use, nothing else changed (`--narrow-imports`); one, whose instance
  search did not terminate that way, was compiled with all of Mathlib, as its authors
  did. Most take under a minute; loading all of Mathlib takes about nine on this machine.
* **The five main theorems.** Each rewritten proof has the statement of the original and
  its proof's steps, most of them PyLeanX constructs; Lean accepted each. Each PyLeanX
  statement (for `alternating`, with `AlternatingConclusion` written out, see above) is
  accepted with the citation of the original as its proof: the text PyLeanX shows is
  what the development proves.
* **Every theorem of those modules.** `--verify-all` rewrites each theorem and has
  Lean check it, one module per process: 4,070 of 4,070 verified, in the 288 modules
  that have theorems. The 50 modules downstream of the file compiled with all of
  Mathlib take 1 to 30 minutes each on this machine, depending on free memory. Each
  module was checked with the rewriter as it was then; a module was checked again
  only when one of its rewrites had been rejected. 51 theorems are
  private to their file (or cite private lemmas) and cannot be stated outside it; they
  are not counted. This run is also how the rewriter was debugged: its first pass
  verified 105 of 164, and every rejection since was a defect of the rewriting (see
  below), not of the development, whose own proofs Lean accepted when the modules were
  built.
* **What a rewrite is.** The steps cite the development's own lemmas
  (`Construction.alternating_analytic`, …), compiled above. A step kept as Lean text is
  the authors' text. So a verified rewrite says that the proof, reorganized as PyLeanX
  steps, is still a proof; it is not a new proof.
* **Not the comparator.** None of this compares a statement with its challenge by
  OpenAI's `comparator` tool; that the texts agree is checked as text only.
* **Not built:** the other 710 files, among them the eight theorems the cover adds.

## The explorer page

`bp.to_html("ns.html", detail=400)` writes one 8.5 MB page in about 15 s: the outline, the
map to scale, each theorem's neighbourhood in the citation graph, and for the 400
theorems carrying the largest parts the proof in words, the PyLeanX rewrite and the Lean
source (every theorem keeps its statement and its place in the graph). Its script was run
under Node over all 6,828 nodes and every tab without errors, and the page was checked in
headless Edge.

## What the repository taught the core

Each of these was found here and fixed in the core; none is specific to this repository.

**Reading the source**

* **Citations inside `⟨…⟩` were lost.** Every `⟨…⟩` in a proof was read as a pattern
  that binds names, so `exact ⟨Construction.force ν M w, MachineTorus.analytic_result …⟩`
  cited nothing: two of the five declared theorems appeared to need no other theorem.
  The five theorems need 2,908 theorems, not 599. (On Vlasov–Maxwell, the main theorem
  needs 2,099 theorems, not 1,974.)
* **Fields of section variables** (`A.K_nonneg` with `variable (A : RoutingData)`), and
  **theorems needed through a definition**.
* **Statements read whole**: a `let` or a `match` inside a statement (their `:=` and `|`
  were taken for the start of the proof), structure values written one field per line,
  a default-valued argument, a declaration indented after an `open`.
* **Several main theorems**: `Blueprint` of a list, `SourceIndex.cover`, comparator
  challenges.

**Stating a theorem where the source states it** (all found by `--verify-all`)

* arguments that are not variables of a numeric type: instance arguments (`[NeZero d]`),
  named arguments (`f (K := K) x`), untyped binders (`{α β}`), type parameters only the
  text mentions;
* **implicit arguments stay implicit** and **the arguments keep their order**: what
  `wlog … generalizing i j` gives, and what `induction` generalizes, depend on both;
* **the namespace**: inside `namespace OAI.AlternatingNS`, `Field` is the development's;
  with `open OAI.AlternatingNS` it is ambiguous with Mathlib's;
* `open A (x)`, `open Real`, file-local instances (`attribute [local instance] …`).

**Proofs as PyLeanX**

* about forty tactics as PyLeanX constructs, each used only when the PyLeanX step renders
  back to the source step: `have h := lemma x` (`pl.note`), `refine`, `change`, `simpa …
  using`, `rcases`, `rintro`, `filter_upwards`, `t <;> s`, `by_cases`, …;
* pattern matches (`cases x with | a => … | b => …`, `induction … using … generalizing`),
  claims with their own arguments (`have h (x : ℝ) (hx : 0 < x) : P := …`), and proofs
  inside proofs, to every depth;
* a claim proved by a term stays a term (`have h : HasFDerivAt f _ x := hd` reads `_`
  from `hd`; `:= by exact hd` does not).

Steps as PyLeanX constructs: 91.5%, from 38% when this case study began.

**Building a library on a laptop**

* `pyleanx add --extend`; a failed build no longer forgets what was built;
* narrowed imports find what Lean reports missing: names generated by `@[to_additive]`,
  lemmas `fun_prop` needs, notation (`![a, b]`), namespaces that only hold notation,
  instances (searched in Mathlib's source by class and type), names of a namespace opened
  inside another; and fall back to all of Mathlib for a module when none of that is
  enough.

## Not done

* 710 of the development's 1,006 files are not built here: the 5,600 or so rewrites of
  their theorems (of 9,729 in all) are not checked by Lean.
* The cover is chosen by size, not by importance: `supported_solutionJetValue_smooth_time`
  is a large lemma nothing in the index uses, not a headline result.
* 8.5% of the proof steps stay Lean text: `calc` blocks, terms that hold a tactic block,
  `convert`, `norm_num at h`, and other tactics PyLeanX has no construct for.
* The reading of the model's definitions in words is the author's, not checked by Lean.
* No paper links: the four papers' sources are not in the repository's `lean` folder.
