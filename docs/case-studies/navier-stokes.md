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

Everything on this page except the section [Checked by Lean](#checked-by-lean) is read
from the source text. Lean checked **three** rewritten proofs here, those of the declared theorems
`OAI.AlternatingNS.alternating` (with its statement written out in full),
`OAI.BoxTransport.Routing.balanced_box_routing` and `OAI.Solenoidal.sheet_theorem`, after
building the 73 modules they need; the other 9,725 rewrites are not checked by Lean.

```console
$ git clone --filter=blob:none --sparse https://github.com/openai/math
$ python examples/navier_stokes_explorer.py --oai math/lean --html ns.html
```

## Survey

| | |
|---|---|
| Indexed | 1,006 Lean files, 13,560 declarations, 106,967 lines |
| Declarations | 9,728 theorems, 3,084 definitions, 101 structures, 86 instances, 32 inductive types |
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

These five theorems need 2,907 of the 9,728 theorems. The rest belongs to results that
have no challenge. `SourceIndex.cover` finds them: of the 768 theorems nothing else uses,
it takes the one needing the most theorems, then the one adding the most not yet needed,
and so on.

| Theorem | theorems it needs | adds |
|---|---|---|
| `ForcedComputation.VelocityDetector.torus_velocity_undecidable_unconditional` | 1,405 | 1,405 |
| `VelocityDetection.main_result` | 1,365 | 1,365 |
| `PeriodicLattice.RapidTorus.solenoidal_rapid_torus` | 660 | 660 |
| `ForcedComputation.VelocityDetector.plane_velocity_undecidable_unconditional` | 699 | 486 |
| `BalancedTransport.balanced_three_stack_realization` | 481 | 481 |
| `RapidForcing.compact_support_slow_decay` | 419 | 419 |
| `ForcedComputation.slow_particle_undecidable_unconditional` | 691 | 365 |
| `ForcedComputation.alternating_particle_undecidable_unconditional` | 361 | 334 |
| `ForcedComputation.PlaneScalarMild.CompatibleData.supported_solutionJetValue_smooth_time` | 348 | 320 |
| `Alternating.explicit_navierStokes_material_simulation` | 249 | 244 |

## One blueprint of thirteen theorems

`Blueprint(idx, [names…], title=…)` explains several main theorems together. They hang
from one extra node, the development; the outline is the dominator tree as before, so a
part that two main theorems share appears beside them, not under either.

The thirteen theorems (five declared, eight from the cover) need **6,825 theorems and
2,894 definitions in 829 files** (68,876 lines), with chains of citations up to 20 deep.

| Part | share of all lines | lines |
|---|---|---|
| `VelocityDetection.main_result` * | 18% | 12,217 |
| `VelocityDetector.torus_velocity_undecidable_unconditional` * | 18% | 12,130 |
| `VelocityDetector.plane_velocity_undecidable_unconditional` * | 9% | 6,169 |
| `RapidTorus.solenoidal_rapid_torus` * | 8% | 5,662 |
| `BalancedTransport.balanced_three_stack_realization` * | 7% | 4,682 |
| `ForcedComputation.slow_particle_undecidable_unconditional` * | 6% | 4,325 |
| `RapidForcing.compact_support_slow_decay` * | 6% | 4,295 |
| `CompatibleData.supported_solutionJetValue_smooth_time` * | 5% | 3,514 |
| `Solenoidal.sheet_theorem` * | 4% | 2,780 |
| `Construction.alternating_analytic` (shared) | 3% | 2,329 |
| `AlternatingNS.alternating` * | 3% | 2,092 |
| `Routing.balanced_box_routing` * | 3% | 2,029 |
| `Alternating.explicit_navierStokes_material_simulation` * | 3% | 1,895 |

\* a main theorem. A share is what *only* that part carries; the remaining lines are
lemmas that several parts use.

## Proofs rewritten in PyLeanX

All 9,728 theorems of the index are rewritten (`restructure`), in about 75 s; 23,044 of
their 39,926 top-level and bullet steps become PyLeanX constructs, the rest stay Lean
text. For the 6,825 theorems of the blueprint: 16,721 of 28,805 steps.

```python
theorem = pl.Theorem(
    'alternating_rewritten', [ν],
    assumptions={'hν': pl.Lt(0, ν), 'hc': pl.lean_prop('ComputableReal ν')},
    conclusion=pl.lean_prop('AlternatingConclusion ν'),
    imports=['OAI.MathematicalPhysics.AlternatingFlow.Main'],
    opens=['OAI', 'OAI.AlternatingNS'],
    proof=pl.proof(
        pl.obtain('cf hcf hf', pl.ref('OAI.AlternatingNS.Effective.Certified.programs', …)(
            pl.lean_term('Effective.force_certified ν'), pl.lean_term('Effective.force_named ν hc'))),
        pl.obtain('cu hcu hu', pl.ref('OAI.AlternatingNS.Effective.Certified.programs', …)(…)),
        pl.raw_tactic('refine ⟨cf,cu,hcf,hcu,Spatial.box,Spatial.box_compact,?_⟩'),
        pl.intro('M', 'w', 'hM', 'hw'),
        pl.obtain('_ hfs hUs … hhalt',
                  pl.ref('OAI.AlternatingNS.Construction.alternating_analytic', …)(…)),
        pl.exact(pl.lean_term('⟨Construction.force ν M w, Construction.velocity M w, X, …⟩'))))
```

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

The rewrite above, as printed, was checked by the pinned Lean (2026-11-30):

```console
$ pyleanx add oai https://github.com/openai/math --rev 4eaee87548250b2682affda7d05d947c05554bae \
      --subdir lean --module OAI.MathematicalPhysics.AlternatingFlow.Main --narrow-imports
$ # (with --extend when the library `oai` already holds other modules of that commit)
$ python examples/navier_stokes_explorer.py --oai math/lean --verify
   Lean: OAI.AlternatingNS.alternating rewritten: verified=True (verified);
   axioms: propext, Classical.choice, Quot.sound
   Lean: OAI.AlternatingNS.alternating written out: verified=True (verified);
   axioms: propext, Classical.choice, Quot.sound
```

What this establishes, and what it does not:

* Lean compiled the 40 modules that `OAI.MathematicalPhysics.AlternatingFlow.Main` imports
  (7,870 lines) from the pinned commit, each with `import Mathlib` replaced by the Mathlib
  modules it uses and nothing else changed (`--narrow-imports`; all of Mathlib does not
  load on the test machine). Most take about a minute; under memory pressure some took up
  to 23 minutes.
* The PyLeanX theorem `alternating_rewritten` has the statement of
  `OAI.AlternatingNS.alternating` and the six top-level steps of its proof, five of them
  PyLeanX constructs. Lean accepted it, and its axiom audit lists `propext`,
  `Classical.choice` and `Quot.sound`: the three axioms the comparator challenge permits,
  and no `sorryAx` anywhere below it.
* The written-out statement `alternating_stated` ([above](#what-the-main-theorem-states))
  is accepted with the citation of `OAI.AlternatingNS.alternating` as its proof, and the
  same three axioms: Lean confirms that the text written out is what the theorem proves.
  The table and the paragraph in words there are a reading, not checked.
* The steps cite the development's own lemmas (`Effective.Certified.programs`,
  `Construction.alternating_analytic`, …). Their proofs are the authors' Lean, compiled
  above; they are not rewritten proofs.
* Neither check is a comparison with the challenge statement by the `comparator` tool.
* A second declared theorem, `OAI.BoxTransport.Routing.balanced_box_routing` (7 more
  modules), is checked the same way: its rewrite, both steps PyLeanX constructs, and its
  restatement are verified with the same three axioms. Its statement names no single
  conclusion to write out; it reads `∃ U Φ, AdmissibleField U ∧ IsGlobalFlow U Φ ∧
  Delivers a b h k Φ` as written.
* A third, `OAI.Solenoidal.sheet_theorem` (26 more modules): its rewrite and its
  restatement are verified with the same three axioms. Here the check says little about
  the rewriting: the proof is a pattern match (`cases N with | zero => … | succ N => …`),
  which stays Lean text, so 0 of its 3 steps are PyLeanX constructs.
* The other two declared theorems (`balanced_three_stack_realization`, 60 modules to
  build; `VelocityDetection.main_result`, 152) and the eight from the cover are not built
  or checked.

## The explorer page

`bp.to_html("ns.html", detail=400)` writes one 8 MB page in about 30 s: the outline, the
map to scale, each theorem's neighbourhood in the citation graph, and for the 400
theorems carrying the largest parts the proof in words, the PyLeanX rewrite and the Lean
source (every theorem keeps its statement and its place in the graph). Its script was run
under Node over all 6,826 nodes and every tab without errors, and the page was checked in
headless Edge.

## What the repository taught the core

Each of these was found here and fixed in the core; none is specific to this repository.

* **Citations inside `⟨…⟩` were lost.** Every `⟨…⟩` in a proof was read as a pattern
  that binds names, so `exact ⟨Construction.force ν M w, MachineTorus.analytic_result …⟩`
  cited nothing: two of the five declared theorems appeared to need no other theorem.
  Only a `⟨…⟩` after `obtain`, `rintro`, `fun`, `with`, `|` … binds names now. The five
  theorems need 2,907 theorems, not 599. (On Vlasov–Maxwell, the main theorem needs
  2,099 theorems, not 1,974.)
* **Fields of section variables.** With `variable (A : RoutingData)`, `A.K_nonneg` in a
  proof is `RoutingData.K_nonneg`; section variables now type their names.
* **Theorems needed through a definition.** A theorem whose proof uses a definition
  whose body cites a theorem needs that theorem; it was in the blueprint but outside its
  outline.
* **Several main theorems**: `Blueprint` of a list, `SourceIndex.cover`, `roots(within=…)`,
  comparator challenges.
* **Statements PyLeanX could not write**: instance arguments that are not a structure on
  a type parameter (`[NeZero d]`, 185 theorems; `pl.Theorem(instances=[…])`) and named
  arguments (`f (K := K) x`, about 80; `:=` is accepted inside brackets). 264 theorems
  were not rewritten before; none now.
* **More of a proof as PyLeanX.** `obtain` over several lines and with `_`; and tactics
  PyLeanX already has (`constructor`, `rfl`, `ring`, `linarith […]`, `nlinarith […]`,
  `norm_num […]`, `simp [only] […] [at h]`, `rw […] [at h]`, `unfold`) whenever the PyLeanX
  tactic renders back to the same Lean text, with the lemmas they list as citations.
  Steps as PyLeanX constructs: 58%, from 38%.

## Not done

* Lean checked one rewrite, the main theorem's ([Checked by Lean](#checked-by-lean)); 40
  of the 1,006 modules are built on the test machine. The instance-argument and tactic
  rewriting has a Lean integration test (`tests/integration/test_reading_lean.py`), which
  runs in CI.
* The cover is chosen by size, not by importance: `supported_solutionJetValue_smooth_time`
  is a large lemma nothing in the index uses, not a headline result.
* Each step's own proof stays Lean text; `have h := term`, `refine`, `calc`, `change` and
  pattern matches are not PyLeanX constructs yet.
* No paper links: the four papers' sources are not in the repository's `lean` folder.
