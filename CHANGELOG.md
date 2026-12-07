# Changelog

All notable changes are recorded here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and the project uses
[semantic versioning](https://semver.org/) (while in 0.x, minor versions may break the API;
see [docs/stability.md](docs/stability.md)).

## [Unreleased]

## [0.3.0] - 2026-12-07

Explaining whole Lean developments, and connecting them to their paper and to PyLeanX.

Checked on OpenAI's forced Navier–Stokes development: Lean verified the PyLeanX rewrite and
the PyLeanX statement of all five of its declared main theorems, and the rewritten proof
of every theorem of the 296 modules they need, 4,070 of 4,070
(`docs/case-studies/navier-stokes.md`).

### Added

- `thm.pin()` and `pl.pin([...])`: search once. One Lean run records which alternative
  closed each step that has no explicit proof; the theorem is then rendered, checked and
  fingerprinted with those alternatives only (`thm.pins`, `thm.unpin()`, `PinReport`).
  On the nine `examples/readable_*.py` proofs (51 searched steps) the generated Lean goes
  from 398 KB to 48 KB and a re-check in the kept Lean process from 11.5 s to 2.4 s; a
  check in a fresh process from 18.7 s to 15.6 s (loading the imports dominates there).
  The pinning run is not a verification; `verify()` checks the pinned proof as usual, and
  a pin that no longer fits makes Lean reject the step.
- Pins that outlive the session. `pyleanx check SCRIPT --watch` stores what each search
  found in the Lean project (`.pyleanx/pins/`), so after a save only the steps that
  changed search, and the next session starts from the stored answers.
  `pyleanx pin SCRIPT [--fast] [--clear] [--json]` searches once and stores the result;
  `pyleanx check SCRIPT --pins` verifies with the stored pins (a theorem rejected with
  them is verified again without). In Python: `pl.pins.check_and_pin`, `load_pins`,
  `save_pins`, `store_path`, `searched`, and `pl.pin(..., keep=True)` (steps that have a
  pin are not searched again).
- `examples/navier_stokes_main_theorems.ipynb`: a readable proof of each of the five
  declared main theorems of OpenAI's forced Navier–Stokes development, written by hand in
  PyLeanX. The steps print as numbered sentences; each is Lean text proved by citing the
  development's lemmas by name. Lean verified all five; the conclusions are the
  originals'. The sentences and reasons are not checked by Lean.
- `pl.lean_prop(text, words=…)` and `pl.lean_term(text, words=…)`: Lean text that prints
  as a sentence in `prose()` and `pl.latex`. The words are display only; Lean reads the
  text.
- `pl.choose(…, proof=…)`: the existence statement proved by the given proof instead of
  the generated alternatives.
- `prose()` lists the hypotheses and states the conclusion as a sentence when they have
  words, and does not repeat a long conclusion at the end of the proof.
- `examples/navier_stokes_blowup.ipynb`: a reading of OpenAI's paper *Finite time blowup
  for Navier–Stokes* (a different result from the Lean development above, and not
  formalized). Theorem 1.1 is stated in PyLeanX with the `OAI` library's operators and
  printed clause by clause with `pl.latex`; Lean checks that the statement is well formed,
  not that it is true. Eight short facts the proof uses are PyLeanX theorems verified by
  Lean (similarity coordinates, energy and Reynolds exponents, the stress cone
  coordinates, the two wave amplitudes and their positivity, the residual exponents). The
  main calculations are redone with SymPy (Lemma 4.1, incompressibility, the heat
  exterior, the increment identity, the pulse rates, the viscosity rescaling), and the
  mechanism is plotted with a stand-in profile. Section 7.3 follows the construction of
  the singular profile (the paper's Theorem 4.6) piece by piece: the explicit pieces and
  their shears, the reference integrals (4.34), the loop of admissible shears (4.37), the
  radial oscillation (4.38) and the repair of the five moments are recomputed with SymPy
  and NumPy, and three inequalities of the argument are verified by Lean (12 of 12 Lean
  checks in the notebook). The implicit pieces of the profile are not checked. Needs
  SymPy, NumPy, SciPy and Matplotlib.
- `examples/navier_stokes_paper.ipynb`: the forced Navier–Stokes proof explained for a
  mathematician: the ideas of `OAI.AlternatingNS.alternating` one per section, each with
  its Lean definitions, its key lemma in words and the lemma's proof rewritten in PyLeanX
  as a cell that runs, followed by `theorem.verify(PROJECT)` and
  `theorem.prose(verified_proof)` (11 rewritten proofs, each verified by Lean); the other
  four main theorems in brief.
- `thm.prose(result)` for proofs whose steps are Lean tactics (a proof rewritten from
  Lean): each tactic is a sentence ("From `…`, obtain a, ha.", "Rewrite with `[ha]`.",
  cases with their own sub-steps) instead of `[Lean] …`; a step that uses an earlier
  claim says which step it is; the statement lists the hypotheses with their names, one
  per line, and a long conjunction as a list. `pyleanx.reading.sketch.tactic_steps(text)`
  gives these sentences for any Lean tactic text.
- `pl.Theorem(…, implicit=[i, j])`: variables written `{i j : T}`; rewrites and
  restatements keep the braces of the source (what `wlog … generalizing i j`, or a lemma
  applied later, gives depends on them). `pl.claim(…, proof=pl.exact(t), term=True)`:
  `have h : P := t`, the term read together with `P` (needed when `P` has a `_`).
- `pyleanx.reading.audit.verify_modules(index, log=…)` and `pyleanx blueprint …
  --verify-all --log rows.jsonl`: Lean checks the rewritten proof of every theorem of the
  built modules, one module per process, resumable; `summary(rows)` counts them.
- `pl.Theorem(…, order=["b", "[NeZero b]", "hb", "c"])`: the order of the arguments when it
  is not variables, instances, hypotheses. Rewrites and restatements keep the source's
  order: a variable's type may mention a hypothesis, an instance may be needed by a later
  variable, and `induction` generalizes what depends on its target in that order.
- `pl.Theorem(…, namespace="A.B")` states and proves the theorem inside `namespace A.B`
  (it keeps its own name), so a name of `A.B` wins over one at the root, as in the
  library's own file; `local_instances=[…]` (`attribute [local instance] … in`);
  `type_params=[α]` for a type parameter only the statement's Lean text mentions.
  Rewrites and restatements use all three, read from the source. Theorems containing
  Lean text (`pl.lean_term`, `pl.lean_prop`) can be read back from their canonical form.
- `pyleanx blueprint … --restate NAME` (the statement written out, with the definitions
  it is written in) and `--verify` (Lean checks `--restructure` / `--restate`; exit 1 if
  rejected).
- `pl.grind(*lemmas)` and `pl.simp_all(*lemmas)`; `examples/prime_factor.py` (a home-made
  `IsPrime`, and every n > 1 has a prime factor, the theorem citing itself for a smaller
  number; verified by Lean).
- `pl.then_all(t, s)` (`t <;> s`), `pl.fin_cases`, `pl.split_ifs`, `pl.classical`;
  `pl.cases_with(…, using="Finset.induction_on", generalizing="m")`; `rcases h with ⟨a, b⟩`
  and `a | b` are `pl.cases`; `a; b` on one line is `pl.steps`. Navier–Stokes: 41,889 of
  46,175 steps (90.7%); with `pl.filter_upwards(…, names=…)`, `pl.rintro("⟨a, b⟩")`,
  `pl.exact_mod_cast`, `pl.field_simp`: 42,518 of 46,177 (92.1%).
- `pl.Theorem(opens=["Nat.Partrec (Code)"])`: open only the listed names
  (`open Nat.Partrec (Code) in`).
- Rewritten proofs are PyLeanX at every depth: the proof of a claim (`have h : P := by …`)
  and of each arm of a pattern match is rewritten in turn, numbered under its step
  (`2.1.1`). `pl.claim(prop, name=…, given="(x : ℝ) (hx : 0 < x)", proof=…)` is a claim
  with its own arguments (`have h (x : ℝ) (hx : 0 < x) : P := …`); a term proof with no
  tactic block is `pl.exact`. Navier–Stokes: 40,019 of 45,801 steps (87.4%).
- More proof steps as PyLeanX constructs, each rendering the Lean it names: `pl.note(name,
  term)` (`have h := term`), `pl.local_def(name, value, type=…)` (`let`), `pl.refine`,
  `pl.change(prop, at=…)`, `pl.simpa(*lemmas, using=…, only=…)`, `pl.dsimp`, `pl.simp_rw`,
  `pl.by_cases(name, prop)`, `pl.funext`, `pl.subst`, `pl.by_contra`, `pl.push_cast`,
  `pl.fun_prop`, `pl.congr(n)`. The rewriter uses them when the PyLeanX step renders back
  to the source step (lemmas they name become `pl.ref` citations): 33,711 of 40,584 steps
  of the Navier–Stokes development (83.1%) are now PyLeanX constructs, from 60.5%. The
  integration test with these steps and a pattern match passes with the pinned Lean.
- `pl.cases_with(target, ("zero", proof), ("succ n", proof), tactic="cases" | "induction")`:
  a proof per constructor (`cases n with | zero => … | succ n => …`). The rewriter
  (`restructure`) writes pattern-match proofs with it, each arm structured in turn
  (498 in the Navier–Stokes development; 60.5% of its steps are now PyLeanX constructs).
- `restate(decl, index, unfold=True)`: a conclusion that is a definition of the
  development applied to arguments (`AlternatingConclusion ν`) is replaced by the
  definition's body, so the PyLeanX theorem states what is proved; the proof is the same
  citation. `Restatement.unfolded`, `.statement`, `.definitions(index)` (the definitions
  the statement is written in); `unfold_definition`, `mentioned`. Lean verified the
  written-out Navier–Stokes main theorem.
- `examples/navier_stokes_explorer.py --verify`: Lean checks the rewrite of the shown
  theorem and prints its axioms. The main theorem `OAI.AlternatingNS.alternating` is
  verified this way (40 modules of the development built with narrowed imports).
- `pyleanx add NAME SOURCE --extend --module …` (`add_library(extend=True)`): add root
  modules to a library already vendored from the same source and revision; its modules
  keep their vendored text and their build. `add` refuses a second library that shares
  a top-level namespace with an existing one (Lean looks for all modules of one
  namespace in one directory).
- Large repositories with several main theorems (tested on OpenAI's forced Navier–Stokes
  computation: 9,728 theorems in 1,006 files; `docs/case-studies/navier-stokes.md`,
  `examples/navier_stokes_explorer.py`):
  - `Blueprint(idx, [targets…], title=…)`: several main theorems under one top node;
    outline, Markdown page, explorer page and statistics work as for one theorem.
  - `SourceIndex.cover(within, share, k)`: main theorems that together need most of a
    development; `SourceIndex.roots(k, within=…)`.
  - `pyleanx.reading.comparator`: `read_challenges` (the theorems a repository declares
    in its comparator configurations) and `compare_statements` (is each stated with its
    challenge's text).
  - CLI `pyleanx blueprint`: repeatable `--target`, `--comparator DIR`, `--cover [N]`,
    `--within TEXT`, `--title`.
  - `pl.Theorem(instances=["NeZero d"])`: instance arguments that are not a structure
    on a type parameter. `pl.obtain` and `pl.intro` accept `_` for a part left unnamed.
  - `restructure` rewrites more of a proof: `obtain` over several lines, and the tactics
    PyLeanX has (`constructor`, `rfl`, `ring`, `omega`, `positivity`, `linarith […]`,
    `nlinarith […]`, `norm_num […]`, `simp [only] […] [at …]`, `rw […] [at …]`, `unfold`)
    when the PyLeanX tactic renders back to the same Lean text; the lemmas they list
    become citations. Statements with instance arguments or named arguments are
    rewritten.
- `pyleanx.reading.source`: a Lean development indexed from its source text, without
  running Lean (`SourceIndex.load(dir, root=…)`): declarations with namespaces, arguments,
  statements, bodies, doc comments, attributes, opened namespaces, structure fields; what
  each statement and each proof uses, resolved as Lean resolves names in the common cases
  (namespaces, `open`, the declaration's own namespace, dot notation on typed
  hypotheses, fields of a lemma's result); `uses`, `used_by`, `closure`, `search`.
- `pyleanx.reading.sketch`: statements (`statement_words`), definitions
  (`definition_words`) and tactic proofs (`sketch`: numbered, nested steps with the
  declarations each cites) in words, from the source.
- `pyleanx.reading.blueprint.Blueprint`: a development explained top-down from its main
  theorem: the outline from the **dominator tree** of citations (each part with the share
  of the development only it needs), the definitions the statement uses, each lemma with
  its sketch, the most-cited foundations, paper links (author-given, checked to exist) and
  suggestions (by vocabulary), `paper_map` (each statement of the paper -> lemmas),
  `chain`, Mermaid and JSON output, and `attach` for Lean-elaborated readings.
  CLI: `pyleanx blueprint DIR --root … --target NAME [--paper main.tex] [--link N=LABEL]
  [--outline | --explain NAME | --mermaid | --json]`.
- `pyleanx.reading.restate`: a library theorem as a PyLeanX theorem whose proof cites it
  (`exact <decl> <explicit arguments>`), with `verify()` and `same_statement()` (Lean
  checks the citation, and that the statement is the library's, by `rfl`).
- `pl.Theorem(..., opens=[...])`: namespaces opened for one theorem (`open … in`), so a
  statement can be written in a library's own terms; kept by serialization and
  `same_statement_as`.
- `pyleanx add … --narrow-imports` (`add_library(narrow_imports=True)`): vendored modules
  that `import Mathlib` are compiled with only the Mathlib modules they use; a module that
  then misses a name, an instance or a dot-notation lemma gets its module and is compiled
  again. Recorded per module (`Library.narrowed`, part of the content hash).
- Reading with minimal imports also finds lemmas reached by dot notation
  (`reading.imports.dot_candidates`: `h.f` with `h : T` is `T.f`; a lemma named `t_…`
  concludes `T …`) and instance modules (`INSTANCE_MODULES`,
  `register_instance_modules`).
- Papers: `proof` environments are blocks too (`proof:<label>`), so a lemma can be linked
  to the proof it formalises.
- Certifiers: root atoms enter the inequality search with their equation
  (`√x² = x`, `register_root`); nonnegative atoms are multiplied with hypotheses;
  a goal is also proved by contradiction from its negation (`16·C ≤ √A` from
  `256·C² ≤ A`, which needs the negated goal times itself); `P ∨ Q` and `P ∧ Q` goals by
  certifying their parts.
- `examples/vlasov_maxwell_paper.py` and the tutorial *Explaining a Lean development*.
- `pyleanx.reading.structure.restructure`: a library proof rewritten in PyLeanX: the
  statement as in `restate` (kept as written unless PyLeanX writes it identically), and the
  proof's top-level steps as PyLeanX constructs (`pl.intro`, `pl.obtain`, `pl.claim`,
  `pl.exact`/`pl.apply` with `pl.ref(<full name>)(args)`, `pl.branches` for bullets), each
  step's own proof and the other steps kept as Lean text; `.outline()`, `.citations`,
  `.coverage()`, `.verify()`, `.same_statement()`, and `verify_rewrites` (many in one Lean
  process). On OpenAI's Vlasov–Maxwell development 3,404 of 3,436 theorems are rewritten;
  Lean verified all 154 rewrites of the 11 vendored modules.
- `pyleanx.reading.explorer` / `Blueprint.to_html(path)`: an interactive, self-contained
  page for a development: the dominator outline, a map of the development to scale, each
  theorem's neighbourhood in the citation graph, and per theorem its statement in words and
  Lean, the definitions it uses, its paper link, its proof in words, its proof rewritten in
  PyLeanX and its source; search and deep links. `detail=N` for very large developments.
- `SourceIndex.roots()` (candidate main theorems: used by nothing, ranked by what they
  need) and `SourceIndex.overview()` (sizes, `sorry`/`admit` left in proofs, declared
  axioms); `Blueprint.restructure`, `Blueprint.weights`, `Blueprint.to_mermaid(around=…)`.
  CLI: `pyleanx blueprint DIR --roots`, `--html PAGE [--detail N]`, `--restructure NAME`,
  `--mermaid --around NAME`.
- Source reading: section `variable`s are recorded and enter a statement as Lean 4 includes
  them (mentioned ones, transitively, and the instances on them); `open scoped` is told
  apart from `open` (`Declaration.scoped`; `pl.Theorem(opens=["scoped X"])` renders
  `open scoped X in`); a sketch step keeps its full source (`SketchStep.source`).
- Identifiers may use Lean's letter-like symbols (`ℓ`, `𝒜`, `𝕜`, subscript letters `aₜ`).
- `examples/vlasov_maxwell_explorer.ipynb`.

### Fixed

- `pl.field_simp()` imports `Mathlib.Tactic.FieldSimp` (Lean answered "unknown tactic"
  unless another step happened to import it).
- A negative exponent is parenthesized, `q ^ (-h)`: Lean does not parse `q ^ -h`.
- `thm.prose()` hid a cast `(j : ℝ)` together with an earlier parenthesis of the same
  formula: `ρ(0) = (j : ℝ)/10` was printed `ρ0) = (j/10`.
- `thm.prose()` no longer alters Lean text (`pl.lean_term`, `pl.lean_prop`): `U 0 x` was
  printed `U 0x`, `b ^ n` as `b \^{} n`, `List ℕ` as `List\ \mathbb{N}`. Such text is
  typeset `\texttt{…}` (was `\text{…}`), and as code in Markdown. In Jupyter the
  sub-steps of a step (2.1, 2.2) are each on their own line (they ran together).
- Steps in words: `change` reads "Restate the goal as …" (was "Unfold …"), `generalize`
  no longer reads "Define …", `ext` is a sentence, "1 part remains" (was "remain").
- Statements in words: `∀ᵐ x ∂μ, P` reads "for almost every x (μ), P" (was "for every ᵐ,
  x, ∂…"); `Set.Icc a b` reads `[a, b]` (was `Set.[a, b]`).
- Rewrites, found by Lean on the last modules checked: a theorem proved by the fields
  after `where` is one structure block (`exact { field := … }`), no longer `exact
  field := …`; `α →. β` (a partial function) is one type, not a function arrow; the body
  of a sum or product may start with a sign (`∑ i, -f i`); a name starting with `fun`
  (`fundamentalCell`) is no longer parenthesised as a `fun` binder, which made `simp`
  and `norm_num` reject it as a lemma.
- `build-lib`: a failed build no longer drops the up-to-date record of the modules after
  the failing one (they were all compiled again on the next run).
- Rewritten claims: a name a proof step obtained or a pattern bound is Lean text of
  unknown sort (`pl.lean_term('k')`), no longer marked as a real number.
- Found by having Lean check every rewrite of a module (first run: 105 of 164 verified):
  a binder with no type (`{α β}`) was dropped from the statement (now a type variable
  when plainly one, else a hole `(i : _)`); `open A (x)` was rendered as `open A`;
  `lemma.to_comp.comp a b` was cited as `lemma a b`; `apply t <;> s` was written
  `apply (t <;> s)`.
- `read_lean(…, automation=True)`: a file that does not import the tactics the
  certificates use (`linear_combination`) had no automation step explained; their modules
  are now added on its last import line (recorded as `evidence["certificate_imports"]`).
  This was a failing CI test, as was the blueprint tutorial, whose examples read a
  checkout of a Lean repository and are now shown without being run.
- Narrowed imports: a namespace that only holds notation (`open scoped ZeroAtInfty`) is
  found by the Mathlib file of that name.
- The Mathlib name index missed names generated by `@[to_additive]` when the attribute
  holds a doc comment (its closing `]` starts a line), and `public` declarations: 273,845
  names, from 270,009.
- Rewrites: `apply f at h` was written `apply (f at h)`.
- A `let` inside a statement (`∀ ν, 0 < ν → let f := g ν ⏎ P f`): its `:=` was taken for
  the start of the proof. The statement is now read whole and written `let f := g ν; P f`
  (Lean text accepts a `let … := …;`, still no `:=` that would end its binder).
- Narrowed imports: `open Turing PartrecToTM2` finds names of `Turing.PartrecToTM2`.
- Narrowed imports: notation that names no declaration (`![a, b]`) brings its module.
- Import widening never adds a Mathlib module that the project's Mathlib does not have;
  `Primcodable`, `Denumerable`, `Encodable` are in the instance table.
- Import widening: a missing instance whose class is printed with dot notation on its
  argument (`volume.IsNegInvariant`) is recognized; `IsNegInvariant`, `IsInvInvariant`,
  `IsOrderedAddMonoid`, `IsOrderedMonoid` are in the instance table.
- Import widening: for `fun_prop`'s "No theorems found for `Real.exp` in order to prove
  `ContDiff …`", the module of the lemma named for that function and property
  (`Real.contDiff_exp`) is added.
- Import widening: for Lean's "Invalid field" on a term that is not a hypothesis
  (`(ContDiff.contDiffAt hF).isSymmSndFDerivAt`), the Mathlib names ending in that field
  are tried.
- Libraries with `--narrow-imports`: a module with no `import Mathlib` of its own (it had
  Mathlib through the modules it imports) now gets the Mathlib modules it uses, and the
  build's retry on unknown names covers it; a module whose imports were widened during
  a build is written with the bytes that were hashed (no CRLF translation on Windows).
- Source reading (`pyleanx.reading.source`), found on the Navier–Stokes development:
  an anonymous constructor in a term (`exact ⟨Foo.bar, baz x⟩`) was read as a pattern
  binding its names, so its citations were lost (only `⟨…⟩` after `obtain`, `rintro`,
  `fun`, `with`, `|` … binds names now); names after `intro x;` on the same line were
  taken as bound; section `variable`s did not type their names, so `A.K_nonneg` was not
  resolved; a theorem needed only through a definition was outside the blueprint's
  outline. Dependency counts grow accordingly (Vlasov–Maxwell's main theorem needs
  2,099 theorems, not 1,974).
- Lean type text may contain `:=` inside brackets (a named argument `f (K := K) x`); it
  is still refused outside brackets.
- `restate`/`restructure` of a theorem outside every namespace opened a namespace named
  after the theorem.

- Rewrites keep an operation on two literals as written (`(1 : ℝ)/2` was evaluated by
  Python to the float 0.5 and rejected; `1024^2` to 1048576).
- `minimal_imports` no longer hard-codes one development's namespace: the namespaces a
  file declares are skipped.
- Reading Lean statements: an operand kept as Lean text is parenthesised unless it is a
  plain name (`2*A*(b-a)*P` was rendered `2 * A * b-a * P`); `t-s` is a subtraction, not
  one name (`2 * t-s` was read as `2 * (t-s)`); `=ᶠ[…]`/`≤ᶠ[…]` stay Lean text; bundled-map
  arrows (`E →L[ℝ] F`, `→ₗ`, `→+`, …) are not function arrows; `(A) → (B)` is not
  unwrapped as one parenthesis. `same_statement` would have rejected the affected
  restatements; they are now right.
- A statement starting with an absolute value (`|x| ≤ …`) is no longer taken for a match
  alternative; continuation lines of a bullet's first step stay in that step.
- Lean type text: forbidden words are matched as words (`initialConeLabels` contains no
  `elab`); `sorry` anywhere is still rejected.

## [0.2.0] - 2026-11-20

The core: statements, operations, the derivation graph, the justification engine (rules
and certifiers) and the extension interface on which domain packages are built, measured
against the pinned Lean. The extension interface is **beta** (see
[docs/stability.md](docs/stability.md)): domain packages will be added on top of it.

### Added
- **Reading Lean proofs** (`pyleanx.reading`; `pl.read_lean`, `pl.read_proof`,
  `pyleanx read FILE.lean`, `pyleanx explain NAME --prose`): any Lean proof read back as
  mathematics: each step classified by its effect on the goals and said in words with its
  line, the derivation graph, automation steps explained by certificates that Lean replays
  on the step's proof state (and `simp?` for simp), a markdown page with the library facts
  used, a rewrite as a PyLeanX written proof, suggested passages of a paper
  (`--paper main.tex`), and `imports="minimal"` for files that import all of Mathlib.
  `pl.lean_term` / `pl.lean_prop`: Lean text as a term or proposition.
  [Tutorial](docs/tutorials/reading.md).
- **Certifiers** (`pyleanx.justify.register_certifier`): a step's statement and the
  statements in its scope go to Python, which may search for a *certificate* (tactic text
  Lean only checks); certificates are tried before the rules and are never trusted.
  `Derivation.certificates(step)` shows them; claims, chain links, conclusions and
  `pl.auto()` get them. **`pyleanx.certifiers`** (opt-in, `pip install pyleanx[certify]`):
  polynomial equalities, inequalities (Positivstellensatz by linear programming),
  existential witnesses and divisibility, with non-ring terms as atoms and division as
  multiplication by an inverse atom; contradictions for `False` goals. The derivation graph
  computes goals through `fix`, `take`, `suffices`, `suppose_not`, case splits and
  induction. On 28 steps from eight areas, Lean proves 28 with certificates and 14
  without. [docs/core.md](docs/core.md), tutorial
  [Writing a certifier](docs/tutorials/certifiers.md).
- `DomainPack.certifier` (a pack's certifiers apply only where its vocabulary is used) and
  `DomainPack.nonneg` / `justify.register_nonneg` (terms `positivity` proves nonnegative,
  declared without importing the certifiers).
- **Domain packages**: separate distributions built on the core and never imported by it,
  discovered through the `pyleanx.packs` entry point (`pyleanx.packs.load_plugins`;
  `pyleanx doctor` lists them, `pyleanx facts` searches their facts). A package takes part
  once imported, so the Lean a proof generates depends only on the proof and the packages
  imported. [docs/domains.md](docs/domains.md).
- **`pyleanx-analysis`** (`domains/analysis`): real and measure-theoretic analysis as a
  domain package: vocabulary, facts (Markov's inequality, …), justification rules for
  integrability, a.e. nonnegativity and finiteness of measures, numeric sanity checks of
  functions, derivatives and integrals, explanation hints, and a Lean-verified chapter in
  which Markov's inequality and an interval bound are one-step proofs (three steps
  without the package).
- `pyleanx new FILE`: a template written proof to start from.
- Finite sums and products over `pl.finset_range(n)` ({0, …, n − 1}, written ∑_{i<n}):
  evaluated by the sanity check, so a wrong closed form is reported with a value of n;
  example `examples/readable_odd_sum.py` (1 + 3 + … + (2n − 1) = n² by induction).
- Numeric evaluator: function-valued variables, λ terms, big operators through handlers
  (`register_bigop`), hypotheses that hold by construction (`Construction.defined`).
- **The core** ([docs/core.md](docs/core.md)): the domain-free engine PyLeanX is built on,
  by its PyTorch equivalence, with guardrail tests (golden Lean of every written proof; no
  domain pack imported or named by a core module).
  - `pyleanx.justify`: the justification engine. A step's tactic search is assembled from
    rules in ordered slots; packs register their rules (`register_pack`, `add_rule`) and
    they apply only to theorems that use the pack's vocabulary. Geometry's rules moved
    from the core into the geometry pack.
  - `pyleanx.derivation` (`thm.derivation()`, `pl.derivation`): the derivation graph of a
    written proof (statements, citations, scope, dependencies).
  - `pyleanx.ops`: statement operations as one API (`substitute`, `exchange`, `free_vars`,
    `same`, `sorts`, `symbols`, `vocabulary`).
  - The numeric sanity check is a framework (`register_function`, `register_apply`,
    `register_sampler`, `register_construction`); points and figures are the geometry
    pack's.
  - A step stating a plain relation (=, ≤, <, ≥, >) and every link of a chain are no longer
    searched a second time after `intros` (which has nothing to introduce there): the Lean
    generated for the 73 written proofs is 24% smaller (24.6 MB → 18.7 MB).
  - Compact Lean: the side-goal closers of the justification search are one Lean macro per
    file instead of being repeated in every alternative; Lean's work for the Euclid proofs
    halves (parsing 19 s → 5 s).
  - `pl.domain_pack(name, sorts=…, symbols=…)`: one object through which a pack registers
    justification rules, citable facts, numeric evaluators, samplers and constructions,
    and explanation hints (`register_hint`); the geometry pack is written with it.
  - Fact search keeps a registry of domains (`register_domain`); the built-in packs are
    listed in `pyleanx.packs`, and third-party packs register the same way.
- [Citable facts](docs/facts.md): a generated page listing all 390 facts of the domain
  modules with the label that selects each one in `because=`.
- A step that cites a hypothesis no part of the proof defines (`because="hz"` where only `hx`
  exists) is refused when the theorem is built, with the closest names, instead of failing
  later in Lean as an unknown identifier.

- `pyleanx check SCRIPT --watch`: re-checks on every save, with Lean kept loaded, after a
  numeric sanity check; prints each proof with its verdict.
- The first `check()` of a session says what it is doing while Lean loads its imports and
  checks the shipped facts (on stderr; `PYLEANX_QUIET=1` silences it).
- `sanity_check` draws isosceles figures: for a hypothesis |AB| = |AC| it places C on the circle
  about A through B, so isosceles-triangle proofs are tried on samples instead of skipped;
  likewise right angles (∠ACB = 90°: B on the perpendicular to CA at C), e.g. Pythagoras, and
  parallels (a parallelogram's fourth vertex), equilateral triangles (two circles) and vertical
  angles; parallel/perpendicular lines and points on a line are evaluated. Of the 72
  benchmark proofs, 28 are now tried on samples (18 before), with no finding on any of them.

### Changed
-- The source distribution no longer contains notebook checkpoints and generated explorer
  pages (8 MB → 0.8 MB).
 The citable-fact catalogues (theorem bank indexing, the agent's import table) come from the
  domain registry: the `realvar` and `hilbert` packs are included now, and so is an
  installed domain package once imported. Existing catalogue keys are unchanged.
- Proofs cite facts by name (`because=[geo.sss, "h"]`); the examples, tutorials and README
  no longer cite by description. `geo.cpctc` is the CPCTC family as one name, and `because=`
  accepts such a group. Descriptions remain a way to *find* facts (`pl.search_facts`,
  `pyleanx facts`) and are still accepted in `because=` for exploring. Generated Lean is
  unchanged (each description named exactly the fact now cited).
- The gap filler tries "lemma applied to a cited fact" only when a step cites at most about a
  dozen facts; a step citing dozens of facts hit Lean's per-declaration time limit.
- CI runs the Lean integration tests, every example script and the naturalness benchmark as
  three parallel jobs; failures are reported as annotations, and a written proof that Lean
  rejects now fails the benchmark job.

### Fixed
- `pl.similarly(replace=…)` takes a pair `(x, e)` or a list of pairs; the documented
  `replace={x: e}` never worked (variables cannot be dictionary keys).
- A failed gap-filled step no longer shows `grind`'s search state as "Still to show: False
  [grind] …"; it gets a hint about checking the cited facts instead.
- A one-word label (`because="SSS"`, `"SAS"`) cites its fact; it was taken as a Lean name.
  Citing the CPCTC family by its label is now checked by Lean in `examples/euclid_book1.py`.
- `TheoremBank.index_catalogs` asks Lean only for Mathlib declarations; it failed on the
  facts PyLeanX proves itself (`geo.altitude`, …), which exist only in files that include
  their proofs. Found by running `examples/theorem_bank.py`.
- Tutorial excerpts of example files are shown as fragments, so the documentation test runs
  every page to the end.

## [0.1.0] - 2026-11-17

First public release. Pinned to Lean `v4.34.1` and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

### Added: core
- Typed, immutable expression IR with operator overloading (`pl.symbols`, `==`/`<=` build
  propositions, `pl.And/Or/Not/Implies/Iff/Forall/Exists`), exact literals, explicit casts.
- `pl.Theorem` and the `@pl.theorem` decorator; typed tactics (`ring`, `positivity`,
  `linarith`, `nlinarith`, `simp`, `omega`, `norm_num`, `intro`, `exact`, `apply`, `rw`, `use`,
  `constructor`, …) and gated `raw_tactic` for model-generated text.
- Deterministic Lean rendering with a source map; Python file:line origins in diagnostics.
- Batch verification (`verify`, `verify_all`) with a position-checked `#print axioms` audit,
  `AxiomPolicy` (rejects `sorryAx`, non-standard axioms and native evaluation by default),
  reproducibility fingerprint, verified-only result cache, stable JSON schema.
- CLI: `init`, `doctor`, `show-lean`, `compile`, `check`, `cache`, `bank`, `agent`, `infoview`.
- Interactive proof sessions on a persistent Lean REPL (`thm.session()`, `apply/peek/undo`).
- Jupyter display: typeset statements, results and goal states; `pl.latex`; Greek and
  subscript identifiers; `ℝ ℕ ℤ ℚ` output option.
- Domain modules `pl.algebra`, `pl.analysis` (sin, cos, π), `pl.geometry` (points of ℝ²,
  distance, angle) with lemma catalogs checked against the pinned Mathlib.
- `pl.TheoremBank`: Lean-indexed, versioned theorem bank with search and evidence.
- `pyleanx.agent`: `ProofEnv` with JSON tool schemas, proof search, proposers, a 13-problem
  benchmark (baseline 9/13) and a JSON-lines server.
- `pl.infoview`: Mathlib declarations displayed as Lean states them.

### Added: written proofs, domain libraries, natural proofs
- Open Lean types: `pl.Type("…")`, `pl.Fn`, `pl.Prod`, `pl.Fin`, `pl.EuclideanSpace`;
  terms of these types are checked by Lean (built-in sorts keep their Python checks).
- General terms: `pl.var`, `pl.const`, `pl.app`, `pl.fun`, `pl.sum`, `pl.prod`, `pl.integral`,
  `pl.pair`, `pl.field`, `pl.ascribe`, `pl.smul`, `pl.norm`; structure fields as attributes.
- Definitions: `@pl.define`, `pl.define_type`, `@pl.structure`, `pl.mk`.
- Structured proofs: `pl.have`, `pl.calc`, `pl.show`, `pl.obtain`, `pl.cases`, `pl.induction`,
  `pl.unfold`, `pl.ext`, `pl.proof`, `pl.auto`; `Theorem.auto_prove`.
- External libraries: `pyleanx add/libs/build-lib/remove` (`pl.add_library`, …).
- Generated bindings: `pl.lib.use(module)`, `pl.lib.search`, `pyleanx bindings`.
- Faithfulness: `Theorem.same_statement_as(name)`.
- `pl.mathlib.<any Lean name>`: all Lean core, Batteries and Mathlib declarations by name, with
  the defining module found automatically (index of the pinned sources);
  `pl.mathlib.find/search`, `pyleanx mathlib find|search|index`.
- `pl.proof_graph(...)` / `pyleanx proof-graph NAME`: the lemmas, definitions and types a
  theorem rests on, as computed by Lean, down to its axioms, with statistics of the full
  dependency closure. Shown as a text tree, Mermaid (Jupyter), DOT, JSON or HTML.
- `pl.explain(...)` / `pyleanx explain NAME`: a library proof step by step: its exact
  source, the goal before and after each tactic and rewrite, the lemmas each step used, and
  their statements. Lean re-elaborates the pinned source. The result is marked `exact` only
  if the proof term and statement match the compiled ones Lean verified. It also accepts
  your own `pl.Theorem`; Lean then replays exactly the source `verify()` checks.
- Written proofs: `pl.claim(P, because=…, note=…)`, `pl.conclude(…)` and `pl.let(f, …)`
  write a proof as statements with reasons; Lean fills routine gaps with standard
  automation and checks every step. `thm.prose(result)` prints the proof as numbered
  steps (text or typeset in Jupyter).
- `Theorem(…, avoid=[lemmas])`: the proof must not use these lemmas. Gap-filling
  automation excludes them and a Lean check fails verification if the proof term refers to
  them (catches circular proofs, e.g. `simp` proving sin²+cos²=1 with that very lemma).
- Vocabulary for written proofs: `an.deriv`, `an.differentiable` and calculus facts;
  `geo.line`, `geo.parallel`, `geo.on_segment`, `geo.collinear`, `geo.triangle`,
  `geo.similar`, `geo.similar_AA`. Facts Mathlib lacks in citable form
  (`geo.corresponding_angles`, `geo.similar_sides`) ship as Lean theorems with proofs,
  checked in every file that cites them.
- Written proofs across mathematics: `pl.fix`/`pl.assume` (let x be arbitrary, assume P),
  `pl.take` (witness), `pl.choose` (obtain from an existence fact), `pl.suppose_not`
  (contradiction), `pl.cases_on`/`pl.case`, `pl.induction_on`, `pl.chain` (a = b ≤ c with a
  reason per link) and `pl.suffices`; nested blocks print as numbered sub-steps (6.1, 6.2)
  that match the Lean step names (`step6_1`). The gap filler also uses one half of a cited
  `∧`/`↔`, `omega`, `push_cast` and splitting `∧`.
- `pl.type_param("G", "Group", label="group")` and `alg.group`/`ring`/`field`/…: theorems
  about every group (Lean `{G : Type*} [Group G]`).
- `pyleanx.numbers`: divisibility, parity, primes, factorials. `an.tendsto` with the ε–N
  definition `an.tendsto_iff` (shipped with its proof), `an.triangle_inequality`.
- Examples: Euclid's infinitely many primes, n(n+1) even by cases, limit of a sum (ε–N),
  groups with x² = 1 are abelian, Bernoulli's inequality by induction.
- `pyleanx.complex_analysis`: ℂ, discs and circles, holomorphy, `circle_integral`, Cauchy's
  theorem for a disc and the integral ∮ dz/(z − w) = 2πi. Example
  `readable_cauchy_integral.py`: Cauchy's integral formula from Cauchy's theorem, avoiding
  Mathlib's own formula.
- Citing proved theorems: `because=thm` / `pl.cite(thm)` carries the theorem with its proof;
  it is emitted before the citing theorem and re-checked by Lean in every run. Citing a
  theorem without a proof is an error, and a failed cited proof rejects exactly the theorems
  that cite it. The bank records citations as dependencies and makes loaded theorems
  citable. Example `using_cauchy_integral.py`: ∮_{|z|=2} z²/(z − 1) dz = 2πi.
- The Hilbert kernel away from its singularity (`examples/hilbert_kernel.py`): smoothness
  |1/(x−y) − 1/(x−y₀)| ≤ 2|y−y₀|/|x−y₀|², cancellation against a mean-zero b on
  I = [y₀ − t, y₀ + t], and the decay |∫_I b(y)/(x−y) dy| ≤ (2t/|x−y₀|²)∫_I|b| for
  |x − y₀| > 2t, and Hörmander's estimate ∫_{|x−y₀|>2t} |∫_I b(y)/(x−y) dy| dx ≤ 2∫_I|b|
  — written proofs verified by Lean. Shipped facts ∫_{|x−y₀|>s} dx/(x − y₀)² = 2/s.
- The gap filler tries `field_simp` alone; prose brackets denominators like 2t.
- Natural proofs (`docs/tutorials/natural-proofs.md`): `thm.check()` / `pl.check_all` check in
  a persistent Lean REPL (seconds after the first run; same audit as `verify`, not archived);
  `thm.sanity_check()` finds false steps on random numbers; `pl.explain_failure` and the prose
  explain rejections step by step; reasons may be descriptions (`because="AA similarity"`,
  `pl.search_facts`, `pl.fact`); `pl.similarly(step, exchange=(A, B))`; a sturdier gap filler
  (cheap matching first, either orientation, two-fact applications, notation symmetry).
- Every catalogue fact has a textbook label; a description equal to a label selects that
  fact, or a whole family sharing the label ("CPCTC"), whose members Lean tries.
- CLI: `pyleanx sanity script.py` (numeric check of every step, no Lean) and
  `pyleanx facts <description>` (search the citable facts). The sanity check constructs
  points the hypotheses determine (a point between two others, `M = midpoint(A, B)`).
- Euclid Book I propositions as written proofs (`examples/euclid_book1.py`) and a naturalness
  benchmark over the examples (`benchmarks/naturalness.py`, `docs/benchmark.md`).
- Pythagoras' theorem from similar triangles, as in a textbook (`examples/pythagoras_similar.py`):
  the leg rule AC² = AD·AB (△ABC ∼ △ACD by AA, 2 steps) and Pythagoras (drop the altitude,
  the leg rule at A and at B, add; 5 steps), both verified by Lean without Mathlib's
  Pythagoras. Geometry: `geo.perpendicular(l₁, l₂)`, `geo.on_line`, `geo.altitude` (every
  triangle), `geo.foot_right_angles`, `geo.foot_between`, `geo.right_triangle_acute`,
  `geo.altitude_to_hypotenuse`, `geo.common_angle`, `geo.proportional_sides`. The gap filler
  treats ∠ACB/∠BCA, "between A and B"/"between B and A" and the vertex order of a triangle as
  the same, as a textbook does.
- The intervals of an open set and the Calderón–Zygmund intervals (`examples/cz_intervals.py`):
  endpoints sup{y ≤ x : y ∉ U} and inf{y ≥ x : y ∉ U}, intervals that meet coincide, and every
  x ∈ {Mf > α} lies in an interval (a, b) ⊆ {Mf > α} with a, b ∉ {Mf > α} and
  ∫_[a,b]|f| ≤ 2α(b − a) — written proofs verified by Lean. The gap filler builds ⟨h₁, …, hₙ⟩.
- The Calderón–Zygmund decomposition on ℝ (`examples/calderon_zygmund.py`): with
  Ω = {Mf > α}, Ω is open, |Ω| ≤ 8‖f·1{|f|>α/2}‖₁/α, |f| ≤ α a.e. off Ω, and every interval
  meeting ℝ ∖ Ω has average ≤ 2α — written proofs verified by Lean. Lebesgue's
  differentiation theorem in textbook form ships in `pyleanx.realvar`, with its Lean proof.
- The Hilbert transform on L²(ℝ) (`pyleanx.hilbert`, `examples/hilbert_transform.py`):
  Hf = 𝓕⁻(−i sgn ξ·𝓕f) as a shipped definition; written proofs, verified by Lean, that
  ‖Hf‖₂ = ‖f‖₂ and H(Hf) = −f (via Plancherel and the a.e. calculus of L²).
- The Lᵖ bound for the Hardy–Littlewood maximal function (`examples/marcinkiewicz.py`):
  p∫₀^∞ t^{p−1}μ{Mf > t} dt ≤ (8p·2^{p−1}/(p−1))∫|f|^p, from the weak-type bound by the
  calculus lemmas 9a–9e, a measurability argument on (0,∞)×ℝ and Tonelli — all written
  proofs verified by Lean. Real exponents, [0, ∞]-valued integrals, intervals, indicators,
  pairs and product measures in `pyleanx.realvar`.
- Real-variable methods (`pyleanx.realvar`) and `examples/singular_integrals.py`: the Vitali
  covering lemma for finite families, integrals over disjoint intervals, and the covering
  bound behind the Hardy–Littlewood maximal inequality, and the maximal inequality itself
  on compact sets and its weak type (1,1) form on measurable sets of finite measure
  (α|{Mf > α}| ≤ 4‖f‖₁), all as PyLeanX written proofs verified by Lean; lecture notebook
  `examples/lecture_singular_integrals.ipynb`. `pl.union`, `pl.integral(within=…)`, and `⊆` as an infix relation.
- Harmonic analysis (`pyleanx.harmonic`, conventions of Stein–Shakarchi): Fourier
  coefficients on [−π, π], Fourier transform and inverse on ℝ, L²/L¹, the two sides of
  Parseval, and 18 shipped facts (Parseval, Bessel, Riemann–Lebesgue for coefficients and
  for the transform, (f′)^(n) = in f̂(n), the Gaussian, Fourier inversion, the integral
  formulas). Shipped *definitions* used in statements are now emitted into the Lean file.
  Lecture notebook `examples/lecture_harmonic_analysis.ipynb` (partial sums and the Gibbs
  phenomenon, decay, Riemann–Lebesgue, Gaussian dilation; three worked examples, a wrong
  step, three exercises); helpers in `examples/harmonic_lecture.py`. Plain-text prose shows
  f̂, ξ and ‖z‖.
- Real analysis as in a textbook: `pyleanx.analysis` gains definitions with ε–N / ε–δ
  unfoldings (`continuous_at`, `cauchy`, `uniformly_continuous_on`, `continuous_on`,
  `differentiable_on`, `increasing`, `bounded`, …) and 29 shipped theorems under textbook
  names (IVT, EVT, Rolle, MVT, Bolzano–Weierstrass, monotone convergence, Heine–Cantor,
  completeness, limit algebra, squeeze, Archimedean property), plus absolute-value facts.
  `pl.take(w, such_that=P, because=…)` ("take δ = ε/3 > 0"). Sequences given by a formula
  print as the formula; written proofs show casts `(n : ℝ)` as `n`; `choose … names=` quotes
  each part of a conjunction. Gap filler: substitute a cited equation, then algebra (also
  inside |…|). Lecture notebook `examples/lecture_real_analysis.ipynb` for mathematicians
  (phrasebook, catalogue, five worked examples, a rejected wrong proof, four exercises),
  helpers in `examples/analysis_lecture.py`; `examples/lecture_tools.py` holds the shared
  `check` (names the failing step from Lean's own step tags).
- Interactive lecture notebook `examples/lecture_congruent_triangles.ipynb` (congruent
  triangles: SSS, SAS, ASA, CPCTC) with SVG figures, slider explorers, worked examples, a
  rejected wrong proof, and four exercises checked by Lean via `check(...)`, which names the
  step Lean could not justify; helpers and verified solutions in `examples/geometry_lecture.py`.
- High-school plane geometry catalogue in `geo` (64 citable facts by chapter): SSS/SAS/ASA/
  AAS/HL congruence and CPCTC, similarity, alternate and co-interior angles, angle sum,
  exterior angle, isosceles triangles, Pythagoras, laws of sines and cosines, midpoints and
  the midsegment theorem, perpendicular bisectors, Thales, intersecting chords, parallelogram
  diagonals; 17 are shipped with Lean proofs. New vocabulary: `congruent`, `midpoint`,
  `is_midpoint`, `right_angle`, `opposite_sides`, `same_side`, `on_circle`, `concyclic`,
  `parallelogram`. Example `textbook_geometry.py` (five textbook proofs). The gap filler also
  uses a part of a cited conjunction, a cited fact with its points in another order, and a
  cited rewrite rule applied everywhere (e.g. `geo.angle_comm`).
- Auxiliary constructions in geometry: `geo.extend_beyond`, `geo.strictly_between`, shipped
  construction facts (`geo.extension_between/length/triangle`, `geo.bisector_parallel`,
  `geo.componendo`, …). Example `readable_angle_bisector.py`: the angle bisector theorem by
  extending BA and citing the proved side-splitter theorem. The gap filler also uses a
  cited equation reversed (`exact h.symm`).
- `avoid=` also checks inside cited PyLeanX facts and theorems, and imports avoided lemmas' modules. The gap
  filler also applies a cited lemma to a cited fact and rewrites with cited equations.

- Examples `readable_trig.py` (sin²+cos²=1 by derivatives), `readable_side_splitter.py`
  (similar triangles), `readable_am_gm.py`; `side_splitter.py`, `side_splitter_vectors.py`.

### Fixed
- Interactive sessions build and run the Lean REPL with the pinned toolchain's `lake`, so they
  work when elan has no default toolchain (as on CI) and never use a different Lean version.

### Changed
- `geo.corresponding_angles` now states both pairs of equal angles; cite it for either one
  (`geo.corresponding_angles_2` is removed). Written-proof steps are named by position among
  all steps (`step2` is printed step 2), not among claims only.
- The default time limit per Lean run is 900 s (was 300 s): a cold load of larger Mathlib
  modules (e.g. trigonometry) can exceed 300 s on a slow or memory-starved machine. The
  timeout diagnostic now says how to raise the limit.

### Security
- Raw tactic text nested inside structured proof steps is gated like top-level raw text.
- Lean type text is validated so it cannot escape its binder or add commands.
- A definition that fails to elaborate rejects every theorem in its Lean file.
