# Explaining a Lean development

[Reading a Lean proof](reading.md) explains *one* proof as Lean elaborated it. A
formalization of a research paper has thousands: OpenAI's Vlasov–Maxwell development has
3,436 theorems in 207 files. This tutorial explains such a development as a whole, from its
source text (no Lean run), and connects it to the paper and to PyLeanX.

```py
from pyleanx.reading import Blueprint, SourceIndex, restate
from pyleanx.reading.paper import Paper

idx = SourceIndex.load("math/lean/OAI/Analysis/VlasovMaxwell", root="math/lean")
paper = Paper.from_tex("math/preprints/…/main.tex")
bp = Blueprint(idx, "global_classical_solution", paper=paper,
               links={"global_classical_solution": "thm:global",
                      "Admissible.population_increment": "prop:increment"})
print(bp.to_markdown(depth=2))       # the proof of the development, as a page
```

The same from the command line:

```console
$ pyleanx blueprint math/lean/OAI/Analysis/VlasovMaxwell --root math/lean \
    --target global_classical_solution --outline
$ pyleanx blueprint … --target global_classical_solution --paper main.tex \
    --link global_classical_solution=thm:global > blueprint.md
$ pyleanx blueprint … --target global_classical_solution --explain q_lipschitz
```

## Starting with an unfamiliar repository

```console
$ pyleanx blueprint math/lean/OAI/Analysis/VlasovMaxwell --root math/lean --roots
207 files, 4053 declarations, 78079 lines: 3436 theorem, 503 def, 99 field, 13 structure, 2 instance
sorry/admit in: none; axioms declared: none
candidate main theorems (used by nothing else; theorems each needs):
  OAI.RVM.global_classical_solution  (2099)
  OAI.RVM.SmoothClassicalPrefix.actual_angular_family_bound  (794)
  …
$ pyleanx blueprint … --target global_classical_solution --html vm.html
```

`idx.overview()` says what a reader must know before trusting anything (proofs left with
`sorry`/`admit`, declared axioms; Lean's audit of a built theorem reports these too), and
`idx.roots()` the candidate main results: theorems nothing else uses, by how much they
need. `--html` writes the explorer page described [below](#the-explorer-page).

### A development with several main theorems

A large repository often proves many results. Three things find them:

```py
from pyleanx.reading.comparator import compare_statements, read_challenges

challenges = read_challenges("lean/ComparatorChallenges")   # the authors' own list
compare_statements(challenges, idx)     # each stated as in its challenge? (text)
idx.roots(20, within="NavierStokes")    # candidates in one part of the repository
idx.cover("NavierStokes", k=10)         # theorems that together need most of it

bp = Blueprint(idx, [t for c in challenges for t in c.theorems],
               title="Forced Navier–Stokes computation")
```

* **Comparator challenges.** A project checked with the `comparator` tool keeps, for
  each main result, a JSON file naming the theorem, the module that proves it and the
  axioms allowed, next to a Lean file stating it from Mathlib alone.
* **`cover`** takes, of the theorems nothing else uses, the one needing the most
  theorems, then the one adding the most not yet needed, and so on. It chooses by size:
  check that what it returns are results and not large unused lemmas.
* **`Blueprint` of a list** hangs the main theorems from one extra node, the
  development. Outline, map and explorer work as for one theorem; a part that two main
  theorems share appears beside them, not under either.

```console
$ pyleanx blueprint lean/OAI/MathematicalPhysics … --root lean \
    --comparator lean/ComparatorChallenges --cover 10 --within NavierStokes \
    --title "Forced Navier–Stokes computation" --html ns.html --detail 400
```

The [Navier–Stokes case study](../case-studies/navier-stokes.md) does this for 9,728
theorems in 1,006 files.

## The development, indexed

`SourceIndex.load` splits each file into its declarations: kind, full name (namespaces
tracked), arguments, statement, body, doc comment, attributes, the namespaces opened, and
the fields of structures. Indexing 207 files takes about a second.

`idx.uses(name)` resolves the names a declaration mentions as Lean does in the common
cases: the current namespaces, `open`, the namespace of the declaration's own name, dot
notation on a hypothesis whose type is written in a binder (`hd.population_increment` with
`hd : Admissible d` is `Admissible.population_increment`), and a field of a resolved
lemma's result. It separates what the **statement** uses (definitions) from what the
**proof** cites (lemmas). A name it cannot resolve is listed as unresolved, never guessed;
pass `library=load_index()["names"]` to resolve Mathlib names as well.

```py
idx.uses("global_classical_solution").proof
# ('OAI.RVM.global_classical_of_uniform_physical_increment',
#  'OAI.RVM.Admissible.uniform_physical_population_increment')
idx.used_by("q_lipschitz")      # where a lemma is cited
idx.closure("global_classical_solution")   # everything it needs, with distances
```

## Statements and proofs in words

`statement_words` puts a statement's logic into words (quantifiers, implications,
conjunctions; the atoms as mathematical text), `definition_words` a definition
(a `Prop`-valued one as a condition, a structure as its fields), and `sketch` a proof as
numbered steps, nested where the source nests them (`have h : T := by …`, `·` cases), each
with the declarations it cites:

```text
For every d : Datum with `Admissible d` (hd): there is s : Solution such that
`Classical d s`, `SmoothOnFiniteHorizons s` and for every s' : Solution with
`Classical d s'`, `SameNonnegativeTime s s'`.

`Admissible d` holds when `ContDiff ℝ ∞ d.f₀`, `HasCompactSupport d.f₀`, for every z,
`0 ≤ d.f₀ z`, … and for every x, `divergence d.B₀ x = 0`.

1. From `hd.population_increment H` (using [population_increment]), obtain M, A, P₀, …
2. Provide `⟨M, A, P₀, hM, hA, ?_⟩`; 1 part (?_) remains to be shown.
…
```

A sketch reads the source without goals: what a step proves is shown when the source
writes it (`have h : T`, `suffices`, `show`, `calc`). For the goal before and after every
step, and certificates for automation, elaborate the file with `read_lean` and
`bp.attach(readings)`; the elaborated prose then replaces the sketch.

## The outline: what rests on what

`bp.outline()` is the proof's structure. A lemma *dominates* another when every chain of
citations from the main theorem to the second passes through the first; whatever a lemma
dominates is used only through it. The dominator tree, weighted by lines, splits the
development into parts in the way a reader would:

```text
global_classical_solution  [100%]
  Admissible.uniform_physical_population_increment ⇐ … ⇐ Admissible.force_bulk_retarded_uniform  [54%]
    Admissible.force_bulk_receiver_residual_uniform  [33%]
    Admissible.direct_remaining_source_unrestricted_uniform ⇐ …  [4%]
    Admissible.magnetic_small_uniform  [3%]
  global_classical_of_uniform_physical_increment ⇐ … ⇐ bounded_momentum_arbitrarily_long_prefix  [45%]
    bounded_momentum_uniform_restart  [21%]
    …
```

These are exactly the paper's two propositions: the signed momentum increments
(`prop:increment`, 54% of the development) and local theory with continuation
(`prop:continuation`, 45%). A chain `A ⇐ B` is a lemma proved essentially from one other
(each carries at least 90% of the one above). `bp.key_lemmas()` lists the opposite end:
the small lemmas cited by most of the development (here `dot_eq_inner`, `q_pos`, …).
`bp.chain(a, b)` shows how a lemma is reached.

## The paper

Two kinds of correspondence, never mixed:

* **links** you give (`links={lean name: paper label}`); both sides are checked to exist,
  and a proof environment counts as a block labelled `proof:<label>` (the proof of
  `thm:global` is `proof:thm:global`);
* **suggestions** by shared vocabulary, with their scores: for each lemma the passages most
  like it, and `bp.paper_map()` for each statement of the paper the lemmas most like it
  (on the Vlasov–Maxwell paper: `sel:exponents` "Receiver coefficient on selected bins" ↔
  `receiverCoefficient_on_selected_bins`).

## Statements of a library as PyLeanX theorems

`restate(decl)` writes a library theorem as a PyLeanX theorem whose proof cites it:

```py
r = restate(idx["no_bounded_doubling_times"], name="paper_no_blowup")
print(r.script)
```

```text
t = pl.var('t', pl.Fn(pl.Nat, pl.Real))
Δ = pl.var('Δ', pl.Fn(pl.Nat, pl.Real))
M = pl.var('M', pl.Real)
…
theorem = pl.Theorem(
    'paper_no_blowup', [t, Δ, M, A, T, N],
    assumptions={'hM': pl.Lt(0, M), 'hA': pl.Lt(0, A), 'ht': pl.lean_prop('∀ n, t n ≤ T'), …},
    conclusion=pl.FALSE,
    imports=['OAI.Analysis.VlasovMaxwell.Maxwell.ExtendedField'],
    opens=['OAI', 'OAI.RVM', …],
    proof=pl.exact(pl.ref('OAI.RVM.no_bounded_doubling_times', …)(N, pl.hyp('hM'), …)))
```

Numbers, arithmetic and relations become PyLeanX expressions; the rest stays Lean text.
The statement is written in the library's terms, so the theorem opens its namespaces
(`pl.Theorem(..., opens=[...])` renders `open … in` before the theorem). With the library
built (`pyleanx add … --narrow-imports`, see [Libraries](libraries.md)), Lean checks both
`r.verify()` (the citation proves the PyLeanX statement) and `r.same_statement()` (the
PyLeanX statement is the library's, by `rfl`).

`--narrow-imports` matters for developments whose files `import Mathlib`: each vendored
file is compiled with only the Mathlib modules it uses (from the Mathlib index; modules for
instances Lean could not find are added on a retry). The proofs are compiled and checked
as written; only the import lines change, and the change is recorded in the library's
manifest and content hash.

## Proofs rewritten in PyLeanX

`restate` cites a library proof; `restructure` rewrites it. The statement is built as by
`restate`, and the proof's **top-level structure** becomes PyLeanX:

| Lean (top level) | PyLeanX |
|---|---|
| `intro x h` | `pl.intro("x", "h")` |
| `obtain ⟨x, hx⟩ := lemma a b` | `pl.obtain("x hx", pl.ref("NS.lemma")(a, b))` |
| `have h : P := proof` | `pl.claim(P, because=[cited lemmas], name="h", proof=<Lean>)` |
| `exact lemma a` / `apply lemma a` | `pl.exact(pl.ref("NS.lemma")(a))` / `pl.apply(…)` |
| `·` bullets | `pl.branches(<each bullet, rewritten>)` |
| `constructor`, `rfl`, `ring`, `linarith [h, lemma x]`, `nlinarith […]`, `norm_num […]`, `simp only [a, b] at h`, `rw [lemma x, ← h] at h'`, `unfold f` | `pl.constructor()`, …, `pl.rw(pl.ref("NS.lemma")(x), pl.rev(h), at=["h'"])`: PyLeanX's own tactic, when it renders back to the same Lean text |
| `cases x with \| zero => … \| succ n => …` (or `induction`) | `pl.cases_with(x, ("zero", …), ("succ n", …))`, each arm's proof rewritten in turn |
| `have h := lemma x y`, `let x : T := v`, `refine ⟨?_, h⟩`, `change P at h`, `simpa [a] using t`, `dsimp`, `simp_rw`, `by_cases h : P`, `funext x`, `ext i`, `subst h`, `by_contra h`, `push_cast`, `fun_prop`, `congr 1` | `pl.note("h", pl.ref("NS.lemma")(x, y))`, `pl.local_def`, `pl.refine`, `pl.change`, `pl.simpa`, …: again only when the PyLeanX step renders back to the same Lean text |
| anything else | `pl.raw_tactic(<Lean>)` (the last step: `pl.conclude(proof=…)`) |

```py
from pyleanx.reading import restructure

r = restructure(idx["no_bounded_doubling_times"], idx)
print(r.outline())
```

```text
1. [lean] Define C := `log 1026 + N · log 2 + log 2`.  (line 93)
2. [pl.claim] We have hC: `0 < C`.  (line 94)
3. [lean] Define c := `min ((4*1024*M)²)⁻¹ (4*1024²*A*C)⁻¹`.  (line 99)
4. [pl.claim] We have hc: `0 < c`, by `dsimp [c]; positivity`.  (line 100)
5. [pl.apply] Apply `no_bounded_harmonic_gaps hc ht` (using [no_bounded_harmonic_gaps]) …
6. [pl.intro] Let n be given (and assume what they satisfy).  (line 102)
…
```

The development's own lemmas are cited by **full name** (`pl.ref("OAI.RVM.no_bounded_harmonic_gaps")`),
so the script shows exactly what each step rests on (`r.citations`). Each step's own proof
stays Lean text, comments removed: the rewrite reorganises the proof for reading and
leaves what Lean checks unchanged. A statement is kept exactly as written unless PyLeanX writes it
identically, because a proof's tactics depend on how its goal is written (`x⁻¹` and
`1 / x` are equal, but `apply` and `rw` see different terms).

With the library built, Lean checks the rewritten proof (`r.verify()`, raw Lean text
allowed for this theorem only; many at once with `verify_rewrites`) and that the statement
is the library's (`r.same_statement()`). On OpenAI's Vlasov–Maxwell development, 3,435 of
3,436 theorems are rewritten, and 13,693 of 22,904 steps are PyLeanX constructs; on its
Navier–Stokes development, all 9,728. Lean verified all 154 rewrites of the 11 vendored
Vlasov–Maxwell modules, before the tactics of the table's seventh row were rewritten;
those are covered by a Lean integration test.
An instance argument that is not a structure on a type parameter (`[NeZero d]`) becomes
`pl.Theorem(instances=["NeZero d"])`. A proof that uses what only its file provides (`private` lemmas, local
notation) cannot be checked outside the file; the rewrite's `notes` say so.
Section `variable`s are handled: a statement includes the ones it mentions, as in Lean 4.

### Checking every rewrite

One verified rewrite says little about the rewriter. With the modules built, Lean can
check them all:

```console
$ pyleanx blueprint math/lean/OAI --root math/lean --verify-all --log rewrites.jsonl
OAI.Analysis.BoxTransport.Computation: 36 of 36 verified (18 s)
OAI.Analysis.BoxTransport.Expressions: 97 of 97 verified (22 s)
…
```

```py
from pyleanx.reading.audit import verify_modules, summary

rows = verify_modules(idx, log="rewrites.jsonl")   # one row per theorem; resumes from the log
summary(rows)                                     # theorems, verified, rejected, axioms
```

Each module's theorems go to one Lean process; a theorem private to its file is skipped
(it cannot be stated outside it). A rejection is a defect of the rewriting, not of the
development, whose own proofs Lean accepted when the modules were built.

## The explorer page

`bp.to_html("page.html")` (CLI `--html`) writes one self-contained page (no network)
for a whole development:

* **Outline**: the dominator tree, each part with its share of the lines; tiny parts are
  folded behind one row.
* **Map**: the same tree drawn to scale (an icicle chart). Click to zoom.
* **Neighbourhood**: the selected theorem with the theorems that use it and those it
  uses. Click any of them to move there.
* **Details**: the statement in words and in Lean, the dominator chain from the main
  theorem, the definitions used, the paper link, and tabs for the proof in words, the
  proof rewritten in PyLeanX, the Lean source, and the full lists of uses and users.
* **Files**, **Foundations** (the most-needed lemmas), **About** (`sorry`/axiom report,
  paper links), search (`/`), and deep links (`page.html#OAI.RVM.q_lipschitz`).

The page for OpenAI's Vlasov–Maxwell development (2,099 theorems) is about 12 MB with everything included;
`detail=500` keeps the proofs, rewrites and sources for the 500 theorems carrying the
largest parts only (5 MB at `detail=300`), and every theorem stays in the graph. In
Jupyter, `IFrame("page.html", width="100%", height=820)` shows it inline;
`bp.to_mermaid(around=name)` gives one theorem's neighbourhood as a Mermaid diagram.

## A worked example

[`examples/vlasov_maxwell_paper.py`](https://github.com/vizpageai/pyleanx/blob/main/examples/vlasov_maxwell_paper.py)
puts the three together for OpenAI's paper: the blueprint, the paper's statements
restated with citations of OpenAI's proofs, and the paper's elementary key steps (the
closing of the bootstrap, the dichotomy behind "no blow-up at dyadic times") proved
natively in PyLeanX. The notebook
[`examples/vlasov_maxwell_explorer.ipynb`](https://github.com/vizpageai/pyleanx/blob/main/examples/vlasov_maxwell_explorer.ipynb)
surveys the repository, opens the explorer page, rewrites the proof top-down and has Lean
check the rewrites. See the [case study](../case-studies/vlasov-maxwell.md).
