# Explaining a Lean development

[Reading a Lean proof](reading.md) explains *one* proof as Lean elaborated it. A
formalization of a research paper has thousands: OpenAI's Vlasov–Maxwell development has
3,436 theorems in 207 files. This tutorial explains such a development as a whole, from its
source text (no Lean run), and connects it to the paper and to PyLeanX.

```python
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

```python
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
2. Provide `⟨M, A, P₀, hM, hA, ?_⟩`; 1 part (?_) remain to be shown.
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

```python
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

## A worked example

[`examples/vlasov_maxwell_paper.py`](https://github.com/vizpageai/pyleanx/blob/main/examples/vlasov_maxwell_paper.py)
puts the three together for OpenAI's paper: the blueprint, the paper's statements
restated with citations of OpenAI's proofs, and the paper's elementary key steps (the
closing of the bootstrap, the dichotomy behind "no blow-up at dyadic times") proved
natively in PyLeanX. See the [case study](../case-studies/vlasov-maxwell.md).
