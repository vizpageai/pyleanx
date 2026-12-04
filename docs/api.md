# PyLeanX API reference (v0.2)

All names are available as `import pyleanx as pl`.

## Sorts

`pl.Nat`, `pl.Int`, `pl.Rat`, `pl.Real`, `pl.Prop` are descriptors of Lean types
(`Nat`, `Int`, `Rat`, `Real`, `Prop`), not Python numeric types.

## Symbols and literals

| Call | Result |
|---|---|
| `pl.symbol("x", pl.Real)` | fresh variable `x : Real` |
| `pl.symbols("x y", pl.Real)` | tuple of fresh variables |
| `pl.prop_symbol("P")` | proposition variable `P : Prop` |
| `pl.nat(3)`, `pl.integer(-3)` | typed integer literals |
| `pl.real("0.1")`, `pl.real(2)` | exact real literal (`1/10`, `2`) |
| `pl.rat(2, 3, sort=None)` | exact fraction; untyped unless `sort` is given |
| `pl.cast(e, pl.Real)` | explicit embedding Nat → Int → Rat → Real, rendered `(↑e : Real)` |
| `pl.TRUE`, `pl.FALSE` | `True`, `False` |

Each variable has an identity (`uid`). Two variables with the same name are different
variables, and using both in one theorem is a `ScopeError`.

Python `int` literals take the sort of the term they combine with (`x + 2` with
`x : Real`). Python `float` and `bool` are rejected.

## Expressions

Arithmetic: `+ - * /`, `**` (natural-number exponents only), unary `-` (not on Nat),
`//` and `%` (Nat/Int only). Functions: `pl.sqrt`, `pl.exp`, `pl.log` (Real),
`abs(e)`/`pl.abs`, `pl.min`, `pl.max`. Custom typed functions use
`pl.Func("Lean.name", (arg sorts…), result_sort, imports=(…))`.

Propositions: `==`, `!=`, `<`, `<=`, `>`, `>=`; `pl.Eq`, `pl.Ne`, and `pl.Le`, `pl.Lt`,
`pl.Ge`, `pl.Gt`, which keep the written orientation (Python turns `0 <= x` into
`x >= 0`, which matters when a hypothesis must match a Mathlib lemma such as
`Real.sq_sqrt : 0 ≤ x → …`);
`pl.Not(p)`/`~p`, `pl.And(p, q, …)`/`p & q`, `pl.Or(…)`/`p | q`,
`pl.Implies(p, q, …)` (right-nested), `pl.Iff(p, q)`,
`pl.Forall([x, y], body)`, `pl.Exists([x], body)`.

Structural API: `e.same_structure(other)`, `e.canonical()`, `e.to_lean()`,
`pl.free_vars(e)`.

## Theorems

```python
pl.Theorem(name, variables=[...], assumptions=..., conclusion=prop,
           imports=(...), proof=None)
```

- `assumptions`: list of `pl.Hypothesis(name, prop)`, `(name, prop)` tuples, a
  `{name: prop}` dict, or bare propositions (auto-named `h1`, `h2`, …). Order is kept.
- `thm.prove(tactic)`: attach a proof script (returns `thm`); does **not** verify.
- `thm.to_lean(project=None)`: deterministic Lean source (pure).
- `thm.verify(project=None, use_cache=True, timeout=None)` returns a `VerificationResult`.
- `thm.canonical()`: JSON-able canonical IR (used in fingerprints).

Statement validation (before Lean): every free variable declared, unique names, no
quantifier capture or shadowing, safe identifiers, proposition-valued statements.

### Decorator

```python
@pl.theorem(proof=None, name=None, assumptions=None, imports=())
def name(x: pl.Real, n: pl.Nat): return <proposition>
```

Each parameter needs a sort annotation (`*args`/`**kwargs` are rejected). `assumptions` is
a function of the same parameters returning anything `Theorem(assumptions=...)` accepts.
Bare `@pl.theorem` (no parentheses) also works. The result is a normal `pl.Theorem`.

### Display

`e.to_latex()`, `thm.to_latex()`, `pl.latex(obj)`; Jupyter uses `_repr_latex_` (expressions)
and `_repr_markdown_` (theorems, results). Names: `α`→`\alpha`, `x₁`/`x1`/`x_1`→`x_{1}`,
multi-letter names→`\mathit{...}`. Display only; never sent to Lean.

### Identifiers

ASCII letters, Greek letters (except `λ Π Σ`), digits, subscript digits `₀-₉`, `_`, `'`;
must start with a letter (or `_` + letter/digit); Lean keywords and core names are rejected.

## Tactics

| PyLeanX | Lean |
|---|---|
| `pl.ring()` | `ring` |
| `pl.positivity()` | `positivity` |
| `pl.omega()` | `omega` |
| `pl.simp(*lemmas, only=False, at=...)` | `simp [..] at ..` |
| `pl.linarith(*lemmas)`, `pl.nlinarith(*lemmas)` | `linarith [..]` |
| `pl.norm_num(*lemmas)` | `norm_num [..]` |
| `pl.intro("h", ...)` | `intro h ...` |
| `pl.exact(term)`, `pl.apply(term)` | `exact t`, `apply t` |
| `pl.rw(rule, pl.rev(rule2), at=...)` | `rw [rule, ← rule2] at ..` |
| `pl.use(e, ...)` | `use e, ...` |
| `pl.rfl()`, `pl.decide()`, `pl.constructor()`, `pl.assumption()` | same |
| `pl.steps(t1, t2)` or `t1 >> t2` | sequential tactics |
| `pl.branches(t1, t2)` | `· t1` / `· t2` bullets (one per goal) |
| `pl.raw_tactic(text, imports=())` | **untrusted** text; policy-gated |

Terms: a string is a hypothesis/lemma name (validated); `pl.ref("Nat.add_zero")`
references a library declaration (optionally with `imports=`); `pl.ref(theorem)`
references an earlier `Theorem`; calling a reference applies it:
`pl.ref("mul_pos")("ha", "hb")`, `pl.mathlib.sq_nonneg(x - 1)`.

## Verification

```python
results = pl.verify_all([thm1, thm2], project=None, use_cache=True, timeout=None)
```

`VerificationResult` fields: `theorem`, `status` (`verified`, `rejected`, `timeout`,
`environment_error`, `policy_rejected`), `verified` (property), `diagnostics`
(`Diagnostic`: severity, message, line, column, span_kind, span_label, python_origin),
`axioms`, `lean_source`, `toolchain`, `mathlib_revision`, `source_map`, `duration_ms`,
`cache_hit`, `fingerprint`, `policy`, `raw_tactics_used`. Methods: `summary()`,
`to_dict()`, `to_json()`, `from_dict()`.

While writing, check in a persistent Lean process (seconds after the first call; see
[Fast feedback and natural steps](tutorials/natural-proofs.md)):

```python
res = thm.check()                     # or pl.check_all([thm1, thm2], project=None, timeout=None)
thm.sanity_check()                    # random samples, no Lean; finds false steps
pl.explain_failure(thm, res)          # why a step was not accepted, in the proof's words
report = thm.pin(fast=True)           # search once: record what closed each automatic step
thm.unpin()                           # back to the full search
```

`thm.pin(project=None, *, fast=False, timeout=None)` (and `pl.pin([thm1, …])` for several
theorems in one run) returns a `PinReport` (`pinned`, `steps`, `skipped`, `trace_result`,
`to_dict()`); the pins are in `thm.pins` and in `thm.canonical()`. A pinned theorem is
checked with the recorded alternatives only; `verify()` is still what verifies it.

Pins can be kept between sessions: `pl.pins.check_and_pin(theorems, project=None, *,
store=None, fast=True, timeout=None)` applies the pins stored in `store`, checks with a
search only where a step has no pin, checks a theorem rejected with pins once more without
them, and stores the result. `pl.pins.store_path(project, script)` is the file the command
line uses (`<project>/.pyleanx/pins/`); `load_pins(theorems, path)`,
`save_pins(theorems, path)` and `searched(thm)` (tag → alternatives, no Lean) are the parts.
`pl.pin(theorems, keep=True)` searches only the steps without a pin.

`check` runs the same Lean source with the same audit and policy as `verify_all`; its results
have `backend="repl"` and are not cached. At most two import environments are kept per
process (`pyleanx.backend.repl_check.MAX_IMPORT_SETS`); the process is stopped at exit.

## Interactive sessions (M5; `pip install 'pyleanx[interactive]'`)

```python
s = thm.session(project=None, timeout=600, launch="auto", preload=None)   # ProofSession
```

| Member | Meaning |
|---|---|
| `s.goals` | `Goals` (tuple of Lean goal strings) for the current state |
| `s.apply(*tactics)` | apply in order, stop at the first failure; returns `StepResult(ok, tactic, goals, error, status)` |
| `s.peek(tactic)` | try without recording |
| `s.undo(n=1)`, `s.reset()` | step back |
| `s.history`, `s.script` | applied tactics; `pl.steps(...)` of them |
| `s.is_complete` | the REPL reports no goals (**not** verification) |
| `s.finish()` | attach the script as `thm.proof` (requires completeness) |
| `s.verify()` | `finish()` + batch `thm.verify()`: the authoritative check |

- All sessions for a project share one persistent REPL; import environments are cached,
  so Mathlib loads once. `pl.shutdown_sessions()` stops the REPL processes.
- If a tactic needs a module that isn't loaded, the session re-imports and replays its
  history. If the REPL crashes or times out, it restarts and replays automatically.
- `preload`: extra modules imported up front. Default: common Mathlib tactics (`ring`,
  `positivity`, `linarith`, `norm_num`) when the statement already uses Mathlib.
- `launch`: `"binary"` runs LeanInteract's compiled `repl`; `"interpreted"` runs the same
  REPL program with the pinned `lean --run`; `"auto"` uses the binary unless the OS refuses
  to execute it (e.g. application control on managed Windows machines).
- Raw tactics follow the same policy gate and screening as the batch backend.

## Domain modules (M6)

Thin wrappers around Mathlib with concrete sorts. Each module has a `LEMMAS` catalog of
references (`pl.proofs.Name`, with the import each needs) checked by `#check` against the
pinned Mathlib (`VERIFIED_MATHLIB`). A reference asserts nothing; Lean checks every use.
The module docstrings list the abstractions and limitations.

| Module | Terms | Helpers / lemma examples |
|---|---|---|
| `pl.algebra` | (core arithmetic) | `identity(name, lhs, rhs)` (ring), `nonneg(name, e)` (positivity), `inequality(name, lhs, "<=", rhs, assumptions=…)` (nlinarith), `am_gm_two(name, a, b)`; `sq_nonneg`, `add_sq`, `sub_sq`, `abs_add_le`, `two_mul_le_add_sq`, … |
| `pl.analysis` | `sin`, `cos`, `pi()`, plus `sqrt`, `exp`, `log`, `abs_` | `sin_sq_add_cos_sq`, `sq_sqrt`, `exp_pos`, `add_one_le_exp`, `log_le_sub_one_of_pos`, `pi_pos`, … |
| `pl.geometry` | `Point` (= `EuclideanSpace ℝ (Fin 2)`), `point`, `points`, `dist`, `angle`, `line`, `parallel`, `on_segment`, `collinear`, `triangle`, `similar` | `dist_triangle`, `dist_comm`, `angle_comm`, `angle_add_angle_add_angle_eq_pi`, `pythagoras_iff`, … |

```python
A, B, C = geo.points("A B C")
pl.Theorem("angle_sum", [A, B, C], assumptions={"h": B != A},
           conclusion=geo.angle(A, B, C) + geo.angle(B, C, A) + geo.angle(C, A, B) == pl.pi(),
           proof=pl.exact(geo.angle_add_angle_add_angle_eq_pi(C, pl.hyp("h"))))
```

Points support only `=` and `≠`; ordering, arithmetic and numeric literals on points are
`SortError`s. `pl.sin`, `pl.cos`, `pl.pi` are also exported at top level.

## Theorem bank (M7)

A local, file-backed index (`~/.pyleanx/bank.json`, or `$PYLEANX_BANK`). Each entry keeps
a **canonical ID** (`geometry.dist_triangle`) separate from the **Lean name**
(`dist_triangle`), plus its formalization (system, toolchain, library revision), the
statement text and its SHA-256, assumptions, aliases, tags, provenance, dependency edges,
and, for theorems proved through PyLeanX, the verification evidence and canonical theorem.

```python
bank = pl.TheoremBank.open()               # or pl.TheoremBank(path); TheoremBank() = in memory
bank.index_catalogs()                      # one Lean run: statements come from `#check`
bank.index_declarations({"my.id": pl.ref("Nat.succ_le_of_lt", imports=[...])})
hits = bank.search("triangle inequality")  # ranked over IDs, names, aliases, tags, text
lemma = bank.ref("geometry.dist_triangle") # Name with imports; refuses other versions
bank.add_theorem(thm, result, id="my.lemma", dependencies=[...])  # verified results only
lemmas = bank.load_with_dependencies("my.lemma")   # rebuilt Theorems, deps first
pl.verify_all([*lemmas, main])             # reuse = re-check in the same Lean file
bank.link("my.lemma", "isabelle", "Foo.bar")   # informational; never used as equivalence
bank.save()
```

`ref`/`load` raise `VersionMismatchError` when the entry's toolchain or Mathlib revision
differs from the project's, and `CrossSystemError` for non-Lean entries. A bank entry is a
pointer, never a proof: anything it contributes is checked by Lean again.

`pl.theorem_from_canonical(data)` rebuilds a theorem from `Theorem.canonical()` JSON
exactly (strict: unknown sorts/functions/tactics are errors).

## Library declarations, infoview-style

`pl.infoview(*items, imports=(), project=None)` shows Mathlib/core declarations the way the
editor's infoview does, from Lean's own `#check name` output, without restating them:

```python
pl.infoview(pl.algebra.abs_add_le)   # or pl.infoview("abs_add_le", imports=[...])
# α : Type u_1
# inst✝ : Lattice α
# inst✝ : AddCommGroup α
# inst✝ : AddLeftMono α
# a b : α
# ⊢ |a + b| ≤ |a| + |b|
```

Items are names, `pl.ref(...)` or catalog lemmas; with no known module, `import Mathlib` is
used (slow). The result is a `DeclView` (`.goal`, `.signature`, `.binders`, `.conclusion`;
a `DeclViews` tuple for several items) and renders as a Lean block in Jupyter. PyLeanX only
splits the signature for layout (instances are shown as `inst✝`, numbering omitted); this is
display, never verification. CLI: `pyleanx infoview NAME... [--import MODULE] [--json]`.

## Proof graphs: what a theorem rests on

`pl.proof_graph(item, depth=2, *, max_nodes=60, detail="lemmas", imports=(), project=None,
timeout=None, refresh=False)` returns a `ProofGraph`. It shows the lemmas, definitions and
types that the declaration's statement and proof use, down to `depth` levels, together with
the axioms underneath and statistics of the full dependency closure. Lean computes the
graph: a metaprogram run by the pinned toolchain reads each declaration's statement and its
proof term or body. Nothing is parsed from source text.

- `g.axioms`: every axiom the declaration depends on (the `#print axioms` set).
- `g.nodes[name]` is a `GraphNode`: `kind`, `module`, `type` (the statement), `body_uses`,
  `statement_uses`, and `axioms` for that node alone.
- `g.uses(name)`, `g.used_by(name)`, `g.hidden(name)`, `g.edges()`.
- `print(g)` shows a text tree plus the foundation summary. `g.tree(statements=True)`
  includes each statement. In Jupyter, `g` renders as a Mermaid diagram.
- `g.to_mermaid()`, `g.to_dot()`, `g.to_json()`, `g.to_html()`, `g.save_html(path)`.

Lean's internal helpers (`foo.proof_1`, `match_1`) are looked through. Constructors,
recursors and recursion helpers (`Nat.below`, `Nat.brecOn`) are drawn as their type.
Instances, classes and projections (`instHAdd`, `HAdd.hAdd`) are left out. With the default
`detail="lemmas"`, Lean's base logic (`Eq`, `True`, `rfl`, `congrArg`, `Eq.mpr`, simp's
`eq_self`: everything in `Init.Prelude`, `Init.Core`, `Init.SimpLemmas` and
`Init.PropLemmas`) is listed under "foundation" instead of drawn. All of these still count toward the axioms and the
closure statistics. CLI: `pyleanx proof-graph NAME [--depth N] [--all] [--statements]
[--format text|mermaid|dot|json|html] [--out FILE]`.

## Explaining a proof: `pl.explain`

`pl.explain(item, *, imports=(), project=None, timeout=None, refresh=False)` returns an
`Explanation` of a proof, exactly as Lean verified it. `item` is either a library
declaration (a name, catalog lemma or `pl.mathlib` reference) or one of your own
`pl.Theorem`s. For your own theorem, Lean replays the exact source that `verify()` checks,
and `exact` means it was accepted in that run with no errors and an axiom audit that passes
the project policy. `e.automation` lists the internal certificate lemmas of tactics such as
`omega`, `ring` and `linarith`; the printout collapses them into a one-line count.

- `e.source`, `e.file`, `e.first_line`, `e.last_line`, `e.statement` (as printed by Lean).
- `e.steps` holds `ProofStep`s: `text` (the exact source of the step), `line`, `column`,
  `depth` (a rewrite rule inside `rw [...]` has depth 1), `goals_before`, `goals_after`,
  and `uses` (the lemmas Lean recorded for that step).
- `e.cited` lists the drawn constants in the proof term, `e.used` lists everything used, and
  `e.lemmas[name]` gives a `LemmaInfo` (`kind`, `module`, `statement`).
- `e.exact`, `e.exactness()`, `e.evidence`: the compiled and re-elaborated proof-term and
  statement hashes, package, pinned revision, file SHA-256 and replay errors.
- `e.deeper(name)` explains a lemma the proof used. `print(e)` gives the walkthrough, and
  Jupyter renders it too. `e.to_json()` returns the same data as a dictionary.

Method: one private Lean REPL process, closed afterwards. It imports the compiled module and
probes the declaration (module, source range, proof-term hash). It then re-elaborates the
source file with `FileCommand(allTactics, infotree)`, probes the hash again, and collects
the tactic steps inside the declaration's range. `exact` requires a clean replay, equal
hashes and an unmodified pinned source. CLI: `pyleanx explain NAME [--json]`. The exit code
is 3 when the explanation is not shown to be exact.

## All of Mathlib by name: `pl.mathlib`

`pl.mathlib.<Lean.Name>` resolves any Lean core / Batteries / Mathlib declaration and records
the module that defines it (so the generated Lean imports exactly that module). Theorems are
lemmas, definitions callable terms, types sorts; namespaces nest (`pl.mathlib.Real.sqrt`).
`pl.mathlib.find(name)` -> `(module, kind)`, `pl.mathlib.search(words)`, CLI
`pyleanx mathlib find|search|index`. The index is built from the pinned sources once per
Mathlib revision. The hand-picked entries (`pl.mathlib.sq_nonneg`, …) and
`pl.ref(name, imports=[module])` keep working.

## General Lean vocabulary (open types, terms)

| Python | Lean |
|---|---|
| `pl.Type("Set ℝ", imports=[…])`, `pl.Fn(A, B)`, `pl.Prod(A, B)`, `pl.Fin(n)`, `pl.EuclideanSpace(n)` | any type; `A → B`; `A × B`; `Fin n`; `EuclideanSpace ℝ (Fin n)` |
| `pl.var("f", pl.Fn(V, pl.Real))`, `f(x)` | `(f : V → ℝ)`, `f x` |
| `pl.const("Finset.range", imports=[…])`, `pl.app(fn, *args)` | any declaration, application |
| `pl.fun(lambda x: …, sort)` | `fun (x : T) => …` |
| `pl.sum(pl.Fin(3), lambda i: …)`, `pl.sum(s, lambda i: …, sort=pl.Nat)` | `∑ i : Fin 3, …`, `∑ i ∈ s, …` |
| `pl.prod(…)`, `pl.integral(lambda t: …, V)`, `pl.integral(f, bounds=(a, b))` | `∏`, `∫ t : V, …`, `∫ t in a..b, …` |
| `pl.norm(e)`, `pl.smul(c, v)`, `pl.pair(a, b)`, `pl.field(e, "f")` / `e.f`, `pl.ascribe(e, T)` | `‖e‖`, `c • v`, `(a, b)`, `e.f`, `(e : T)` |

Terms of open types are checked by Lean, not by Python (comparisons and operators pass
through; numerals are elaborated at the expected type). Built-in sorts keep their strict
Python checks. Type text is validated (one line, balanced, no commands).

## Definitions

`@pl.define(returns=T)` (function → `noncomputable def`), `pl.define_type(name, T)`
(`abbrev`), `@pl.structure` (annotated class → `structure`; fields as attributes, values with
`pl.mk(T, field=…)`). Definitions are emitted before the theorems that use them; a
definition that fails to elaborate rejects every theorem in the file.

## Structured proofs and automation

| Python | Lean |
|---|---|
| `pl.proof(step, …)` | steps in order |
| `pl.have("h", P, proof=None)` | `have h : P := by …` |
| `pl.calc(a, ("=", b, proof), ("<=", c))` | `calc a` / `_ = b := by …` / `_ ≤ c := by …` |
| `pl.show(P)`, `pl.unfold(f)`, `pl.ext("i")` | `show P`, `unfold f`, `ext i` |
| `pl.obtain("x hx", h)`, `pl.cases(h, "h1", "h2")` | `obtain ⟨x, hx⟩ := h`, `rcases h with h1 \| h2` |
| `pl.induction("n", zero=…, succ=…)` | `induction n with \| zero => … \| succ k ih => …` |
| `pl.cases_with(x, ("zero", p0), ("succ n", p1))`, `tactic="induction"` | `cases x with \| zero => … \| succ n => …`: a proof per constructor, each naming what it carries |
| `pl.cases_with(s, …, tactic="induction", using="Finset.induction_on", generalizing="m")` | `induction s using Finset.induction_on generalizing m with …` |
| `pl.cases(h, "a b")`, `pl.cases(h, "h1", "h2")` | `rcases h with ⟨a, b⟩`, `rcases h with h1 \| h2` |
| `pl.then_all(pl.constructor(), pl.linarith())` | `constructor <;> linarith`: the second tactic on every goal the first leaves |
| `pl.rintro("x", "⟨a, b⟩", "rfl")` | `rintro x ⟨a, b⟩ rfl` |
| `pl.filter_upwards(h1, h2, names="x hx")` | `filter_upwards [h1, h2] with x hx` |
| `pl.exact_mod_cast(term)`, `pl.field_simp()`, `pl.fin_cases("i")`, `pl.split_ifs("h")`, `pl.classical()` | the Lean tactic of the same name |
| `pl.claim(P, name="h", given="(x : ℝ) (hx : 0 < x)", proof=…)` | `have h (x : ℝ) (hx : 0 < x) : P := …`: a claim with its own arguments |
| `pl.claim(P, name="h", proof=pl.exact(t), term=True)` | `have h : P := t` (the term read together with `P`) |
| `pl.note("h", term)` | `have h := term`: name what a lemma or term gives |
| `pl.local_def("x", value, type="ℝ")` | `let x : ℝ := value` |
| `pl.refine(term)`, `pl.change(prop, at="h")` | `refine ⟨?_, h⟩`, `change P at h` |
| `pl.simpa(*lemmas, using=term, only=True)`, `pl.dsimp(…)`, `pl.simp_rw(…, at="h")` | `simpa only [a] using t`, `dsimp [a]`, `simp_rw [a] at h` |
| `pl.by_cases("h", prop)`, `pl.by_contra("h")`, `pl.subst("h")`, `pl.funext("x")`, `pl.congr(1)`, `pl.push_cast()`, `pl.fun_prop()` | the Lean tactic of the same name |
| `pl.auto(*hints, aesop=True, library_search=False)` | `first` over rfl, ring1, norm_num, simp, linarith, positivity, nlinarith, field_simp, aesop (each must close the goal) |

Missing step proofs default to `pl.auto()`. `thm.auto_prove(*hints)` tries the strategies as
separate candidates and attaches the first one Lean verifies.

## Written proofs: claims with reasons

See the tutorial [Writing proofs like a mathematician](tutorials/written-proofs.md).

| Python | Lean |
|---|---|
| `pl.let(f, lambda t: …)` / `pl.let(N, expr)` | `set f : T := … with f_def` |
| `pl.claim(P, because=[facts], note="…", name="", proof=None)` | `have stepN : P := by <gap filler>` |
| `pl.conclude(because=[facts], note="…")` | the goal, closed by the gap filler |
| `pl.fix(x, …, assume={"h": P})`, `pl.assume(P, name="h")` | `intro x (h : P)` |
| `pl.take(w, …)` | `refine ⟨w, ?_⟩` |
| `pl.choose(x, such_that=P, because=…, names="h")` | `obtain ⟨x, h⟩ : ∃ x, P := by <gap filler>` (or `by <proof>` with `proof=`) |
| `pl.suppose_not(P=None, name="h")` | `by_contra h_neg; have h : P := …` |
| `pl.cases_on(pl.case(P₁, *steps, name="h"), …, because=…)` | `have : P₁ ∨ …; rcases … with h \| h` |
| `pl.induction_on(n, base=[…], step=[…], k=k, ih="ih")` | `induction n with \| zero => … \| succ k ih => …` |
| `pl.chain(a, (rel, b[, because[, note]]), …, name="")` | `have : a R z := by calc …` (concludes when last) |
| `pl.suffices(P, because=…, name="h")` | `suffices h : P by <gap filler>` |
| `pl.type_param("G", "Group", label="group")` | binders `{G : Type*} [Group G]` |
| `because=thm` / `pl.cite(thm)` (a proved `pl.Theorem`) | the cited theorem and its proof are emitted first and re-checked; unproved → error; a failed cited proof rejects its citers |
| `pl.Theorem(…, avoid=[lemmas])` | `simp [-lemma]` in gap fillers, plus a Lean check that fails if the proof term refers to them |
| `thm.prose(result=None)`, `pl.prose(thm, result)` | the proof as numbered, nested steps (text / Jupyter) |
| `pl.similarly("h1", exchange=(A, B), name="h2")`, `replace=(x, e)` or a list of pairs | the step `h1` again with the substitution (statement, reasons, sub-proof); hypotheses renamed to the exchanged ones |
| `because=[geo.similar_AA, "hABC"]`; a family: `because=[geo.cpctc, "h"]` | facts by name (the form to use in kept proofs), hypotheses and steps by their names; every fact's name and label is in [Citable facts](facts.md) |
| `pl.search_facts("similar triangles")`, `pl.fact("…")` | find a fact by what it says (also accepted in `because=` for exploring: a description, or a one-word label such as `"SSS"`; unclear ones are refused with candidates) |

The gap filler uses cited facts directly, applies them (discharging side conditions from the
context), uses one half of a cited `∧`/`↔`, and tries `simp`/`norm_num`/`linarith`/
`nlinarith`/`omega`/`ring`/`field_simp`/`push_cast`/`fun_prop`/`positivity`/splitting `∧`,
also after unfolding `pl.let` definitions and introducing `∀` variables; each attempt must
close the step. Matching that unfolds only reducible definitions is tried first, so a fact
that does not fit fails at once; facts may be cited in either orientation, a lemma may be
applied to two cited facts, and notation that a textbook does not distinguish (∠ABC/∠CBA,
|AB|/|BA|, betweenness and triangle vertex order, the distinct vertices of a triangle) is
handled for you.

High-school plane geometry: `geo` has a chapter-by-chapter catalogue of citable facts
(congruence, CPCTC, similarity, parallel lines, right triangles, midpoints, circles,
quadrilaterals); see the tutorial's "High-school plane geometry" section.

Real analysis: `an` has textbook definitions with their ε–N / ε–δ unfoldings and the big
theorems (IVT, EVT, Rolle, MVT, Bolzano–Weierstrass, monotone convergence, Heine–Cantor,
completeness, algebra of limits, squeeze); see the tutorial's "Real analysis as in a
textbook". `pl.take(w, such_that=P, because=…)` gives a witness with its side condition.

Harmonic analysis: `pyleanx.harmonic` (`ha`) has Fourier coefficients on [−π, π], the
Fourier transform on ℝ and its inverse, L², and Parseval, Bessel, Riemann–Lebesgue,
integration by parts for coefficients, the Gaussian and Fourier inversion as citable facts;
see the tutorial's "Harmonic analysis" section.

Vocabulary: `pyleanx.complex_analysis` (ℂ, discs, circles, `holomorphic_on`, `circle_integral`,
Cauchy's theorem for a disc, `kernel_integral`, `INTEGRAL_FORMULA`); `pyleanx.numbers` (`divides`, `even`, `odd`, `prime`, `factorial`, `gcd` and
parity/divisibility/prime facts); `an.tendsto`, `an.tendsto_iff` (ε–N, shipped),
`an.triangle_inequality`, `an.deriv`, `an.differentiable` and calculus facts;
`alg.group`/`abelian_group`/`ring`/`comm_ring`/`field`, `alg.inv` and group facts;
`geo.line`, `geo.parallel`, `geo.on_segment`, `geo.collinear`, `geo.triangle`,
`geo.similar`, `geo.similar_AA`, `geo.strictly_between`, `geo.extend_beyond` (auxiliary points)
with the shipped construction facts `geo.extension_between/length/triangle`,
`geo.bisector_parallel`, `geo.triangle_sides_pos`, `geo.between_dist_pos`, `geo.componendo`,
and the shipped facts `geo.corresponding_angles` (both
pairs of angles) and `geo.similar_sides`. Shipped facts are Lean theorems with proofs,
emitted into every file that cites them.

## The core: operations, derivations, packs, checkers

See [The core](core.md) for the design. The objects users meet:

| Call | What it gives |
|---|---|
| `pl.finset_range(n)` | {0, …, n − 1}; `pl.sum(pl.finset_range(n), lambda k: k**2, sort=pl.Nat)` is written ∑_{k<n} k² and evaluated by the sanity check |
| `pyleanx.ops.substitute(e, (x, 0))`, `ops.exchange(e, (A, B))`, `ops.free_vars(e)`, `ops.same(a, b)`, `ops.vocabulary(thm)` | operations on statements (pairs, since variables cannot be dict keys) |
| `thm.derivation()` / `pl.derivation(thm)` | the proof's steps, what each cites and has in scope; prints as a table (`depends_on`, `cited_by`) |
| `d.goal(node)`, `d.scope_statements(node)` | the goal a step proves (tracked through `fix`, `take`, `suffices`, `suppose_not`, cases, induction) and the statements in its scope |
| `d.certificates("h1")` | what the registered certifiers propose for a step (Lean checks whichever is used) |
| `pl.domain_pack(name, sorts=…, symbols=…, imports=…)` | a domain pack: `.rule`, `.certifier`, `.nonneg`, `.facts`, `.function`, `.apply`, `.sampler`, `.bigop`, `.construction`, `.hint` ([Domain packages](domains.md)) |
| `pyleanx.justify.register_certifier(name, certify, priority=…, imports=…)` | a certifier: `certify(goal)` searches in Python and returns tactic text Lean checks ([Writing a certifier](tutorials/certifiers.md)) |
| `pl.read_lean(file_or_text, theorem=None, imports=None)` | a Lean proof read: `.prose(level=…)`, `.derivation()`, `.to_markdown(paper=…)`, `.steps`, `.explanations` ([Reading a Lean proof](tutorials/reading.md)) |
| `pl.read_proof(name)` | a library proof read through `pl.explain` (exactly the compiled proof) |
| `pyleanx.reading.rewrite.rewrite(proof, mode="faithful" \| "natural")` | the proof as a PyLeanX written proof script; `.verify()` |
| `pyleanx.reading.paper.Paper.from_tex(main_tex)` | a paper's statements, proofs (`proof:<label>`) and labelled equations; `paper.connect(proof)` suggests passages |
| `SourceIndex.load(dir, root=…)` (`pyleanx.reading`) | a Lean development read from its source (no Lean): `idx[name]`, `.uses(name)` (`.statement`, `.proof`, `.library`), `.used_by`, `.closure`, `.search` ([Explaining a Lean development](tutorials/blueprint.md)) |
| `Blueprint(idx, target, paper=…, links={name: label})` | the development explained: `.outline()` (dominator tree), `.to_markdown(depth=…)`, `.explain(name)`, `.key_lemmas()`, `.chain(a, b)`, `.paper_map()`, `.attach(readings)`, `.to_mermaid(around=…)`, `.restructure(name)`, `.to_html()`, `.to_json()`; CLI `pyleanx blueprint` |
| `statement_words(binders, statement)`, `sketch(decl, idx)` | a statement and a proof in words, from the source |
| `restate(decl, name=…)` | a library theorem as a PyLeanX theorem citing it: `.script`, `.theorem`, `.verify()`, `.same_statement()` |
| `restructure(decl, idx)` (`pyleanx.reading`) | a library proof rewritten in PyLeanX: its top-level steps as `pl.obtain`/`pl.claim`/`pl.apply`/… citing the development by full name, each step's own proof as Lean text: `.script`, `.theorem`, `.outline()`, `.citations`, `.coverage()`, `.verify()`, `.same_statement()`; `verify_rewrites(list)` checks many at once |
| `Blueprint.to_html(path, detail=None)` | an interactive page: outline, map to scale, each theorem's dependencies and dependents, its statement, proof in words, PyLeanX rewrite and source; CLI `pyleanx blueprint … --html PAGE` |
| `Blueprint(idx, [targets…], title=…)` | several main theorems explained together, from one extra top node (`.targets`, `.virtual`); everything else as for one theorem; CLI: repeat `--target`, `--title` |
| `SourceIndex.cover(within="", share=0.95, k=12)` | main theorems that together need most of the development: (theorem, theorems it needs, theorems it adds); CLI `--cover [N] [--within TEXT]` |
| `read_challenges(dir)`, `compare_statements(challenges, idx)` (`pyleanx.reading.comparator`) | the main theorems a repository declares in its comparator configurations, and whether each is stated with its challenge's text; CLI `--comparator DIR` |
| `pl.Theorem(…, instances=["NeZero d"])` | instance arguments that are not a structure on a type parameter, as Lean text: rendered `[NeZero d]` after the variables |
| `pyleanx.reading.audit.verify_modules(idx, log="rows.jsonl")`, `summary(rows)` | Lean checks the rewritten proof of every theorem of the built modules, module by module (resumable) |
| `pl.Theorem(…, implicit=[i, j])` | variables Lean is to infer: `{i j : T}` |
| `pl.Theorem(…, order=["x", "h", "[NeZero b]", "y"])` | the order of the arguments, when it is not variables, instances, hypotheses |
| `pl.Theorem(…, namespace="A.B")` | the theorem is stated and proved inside `namespace A.B` (it keeps its own name): names of `A.B` win over names at the root |
| `pl.Theorem(…, local_instances=["A.coding"])` | `attribute [local instance] A.coding in` |
| `pl.Theorem(…, type_params=[α])` | a type parameter that only the statement's Lean text mentions |
| `pl.Theorem(…, opens=["Nat.Partrec (Code)"])` | `open Nat.Partrec (Code) in`: only the listed names |
| `SourceIndex.roots(k, within="")`, `.overview()` | candidate main theorems; sizes, `sorry`/`admit`, declared axioms; CLI `pyleanx blueprint DIR --roots` |
| `pl.Theorem(..., opens=["A", "A.B"])` | namespaces opened for this theorem (`open … in`) |
| `pyleanx add … --narrow-imports` | vendor a library whose files `import Mathlib`, compiling each with only the Mathlib modules it uses |
| `pl.lean_term(text, sort)`, `pl.lean_prop(text)` | a term or proposition as Lean text (validated; Lean elaborates it) |
| `pl.lean_prop(text, words="H is continuous")` | the same, printed as that sentence by `thm.prose` and `pl.latex` (Lean reads the text, not the words) |
| `import pyleanx.certifiers` (`pip install 'pyleanx[certify]'`) | the shipped certifiers: polynomial equalities, inequalities (Positivstellensatz by linear programming), ∃ witnesses, divisibility; `pyleanx.certifiers.disable()` / `.enable()` (an import registers them once) |
| `pyleanx.packs.load_plugins()` | import the installed domain packages (entry point `pyleanx.packs`) |
| `pyleanx.backend.interface.get_checker("batch" \| "repl")`, `register_checker` | the kernels `verify` and `check` use; registering one is trusting it |

## Libraries and generated bindings

```
pyleanx add NAME SOURCE --rev SHA [--subdir DIR] --module ROOT [--module ROOT …] [--lean-option K=V]
pyleanx libs | build-lib NAME | remove NAME
pyleanx bindings MODULE… [-o bindings.py] [--search WORDS]
```

`pl.add_library(...)`, `pl.list_libraries()`, `pl.build_library(name)`, `pl.remove_library(name)`.
`ns = pl.lib.use(*modules)` exports declarations once (cached) and returns a namespace:
types become sorts, definitions callable constants, predicates propositions, theorems
citable lemmas. `pl.lib.get(name)`, `pl.lib.decl(name)` (Lean's type and docstring),
`pl.lib.search(words)`, `pl.lib.write_bindings(modules, path)`.

## Faithfulness

`thm.same_statement_as(name_or_binding)` returns `SameStatement` (truthy if Lean proves the
two statements equal by `rfl`); `pl.same_statement(thm, name)`.

## Proof agents (M8): `pyleanx.agent`

| API | Purpose |
|---|---|
| `agent.ProofEnv(thm, project, allow_raw=False, max_steps=200)` | `observe()`, `act(text \| Tactic \| canonical JSON)`, `peek`, `undo`, `verify()`, `transcript`, `transcript_jsonl()` |
| `agent.TOOLS`, `env.call_tool(name, args)` | JSON-schema tools (`get_state`, `apply_tactic`, `undo`, `verify`) for tool-calling LLMs |
| `agent.tactic_from_text(text, allow_raw=False)` | common tactics → structured IR (with catalog imports); anything else → `RawTactic` only if allowed |
| `agent.AutomationProposer()`, `agent.RetrievalProposer(bank)`, `agent.ChainProposer(...)` | baseline proposers (`obs -> [tactic, ...]`) |
| `agent.search_proof(thm, proposer, project, max_depth, max_expansions)` | DFS with backtracking on the REPL → `ProofAttempt` |
| `agent.try_proofs(thm, candidates, project)` | REPL-free: candidates as renamed copies in one batch run; winner re-verified |
| `agent.basic()`, `agent.export_jsonl(path)`, `agent.run_benchmark(proposer, mode="session"\|"batch")` | 13-problem baseline set and scoring |

`ProofAttempt.verified` is true only when the batch backend verified the script.
`allow_raw=True` switches the project policy to `allow_raw_tactics=True` for that
environment: free-form text then runs after screening, and the final audit still
rejects `sorry`, foreign axioms and `native_decide`.

`pyleanx agent serve` speaks JSON lines on stdin/stdout:
`{"id":1,"method":"open","params":{"theorem":<canonical JSON>}}`, then `tools`,
`call` (`{"name":"apply_tactic","arguments":{"tactic":"ring"}}`), `transcript`, `close`.
Proofs inside submitted theorems are dropped; only the operator's `--allow-raw` enables
raw text.

## Projects and policy

```python
proj = pl.find_project()                       # see resolution order in project.py
proj = pl.LeanProject.at("path/to/lean-project", timeout=120,
                         import_mode="minimal",  # or "mathlib" => `import Mathlib`
                         extra_imports=("Mathlib.Tactic.Linarith",),
                         policy=pl.AxiomPolicy(allow_raw_tactics=False),
                         lean_options=(("maxHeartbeats", "400000"),),
                         unicode_types=False)    # True: ℝ ℕ ℤ ℚ in generated Lean
```

`pl.AxiomPolicy(allowed=STANDARD_AXIOMS, allow_native=False, allow_raw_tactics=False,
extra_allowed=frozenset())`. `sorryAx` is never accepted. `debug.*` Lean options are refused.

## CLI

```
pyleanx init [DIR] [--force] [--no-cache-get]
pyleanx doctor [--project P] [--json]
pyleanx show-lean SCRIPT [--project P] [--mathlib-imports] [--unicode-types]
pyleanx compile SCRIPT [-o OUT.lean]
pyleanx check SCRIPT [--json] [--include-source] [--no-cache] [--timeout S] [--allow-raw-tactics]
pyleanx check SCRIPT --watch     # re-check on every save, Lean kept loaded
pyleanx check SCRIPT --pins      # verify with the stored pins (no search where one is stored)
pyleanx pin SCRIPT [--fast] [--clear] [--json]   # search once; store what closed each step
pyleanx new FILE                 # a template written proof to start from
pyleanx sanity SCRIPT            # try every step on random numbers (no Lean)
pyleanx facts WORDS...           # find citable facts (installed domain packages too)
pyleanx cache stats|clear
pyleanx bank index|search|show|list [QUERY] [--bank FILE] [--json]
pyleanx infoview NAME... [--import MODULE]... [--json]
pyleanx agent bench [--mode session|batch] [--problems a,b] [--json]
pyleanx agent export [-o FILE.jsonl]
pyleanx agent serve [--allow-raw]
```

If Windows blocks the `pyleanx.exe` launcher, use `python -m pyleanx ...` (same arguments).

`check` exits 0 only if every theorem is verified; 1 otherwise; 2 on usage/script errors.
