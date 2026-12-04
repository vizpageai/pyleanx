# PyLeanX

[![ci](https://github.com/vizpageai/pyleanx/actions/workflows/ci.yml/badge.svg)](https://github.com/vizpageai/pyleanx/actions/workflows/ci.yml)
[![docs](https://github.com/vizpageai/pyleanx/actions/workflows/docs.yml/badge.svg)](https://vizpageai.github.io/pyleanx/)
[![PyPI](https://img.shields.io/pypi/v/pyleanx.svg)](https://pypi.org/project/pyleanx/)
[![Python](https://img.shields.io/badge/python-3.11%20%7C%203.12%20%7C%203.13-blue)](https://pypi.org/project/pyleanx/)
[![License: MIT](https://img.shields.io/badge/license-MIT-green.svg)](LICENSE)

**Write theorems in Python. Have them checked by the Lean 4 kernel.**

📖 **Documentation: <https://vizpageai.github.io/pyleanx/>**: installation, tutorials for
mathematicians, scientists and AI researchers, and the API reference.

PyLeanX is a Python-first frontend for Lean 4 + Mathlib, built for mathematicians
and for AI/ML pipelines. Think of the PyTorch experience: symbolic objects,
operator overloading, a compile step, but here the "backend" is Lean, and
Lean alone decides whether a proof is correct.

```python
import pyleanx as pl

x, y = pl.symbols("x y", pl.Real)
thm = pl.Theorem("square_identity", variables=[x, y],
                 conclusion=(x + y)**2 == x**2 + 2*x*y + y**2)
thm.prove(pl.ring())

print(thm.to_lean())          # exact Lean source that will be checked
result = thm.verify()         # runs Lean + axiom audit
assert result.verified, result.diagnostics
print(result.axioms)          # ('propext', 'Classical.choice', 'Quot.sound')
```

Generated Lean:

```lean
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem square_identity (x y : Real) :
    (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by
  ring

#print axioms square_identity
```

> **Status: alpha (0.2.0).** The Python API, Lean code generation, verification with axiom
> audit, written proofs and the core (derivation graph, justification rules, certifiers, the
> extension interface for domain packages) are implemented and tested against real Lean.
> See [docs/roadmap.md](docs/roadmap.md) for test evidence and known limitations. The API may
> still change in 0.x releases ([stability policy](docs/stability.md)).

## Write proofs like a textbook

A proof is a list of steps, each with its reason in words; Lean checks every one.

```python
from pyleanx import geometry as geo

pythagoras = pl.Theorem(
    "pythagoras", [A, B, C],
    assumptions={"hABC": geo.triangle(A, B, C), "hC": geo.right_angle(A, C, B)},
    conclusion=AC**2 + BC**2 == AB**2,
    proof=pl.proof(
        pl.choose(D, such_that=pl.And(geo.strictly_between(D, A, B),
                                      geo.right_angle(A, D, C), geo.right_angle(B, D, C)),
                  because=[geo.altitude_to_hypotenuse, "hABC", "hC"],
                  names="hD hAD hBD"),
        pl.claim(AC**2 == AD * AB, because=[leg_rule, "hABC", "hC", "hD", "hAD"], name="h1"),
        pl.similarly("h1", exchange=(A, B), name="h2"),          # BC² = BD·BA
        pl.claim(AB == AD + DB, because=[geo.segment_addition, "hD"], name="hseg"),
        pl.chain(AC**2 + BC**2, ("=", AD * AB + BD * BA, ["h1", "h2"]),
                 ("=", (AD + DB) * AB, geo.dist_comm), ("=", AB**2, "hseg"))))

print(pythagoras.prose(pythagoras.check()))   # numbered steps, ✔ Checked by Lean
```

* **Precise reasons, read in words**: each step cites facts by name (`geo.similar_AA`); the
  printed proof shows them as the textbook says them ("AA similarity").
  `pl.search_facts("…")` finds a fact by what it says.
* **Fast feedback**: `thm.check()` keeps Lean running and re-checks in seconds;
  `thm.sanity_check()` finds a false step on random numbers before Lean runs.
* **Search once**: `thm.pin()` records which alternative closed each automatic step, so
  later checks do not search again (nine written proofs: 11.5 s → 2.4 s per re-check,
  398 KB → 48 KB of Lean).
* **Failures in the proof's words**: "Step 3, “…”: Lean could not justify it. Still to
  show: … Hint: …".
* **What a textbook leaves implicit** (∠ABC = ∠CBA, |AB| = |BA|, distinct vertices, the order of
  a triangle's vertices) is supplied for you, and checked.
* **Search in Python, checking in Lean**: with `import pyleanx.certifiers`
  (`pip install "pyleanx[certify]"`), steps such as AM–GM, `x/y + y/x ≥ 2`, `∃ y, y² + 2y = 3`
  or `(m − n) ∣ m³ − n³` get a certificate found in Python (a linear program, a solved
  witness, a quotient) that Lean only checks; on 28 test steps Lean proves 28 with
  certificates and 14 without ([Writing a certifier](docs/tutorials/certifiers.md)).

See [examples/pythagoras_similar.py](examples/pythagoras_similar.py),
[examples/euclid_book1.py](examples/euclid_book1.py), the harmonic analysis series
([singular integrals](examples/singular_integrals.py),
[Calderón–Zygmund](examples/calderon_zygmund.py), [Hilbert transform](examples/hilbert_transform.py)),
and the tutorial [Fast feedback and natural steps](docs/tutorials/natural-proofs.md).

## What "verified" means

`result.verified` is `True` only when **all** of these hold:

1. Lean (pinned toolchain `v4.34.1`, pinned Mathlib) accepted the exact generated
   file with no errors in the theorem.
2. An `#print axioms` report was found **at the exact line PyLeanX emitted** for that
   theorem (text printed elsewhere cannot spoof it).
3. Every axiom the proof transitively depends on is allowed by the policy: by default
   only `propext`, `Classical.choice`, `Quot.sound`. `sorryAx`, user axioms, and
   native-evaluation trust (`Lean.ofReduceBool`, …) are rejected.

The result also records the toolchain, Mathlib revision, Lean source, diagnostics with
Python file:line origins, timing, and a reproducibility fingerprint.

Python never decides truth. A mock backend, a symbolic simplifier, a finished tactic
or a zero exit code is never reported as `verified`.

## Install

Requirements: Python ≥ 3.11 and [elan](https://lean-lang.org/install/manual/) (Lean's
toolchain manager).

```bash
pip install pyleanx              # or "pyleanx[interactive]" for step-by-step proof sessions
pyleanx init                     # pinned Lean/Mathlib workspace + `lake exe cache get`
pyleanx doctor                   # check everything
```

From a checkout: `pip install -e ".[dev,interactive,docs]"`. Full instructions, including
managed Windows machines: [docs/install.md](docs/install.md).

If a security policy blocks the generated `pyleanx.exe` launcher (as on some managed
Windows machines), use `python -m pyleanx doctor`, `python -m pyleanx check ...` etc.

In a source checkout, the repository's `lean-project/` is found automatically;
otherwise `pyleanx init` creates `~/.pyleanx/lean-project`. Set `PYLEANX_PROJECT` to
use another workspace. The first `lake exe cache get` downloads several GB of prebuilt
Mathlib; nothing is rebuilt from source.

## Examples

| File | Statement | Tactic |
|---|---|---|
| [examples/square_identity.py](examples/square_identity.py) | (x+y)² = x²+2xy+y² over ℝ | `ring` |
| [examples/square_nonnegative.py](examples/square_nonnegative.py) | x² ≥ 0 over ℝ | `positivity`, `exact sq_nonneg x` |
| [examples/nat_add_zero.py](examples/nat_add_zero.py) | n + 0 = n over ℕ | `simp`, `omega` |
| [examples/implication.py](examples/implication.py) | P → P; a>0 ∧ b>0 ⇒ a+b>0 | `intro`/`exact`, `linarith` |
| [examples/bad_proof.py](examples/bad_proof.py) | false claim / wrong tactic | must be rejected |
| [examples/ai_batch.py](examples/ai_batch.py) | candidate proofs incl. LLM text | batch + JSON |
| [examples/pythagoras_similar.py](examples/pythagoras_similar.py) | Pythagoras by similar triangles | written proof |
| [examples/euclid_book1.py](examples/euclid_book1.py) | Euclid I: angle sums, exterior angle, midsegment | written proofs |
| [examples/calderon_zygmund.py](examples/calderon_zygmund.py) | the Calderón–Zygmund decomposition | written proofs |

```bash
pyleanx show-lean examples/square_identity.py
pyleanx check examples/square_identity.py          # exit 0
pyleanx check examples/bad_proof.py                # exit 1, with diagnostics
pyleanx check examples/implication.py --json       # machine-readable
pyleanx new my_proof.py                            # a template written proof to start from
pyleanx check my_proof.py --watch                  # re-check on every save, in seconds
```

Scripts expose a module-level `THEOREMS` list or a `build()` function. **The CLI
executes the script as ordinary Python; only run scripts you trust.**

## Interactive proving (step by step)

```bash
pip install -e ".[interactive]"     # adds LeanInteract (pinned)
```

```python
s = thm.session()            # persistent Lean REPL; Mathlib loads once (~30 s here)
s.goals                      # ('x y : ℝ\n⊢ (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2',)
s.apply(pl.positivity())     # ❌ "not a positivity goal" — state unchanged
s.peek(pl.ring())            # try without recording
s.apply(pl.ring())           # ✔ no goals — each step takes well under a second once warm
s.undo()                     # step back
s.apply(pl.ring())
s.verify()                   # the ONLY way to get verified: batch Lean run + axiom audit
```

A session is an aid, like a Lean editor's goal view. `s.is_complete` only means the REPL
sees no goals; `s.verify()` turns the recorded tactics into a proof and runs the normal
batch check. Sessions share one REPL per project (`pl.shutdown_sessions()` stops it). In
Jupyter, sessions, goals and step results render as formatted output.

## Decorator syntax, Greek names, LaTeX

```python
@pl.theorem(proof=pl.positivity(), assumptions=lambda α, x: {"hα": α > 0})
def scaled_square(α: pl.Real, x: pl.Real):
    return α * x**2 + α > 0

scaled_square.verify()
scaled_square.to_latex()   # \forall \alpha, x \in \mathbb{R},\quad \alpha > 0 \;\Longrightarrow\; \alpha x^{2} + \alpha > 0
```

- `@pl.theorem` turns a function into a `pl.Theorem`. Parameter annotations give the sorts,
  and the function is called once with fresh symbols. It runs as ordinary Python; it is not
  a source-code compiler.
- Variable names may use Greek letters and subscript digits: `pl.symbol("θ", pl.Real)`,
  `pl.symbol("x₁", pl.Real)`. Python identifiers cannot contain `₁`; write `x1` there
  (it still displays as $x_1$). `λ`, `Π`, `Σ` are rejected because they are Lean syntax.
- `LeanProject(unicode_types=True)` / `--unicode-types` writes `ℝ ℕ ℤ ℚ` instead of
  `Real Nat Int Rat` (and imports the Mathlib notation modules).
- **Jupyter:** expressions render as typeset math, theorems as a typeset statement with
  the Lean source in a collapsible block, and results with ✅/❌. `pl.latex(obj)` returns
  the LaTeX string. LaTeX is display only; Lean only ever sees `to_lean()`.

## Algebra, analysis and plane geometry

```python
from pyleanx import algebra as alg, analysis as an, geometry as geo

alg.am_gm_two("am_gm", a, b)                         # 2ab ≤ a² + b², proof supplied
pl.Theorem("trig", [x], conclusion=an.sin(x)**2 + an.cos(x)**2 == 1,
           proof=pl.exact(an.sin_sq_add_cos_sq(x)))
A, B, C = geo.points("A B C")                        # points of ℝ²
pl.Theorem("angle_sum", [A, B, C], assumptions={"h": B != A},
           conclusion=geo.angle(A, B, C) + geo.angle(B, C, A) + geo.angle(C, A, B) == pl.pi(),
           proof=pl.exact(geo.angle_add_angle_add_angle_eq_pi(C, pl.hyp("h"))))
```

Each module's lemma catalog names declarations checked against the pinned Mathlib; see
[examples/domains.py](examples/domains.py) and the module docstrings for limitations.

## Domain packages

Mathematics beyond the core comes in separate packages built on PyLeanX's public API, the
way torchvision is built on torch. [`pyleanx-analysis`](domains/analysis) brings real and
measure-theoretic analysis: its vocabulary and facts, justification rules for the side
conditions a textbook never writes (|f| is integrable when f is, |f| ≥ 0 a.e., compact
sets have finite measure, …), and numeric checks of functions, derivatives and integrals.
With it, Markov's inequality is a one-step proof:

```python
import pyleanx_analysis as an
from pyleanx_analysis import facts

markov = pl.Theorem("markov_inequality", [f, alpha],
                    assumptions={"hf": an.integrable(f)},
                    conclusion=alpha * an.measure(level) <= an.l1_norm(f),
                    proof=pl.proof(pl.conclude(because=facts.markov)))
```

See [Domain packages](docs/domains.md) for writing one.

## Seeing a Mathlib theorem as Lean states it

```python
pl.infoview(pl.algebra.two_mul_le_add_sq)      # or pl.infoview("name", imports=[...])
```
```
R : Type u
inst✝ : CommSemiring R
...
a b : R
⊢ 2 * a * b ≤ a ^ 2 + b ^ 2
```

This is Lean's own `#check` output laid out like the editor's infoview (no restating, no
proof). CLI: `python -m pyleanx infoview two_mul_le_add_sq --import Mathlib.Algebra.Order.Ring.Unbundled.Basic`.

## Every Mathlib name, no module paths

```python
M = pl.mathlib                                 # 266k names: Lean core, Batteries, Mathlib
thm = pl.Theorem("t", [x], conclusion=pl.Le(0, M.Real.sqrt(x)),
                 proof=pl.exact(M.Real.sqrt_nonneg(x)))   # imports Mathlib.Analysis.Real.Sqrt
M.search("sum range succ")                     # find names; `pyleanx mathlib search …`
```

`pl.ref("name", imports=["Mathlib.Module"])` still works when you want to name the module.

## Any Lean vocabulary, your own definitions, other libraries

```python
V = pl.EuclideanSpace(3)
x, c = pl.var("x", V), pl.var("c", pl.Real)
pl.norm(pl.smul(c, x)) == pl.norm(c) * pl.norm(x)          # ‖c • x‖ = ‖c‖ * ‖x‖

@pl.define(returns=pl.Real)
def q(v: V):
    return pl.sqrt(1 + pl.norm(v)**2)

pl.Theorem("one_le_q", [x], conclusion=pl.Le(1, q(x)), proof=pl.proof(
    pl.unfold(q),
    pl.have("h", pl.Le(1, 1 + pl.norm(x)**2), pl.auto(pl.ref("sq_nonneg")(pl.norm(x)))),
    pl.exact(pl.ref("Real.one_le_sqrt.mpr")("h"))))
```

Functions (`pl.fun`), sums and integrals (`pl.sum`, `pl.integral`), structures
(`@pl.structure`), step-by-step proofs (`pl.have`, `pl.calc`, `pl.induction`, `pl.auto`), and
libraries beyond Mathlib (`pyleanx add`, then `pl.lib.use(...)`), including a check that a
Python statement *is* a library theorem's statement (`thm.same_statement_as(...)`). See
[docs/tutorials/general.md](docs/tutorials/general.md) and
[docs/tutorials/libraries.md](docs/tutorials/libraries.md).

## Reading Lean: one proof, or a whole development

PyLeanX also goes the other way: from Lean to something a person can read.

```py
import pyleanx as pl
from pyleanx.reading import SourceIndex, Blueprint, restructure, restate

p = pl.read_lean("MyProof.lean", "my_theorem")      # Lean elaborates it; PyLeanX reads it
print(p.prose())                                    # the proof's steps, in words

idx = SourceIndex.load("math/lean/OAI", root="math/lean")   # a development, from its text
bp = Blueprint(idx, "OAI.AlternatingNS.alternating")       # what the theorem rests on
bp.to_html("explorer.html")                         # outline, proof graph, every theorem
r = restructure(idx["OAI.AlternatingNS.alternating"], idx) # its proof rewritten in PyLeanX
print(r.script)                                     # pl.obtain(…), pl.cases_with(…), …
r.verify()                                          # Lean checks the rewrite (library built)
# pyleanx blueprint … --verify-all                  # … and every rewrite of the built modules
restate("OAI.AlternatingNS.alternating", idx, unfold=True) # its statement, written out
```

* **A proof in words**: each tactic step with what it introduced, what it cited and, for
  `linarith`/`nlinarith` steps, a certificate found by PyLeanX and replayed by Lean.
* **A development as a whole**, read from the source text in seconds: what its main
  theorems rest on, the parts each one carries alone, an explorer page of the proof graph.
* **Proofs rewritten in PyLeanX**, at every depth: on OpenAI's formalization of universal
  computation in forced Navier–Stokes flows (9,728 theorems), 92% of the proof steps
  become PyLeanX constructs, and Lean has verified the rewrites of all five of its
  declared main theorems and of every theorem (4,070) in the 296 modules they need
  ([case study](docs/case-studies/navier-stokes.md)).

See [Reading a Lean proof](docs/tutorials/reading.md) and
[Explaining a Lean development](docs/tutorials/blueprint.md).

## Theorem bank

`pl.TheoremBank` indexes declarations with the statements Lean reports, searches them
(`bank.search("triangle inequality")`), hands back version-checked lemma references
(`bank.ref(id)`), and stores your verified theorems with their evidence for reuse
(`bank.add_theorem`, `bank.load_with_dependencies`). CLI: `pyleanx bank index|search|show`.
See [examples/theorem_bank.py](examples/theorem_bank.py).

## Proof agents

`pyleanx.agent` lets programs and AI models propose proofs that Lean checks:
`agent.ProofEnv(thm)` (observe/act/undo/verify, plus JSON tool schemas for tool-calling
models), `agent.search_proof(thm, proposer)` (backtracking search; an LLM is just a
proposer), `agent.try_proofs` (no REPL needed), a 13-problem baseline benchmark
(`pyleanx agent bench`), and `pyleanx agent serve` (JSON lines over stdio). However a
script was found, it is **verified only by the batch Lean run and axiom audit**. See
[examples/agent_search.py](examples/agent_search.py).

## For AI and data pipelines

- `pl.verify_all(theorems)` checks many theorems in one Lean process, with a separate
  status, axiom audit and diagnostics for each.
- `VerificationResult.to_dict()/to_json()` and `pyleanx check --json` give a stable
  schema (`schema_version: 1`).
- `pl.raw_tactic("nlinarith [sq_nonneg (x - 1)]")` accepts model-generated tactic
  text, but it is **untrusted**: rejected unless the policy sets
  `allow_raw_tactics=True`, screened for commands/options, and still kernel-checked and
  audited. See [docs/security.md](docs/security.md).
- Diagnostics carry Lean positions, the tactic step that failed, and the Python line
  that created it.

## Notation caveats (read this)

- `==`, `<`, `<=`, … build **propositions**. Expressions have no truth value: `if x == 0:`,
  `and`, `or`, `not`, chained `0 <= x <= 1`, builtin `min`/`max` raise
  `SymbolicTruthValueError`. Use `pl.And/pl.Or/pl.Not` (or `&`, `|`, `~`),
  `pl.And(0 <= x, x <= 1)`, `pl.min/pl.max`.
- Expressions are unhashable (no dict keys/sets); compare with `a.same_structure(b)`.
- Python reflects comparisons with a literal on the left: `0 <= x` is rendered `x ≥ 0`
  (the same proposition in Lean).
- No Python floats: `0.1` is not exact. Use `pl.real("0.1")` or `pl.rat(1, 10)`.
  `2/3` is evaluated by Python *before* PyLeanX sees it; write `pl.rat(2, 3)`.
- No implicit coercions: `n + x` with `n : Nat`, `x : Real` is an error; write
  `pl.cast(n, pl.Real) + x`.
- `Nat` subtraction truncates and `/` on `Nat`/`Int` is floor division, exactly as in Lean.
- PyLeanX is not a general Python-to-Lean compiler; arbitrary Python functions are not
  translated.
- A kernel check certifies the **generated Lean statement**. Whether that statement
  faithfully captures the informal theorem you had in mind is your responsibility:
  always read `thm.to_lean()`.

## Documentation

The full documentation is at <https://vizpageai.github.io/pyleanx/>. In this repository:

- Tutorials: [first theorem](docs/tutorials/first-theorem.md),
  [using Mathlib](docs/tutorials/mathlib.md), [interactive proving](docs/tutorials/interactive.md),
  [checking derivations](docs/tutorials/scientists.md), [proof agents](docs/tutorials/ai.md)
- [docs/api.md](docs/api.md): API guide
- [docs/architecture.md](docs/architecture.md): design and trust pipeline
- [docs/security.md](docs/security.md): trust model, raw tactics, sandboxing
- [docs/troubleshooting.md](docs/troubleshooting.md)
- [docs/roadmap.md](docs/roadmap.md): milestones, test evidence, blockers
- [docs/stability.md](docs/stability.md): versioning and deprecation policy
- [IMPLEMENTATION_PLAN.md](IMPLEMENTATION_PLAN.md): the engineering specification

## Contributing, security, citing

Contributions are welcome: see [CONTRIBUTING.md](CONTRIBUTING.md) and the
[Code of Conduct](CODE_OF_CONDUCT.md). Report soundness problems privately as described in
[SECURITY.md](SECURITY.md). If you use PyLeanX in research, please cite it
([CITATION.cff](CITATION.cff)) together with Lean 4 and Mathlib.

## License

MIT. See [LICENSE](LICENSE). (Lean 4 and Mathlib are Apache-2.0; they are dependencies, not bundled.)
