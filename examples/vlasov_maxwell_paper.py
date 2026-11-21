"""OpenAI's relativistic Vlasov–Maxwell paper, read with PyLeanX on top of its Lean proof.

Three things, none of which re-implements OpenAI's 90,000 lines of Lean:

1. **The proof explained.** A blueprint of the whole development, computed from its source
   (``pyleanx.reading.Blueprint``): the main theorem in words, what its statement means,
   the outline of the proof (each part with the share of the development only it needs),
   each lemma with its proof as steps, and the paper's statements matched to the lemmas.
2. **The paper's statements as PyLeanX theorems that cite OpenAI's proofs**
   (``pyleanx.reading.restate``): each statement written from the Lean declaration, its
   proof ``exact OAI.RVM.<lemma> …``. With the library built, Lean checks each citation
   and that the PyLeanX statement *is* OpenAI's (``same_statement``).
3. **OpenAI's proofs rewritten in PyLeanX** (``pyleanx.reading.restructure``): each proof's
   top-level steps as PyLeanX constructs (``pl.obtain``, ``pl.claim``, ``pl.apply``, …)
   citing OpenAI's lemmas by full name, each step's own proof kept as Lean text. With the
   library built, Lean checks the rewritten proofs.
4. **The key elementary steps, proved in PyLeanX** (Mathlib only): the closing of the
   bootstrap (the paper's ``eq:closure-improvement``) and the dichotomy behind
   "no blow-up at dyadic times" (the proof of ``thm:global``), as written proofs whose
   arithmetic steps carry certificates that Lean replays.

Setup (once):

    git clone https://github.com/openai/math        # at 4eaee87; the paper's LaTeX is in
                                                     # preprints/Global-classical-…/
    python -m pyleanx add oai https://github.com/openai/math \\
        --rev 4eaee87548250b2682affda7d05d947c05554bae --subdir lean --narrow-imports \\
        --module ComparatorChallenges.VlasovMaxwell \\
        --module OAI.Analysis.VlasovMaxwell.Model \\
        --module OAI.Analysis.VlasovMaxwell.Continuation.IncrementBootstrap \\
        --module OAI.Analysis.VlasovMaxwell.Maxwell.ExtendedField \\
        --module OAI.Analysis.VlasovMaxwell.Retarded.VolterraMajorant \\
        --lean-option autoImplicit=false

``--narrow-imports`` builds these 11 of the 207 modules with only the Mathlib modules each
uses (OpenAI's files ``import Mathlib``, which loads all of it). The main theorem needs 206
modules; its restatement is printed, and checked only where that library is built.

Run:

    python examples/vlasov_maxwell_paper.py --oai math/lean --paper math/preprints/…/main.tex
    python examples/vlasov_maxwell_paper.py … --verify          # Lean checks (minutes)
    python examples/vlasov_maxwell_paper.py … --markdown bp.md  # the whole blueprint page
    python examples/vlasov_maxwell_paper.py … --html vm.html     # the interactive explorer
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path

import pyleanx as pl
from pyleanx.reading import Blueprint, SourceIndex, restate, restructure
from pyleanx.reading.notation import register_notation
from pyleanx.reading.paper import Paper
from pyleanx.reading.structure import verify_rewrites

MAIN = "OAI.RVM.global_classical_solution"
DEVELOPMENT = "OAI/Analysis/VlasovMaxwell"

#: the paper's statements and the Lean theorems that prove them (links given by us, the
#: blueprint's authors; PyLeanX checks that both sides exist, not that they agree)
LINKS = {
    "global_classical_solution": "thm:global",
    "Admissible.population_increment": "prop:increment",
    "global_classical_of_uniform_prefix_momentum": "prop:continuation",
    "no_bounded_doubling_times": "proof:thm:global",
    "closure_coefficient_bound": "eq:closure-improvement",
    "exists_tame_volterra_majorant": "cont:tame",
}

#: paper statement -> OpenAI theorem, restated in PyLeanX (the proof cites OpenAI's)
RESTATE = [
    ("thm:global", "global_classical_solution", "paper_global_classical_solution"),
    ("prop:increment", "Admissible.population_increment", "paper_signed_increments"),
    ("proof:thm:global", "no_bounded_doubling_times", "paper_no_blowup_at_doubling_times"),
    ("proof:thm:global", "doubling_interval_lower_bound", "paper_doubling_interval_bound"),
    ("proof:thm:global", "doubling_log_bound", "paper_doubling_log_bound"),
    ("proof:thm:global", "no_bounded_harmonic_gaps", "paper_harmonic_gaps"),
    ("proof:thm:global", "q_lipschitz", "paper_q_one_lipschitz"),
    ("cont:tame", "exists_tame_volterra_majorant", "paper_tame_volterra_majorant"),
]

# how OpenAI's names read in the explanations (a reading aid; the Lean text is kept)
for lean, text in {"OAI.RVM.q": "q", "Real.sqrt": "√"}.items():
    register_notation(lean, text)


def key_ideas() -> list[pl.Theorem]:
    """The paper's elementary key steps, proved in PyLeanX (Mathlib only)."""
    from pyleanx.certifiers import enable

    enable()
    C, M, A, P, S, I = (pl.var(n, pl.Real) for n in ["C", "M", "A", "P", "S", "I"])  # noqa: E741
    sA, sI = pl.sqrt(A), pl.sqrt(I)
    # §Closure: with B(I) = M·P·√I + A·I·S (S = P²L/w), the restored edges and the bulk
    # bound give at most B(I)/4, for M ≥ 8C and A ≥ max(16CM, 256C²); η = 1/256.
    closure = pl.Theorem(
        "vm_closure_improvement", [C, M, A, P, S, I],
        assumptions={"hC": pl.Le(0, C), "hM": pl.Le(0, M), "hA": pl.Le(0, A),
                     "hP": pl.Le(0, P), "hS": pl.Le(0, S), "hI": pl.Le(0, I),
                     "hCM": pl.Le(8 * C, M), "hCA": pl.Le(16 * C * M, A),
                     "hC2A": pl.Le(256 * C ** 2, A)},
        conclusion=pl.Le(C * (P * sI + (M + sA) * I * S)
                         + 2 * (M * P * (sI / 16) + A * (I / 256) * S),
                         (M * P * sI + A * I * S) / 4),
        proof=pl.proof(
            pl.claim(pl.Le(16 * C, sA), because=["hC2A", "hC", "hA"], name="h16",
                     note="256·C² ≤ A, so 16·C ≤ √A"),
            pl.claim(pl.Le(C * sA, A / 16), because=["h16", "hA"], name="hCs"),
            pl.claim(pl.Le(C + M / 8, M / 4), because=["hCM"], name="h1"),
            pl.claim(pl.Le(C * (M + sA) + A / 128, A / 4), because=["hCA", "hCs", "hA"],
                     name="h2"),
            pl.claim(pl.Le(0, P * sI), because=["hP"], name="hPI"),
            pl.claim(pl.Le(0, I * S), because=["hI", "hS"], name="hIS"),
            pl.claim(pl.Le((C + M / 8) * (P * sI), (M / 4) * (P * sI)),
                     because=["h1", "hPI"], name="hp", note="the √I part"),
            pl.claim(pl.Le((C * (M + sA) + A / 128) * (I * S), (A / 4) * (I * S)),
                     because=["h2", "hIS"], name="hq", note="the I·S part"),
            pl.conclude(because=["hp", "hq"])))
    # Proof of thm:global: if 2^{n-1} ≤ a·√Δ + b·Δ, one of the two terms is at least half.
    a, b, D, X = (pl.var(n, pl.Real) for n in ["a", "b", "D", "X"])
    half = pl.Le(X / 2, a * pl.sqrt(D))
    dichotomy = pl.Theorem(
        "vm_increment_dichotomy", [a, b, D, X],
        assumptions={"ha": pl.Lt(0, a), "hb": pl.Lt(0, b), "hD": pl.Le(0, D),
                     "hX": pl.Lt(0, X), "h": pl.Le(X, a * pl.sqrt(D) + b * D)},
        conclusion=pl.Or(half, pl.Le(X / 2, b * D)),
        proof=pl.proof(pl.cases_on(
            pl.case(half, pl.conclude(because=["h1"]), name="h1"),
            pl.case(pl.Not(half), pl.conclude(because=["h", "h2"]), name="h2"))))
    return [closure, dichotomy]


def built_modules() -> set[str]:
    try:
        return {m for lib in pl.libs.list_libraries() for m in lib.modules}
    except Exception:  # noqa: BLE001 - no project: nothing is built
        return set()


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--oai", default=os.environ.get("OAI_MATH_LEAN", ""),
                    help="the lean/ directory of a checkout of openai/math")
    ap.add_argument("--paper", default=os.environ.get("OAI_VM_PAPER", ""),
                    help="the paper's main.tex")
    ap.add_argument("--verify", action="store_true", help="run the Lean checks")
    ap.add_argument("--markdown", help="write the blueprint page here")
    ap.add_argument("--html", help="write the interactive explorer page here")
    ap.add_argument("--depth", type=int, default=2)
    args = ap.parse_args()

    # 1. the proof explained
    if args.oai:
        idx = SourceIndex.load(Path(args.oai) / DEVELOPMENT, root=args.oai)
    else:   # the vendored modules only (pyleanx add …)
        from pyleanx.project import find_project

        src = find_project().path / ".pyleanx" / "libs" / "oai" / "src"
        idx = SourceIndex.load(src / DEVELOPMENT, root=src)
        print(f"(no --oai checkout: indexing the {len(idx.files)} vendored modules only)")
    paper = Paper.from_tex(args.paper) if args.paper else None
    target = MAIN if MAIN in idx else idx.find("no_bounded_doubling_times")
    links = {k: v for k, v in LINKS.items() if k in idx} if paper else {}
    bp = Blueprint(idx, target, paper=paper, links=links)
    st = bp.stats()
    print(f"\n== 1. {bp.nodes[bp.target].short}: {st['theorems']} theorems, {st['files']} "
          f"files, {st['lines']} lines, chains up to {st['depth']} deep")
    print(bp.nodes[bp.target].words())
    print("\nThe structure of the proof:")
    for it in bp.outline(args.depth):
        via = "".join(f" ⇐ {bp.nodes[v].short}" for v in it.via)
        print(f"{'  ' * it.level}{bp.nodes[it.name].short}{via}  [{100 * it.share:.0f}%]")
    if args.markdown:
        Path(args.markdown).write_text(bp.to_markdown(depth=args.depth), encoding="utf-8")
        print(f"(blueprint page written to {args.markdown})")
    if args.html:
        bp.to_html(args.html)
        print(f"(explorer page written to {args.html}; open it in a browser)")

    # 2. the paper's statements, citing OpenAI's proofs
    print("\n== 2. The paper's statements as PyLeanX theorems citing OpenAI's proofs")
    built = built_modules()
    restated = []
    for label, lean, name in RESTATE:
        if lean not in idx:
            continue
        r = restate(idx[lean], name=name, paper=label)
        restated.append(r)
        mark = "built" if r.decl.module in built else "not built here"
        print(f"\n[{label}] {name}  (cites {r.citation}; {mark})\n  {r.words}")
    checkable = [r for r in restated if r.decl.module in built]
    if args.verify and checkable:
        # one Lean process for every citation; then each statement against OpenAI's, by rfl
        results = pl.verify_all([r.theorem for r in checkable])
        for r, v in zip(checkable, results, strict=True):
            same = r.same_statement()
            print(f"  Lean: {r.theorem.name}: citation verified={v.verified}; "
                  f"same statement as {r.citation}={bool(same)}")

    # 3. OpenAI's proofs rewritten in PyLeanX
    print("\n== 3. OpenAI's proofs rewritten in PyLeanX (top-level structure)")
    print(bp.restructure(bp.target).script)
    rewrites = []
    for d in idx:
        if d.kind == "theorem" and d.module in built and not d.private:
            try:
                rewrites.append(restructure(d, idx))
            except ValueError as e:        # a statement PyLeanX cannot write yet
                print(f"  not rewritten: {d.short}: {e}")
    if rewrites:
        a = sum(r.coverage()[0] for r in rewrites)
        b = sum(r.coverage()[1] for r in rewrites)
        print(f"{len(rewrites)} theorems of the built modules rewritten; {a} of {b} steps "
              "as PyLeanX constructs")
        if args.verify:
            ok = sum(bool(v.verified) for v in verify_rewrites(rewrites))
            print(f"  Lean: {ok} of {len(rewrites)} rewritten proofs verified")

    # 4. the key elementary steps, proved in PyLeanX
    print("\n== 4. Key steps proved in PyLeanX (Mathlib only)")
    keys = key_ideas()
    for thm in keys:
        print(f"\n{thm.name}:")
        print(thm.prose() if hasattr(thm, "prose") else thm.to_lean())
    if args.verify:
        for thm, v in zip(keys, pl.verify_all(keys), strict=True):
            print(f"  Lean: {thm.name}: verified={v.verified}")


if __name__ == "__main__":
    main()
