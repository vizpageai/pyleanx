"""OpenAI's forced Navier–Stokes computation, explained from its Lean source.

The development (result 376 of github.com/openai/math, ``lean/docs/376.md``) constructs
smooth forces for incompressible Navier–Stokes flows that make a fluid compute: a particle
enters a fixed region, or the velocity field passes a fixed test, exactly when a given
Turing machine halts. It is about 10,000 theorems in 1,000 files, and it has not one main
theorem but many. This script reads it the way one reads an unfamiliar large repository:

1. **Survey**: what is there; is anything left unproved (``sorry``, axioms).
2. **What it proves**: the theorems its authors declare (comparator challenges), each
   compared with its challenge statement, then the theorems that together need most of
   the development (:meth:`SourceIndex.cover`).
3. **One blueprint of all of them**: the outline, with what each main theorem alone
   carries and what they share.
4. **Proofs rewritten in PyLeanX**, top level first (:func:`restructure`).
5. **The explorer page**: the proof graph, each theorem's dependencies, statement, proof
   in words, PyLeanX rewrite and Lean source.

Without ``--verify`` nothing here runs Lean: everything is read from the source text, so
it takes about a minute. Lean checked the development when its authors built it; this is
a map of what it checked. ``--verify`` has Lean check the rewrite of the theorem shown
(``--show``), with its axiom audit; the modules of that theorem must be built first:

    pyleanx add oai https://github.com/openai/math --rev <commit> --subdir lean \
        --module OAI.MathematicalPhysics.AlternatingFlow.Main --narrow-imports

    git clone --filter=blob:none --sparse https://github.com/openai/math
    python examples/navier_stokes_explorer.py --oai math/lean --html ns.html
"""

from __future__ import annotations

import argparse
import os
import time
from pathlib import Path
from typing import Any

from pyleanx.reading import Blueprint, SourceIndex, restate, restructure
from pyleanx.reading.comparator import compare_statements, read_challenges

#: the folders of the repository this development lives in (and what they import)
PARTS = ["OAI/MathematicalPhysics", "OAI/Analysis/NavierStokes", "OAI/Analysis/BoxTransport",
         "OAI/Analysis/PeriodicLattice", "OAI/Analysis/AffineBernstein"]
TITLE = "Forced Navier–Stokes computation"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--oai", default=os.environ.get("OAI_MATH_LEAN", ""),
                    help="the `lean` directory of a checkout of github.com/openai/math")
    ap.add_argument("--html", help="write the explorer page here")
    ap.add_argument("--detail", type=int, default=400,
                    help="--html: proofs, rewrites and sources for the N largest parts")
    ap.add_argument("--markdown", help="write the blueprint page here")
    ap.add_argument("--show", default="OAI.AlternatingNS.alternating",
                    help="the theorem whose rewrite is printed")
    ap.add_argument("--verify", action="store_true",
                    help="Lean checks the rewrite and the restatement of --show and of every "
                         "declared main theorem whose modules are built (`pyleanx add … "
                         "--module <its module> --narrow-imports`)")
    ap.add_argument("--timeout", type=float, default=3000.0, help="--verify: seconds")
    args = ap.parse_args()
    if not args.oai:
        ap.error("give --oai <checkout>/lean (or set OAI_MATH_LEAN)")
    lean = Path(args.oai)
    paths = [lean / p for p in PARTS if (lean / p).exists()]

    # ---- 1. survey
    t0 = time.time()
    idx = SourceIndex.load(*paths, root=lean)
    ov = idx.overview()
    print(f"1. {ov['files']} files, {ov['declarations']} declarations, {ov['lines']:,} lines: "
          + ", ".join(f"{v} {k}" for k, v in ov["kinds"].items()))
    print(f"   sorry/admit in proofs: {len(ov['sorry'])}; axioms declared: "
          f"{len(ov['axioms'])}   ({time.time() - t0:.0f} s)")

    # ---- 2. what it proves
    print("\n2. The theorems the authors declare (comparator challenges):")
    challenges = read_challenges(lean / "ComparatorChallenges")
    targets: list[str] = []
    for r in compare_statements(challenges, idx):
        if not r.found:
            continue       # a challenge of another development
        print(f"   {r.challenge}: {r.theorem}"
              + ("  [same text as its challenge]" if r.same_text else "  [TEXT DIFFERS]"))
        if r.theorem not in targets:
            targets.append(r.theorem)
    declared = list(targets)
    print("   Theorems that together need most of it (theorems needed, theorems added):")
    for name, need, add in idx.cover("NavierStokes", k=10):
        print(f"   {name}  ({need}, +{add})")
        if name not in targets:
            targets.append(name)

    # ---- 3. one blueprint of all of them
    bp = Blueprint(idx, targets, title=TITLE)
    st = bp.stats()
    print(f"\n3. {len(targets)} main theorems need {st['theorems']} theorems and "
          f"{st['definitions']} definitions in {st['files']} files ({st['lines']:,} lines); "
          f"chains of citations up to {st['depth']} deep.")
    print("   The outline (share of all lines only this part carries):")
    for it in bp.outline(depth=1, min_share=0.02):
        if it.level:
            mark = "*" if it.name in targets else " "
            print(f"   {mark} {bp.nodes[it.name].short}  [{100 * it.share:.0f}%, "
                  f"{it.lines} lines]")
    print("   (* a main theorem; the others are parts that several main theorems share)")

    # ---- 4. proofs rewritten in PyLeanX
    t0 = time.time()
    done = steps = total = 0
    failed: list[str] = []
    for n in bp.nodes.values():
        if n.decl.kind != "theorem":
            continue
        try:
            a, b = restructure(n.decl, idx).coverage()
        except Exception as e:  # noqa: BLE001 - reported
            failed.append(f"{n.name}: {e}")
            continue
        done, steps, total = done + 1, steps + a, total + b
    print(f"\n4. {done} of {done + len(failed)} proofs rewritten in PyLeanX, at every depth "
          f"({steps:,} of {total:,} steps as PyLeanX constructs, the rest kept as Lean "
          f"text; {time.time() - t0:.0f} s; checked by Lean with --verify).")
    for f in failed[:5]:
        print("   not rewritten:", f)
    print(f"\n   {args.show}, rewritten:\n")
    shown = bp.restructure(args.show)
    print(shown.script)

    # what it states: the definition in its conclusion written out, and the definitions
    # that statement is written in (the model: read these to know what is claimed)
    stated = restate(args.show, idx, unfold=True, name=f"{idx[args.show].short}_stated")
    if stated.unfolded:
        print(f"\n   {args.show}, with {stated.unfolded[0]} written out:\n")
        print(stated.script)
    print("   The definitions this statement is written in:")
    for d in stated.definitions(idx):
        body = " ".join(d.body.split())
        print(f"     {d.kind} {d.short} {' '.join(d.binders.split())}".rstrip()
              + (f" := {body[:150]}{'…' if len(body) > 150 else ''}" if body else ""))

    def lean_says(name: str, what: str, v: Any) -> None:
        axioms = ", ".join(v.axioms) if v.axioms is not None else "not audited"
        print(f"   Lean: {name} {what}: verified={v.verified} ({v.status.value}); "
              f"axioms: {axioms}")
        for d in v.diagnostics[:10]:
            if getattr(d, "severity", "") == "error":
                print("    ", d)

    if args.verify:
        # every declared main theorem whose modules are built: its rewritten proof, and its
        # statement as PyLeanX states it (the definition in the conclusion written out)
        from pyleanx.reading.audit import built_modules
        from pyleanx.reading.structure import verify_rewrites

        built = built_modules()
        print()
        for name in dict.fromkeys([args.show, *declared]):
            if idx[name].module not in built:
                print(f"   {name}: its module is not built (pyleanx add … --module "
                      f"{idx[name].module} --narrow-imports --extend)")
                continue
            r = bp.restructure(name)
            done_, total_ = r.coverage()
            lean_says(name, f"rewritten ({done_} of {total_} steps as PyLeanX constructs)",
                      verify_rewrites([r], timeout=args.timeout)[0])
            s = restate(name, idx, unfold=True, name=f"{idx[name].short}_stated")
            lean_says(name, "stated" + (" (written out)" if s.unfolded else ""),
                      s.verify(timeout=args.timeout))

    # ---- 5. the pages
    if args.markdown:
        Path(args.markdown).write_text(bp.to_markdown(depth=2), encoding="utf-8")
        print(f"wrote {args.markdown}")
    if args.html:
        t0 = time.time()
        page = bp.to_html(args.html, detail=args.detail)
        print(f"5. wrote {args.html} ({len(page) / 1e6:.1f} MB, {time.time() - t0:.0f} s): "
              "open it in a browser")


if __name__ == "__main__":
    main()
