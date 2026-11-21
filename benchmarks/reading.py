"""How well does pyleanx.reading explain real Lean proofs? Measured on cached readings.

For each theorem read by ``pl.read_lean`` (cached under ``<project>/.pyleanx/read``):
whether the reading is exact (Lean accepted it, standard axioms), how many steps there are
and how many could not be classified ("other"), how many automation steps there are and how
many were explained by a certificate or ``simp?`` that Lean replayed, and whether the proof
could be rewritten as a PyLeanX script. No Lean run: read the files first, e.g.

    python -m pyleanx read File.lean --minimal-imports
    python benchmarks/reading.py [--project lean-project] [--filter OAI.]
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from pyleanx.reading.automation import CERTIFIED
from pyleanx.reading.rewrite import rewrite
from pyleanx.reading.session import from_record


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--project", default="lean-project")
    ap.add_argument("--filter", default="")
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()
    rows: dict[str, dict] = {}
    for f in sorted(Path(args.project, ".pyleanx", "read").glob("*.json"),
                    key=lambda f: f.stat().st_mtime):
        raw = json.loads(f.read_text(encoding="utf-8"))
        for rec in raw.get("theorems", []):
            if args.filter not in rec["name"]:
                continue
            p = from_record(rec)
            visible = [s for s in p.steps if s.kind not in ("noise", "rule")]
            auto = [s for s in visible if s.closes and (s.tactic in CERTIFIED or
                                                        s.tactic in ("simp", "simp_all"))]
            try:
                rewrite(p)
                rewritable = True
            except Exception:  # noqa: BLE001 - reported as not rewritable
                rewritable = False
            rows[p.name] = {
                "exact": p.exact, "steps": len(visible),
                "other": sum(s.kind == "other" for s in visible),
                "automation": len(auto),
                "explained": sum(s.index in p.explanations for s in auto),
                "rewritable": rewritable}
    if args.json:
        print(json.dumps(rows, indent=1))
        return 0
    print(f"{'theorem':58s} exact steps other auto expl rewrite")
    for n, r in rows.items():
        print(f"{n[-58:]:58s} {'yes' if r['exact'] else 'NO':>5} {r['steps']:5d} "
              f"{r['other']:5d} {r['automation']:4d} {r['explained']:4d} "
              f"{'yes' if r['rewritable'] else 'no':>7}")
    tot = {k: sum(int(r[k]) for r in rows.values()) for k in
           ("exact", "steps", "other", "automation", "explained", "rewritable")}
    print(f"{'total (' + str(len(rows)) + ' theorems)':58s} {tot['exact']:5d} {tot['steps']:5d} "
          f"{tot['other']:5d} {tot['automation']:4d} {tot['explained']:4d} "
          f"{tot['rewritable']:7d}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
