"""Lean checks every rewritten proof of a development, module by module.

    idx = SourceIndex.load("math/lean/OAI", root="math/lean")
    rows = verify_modules(idx, log="rewrites.jsonl")
    summary(rows)        # {'theorems': 2731, 'verified': 2731, 'rejected': 0, ...}

:func:`~pyleanx.reading.structure.restructure` rewrites a proof from its source text; that
the rewrite *is* a proof is for Lean to say. This module asks it for every theorem of the
modules that are built (``pyleanx add … --narrow-imports``), one Lean process per module,
and records one row per theorem: verified or rejected, the axioms, Lean's first errors.
With ``log=`` the rows are appended to a JSON-lines file as each module finishes, and a
later call skips the modules already there: a long run can be stopped and resumed.

It is also how the rewriter is tested on real mathematics: every rejection so far was a
defect of the rewriting (a binder kind, a namespace, a tactic's argument), found here.
Theorems that are private to their file, or cite private lemmas, cannot be stated outside
it and are counted as skipped.
"""

from __future__ import annotations

import json
import time
from collections.abc import Callable, Iterable
from pathlib import Path
from typing import Any

from .source import SourceIndex
from .structure import restructure, verify_rewrites


def built_modules(project: object = None) -> set[str]:
    """Modules of the project's vendored libraries whose compiled file is recorded."""
    from ..libs import list_libraries
    from ..project import find_project

    proj = find_project(project)  # type: ignore[arg-type]
    out: set[str] = set()
    for lib in list_libraries(proj):
        stamps = lib.root_dir(proj.path) / "build-stamps.json"
        try:
            out |= set(json.loads(stamps.read_text(encoding="utf-8")))
        except (OSError, ValueError):
            continue
    return out


def verify_modules(index: SourceIndex, project: object = None, *,
                   modules: Iterable[str] | None = None, log: str | Path | None = None,
                   timeout: float = 3000, progress: Callable[[str], None] | None = print
                   ) -> list[dict[str, Any]]:
    """Rewrite and Lean-check every theorem of ``modules`` (default: the modules of
    ``index`` that are built). One row per theorem::

        {"module", "theorem", "verified", "status", "axioms", "constructs", "steps", "errors"}

    ``status`` is Lean's verdict (``verified``, ``rejected``, …), ``skipped (private)`` for
    a theorem that cannot be stated outside its file, or ``not checked`` when the module's
    Lean process failed. ``log``: a JSON-lines file to append to and to resume from."""
    path = Path(log) if log is not None else None
    rows: list[dict[str, Any]] = []
    if path is not None and path.exists():
        rows = [json.loads(ln) for ln in path.read_text(encoding="utf-8").splitlines()
                if ln.strip()]
    done = {r["module"] for r in rows}
    by_module: dict[str, list[Any]] = {}
    for d in index:
        if d.kind == "theorem":
            by_module.setdefault(d.module, []).append(d)
    wanted = list(modules) if modules is not None else None
    for module in sorted(by_module):
        ready = built_modules(project) if wanted is None else set(wanted)   # read again:
        if module in done or module not in ready:                          # a build may run
            continue
        batch, new = [], []
        for d in by_module[module]:
            row: dict[str, Any] = {"module": module, "theorem": d.name, "verified": False,
                                   "status": "", "axioms": [], "errors": []}
            new.append(row)
            try:
                r = restructure(d, index)
            except Exception as exc:  # noqa: BLE001 - recorded, the run goes on
                row.update(status="not rewritten", errors=[f"{type(exc).__name__}: {exc}"[:400]])
                continue
            row["constructs"], row["steps"] = r.coverage()
            if d.private or any("private" in n for n in r.notes):
                row["status"] = "skipped (private)"
                continue
            batch.append((row, r))
        started = time.monotonic()
        try:
            results = verify_rewrites([r for _, r in batch], project, timeout=timeout) \
                if batch else []
        except Exception as exc:  # noqa: BLE001 - recorded, the run goes on
            for row, _ in batch:
                row.update(status="not checked", errors=[f"{type(exc).__name__}: {exc}"[:400]])
            results = []
        for (row, _), v in zip(batch, results, strict=False):
            row.update(verified=bool(v.verified), status=v.status.value,
                       axioms=list(v.axioms or []),
                       errors=[str(d)[:400] for d in v.diagnostics
                               if getattr(d, "severity", "") == "error"][:4])
        rows.extend(new)
        if path is not None:
            with path.open("a", encoding="utf-8") as f:
                for row in new:
                    f.write(json.dumps(row, ensure_ascii=False) + "\n")
        if progress is not None:
            ok = sum(r["verified"] for r in new)
            checked = sum(r["status"] != "skipped (private)" for r in new)
            progress(f"{module}: {ok} of {checked} verified "
                     f"({time.monotonic() - started:.0f} s)")
    return rows


def summary(rows: Iterable[dict[str, Any]]) -> dict[str, Any]:
    """Counts over the rows of :func:`verify_modules`."""
    rows = list(rows)
    checked = [r for r in rows if r["status"] != "skipped (private)"]
    axioms = sorted({a for r in rows for a in r.get("axioms", [])})
    return {
        "modules": len({r["module"] for r in rows}),
        "theorems": len(checked),
        "verified": sum(r["verified"] for r in checked),
        "rejected": [r["theorem"] for r in checked if not r["verified"]],
        "skipped_private": len(rows) - len(checked),
        "constructs": sum(r.get("constructs", 0) for r in checked),
        "steps": sum(r.get("steps", 0) for r in checked),
        "axioms": axioms,
    }


__all__ = ["built_modules", "summary", "verify_modules"]
