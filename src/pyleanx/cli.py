"""``pyleanx`` command-line interface.

Trust model: ``show-lean``, ``compile`` and ``check`` *execute* the given Python
script (it is ordinary Python, not sandboxed). Only run scripts you trust.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import platform
import re
import runpy
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

from . import __version__
from .backend.cache import ResultCache
from .backend.subprocess_backend import verify_all
from .errors import ProjectError, PyLeanXError
from .project import USER_PROJECT, LeanProject, find_project, write_template
from .render.lean import render_module
from .theorem import Theorem


def _utf8_stdout() -> None:
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8")  # type: ignore[union-attr]
        except (AttributeError, ValueError):  # pragma: no cover
            pass


def load_theorems(script: str) -> list[Theorem]:
    """Run a trusted script and collect ``THEOREMS`` or ``build()``."""
    path = Path(script)
    if not path.is_file():
        raise PyLeanXError(f"script not found: {script}")
    namespace = runpy.run_path(str(path), run_name="__pyleanx__")
    if "build" in namespace and callable(namespace["build"]):
        thms = namespace["build"]()
    elif "THEOREMS" in namespace:
        thms = namespace["THEOREMS"]
    else:
        raise PyLeanXError(
            f"{script} must define a module-level list THEOREMS or a function build() "
            "returning a list of pl.Theorem"
        )
    if isinstance(thms, Theorem):
        thms = [thms]
    thms = list(thms)
    for t in thms:
        if not isinstance(t, Theorem):
            raise PyLeanXError(f"{script}: expected pl.Theorem objects, got {t!r}")
    return thms


def _project_from(args: argparse.Namespace) -> LeanProject:
    proj = find_project(getattr(args, "project", None))
    if getattr(args, "timeout", None):
        proj = proj.with_(timeout=args.timeout)
    if getattr(args, "mathlib_imports", False):
        proj = proj.with_(import_mode="mathlib")
    if getattr(args, "unicode_types", False):
        proj = proj.with_(unicode_types=True)
    return proj


# ------------------------------------------------------------------------------ init
def cmd_init(args: argparse.Namespace) -> int:
    target = Path(args.directory).expanduser().resolve() if args.directory else USER_PROJECT
    written = write_template(target, overwrite=args.force)
    for p in written:
        print(f"wrote {p}")
    print(f"Lean project: {target}")
    if args.no_cache_get:
        print("skipping `lake exe cache get` (--no-cache-get)")
        return 0
    lake = shutil.which("lake")
    if lake is None:
        print("error: `lake` not found; install elan: https://lean-lang.org/install/manual/",
              file=sys.stderr)
        return 1
    print("running `lake exe cache get` (downloads prebuilt Mathlib; may take a while)...")
    rc = subprocess.run([lake, "exe", "cache", "get"], cwd=target, check=False).returncode
    if rc != 0:
        print(f"error: `lake exe cache get` exited with {rc}", file=sys.stderr)
        return rc
    print(f"done. Use it with PYLEANX_PROJECT={target} (found automatically if it is the "
          f"default {USER_PROJECT}).")
    return 0


# ------------------------------------------------------------------------------ doctor
def _version_of(argv: list[str], cwd: Path | None = None) -> str | None:
    try:
        out = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, timeout=120,
                             check=False)
    except (OSError, subprocess.TimeoutExpired):
        return None
    text = (out.stdout or out.stderr).strip()
    return text.splitlines()[0] if out.returncode == 0 and text else None


def cmd_doctor(args: argparse.Namespace) -> int:
    ok = True
    checks: list[tuple[str, bool, str]] = []

    def check(name: str, passed: bool, detail: str) -> None:
        nonlocal ok
        ok = ok and passed
        checks.append((name, passed, detail))

    check("python", sys.version_info >= (3, 11), f"{platform.python_version()} ({sys.executable})")
    check("pyleanx", True, __version__)
    for tool in ("elan", "lake", "lean"):
        exe = shutil.which(tool)
        check(f"{tool} on PATH", exe is not None,
              exe or "missing: install elan from https://lean-lang.org/install/manual/")
    proj = find_project(args.project)
    check("project path", proj.path.is_dir(),
          f"{proj.path}" + ("" if proj.path.is_dir() else "  (run `pyleanx init`)"))
    if proj.path.is_dir():
        try:
            proj.validate()
            check("project files", True, "lean-toolchain, lakefile.toml, lake-manifest.json")
        except ProjectError as exc:
            check("project files", False, str(exc))
        pin = proj.toolchain
        check("pinned toolchain", pin is not None, pin or "missing lean-toolchain")
        mrev = proj.mathlib_revision
        check("pinned mathlib", mrev is not None, mrev or "not in manifest")
        lakefile = proj.path / "lakefile.toml"
        if lakefile.exists() and mrev:
            m = re.search(r'rev\s*=\s*"([0-9a-f]+)"', lakefile.read_text(encoding="utf-8"))
            same = bool(m and m.group(1) == mrev)
            check("lakefile/manifest agree", same,
                  "same mathlib rev" if same else f"lakefile {m and m.group(1)} != manifest {mrev}")
        if shutil.which("lake") and pin:
            # First use of a fresh workspace can take minutes (Lake configures packages).
            if not args.json:
                print("running the project's Lean via `lake env` (the first run after a fresh "
                      "install or a reboot can take a few minutes)...", file=sys.stderr,
                      flush=True)
            try:
                env = proj.lake_env(refresh=True)
                ver = _version_of([env["LEAN"], "--version"], cwd=proj.path)
            except ProjectError as exc:
                ver = None
                check("lake env", False, str(exc))
            expected = pin.split(":")[-1].lstrip("v")
            good = bool(ver and f"version {expected}," in ver)
            check("lean in project", good, ver or "could not run the project's pinned lean")
        from ._domain import catalog_status

        status = catalog_status(mrev)
        checks.append(("domain catalogs", True, status))  # informational only
        check("mathlib cache", proj.mathlib_cache_present(),
              "prebuilt .olean files present" if proj.mathlib_cache_present()
              else f"missing; run `lake exe cache get` in {proj.path}")
    stats = ResultCache().stats()
    check("result cache", True, f"{stats['path']} ({stats['entries']} entries)")
    from .packs import load_plugins

    plugins = load_plugins()
    broken = {n: m for n, m in plugins.items() if m.startswith("failed")}
    check("domain packages", not broken,
          ", ".join(f"{n} ({m})" for n, m in plugins.items()) or "none installed")

    if args.json:
        print(json.dumps({"ok": ok, "checks": [
            {"name": n, "ok": p, "detail": d} for n, p, d in checks]}, indent=2))
    else:
        for name, passed, detail in checks:
            print(f"[{'ok' if passed else 'FAIL'}] {name}: {detail}")
        print("all checks passed" if ok else "some checks failed")
    return 0 if ok else 1


# ------------------------------------------------------------------------------ show/compile
def cmd_show_lean(args: argparse.Namespace) -> int:
    thms = load_theorems(args.script)
    proj = _project_from(args)
    module = render_module(thms, import_mode=proj.import_mode, extra_imports=proj.extra_imports,
                           unicode_types=proj.unicode_types)
    sys.stdout.write(module.source)
    return 0


_TEMPLATE = '''"""{title}

Write the proof step by step; each step cites, by name, the facts it follows from.

    pyleanx sanity {file}          # try every step on random numbers (seconds, no Lean)
    pyleanx check {file} --watch   # re-check with Lean every time you save
    pyleanx facts <words>          # find a fact to cite
"""

import pyleanx as pl

x, y = pl.symbols("x y", pl.Real)

# The statement: variables, conclusion (and hypotheses, named, if there are any:
# assumptions={{"hx": x > 0}}).
am_gm = pl.Theorem(
    "am_gm_two", [x, y],
    conclusion=x * y <= ((x + y) / 2) ** 2,
    proof=pl.proof(
        # 1. a step: what it states, and why
        pl.claim((x - y) ** 2 >= 0, because=pl.mathlib.sq_nonneg, name="hsq"),
        # Hence the conclusion, from the steps above
        pl.conclude(because="hsq"),
    ),
)

THEOREMS = [am_gm]   # what `pyleanx check` and `pyleanx sanity` look at

if __name__ == "__main__":
    print(am_gm.sanity_check())
    print(am_gm.prose(am_gm.check()))
'''


def cmd_new(args: argparse.Namespace) -> int:
    """Write a template script with one written proof (never overwrites a file)."""
    path = Path(args.file)
    if path.exists():
        print(f"{path} exists; choose another name", file=sys.stderr)
        return 1
    title = path.stem.replace("_", " ").capitalize()
    path.write_text(_TEMPLATE.format(title=title, file=path.name), encoding="utf-8")
    print(f"wrote {path}: edit the proof, then `pyleanx sanity {path}` and "
          f"`pyleanx check {path} --watch`")
    return 0


def cmd_sanity(args: argparse.Namespace) -> int:
    """Numeric sanity check of a script's theorems (no Lean; exit 1 if a step looks false)."""
    thms = load_theorems(args.script)
    reports = [t.sanity_check(samples=args.samples) for t in thms]
    if args.json:
        print(json.dumps([{"theorem": r.theorem, "ok": r.ok, "samples": r.samples,
                           "checked_steps": r.checked_steps, "note": r.note,
                           "findings": [str(f) for f in r.findings]} for r in reports],
                         ensure_ascii=False, indent=2))
    else:
        for r in reports:
            print(("✘ " if not r.ok else "· ") + str(r))
    return 0 if all(r.ok for r in reports) else 1


def cmd_facts(args: argparse.Namespace) -> int:
    """Search the facts of the domain modules by description."""
    from .fact_search import search_facts
    from .packs import load_plugins

    load_plugins()  # facts of installed domain packages are searchable too

    hits = search_facts(" ".join(args.query), k=args.limit)
    if args.json:
        print(json.dumps([{"score": s, "name": n, "label": lab} for s, n, lab in hits],
                         ensure_ascii=False, indent=2))
    else:
        for _, name, label in hits:
            print(f"{name:40s} {label}")
    return 0 if hits else 1


def cmd_compile(args: argparse.Namespace) -> int:
    thms = load_theorems(args.script)
    proj = _project_from(args)
    module = render_module(thms, import_mode=proj.import_mode, extra_imports=proj.extra_imports,
                           unicode_types=proj.unicode_types)
    out = Path(args.output) if args.output else Path(args.script).with_suffix(".lean")
    out.write_text(module.source, encoding="utf-8", newline="\n")
    print(f"wrote {out} ({len(thms)} theorem(s)). NOT verified: run `pyleanx check`.")
    return 0


# ------------------------------------------------------------------------------ check
def watch(script: str, project: LeanProject, *, poll: float = 0.5,
          rounds: int | None = None, check: object = None) -> int:
    """Re-check ``script`` every time it is saved, keeping Lean loaded between checks.

    Each round reloads the script, tries every theorem on random numbers (instant, no Lean),
    then checks them in the persistent Lean REPL and prints each proof with its verdict.
    The first round loads Mathlib; later rounds re-check only what changed. Stops on Ctrl-C
    (or after ``rounds`` checks, for tests).
    """
    import time

    remember = check is None   # the real checker: keep what each search found (pins)
    if check is None:
        from .backend.repl_check import check_all as check
    path = Path(script)
    last: float | None = None
    done = 0
    try:
        while rounds is None or done < rounds:
            try:
                mtime: float | None = path.stat().st_mtime
            except OSError:
                mtime = None
            if mtime is None or mtime == last:
                time.sleep(poll)
                continue
            last = mtime
            done += 1
            print(f"\n── {path.name} changed, checking ({time.strftime('%H:%M:%S')}) ──",
                  flush=True)
            try:
                thms = load_theorems(script)
            except Exception as exc:  # noqa: BLE001 - a broken edit must not stop the watch
                print(f"{type(exc).__name__}: {exc}", flush=True)
                continue
            for t in thms:
                try:
                    report = t.sanity_check()
                except Exception:  # noqa: BLE001 - the numeric check is best effort
                    continue
                if not report.ok:
                    print(f"{t.name}: {report}", flush=True)
            t0 = time.monotonic()
            searched = ""
            if remember:
                # steps whose search already has an answer (this session or an earlier
                # one) are checked with it; only new or changed steps search
                from .pins import check_and_pin, store_path

                reports = check_and_pin(thms, project, store=store_path(project, script))
                results = [r.trace_result for r in reports if r.trace_result is not None]
                n_new = sum(len(r.steps) for r in reports)
                searched = f" ({n_new} steps searched)"
            else:
                results = check(thms, project=project)  # type: ignore[operator]
            for t, r in zip(thms, results, strict=True):
                print(t.prose(r), flush=True)
            n_ok = sum(r.verified for r in results)
            print(f"{n_ok}/{len(results)} accepted by Lean in {time.monotonic() - t0:.0f}s"
                  f"{searched}; waiting for changes (Ctrl-C to stop)", flush=True)
    except KeyboardInterrupt:
        pass
    return 0


def cmd_check(args: argparse.Namespace) -> int:
    proj = _project_from(args)
    if args.allow_raw_tactics:
        proj = proj.with_(policy=dataclasses.replace(proj.policy, allow_raw_tactics=True))
    if args.watch:
        if args.json:
            raise PyLeanXError("--watch prints proofs as text; it cannot be combined with --json")
        return watch(args.script, proj)
    thms = load_theorems(args.script)
    if args.pins:
        from .pins import load_pins, store_path

        load_pins(thms, store_path(proj, args.script))
    results = verify_all(thms, project=proj, use_cache=not args.no_cache)
    stale = [t for t, r in zip(thms, results, strict=True) if t.pins and not r.verified]
    if stale:  # a stored pin may be out of date: those theorems are verified without pins
        for t in stale:
            t.unpin()
        again = dict(zip([t.name for t in stale],
                         verify_all(stale, project=proj, use_cache=not args.no_cache),
                         strict=True))
        results = [again.get(r.theorem, r) for r in results]
    if args.json:
        payload = [r.to_dict() for r in results]
        if not args.include_source:
            for p in payload:
                p.pop("lean_source", None)
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        for r in results:
            print(r.summary())
        n_ok = sum(r.verified for r in results)
        print(f"{n_ok}/{len(results)} verified")
    return 0 if results and all(r.verified for r in results) else 1


def cmd_pin(args: argparse.Namespace) -> int:
    """Search once: record what closed each automatic step, and store it for later runs."""
    from .pins import check_and_pin, store_path

    proj = _project_from(args)
    thms = load_theorems(args.script)
    store = store_path(proj, args.script)
    if args.clear:
        store.unlink(missing_ok=True)
        print(f"removed {store}")
        return 0
    reports = check_and_pin(thms, proj, store=store, fast=args.fast, timeout=args.timeout)
    if args.json:
        print(json.dumps([r.to_dict() for r in reports], ensure_ascii=False, indent=2))
    else:
        for r in reports:
            print(r)
        n = sum(len(t.pins) for t in thms)
        print(f"{sum(r.pinned for r in reports)}/{len(reports)} accepted by Lean; {n} pins in "
              f"{store}\nThis was a search, not the verification: run "
              f"`pyleanx check {args.script} --pins`.")
    return 0 if reports and all(r.pinned for r in reports) else 1


# ------------------------------------------------------------------------------ cache
def cmd_cache(args: argparse.Namespace) -> int:
    cache = ResultCache()
    if args.action == "stats":
        print(json.dumps(cache.stats(), indent=2))
    else:
        print(f"removed {cache.clear()} cached result(s)")
    return 0


# ------------------------------------------------------------------------------ bank
def cmd_bank(args: argparse.Namespace) -> int:
    from .bank import TheoremBank

    bank = TheoremBank.open(args.bank)
    if args.action == "index":
        entries = bank.index_catalogs(args.project, timeout=args.timeout)
        path = bank.save()
        print(f"indexed {len(entries)} declaration(s) with Lean-reported statements -> {path}")
        return 0
    if args.action == "list":
        for e in bank:
            print(e.summary())
        print(f"{len(bank)} entr{'y' if len(bank) == 1 else 'ies'} in {bank.path}")
        return 0
    if not args.query:
        print(f"error: `bank {args.action}` needs a query/ID", file=sys.stderr)
        return 2
    if args.action == "show":
        e = bank.get(args.query)
        print(json.dumps(e.to_dict(), ensure_ascii=False, indent=2) if args.json else
              e.summary() + "\n\n" + e.statement)
        return 0
    hits = bank.search(args.query, limit=args.limit)
    if args.json:
        print(json.dumps([{"score": h.score, **h.entry.to_dict()} for h in hits],
                         ensure_ascii=False, indent=2))
    else:
        for h in hits:
            print(f"{h.score:5.1f}  {h.entry.summary()}")
        if not hits:
            print("no matches" + ("" if len(bank) else " (empty bank: run `pyleanx bank index`)"))
    return 0 if hits else 1


# ------------------------------------------------------------------------------ libraries
def cmd_add(args: argparse.Namespace) -> int:
    from .libs import add_library

    opts = []
    for o in args.lean_option or []:
        k, sep, v = o.partition("=")
        if not sep:
            print(f"error: --lean-option needs NAME=VALUE, got {o!r}", file=sys.stderr)
            return 2
        opts.append((k, v))
    lib = add_library(args.name, args.source, rev=args.rev or "", subdir=args.subdir or "",
                      roots=args.module, project=args.project, build=not args.no_build,
                      lean_options=opts, allow_version_mismatch=args.allow_version_mismatch,
                      timeout=args.timeout, narrow_imports=args.narrow_imports,
                      extend=args.extend)
    print(f"added {lib.name}: {len(lib.modules)} module(s) @ {lib.rev[:12] or 'local'}")
    return 0


def cmd_libs(args: argparse.Namespace) -> int:
    from .libs import list_libraries

    libs = list_libraries(args.project)
    if args.json:
        import dataclasses as dc

        print(json.dumps([dc.asdict(x) for x in libs], ensure_ascii=False, indent=2))
        return 0
    for x in libs:
        print(f"{x.name:16s} {len(x.modules):4d} modules  {x.rev[:12] or 'local':12s} "
              f"{x.source}  roots: {', '.join(x.roots)}")
    if not libs:
        print("no libraries (add one with `pyleanx add`)")
    return 0


def cmd_build_lib(args: argparse.Namespace) -> int:
    from .libs import build_library

    build_library(args.name, args.project, timeout=args.timeout)
    return 0


def cmd_remove(args: argparse.Namespace) -> int:
    from .libs import remove_library

    remove_library(args.name, args.project)
    print(f"removed {args.name}")
    return 0


def cmd_bindings(args: argparse.Namespace) -> int:
    from .bindings import export_declarations, write_bindings

    if args.output:
        out = write_bindings(args.modules, args.output, project=args.project,
                             timeout=args.timeout)
        print(f"wrote {out}")
        return 0
    decls = export_declarations(args.modules, args.project, timeout=args.timeout)
    words = (args.search or "").lower().split()
    for d in decls:
        text = (d.name + " " + d.type + " " + (d.doc or "")).lower()
        if all(w in text for w in words):
            print(f"{d.kind:11s} {d.signature()[:160]}")
    return 0


def cmd_mathlib(args: argparse.Namespace) -> int:
    from . import mathlib
    from .mathlib_index import load_index

    if args.action == "index":
        d = load_index(args.project, refresh=True, progress=print)
        print(f"indexed {len(d['names'])} declarations from {d['files']} files")
        return 0
    if not args.query:
        print("error: give a name or search words", file=sys.stderr)
        return 2
    if args.action == "find":
        hit = mathlib.find(args.query)
        if hit is None:
            print(f"{args.query}: not found")
            return 1
        print(f"{args.query}: {hit[1]} in {hit[0]}")
        return 0
    for n in mathlib.search(args.query, limit=args.limit):
        hit = mathlib.find(n)
        print(f"{n:60s} {hit[1] if hit else '':8s} {hit[0] if hit else ''}")
    return 0


# ------------------------------------------------------------------------------ infoview
def cmd_infoview(args: argparse.Namespace) -> int:
    from .infoview import DeclViews, infoview

    found = infoview(*args.names, imports=args.imports, project=args.project,
                     timeout=args.timeout)
    views = found if isinstance(found, DeclViews) else DeclViews([found])
    if args.json:
        print(json.dumps([{"name": v.name, "signature": v.signature,
                           "binders": [dataclasses.asdict(b) for b in v.binders],
                           "conclusion": v.conclusion, "goal": v.goal} for v in views],
                         ensure_ascii=False, indent=2))
    else:
        print(str(views))
    return 0


# ------------------------------------------------------------------------------ proof graph
def cmd_proof_graph(args: argparse.Namespace) -> int:
    from .proofgraph import proof_graph

    g = proof_graph(args.name, depth=args.depth, max_nodes=args.max_nodes,
                    detail="all" if args.all else "lemmas", imports=args.imports,
                    project=args.project, timeout=args.timeout, refresh=args.refresh)
    fmt = args.format
    if fmt == "json":
        text = json.dumps(g.to_json(), ensure_ascii=False, indent=2)
    elif fmt == "mermaid":
        text = g.to_mermaid()
    elif fmt == "dot":
        text = g.to_dot()
    elif fmt == "html":
        text = g.to_html()
    else:
        text = g.tree(statements=args.statements) + "\n\n" + g.foundation()
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
        print(f"wrote {args.out}")
    else:
        print(text)
    return 0


# ------------------------------------------------------------------------------ explain
def cmd_explain(args: argparse.Namespace) -> int:
    from .explain import explain

    e = explain(args.name, imports=args.imports, project=args.project, timeout=args.timeout,
                refresh=args.refresh)
    if getattr(args, "prose", None):
        from .reading import from_explanation

        print(from_explanation(e).prose(level=args.prose))
    else:
        print(json.dumps(e.to_json(), ensure_ascii=False, indent=2) if args.json else str(e))
    return 0 if e.exact else 3


# ------------------------------------------------------------------------------ read
def cmd_read(args: argparse.Namespace) -> int:
    """Read the proofs of a Lean file: in words, as a page, or rewritten for PyLeanX."""
    from pathlib import Path

    from .reading import read_lean

    proofs = read_lean(Path(args.file), None, project=args.project, timeout=args.timeout,
                       automation=not args.no_automation, refresh=args.refresh,
                       imports="minimal" if args.minimal_imports else None)
    if args.theorem:
        proofs = {n: p for n, p in proofs.items() if args.theorem in (n, n.split(".")[-1])}
        if not proofs:
            print(f"no theorem {args.theorem!r} in {args.file}", file=sys.stderr)
            return 2
    if args.json:
        print(json.dumps({n: p.to_json() for n, p in proofs.items()}, ensure_ascii=False,
                         indent=2))
    for p in proofs.values():
        if args.json:
            break
        if args.rewrite:
            from .reading.rewrite import rewrite

            try:
                print(rewrite(p, mode=args.rewrite).script)
            except ValueError as exc:
                print(f"# {p.name}: not rewritten ({exc})")
        elif args.markdown or args.paper:
            paper = None
            if args.paper:
                from .reading.paper import Paper

                paper = Paper.from_tex(Path(args.paper))
            print(p.to_markdown(level=args.level, paper=paper))
        else:
            print(p.prose(level=args.level, lean=args.lean))
        print()
    return 0 if all(p.exact for p in proofs.values()) else 3


def cmd_blueprint(args: argparse.Namespace) -> int:
    """A Lean development explained from its source, top-down from one theorem."""
    from pathlib import Path

    from .reading.blueprint import Blueprint
    from .reading.source import SourceIndex

    library = None
    if args.mathlib:
        from .mathlib_index import load_index

        library = load_index(args.project).get("names", {})
    idx = SourceIndex.load(*args.paths, root=args.root, library=library)
    if args.search:
        for n in idx.search(args.search):
            print(n)
        return 0
    targets = list(args.target or [])
    if args.comparator:
        from .reading.comparator import compare_statements, read_challenges

        challenges = read_challenges(args.comparator)
        print(f"{len(challenges)} comparator challenges in {args.comparator}:")
        for r in compare_statements(challenges, idx):
            state = ("not in the indexed source" if not r.found else
                     "stated with the same text as its challenge" if r.same_text else
                     "its challenge file is not here" if not r.stated else
                     "TEXT DIFFERS from its challenge")
            print(f"  {r.challenge}: {r.theorem} ({state})")
            if r.found and r.theorem not in targets:
                targets.append(r.theorem)
    if args.cover:
        print("main theorems that together need most of the development "
              "(theorems each needs, theorems it adds):")
        for name, need, add in idx.cover(args.within or "", k=args.cover):
            print(f"  {name}  ({need}, +{add})")
            if name not in targets:
                targets.append(name)
    if args.roots or not targets:
        ov = idx.overview()
        print(f"{ov['files']} files, {ov['declarations']} declarations, {ov['lines']} lines: "
              + ", ".join(f"{v} {k}" for k, v in ov["kinds"].items()))
        print(f"sorry/admit in: {', '.join(ov['sorry']) or 'none'}; "
              f"axioms declared: {', '.join(ov['axioms']) or 'none'}")
        print("candidate main theorems (used by nothing else; theorems each needs):")
        for name, need in idx.roots(args.roots or 10, args.within or ""):
            print(f"  {name}  ({need})")
        if not targets and not args.roots:
            print("give --target NAME to explain one of them (or --cover, --comparator)",
                  file=sys.stderr)
            return 2
        return 0
    paper = None
    if args.paper:
        from .reading.paper import Paper

        paper = Paper.from_tex(Path(args.paper))
    links = {}
    for item in args.link or []:
        name, sep, label = item.partition("=")
        if not sep:
            print(f"error: --link needs LEAN_NAME=PAPER_LABEL, got {item!r}", file=sys.stderr)
            return 2
        links[name] = label
    bp = Blueprint(idx, targets, paper=paper, links=links, title=args.title or "")
    if args.html:
        bp.to_html(args.html, detail=args.detail)
        st = bp.stats()
        print(f"wrote {args.html}: {st['theorems']} theorems of {st['files']} files; open it "
              "in a browser")
    elif args.verify_all:
        from .reading.audit import summary, verify_modules

        rows = verify_modules(bp.index, args.project, log=args.log)
        got = summary(rows)
        if args.json:
            print(json.dumps(got, ensure_ascii=False, indent=1))
        else:
            print(f"{got['verified']} of {got['theorems']} rewritten proofs verified by Lean "
                  f"in {got['modules']} built modules ({got['skipped_private']} private to "
                  f"their file, not checked); axioms: {', '.join(got['axioms']) or 'none'}")
            for name in got["rejected"][:20]:
                print(f"  rejected: {name}")
        return 0 if not got["rejected"] else 1
    elif args.restructure or args.restate:
        from .reading.restate import restate

        def lean_says(what: str, v: Any) -> bool:
            axioms = ", ".join(v.axioms) if v.axioms is not None else "not audited"
            print(f"Lean: {what}: verified={v.verified} ({v.status.value}); axioms: {axioms}")
            for d in v.diagnostics[:10]:
                print(f"  {d}")
            return bool(v.verified)

        ok = True
        if args.restructure:
            r = bp.restructure(args.restructure)
            print(r.script)
            done, total = r.coverage()
            print(f"# {done} of {total} steps as PyLeanX constructs")
            for note in r.notes:
                print(f"# note: {note}")
            if args.verify:
                ok = lean_says("rewritten proof", r.verify(args.project)) and ok
        if args.restate:
            decl = bp.index[bp.index.find(args.restate)]
            restated = restate(decl, bp.index, unfold=True)
            print(restated.script)
            for d in restated.definitions(bp.index):
                body = " ".join(d.body.split())
                print(f"# {d.kind} {d.short} {' '.join(d.binders.split())}".rstrip()
                      + (f" := {body[:140]}{'…' if len(body) > 140 else ''}" if body else ""))
            if args.verify:
                ok = lean_says("restatement", restated.verify(args.project)) and ok
        return 0 if ok else 1
    elif args.explain:
        print(bp.explain(args.explain))
    elif args.json:
        print(json.dumps(bp.to_json(), ensure_ascii=False, indent=1))
    elif args.mermaid:
        print(bp.to_mermaid(depth=args.depth, around=args.around or ""))
    elif args.outline:
        for it in bp.outline(args.depth):
            via = "".join(f" <= {bp.nodes[v].short}" for v in it.via)
            print(f"{'  ' * it.level}{bp.nodes[it.name].short}{via}  "
                  f"[{100 * it.share:.0f}%, {it.lines} lines]")
    else:
        print(bp.to_markdown(depth=args.depth))
    return 0


# ------------------------------------------------------------------------------ agent
def cmd_agent(args: argparse.Namespace) -> int:
    from . import agent

    if args.action == "export":
        out = agent.export_jsonl(args.output or "pyleanx-basic.jsonl")
        print(f"wrote {len(agent.basic())} problem statements (no proofs) to {out}")
        return 0
    if args.action == "serve":
        from .agent.server import AgentServer

        return AgentServer(args.project, allow_raw=args.allow_raw).serve()
    problems = agent.basic()
    if args.problems:
        wanted = set(args.problems.split(","))
        problems = [p for p in problems if p.name in wanted]
    report = agent.run_benchmark(problems=problems, project=args.project, mode=args.mode,
                                 timeout=args.timeout)
    print(json.dumps(report.to_dict(), ensure_ascii=False, indent=2) if args.json
          else report.summary())
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="pyleanx", description=__doc__.splitlines()[0])
    p.add_argument("--version", action="version", version=f"pyleanx {__version__}")
    sub = p.add_subparsers(dest="command", required=True)

    s = sub.add_parser("init", help="create the pinned Lean/Mathlib workspace")
    s.add_argument("directory", nargs="?")
    s.add_argument("--force", action="store_true", help="overwrite differing pin files")
    s.add_argument("--no-cache-get", action="store_true")
    s.set_defaults(func=cmd_init)

    s = sub.add_parser("doctor", help="diagnose the Lean/Mathlib environment")
    s.add_argument("--project")
    s.add_argument("--json", action="store_true")
    s.set_defaults(func=cmd_doctor)

    for name, func, help_ in (
        ("show-lean", cmd_show_lean, "print generated Lean for a (trusted) script"),
        ("compile", cmd_compile, "write generated Lean to a file (no verification)"),
        ("check", cmd_check, "verify a (trusted) script's theorems with Lean"),
    ):
        s = sub.add_parser(name, help=help_)
        s.add_argument("script")
        s.add_argument("--project")
        s.add_argument("--mathlib-imports", action="store_true",
                       help="emit `import Mathlib` instead of minimal imports")
        s.add_argument("--unicode-types", action="store_true",
                       help="write ℝ ℕ ℤ ℚ instead of Real Nat Int Rat")
        if name == "compile":
            s.add_argument("-o", "--output")
        if name == "check":
            s.add_argument("--json", action="store_true")
            s.add_argument("--include-source", action="store_true")
            s.add_argument("--no-cache", action="store_true")
            s.add_argument("--timeout", type=float)
            s.add_argument("--allow-raw-tactics", action="store_true",
                           help="permit UNTRUSTED pl.raw_tactic text (screened + audited)")
            s.add_argument("--watch", action="store_true",
                           help="re-check every time the script is saved, keeping Lean "
                                "loaded (seconds per check after the first)")
            s.add_argument("--pins", action="store_true",
                           help="check each automatic step with what `pyleanx pin` or "
                                "--watch found for it, instead of searching again")
        s.set_defaults(func=func)

    s = sub.add_parser("pin", help="search once: record what closes each automatic step "
                                   "of a (trusted) script's theorems")
    s.add_argument("script")
    s.add_argument("--project")
    s.add_argument("--fast", action="store_true", help="use the persistent Lean REPL")
    s.add_argument("--timeout", type=float)
    s.add_argument("--json", action="store_true")
    s.add_argument("--clear", action="store_true", help="forget the stored pins")
    s.set_defaults(func=cmd_pin)

    s = sub.add_parser("new", help="write a template script with a written proof")
    s.add_argument("file")
    s.set_defaults(func=cmd_new)

    s = sub.add_parser("sanity", help="try a (trusted) script's theorems on random numbers "
                       "(no Lean)")
    s.add_argument("script")
    s.add_argument("--samples", type=int, default=300)
    s.add_argument("--json", action="store_true")
    s.set_defaults(func=cmd_sanity)

    s = sub.add_parser("facts", help="find citable facts by description")
    s.add_argument("query", nargs="+")
    s.add_argument("--limit", type=int, default=8)
    s.add_argument("--json", action="store_true")
    s.set_defaults(func=cmd_facts)

    s = sub.add_parser("cache", help="inspect or clear the verified-result cache")
    s.add_argument("action", choices=["stats", "clear"])
    s.set_defaults(func=cmd_cache)

    s = sub.add_parser("bank", help="local theorem bank: index, search, show, list")
    s.add_argument("action", choices=["index", "search", "show", "list"])
    s.add_argument("query", nargs="?", help="search words, or an ID/alias for `show`")
    s.add_argument("--bank", help="bank file (default: $PYLEANX_BANK or ~/.pyleanx/bank.json)")
    s.add_argument("--project")
    s.add_argument("--limit", type=int, default=10)
    s.add_argument("--timeout", type=float)
    s.add_argument("--json", action="store_true")
    s.set_defaults(func=cmd_bank)

    s = sub.add_parser("add", help="vendor and build an external Lean library (e.g. OAI)")
    s.add_argument("name", help="local name for the library, e.g. oai")
    s.add_argument("source", help="git URL or local directory")
    s.add_argument("--rev", help="commit SHA, tag or branch (recorded as a SHA)")
    s.add_argument("--subdir", help="directory of the Lean sources inside the repository")
    s.add_argument("--module", action="append", required=True,
                   help="root module to vendor with its import closure (repeatable)")
    s.add_argument("--lean-option", action="append", help="NAME=VALUE passed to lean -D")
    s.add_argument("--no-build", action="store_true")
    s.add_argument("--allow-version-mismatch", action="store_true")
    s.add_argument("--narrow-imports", action="store_true",
                   help="replace `import Mathlib` by the Mathlib modules each file uses")
    s.add_argument("--extend", action="store_true",
                   help="add the --module roots to the library NAME already vendored "
                        "from the same source and revision")
    s.add_argument("--project")
    s.add_argument("--timeout", type=float)
    s.set_defaults(func=cmd_add)

    s = sub.add_parser("libs", help="list vendored libraries")
    s.add_argument("--project")
    s.add_argument("--json", action="store_true")
    s.set_defaults(func=cmd_libs)

    s = sub.add_parser("build-lib", help="(re)build a vendored library incrementally")
    s.add_argument("name")
    s.add_argument("--project")
    s.add_argument("--timeout", type=float)
    s.set_defaults(func=cmd_build_lib)

    s = sub.add_parser("remove", help="remove a vendored library")
    s.add_argument("name")
    s.add_argument("--project")
    s.set_defaults(func=cmd_remove)

    s = sub.add_parser("bindings", help="list or generate Python bindings for Lean modules")
    s.add_argument("modules", nargs="+", help="Lean modules, e.g. Mathlib.Analysis.Real.Sqrt")
    s.add_argument("-o", "--output", help="write a Python bindings module to this file")
    s.add_argument("--search", help="only list declarations containing these words")
    s.add_argument("--project")
    s.add_argument("--timeout", type=float)
    s.set_defaults(func=cmd_bindings)

    s = sub.add_parser("mathlib", help="find any Lean/Mathlib declaration by name")
    s.add_argument("action", choices=["find", "search", "index"])
    s.add_argument("query", nargs="?", help="a full name (find) or words (search)")
    s.add_argument("--limit", type=int, default=30)
    s.add_argument("--project")
    s.set_defaults(func=cmd_mathlib)

    s = sub.add_parser("infoview", help="show Mathlib/core declarations as Lean states them")
    s.add_argument("names", nargs="+", help="declaration names, e.g. two_mul_le_add_sq")
    s.add_argument("--import", dest="imports", action="append", default=[],
                   help="module to import (repeatable; default: import Mathlib)")
    s.add_argument("--project")
    s.add_argument("--timeout", type=float)
    s.add_argument("--json", action="store_true")
    s.set_defaults(func=cmd_infoview)

    s = sub.add_parser("proof-graph",
                       help="what a theorem's proof rests on, down to Lean's axioms")
    s.add_argument("name", help="declaration name, e.g. Real.sin_sq_add_cos_sq")
    s.add_argument("--depth", type=int, default=2, help="levels to draw (default 2)")
    s.add_argument("--max-nodes", type=int, default=60)
    s.add_argument("--all", action="store_true",
                   help="also expand Lean's base logic glue (rfl, congrArg, ...)")
    s.add_argument("--statements", action="store_true", help="show each statement (text)")
    s.add_argument("--format", choices=["text", "mermaid", "dot", "json", "html"],
                   default="text")
    s.add_argument("--out", help="write to a file instead of printing")
    s.add_argument("--import", dest="imports", action="append", default=[])
    s.add_argument("--project")
    s.add_argument("--timeout", type=float)
    s.add_argument("--refresh", action="store_true", help="ignore the cached graph")
    s.set_defaults(func=cmd_proof_graph)

    s = sub.add_parser("explain",
                       help="a library proof step by step, exactly as Lean verified it")
    s.add_argument("name", help="declaration name, e.g. Complex.sin_sq_add_cos_sq")
    s.add_argument("--import", dest="imports", action="append", default=[])
    s.add_argument("--project")
    s.add_argument("--timeout", type=float)
    s.add_argument("--refresh", action="store_true", help="ignore the cached explanation")
    s.add_argument("--json", action="store_true")
    s.add_argument("--prose", choices=["outline", "detail", "full"],
                   help="the proof in words (pyleanx.reading) instead of Lean's record")
    s.set_defaults(func=cmd_explain)

    s = sub.add_parser("read", help="the proofs of a Lean file, in words (checked by Lean)")
    s.add_argument("file", help="a .lean file")
    s.add_argument("--theorem", help="only this theorem (short or full name)")
    s.add_argument("--level", choices=["outline", "detail", "full"], default="detail")
    s.add_argument("--lean", action="store_true", help="show each step's Lean text too")
    s.add_argument("--markdown", action="store_true", help="a page per theorem")
    s.add_argument("--rewrite", choices=["faithful", "natural"],
                   help="print a PyLeanX written proof (a Python script) for each theorem")
    s.add_argument("--paper", help="the paper's main .tex: suggest the passages each "
                                   "theorem corresponds to (by shared vocabulary)")
    s.add_argument("--minimal-imports", action="store_true",
                   help="import only the Mathlib modules the file needs (not all of Mathlib)")
    s.add_argument("--no-automation", action="store_true",
                   help="do not search certificates for automation steps")
    s.add_argument("--project")
    s.add_argument("--timeout", type=float)
    s.add_argument("--refresh", action="store_true")
    s.add_argument("--json", action="store_true")
    s.set_defaults(func=cmd_read)

    s = sub.add_parser("blueprint", help="a Lean development explained from its source, "
                                         "top-down from one theorem (no Lean run)")
    s.add_argument("paths", nargs="+", help=".lean files or directories")
    s.add_argument("--root", help="directory module names are relative to")
    s.add_argument("--target", action="append",
                   help="the theorem to explain (full name or unique suffix); repeat it for "
                        "a development with several main theorems")
    s.add_argument("--comparator", help="a directory of comparator challenges (*.json): "
                                        "their theorems become targets")
    s.add_argument("--cover", type=int, nargs="?", const=10, default=0,
                   help="add as targets up to N theorems that together need most of the "
                        "development (default 10)")
    s.add_argument("--within", help="--roots/--cover: only theorems whose module or name "
                                    "contains this text")
    s.add_argument("--title", help="the page's title (several main theorems)")
    s.add_argument("--depth", type=int, default=2, help="levels of the outline to detail")
    s.add_argument("--paper", help="the paper's main .tex (links and suggested passages)")
    s.add_argument("--link", action="append", help="LEAN_NAME=PAPER_LABEL (repeatable)")
    s.add_argument("--explain", help="explain one theorem of the blueprint")
    s.add_argument("--outline", action="store_true", help="print only the outline")
    s.add_argument("--mermaid", action="store_true", help="the top of the graph (Mermaid)")
    s.add_argument("--search", help="list declarations whose names contain these words")
    s.add_argument("--roots", type=int, nargs="?", const=10, default=0,
                   help="overview and the N candidate main theorems (default 10)")
    s.add_argument("--html", help="write an interactive explorer page (proof graph, "
                                  "dependencies, each theorem explained and rewritten)")
    s.add_argument("--detail", type=int, help="--html: full details for the N largest parts")
    s.add_argument("--restructure", help="print one theorem's proof rewritten in PyLeanX")
    s.add_argument("--restate", help="print one theorem's statement in PyLeanX, the "
                                     "definition in its conclusion written out, and the "
                                     "definitions it is written in")
    s.add_argument("--verify-all", action="store_true",
                   help="have Lean check the rewritten proof of every theorem of the modules "
                        "that are built, one module at a time; exit 1 if any is rejected")
    s.add_argument("--log", help="--verify-all: a JSON-lines file to append results to "
                                 "and to resume from")
    s.add_argument("--verify", action="store_true",
                   help="--restructure/--restate: have Lean check it (the theorem's "
                        "modules must be built: pyleanx add … --narrow-imports); exit 1 "
                        "if Lean rejects it")
    s.add_argument("--around", help="--mermaid: the neighbourhood of this theorem")
    s.add_argument("--mathlib", action="store_true",
                   help="resolve citations of Mathlib names (uses the Mathlib index)")
    s.add_argument("--project")
    s.add_argument("--json", action="store_true")
    s.set_defaults(func=cmd_blueprint)

    s = sub.add_parser("agent", help="proof-agent tools: benchmark, export problems, serve")
    s.add_argument("action", choices=["bench", "export", "serve"])
    s.add_argument("--project")
    s.add_argument("--mode", choices=["session", "batch"], default="session",
                   help="bench: search on the REPL (session) or batch-check candidates")
    s.add_argument("--problems", help="bench: comma-separated problem names")
    s.add_argument("--timeout", type=float)
    s.add_argument("--json", action="store_true")
    s.add_argument("-o", "--output", help="export: JSONL path")
    s.add_argument("--allow-raw", action="store_true",
                   help="serve: let clients run free-form (screened, audited) tactic text")
    s.set_defaults(func=cmd_agent)
    return p


def main(argv: list[str] | None = None) -> int:
    _utf8_stdout()
    args = build_parser().parse_args(argv)
    try:
        return int(args.func(args))
    except PyLeanXError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":  # pragma: no cover
    sys.exit(main())
