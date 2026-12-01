"""Read any Lean source: a file, or text, elaborated by the pinned Lean.

    proofs = pl.read_lean("Paper.lean")                 # every theorem in the file
    p = pl.read_lean("Paper.lean", "OAI.RVM.my_lemma")   # one theorem
    p = pl.read_lean('''import Mathlib
    theorem t (x : ℝ) (h : 0 < x) : 0 < x ^ 2 := by positivity''', "t")

Lean (the pinned toolchain, in its REPL) elaborates the source once, with every tactic's
goals, the constants it used and the proof state before it. For each theorem PyLeanX then
asks Lean for its statement, the statements of the lemmas it used and ``#print axioms``.
A reading is ``exact`` when the source elaborated without errors in that theorem and its
axioms pass the project's policy: then it is the proof Lean checked.

With ``automation=True`` (the default) each step closed by ``linarith``, ``nlinarith``,
``positivity`` or ``polyrith`` is explained by a certificate found in Python
(:mod:`pyleanx.certifiers`, when installed) and *replayed by Lean on that step's proof
state*: only a certificate Lean accepts is shown, marked as replayed. ``simp`` steps are
explained by Lean's own ``simp?`` (the simp lemmas it used), also run on the step's state.
"""

from __future__ import annotations

import hashlib
import json
import re
import uuid
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .proof import LeanProof, LemmaUse, connect
from .steps import read_steps

_DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|"
                   r"unsafe|partial)\s+)*(theorem|lemma|example|def|instance|abbrev)\b\s*"
                   r"([^\s:({\[]*)", re.M)
_SCOPE = re.compile(r"^(namespace|section|end)\b\s*(\S*)", re.M)


@dataclass(frozen=True)
class Declaration:
    kind: str
    short: str          # as written
    name: str           # with the enclosing namespaces
    first: int          # 1-based line of the declaration
    last: int           # 1-based last line (inclusive)


def declarations(text: str) -> list[Declaration]:
    """The theorems (and definitions) of a Lean file, with their full names and lines."""
    lines = text.splitlines()
    starts: list[tuple[int, str, str, str]] = []
    ns: list[tuple[str, str]] = []           # (kind, name) of open namespaces/sections
    scope_at: dict[int, str] = {}
    for i, line in enumerate(lines, 1):
        m = _SCOPE.match(line)
        if m:
            kind, name = m.group(1), m.group(2)
            if kind in ("namespace", "section"):
                ns.append((kind, name))
            elif ns:
                ns.pop()
            continue
        d = _DECL.match(line)
        if d:
            prefix = ".".join(n for k, n in ns if k == "namespace" and n)
            short = d.group(2)
            full = short if short.startswith("_root_.") or not prefix else f"{prefix}.{short}"
            starts.append((i, d.group(1), short, full.removeprefix("_root_.")))
            scope_at[i] = prefix
    out: list[Declaration] = []
    boundaries = [i for i, _, _, _ in starts] + [len(lines) + 1]
    for k, (i, kind, short, full) in enumerate(starts):
        end = boundaries[k + 1] - 1
        while end > i and (not lines[end - 1].strip() or _SCOPE.match(lines[end - 1])
                           or lines[end - 1].lstrip().startswith(("/-", "--", "open ",
                                                                   "variable", "#"))):
            end -= 1
        out.append(Declaration(kind, short, full, i, end))
    return out


def _source_path(source: str | Path, work: Path) -> tuple[Path, str, bool]:
    """(path, text, is_temporary): a file path as is; Lean text written to a work file."""
    if isinstance(source, Path) or ("\n" not in str(source) and str(source).endswith(".lean")):
        p = Path(source)
        return p, p.read_text(encoding="utf-8"), False
    text = str(source)
    work.mkdir(parents=True, exist_ok=True)
    p = work / "PyLeanXRead.lean"
    p.write_text(text, encoding="utf-8", newline="\n")
    return p, text, True


def _certificate_imports(text: str) -> list[str]:
    """Modules the certificates need that ``text`` does not import (none if it imports all
    of Mathlib, has no imports to extend, or the certifiers are not installed)."""
    try:
        from ..certifiers import IMPORTS
    except ImportError:
        return []
    have = {w for ln in text.splitlines() if ln.startswith("import ") for w in ln.split()[1:]}
    if not have or "Mathlib" in have:
        return []
    return [m for m in IMPORTS if m not in have]


def read_lean(source: str | Path, theorem: str | None = None, *, project: object = None,
              timeout: float | None = None, automation: bool = True,
              refresh: bool = False, imports: str | list[str] | None = None) -> Any:
    """Read the proofs of a Lean file or text (see the module docstring).

    Returns one :class:`LeanProof` when ``theorem`` is given (its short or full name),
    else a dict full name -> LeanProof for every theorem/lemma in the source. Results
    are cached by the source text and the project's pins.

    ``imports="minimal"`` replaces ``import Mathlib`` by the modules the file needs
    (:mod:`.imports`; recorded in each reading's evidence); a list of module names replaces
    the imports by those. The proofs themselves are never changed.
    """
    if imports is not None:
        return _read_with_imports(source, theorem, project=project, timeout=timeout,
                                  automation=automation, refresh=refresh, imports=imports)
    import shutil

    from ..backend.audit import parse_axiom_report
    from ..backend.leaninteract import LeanRepl
    from ..errors import PyLeanXError
    from ..explain import _LEMMAS, _PROBE, _info_json, _lean_str, collect_steps
    from ..project import find_project

    proj = find_project(project)  # type: ignore[arg-type]
    proj.validate()
    work = Path(proj.path) / ".pyleanx" / "build" / uuid.uuid4().hex
    path, text, temporary = _source_path(source, work)
    added = _certificate_imports(text) if automation else []
    if added:
        # the certificates are tactics (`linear_combination …`) that Lean can replay only
        # if their modules are imported: added on the last import line, so every line of
        # the file keeps its number. The proofs are not changed; recorded in the evidence.
        lines_ = text.split("\n")
        last = max(i for i, ln in enumerate(lines_) if ln.startswith("import "))
        lines_[last] += "".join(f" import {m}" for m in added)
        text = "\n".join(lines_)
        work.mkdir(parents=True, exist_ok=True)
        path = work / (path.name if not temporary else "PyLeanXRead.lean")
        path.write_text(text, encoding="utf-8", newline="\n")
    decls = [d for d in declarations(text) if d.kind in ("theorem", "lemma")]
    if theorem is not None:
        decls = [d for d in decls if theorem in (d.name, d.short) or
                 d.name.endswith("." + theorem)]
        if not decls:
            raise PyLeanXError(f"no theorem or lemma {theorem!r} in the source")
    key = hashlib.sha256(json.dumps([READ_VERSION, text, [d.name for d in decls], automation,
                                     proj.config_hash(), proj.libraries_hash()]).encode()
                         ).hexdigest()[:24]
    cache = Path(proj.path) / ".pyleanx" / "read" / f"{key}.json"
    if cache.exists() and not refresh:
        raw = json.loads(cache.read_text(encoding="utf-8"))
    else:
        lines = text.splitlines()
        limit = timeout or max(proj.timeout, 3600)
        repl = LeanRepl(proj)
        li = repl._li
        raw = {"file": str(path) if not temporary else "<text>", "theorems": [],
               "source_sha": hashlib.sha256(text.encode()).hexdigest()}
        try:
            r = repl._run(li.FileCommand(path=str(path.resolve()), all_tactics=True,
                                         infotree="original"), limit)
            msgs = [{"severity": m.severity, "data": m.data,
                     "line": m.start_pos.line if getattr(m, "start_pos", None) else None}
                    for m in getattr(r, "messages", None) or []]
            tactics = list(getattr(r, "tactics", None) or [])
            states = {(t.start_pos.line, t.start_pos.column): t.proof_state for t in tactics
                      if getattr(t, "proof_state", None) is not None}
            for d in decls:
                steps = collect_steps(getattr(r, "infotree", None) or [], tactics, lines,
                                      (d.first, 0), (d.last + 1, 0))
                errors = [m["data"] for m in msgs if m["severity"] == "error"
                          and m["line"] is not None and d.first <= m["line"] <= d.last]
                rec: dict[str, Any] = {
                    "name": d.name, "first_line": d.first, "last_line": d.last,
                    "source": "\n".join(lines[d.first - 1:d.last]), "errors": errors,
                    "steps": [{"text": s["text"], "line": s["start"][0],
                               "column": s["start"][1], "depth": s["depth"],
                               "goals_before": s["before"], "goals_after": s["after"],
                               "uses": s["uses"],
                               "proof_state": states.get(tuple(s["start"]))} for s in steps],
                    "statement": "", "axioms": None, "lemmas": [], "explanations": {}}
                if getattr(r, "env", None) is not None:
                    env = r.env
                    probe = _info_json(repl._run(li.Command(
                        cmd=_PROBE.replace("@@ROOT@@", _lean_str(d.name)), env=env), limit))
                    rec["statement"] = probe.get("type", "")
                    ax = repl._run(li.Command(cmd=f"#print axioms {d.name}", env=env), limit)
                    reports = [rep for m in getattr(ax, "messages", None) or []
                               if (rep := parse_axiom_report(m.data)) is not None]
                    rec["axioms"] = list(reports[0].axioms) if reports else None
                    step_lists = "#[" + ", ".join(
                        "#[" + ", ".join(_lean_str(u) for u in s["uses"]) + "]"
                        for s in rec["steps"]) + "]"
                    lem = _info_json(repl._run(li.Command(
                        cmd=_LEMMAS.replace("@@ROOT@@", _lean_str(d.name))
                        .replace("@@STEPS@@", step_lists), env=env), limit))
                    if "steps" in lem:
                        for s, u in zip(rec["steps"], lem["steps"], strict=True):
                            s["uses"] = u
                        rec["lemmas"] = lem.get("lemmas", [])
                        docs = _docstrings(repl, env, [d["name"] for d in rec["lemmas"]
                                                       if d.get("kind") == "theorem"], limit)
                        for d in rec["lemmas"]:
                            d["doc"] = docs.get(d["name"], "")
                    if automation:
                        from .automation import explain_steps

                        rec["explanations"] = explain_steps(rec, repl, limit)
                raw["theorems"].append(rec)
            raw["messages"] = msgs
        finally:
            repl.close()
            shutil.rmtree(work, ignore_errors=True)
        cache.parent.mkdir(parents=True, exist_ok=True)
        cache.write_text(json.dumps(raw, ensure_ascii=False), encoding="utf-8")
    file_imports = [ln.split()[1] for ln in text.splitlines()
                    if ln.startswith("import ") and len(ln.split()) > 1]
    proofs = {t["name"]: from_record(t, raw.get("file", ""), proj) for t in raw["theorems"]}
    for p in proofs.values():
        p.evidence["file_imports"] = [m for m in file_imports if m not in added]
        if added:
            p.evidence["certificate_imports"] = added
    if theorem is not None:
        return next(iter(proofs.values()))
    return proofs


READ_VERSION = "1"

_DOCS = r"""open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let names : Array String := @@NAMES@@
  let mut out : Array Json := #[]
  for n in names do
    let d ← findDocString? env n.toName
    out := out.push (Json.mkObj [("name", toJson n), ("doc", toJson (d.getD ""))])
  IO.println (Json.compress (Json.arr out))
"""


def _docstrings(repl: Any, env: Any, names: list[str], limit: float) -> dict[str, str]:
    """Lean name -> its docstring (Mathlib's own words for a lemma), where it has one."""
    from ..explain import _lean_str

    if not names:
        return {}
    cmd = _DOCS.replace("@@NAMES@@", "#[" + ", ".join(_lean_str(n) for n in names) + "]")
    try:
        r = repl._run(repl._li.Command(cmd=cmd, env=env), limit)
    except Exception:  # noqa: BLE001 - docstrings are a convenience
        return {}
    for m in getattr(r, "messages", None) or []:
        data = str(getattr(m, "data", "")).strip()
        if data.startswith("["):
            try:
                return {d["name"]: d["doc"] for d in json.loads(data) if d.get("doc")}
            except (ValueError, KeyError, TypeError):
                return {}
    return {}


def _read_with_imports(source: str | Path, theorem: str | None, *, project: object,
                       timeout: float | None, automation: bool, refresh: bool,
                       imports: str | list[str]) -> Any:
    """read_lean with the ``import`` lines replaced (see read_lean), line numbers kept."""
    from ..mathlib_index import load_index
    from ..project import find_project
    from .imports import (
        field_modules,
        instance_modules,
        minimal_imports,
        modules_by_suffix,
        namespace_modules,
        unknown_names,
        with_imports,
    )

    proj = find_project(project)  # type: ignore[arg-type]
    original = Path(source).read_text(encoding="utf-8") if (
        isinstance(source, Path) or ("\n" not in str(source) and str(source).endswith(".lean"))
    ) else str(source)
    mods = minimal_imports(original, proj) if imports == "minimal" else list(imports)
    old_imports = [ln for ln in original.splitlines() if ln.startswith("import ")]
    result: Any = None
    for _attempt in range(3):
        text = with_imports(original, mods)
        offset = len(text.splitlines()) - len(original.splitlines())
        result = read_lean(text, None, project=proj, timeout=timeout, automation=automation,
                           refresh=refresh)
        msgs = _last_messages(proj, text)
        missing = unknown_names(msgs)
        errors = "\n".join(str(m.get("data", "")) for m in msgs if m.get("severity") == "error")
        index = load_index(proj)
        classes = instance_modules(errors) | field_modules(errors, original, index)
        if not missing and not classes:
            break
        extra = (modules_by_suffix(missing, index) |
                 namespace_modules(sorted(missing), index) | classes) - set(mods)
        if not extra:
            break
        mods = sorted({*mods, *extra})
    proofs: dict[str, LeanProof] = result or {}
    for p in proofs.values():
        p.evidence["imports"] = {"original": old_imports, "used": mods}
        p.evidence["note"] = ("elaborated with the imports listed under 'used' instead of "
                              "the file's own; the proofs are unchanged")
        p.first_line -= offset
        p.steps = [_shift(s, offset) for s in p.steps]
        if isinstance(source, Path) or str(source).endswith(".lean"):
            p.file = str(source)
    if theorem is not None:
        found = [p for n, p in proofs.items() if theorem in (n, n.split(".")[-1])
                 or n.endswith("." + theorem)]
        if not found:
            from ..errors import PyLeanXError

            raise PyLeanXError(f"no theorem or lemma {theorem!r} in the source")
        return found[0]
    return proofs


def _shift(s: Any, offset: int) -> Any:
    from dataclasses import replace

    return replace(s, line=s.line - offset) if s.line else s


def _last_messages(proj: Any, text: str) -> list[dict[str, Any]]:
    """The messages of the cached reading of ``text`` (all theorems)."""
    for f in sorted((Path(proj.path) / ".pyleanx" / "read").glob("*.json"),
                    key=lambda p: p.stat().st_mtime, reverse=True)[:5]:
        try:
            raw = json.loads(f.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if raw.get("source_sha") == hashlib.sha256(text.encode()).hexdigest():
            return list(raw.get("messages", []))
    return []


def from_record(rec: dict[str, Any], file: str = "", project: Any = None) -> LeanProof:
    """A LeanProof from one theorem record of :func:`read_lean` (also its cache)."""
    axioms = rec.get("axioms")
    problems: list[str] = []
    if project is not None and axioms is not None:
        problems = list(project.policy.check(axioms))
    exact = not rec.get("errors") and axioms is not None and not problems
    reason = ("" if exact else "; ".join(rec.get("errors") or [])[:400] or
              ("no axiom report" if axioms is None else "; ".join(problems)))
    p = LeanProof(
        rec["name"], rec.get("statement", ""), rec.get("source", ""),
        read_steps(rec.get("steps", [])), exact,
        {"package": "Lean source", "axioms": axioms, "errors": rec.get("errors", [])[:5],
         "reason": reason},
        {d["name"]: LemmaUse(d["name"], d.get("type", ""), d.get("kind", ""),
                             d.get("module", ""), doc=d.get("doc", ""))
         for d in rec.get("lemmas", [])},
        file, rec.get("first_line", 0),
        {int(k): v for k, v in (rec.get("explanations") or {}).items()})
    connect(p)
    return p


__all__ = ["Declaration", "declarations", "from_record", "read_lean"]
