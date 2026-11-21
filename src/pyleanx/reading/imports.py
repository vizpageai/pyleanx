"""The Mathlib modules a Lean file actually needs, instead of ``import Mathlib``.

``import Mathlib`` loads all of Mathlib (minutes, and more memory than a laptop may have
free). For reading a file, PyLeanX can instead import the modules that define the names the
file uses (from the Mathlib index, :mod:`pyleanx.mathlib_index`) and the tactics it calls.
The proofs are not changed, only the ``import`` lines; the reading records the replacement
(``evidence["imports"]``). If Lean then reports an unknown name, the modules defining it
are added and the file is elaborated again.

A proof that elaborates with fewer imports is a proof Lean checked; ``simp`` sets do depend
on imports, so a proof that only works with all of Mathlib loaded fails here (and is
reported, never hidden).
"""

from __future__ import annotations

import re
from typing import Any

#: tactic -> the Mathlib module that provides it (Lean core tactics need none)
TACTIC_MODULES: dict[str, str] = {
    "positivity": "Mathlib.Tactic.Positivity", "linarith": "Mathlib.Tactic.Linarith",
    "nlinarith": "Mathlib.Tactic.Linarith", "polyrith": "Mathlib.Tactic.Polyrith",
    "linear_combination": "Mathlib.Tactic.LinearCombination", "ring": "Mathlib.Tactic.Ring",
    "ring_nf": "Mathlib.Tactic.Ring", "ring1": "Mathlib.Tactic.Ring",
    "field_simp": "Mathlib.Tactic.FieldSimp", "norm_num": "Mathlib.Tactic.NormNum",
    "fun_prop": "Mathlib.Tactic.FunProp", "gcongr": "Mathlib.Tactic.GCongr",
    "bound": "Mathlib.Tactic.Bound", "push_cast": "Mathlib.Tactic.NormNum",
    "filter_upwards": "Mathlib.Order.Filter.Basic", "measurability": "Mathlib.Tactic.Measurability",
    "continuity": "Mathlib.Tactic.Continuity", "interval_cases": "Mathlib.Tactic.IntervalCases",
    "fin_cases": "Mathlib.Tactic.FinCases", "push_neg": "Mathlib.Tactic.PushNeg",
    "by_contra!": "Mathlib.Tactic.ByContra", "contrapose": "Mathlib.Tactic.Contrapose",
    "choose": "Mathlib.Tactic.Choose", "lift": "Mathlib.Tactic.Lift",
    "set": "Mathlib.Tactic.Set", "use": "Mathlib.Tactic.Use", "obtain": "Mathlib.Tactic.Core",
    "rcases": "Mathlib.Tactic.Core", "rintro": "Mathlib.Tactic.Core",
    "convert": "Mathlib.Tactic.Convert", "congr!": "Mathlib.Tactic.CongrExclamation",
    "aesop": "Aesop", "tauto": "Mathlib.Tactic.Tauto",
    "nontriviality": "Mathlib.Tactic.Nontriviality",
    "norm_cast": "Mathlib.Tactic.NormNum", "exact_mod_cast": "Mathlib.Tactic.NormNum",
    "abel": "Mathlib.Tactic.Abel", "module": "Mathlib.Tactic.Module",
    "compute_degree": "Mathlib.Tactic.ComputeDegree", "calc": "", "simp": "", "omega": "",
    "decide": "", "exact": "", "apply": "", "refine": "", "intro": "", "constructor": "",
}
#: always imported for reading (the common tactic framework)
BASE = ("Mathlib.Tactic.Common", "Mathlib.Tactic.Linarith", "Mathlib.Tactic.Positivity",
        "Mathlib.Tactic.FunProp", "Mathlib.Tactic.GCongr")
_IDENT = re.compile(r"(?<![\w.'])([A-Za-z_][\w'.₀-₉]*[\w'₀-₉])")
_OPEN = re.compile(r"^\s*open\s+(?:scoped\s+)?([^\n]+)", re.M)
_NS = re.compile(r"^\s*namespace\s+(\S+)", re.M)


def _opens(text: str) -> list[str]:
    out: list[str] = []
    for m in _OPEN.finditer(text):
        for ns in m.group(1).split():
            if ns in ("in", "hiding", "renaming") or ns.startswith("("):
                break
            if ns not in out:
                out.append(ns)
    prefix = ""
    for m in _NS.finditer(text):
        prefix = f"{prefix}.{m.group(1)}" if prefix else m.group(1)
        if prefix not in out:
            out.append(prefix)
    return out


def modules_for(names: list[str] | set[str], index: dict[str, Any], opens: list[str]
                ) -> set[str]:
    """Modules defining ``names`` (each tried as is and under each open namespace; for a
    dotted name ``a.b.c`` also its prefixes, for dot notation on a constant)."""
    table = index.get("names", {})
    out: set[str] = set()
    for name in names:
        parts = name.split(".")
        candidates = [".".join(parts[:k]) for k in range(len(parts), 0, -1)]
        found = False
        for cand in candidates:
            for full in (cand, *(f"{ns}.{cand}" for ns in opens)):
                hit = table.get(full)
                if hit:
                    out.add(hit[0])
                    found = True
                    break
            if found:
                break
    return out


def minimal_imports(text: str, project: Any = None) -> list[str]:
    """``import`` lines for ``text`` without ``import Mathlib`` (see the module docstring)."""
    from ..mathlib_index import load_index

    index = load_index(project)
    body = re.sub(r"--[^\n]*|/-.*?-/", " ", text, flags=re.S)
    names = set(_IDENT.findall(body))
    opens = _opens(text)
    mods = modules_for(names, index, opens)
    mods |= namespace_modules([ns for ns in opens if not ns.startswith(("OAI", "_root_"))
                               and any(k.startswith(ns + ".") for k in index.get("names", {}))
                               ], index)
    tactics = {m for t, m in TACTIC_MODULES.items() if m and re.search(rf"\b{re.escape(t)}\b",
                                                                        body)}
    keep = [ln.split()[1] for ln in text.splitlines()
            if ln.startswith("import ") and len(ln.split()) > 1 and ln.split()[1] != "Mathlib"]
    return sorted({*BASE, *mods, *tactics, *keep} - {"Init"})


def with_imports(text: str, modules: list[str]) -> str:
    """``text`` with its ``import`` lines replaced by ``modules`` (the rest unchanged, line
    numbers kept: the first import line holds all of them on one line each joined)."""
    lines = text.splitlines()
    idx = [i for i, ln in enumerate(lines) if ln.startswith("import ")]
    if not idx:
        return "\n".join(f"import {m}" for m in modules) + "\n" + text
    # keep line numbers: put every import on the first import line's place, blank the others
    out = list(lines)
    out[idx[0]] = " ".join(f"import {m}" for m in modules) if False else \
        "\n".join(f"import {m}" for m in modules)
    for i in idx[1:]:
        out[i] = ""
    return "\n".join(out)


def unknown_names(messages: list[dict[str, Any]]) -> set[str]:
    """Names Lean reported as unknown (to add their modules and retry)."""
    out: set[str] = set()
    for m in messages:
        if m.get("severity") != "error":
            continue
        out.update(re.findall(r"[Uu]nknown (?:identifier|constant|namespace) [`'‘]([^`'’]+)[`'’]",
                              str(m.get("data", ""))))
    return out


def namespace_modules(namespaces: list[str], index: dict[str, Any]) -> set[str]:
    """For each namespace, one module that declares names in it (so ``open X`` works)."""
    table = index.get("names", {})
    out: set[str] = set()
    for ns in namespaces:
        prefix = ns + "."
        mods = sorted({v[0] for k, v in table.items() if k.startswith(prefix)}, key=len)
        if mods:
            out.add(mods[0])
    return out


def modules_by_suffix(names: set[str], index: dict[str, Any], limit: int = 4) -> set[str]:
    """Modules of Mathlib names ending in ``.name`` (for names Lean could not resolve)."""
    table = index.get("names", {})
    out: set[str] = set()
    for n in names:
        hits = sorted((v[0] for k, v in table.items() if k == n or k.endswith("." + n)),
                      key=len)[:limit]
        out.update(hits)
    return out


__all__ = ["BASE", "TACTIC_MODULES", "minimal_imports", "modules_by_suffix", "modules_for",
           "unknown_names", "with_imports"]
