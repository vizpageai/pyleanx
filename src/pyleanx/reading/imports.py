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
#: type class -> Mathlib modules declaring instances a file may need without naming them
#: (an instance is found by type class search, so the file's names do not lead to it).
#: Used when Lean reports ``failed to synthesize`` after narrowed imports;
#: :func:`register_instance_modules` adds more.
INSTANCE_MODULES: dict[str, tuple[str, ...]] = {
    "MeasureSpace": ("Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace",
                     "Mathlib.MeasureTheory.Measure.Lebesgue.Basic"),
    "MeasurableSpace": ("Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace",
                        "Mathlib.MeasureTheory.Constructions.BorelSpace.Basic"),
    "BorelSpace": ("Mathlib.MeasureTheory.Constructions.BorelSpace.Basic",),
    "IsAddHaarMeasure": ("Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace",),
    "SigmaFinite": ("Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace",),
    "NormedSpace": ("Mathlib.Analysis.Normed.Module.Basic",),
    "InnerProductSpace": ("Mathlib.Analysis.InnerProductSpace.PiL2",),
    "CompleteSpace": ("Mathlib.Analysis.Normed.Module.FiniteDimension",),
    "FiniteDimensional": ("Mathlib.Analysis.InnerProductSpace.PiL2",),
    "ProperSpace": ("Mathlib.Analysis.Normed.Module.FiniteDimension",),
    # negation-invariance of Lebesgue measure: Haar measures on ℝ and on ℝ-vector spaces
    "IsNegInvariant": ("Mathlib.MeasureTheory.Measure.Haar.Unique",
                       "Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar"),
    "IsInvInvariant": ("Mathlib.MeasureTheory.Measure.Haar.Unique",),
    # the order on products and function spaces (`convex_Icc` in ℝ × (Fin 3 → ℝ))
    "IsOrderedAddMonoid": ("Mathlib.Algebra.Order.Monoid.Prod", "Mathlib.Algebra.Order.Pi"),
    "IsOrderedMonoid": ("Mathlib.Algebra.Order.Monoid.Prod", "Mathlib.Algebra.Order.Pi"),
    # codes for computability: ℚ and ℤ are countable, lists and `Fin n → α` are coded
    "Primcodable": ("Mathlib.Data.Rat.Denumerable", "Mathlib.Basic.Denumerable",
                    "Mathlib.Computability.Primrec.List"),
    "Denumerable": ("Mathlib.Data.Rat.Denumerable", "Mathlib.Basic.Denumerable"),
    "Encodable": ("Mathlib.Data.Rat.Denumerable", "Mathlib.Logic.Encodable.Basic"),
    "HasContDiffBump": ("Mathlib.Analysis.Calculus.BumpFunction.InnerProduct",
                        "Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension"),
}


#: notation that names no declaration: the text that uses it -> the module defining it.
#: Without the module the text still parses, as something else (`![a, b]` is `!` applied
#: to a list), so no unknown name is reported.
NOTATION_MODULES: dict[str, str] = {
    "!![": "Mathlib.LinearAlgebra.Matrix.Notation",
    "![": "Mathlib.Data.Fin.VecNotation",
}


def notation_modules(text: str) -> set[str]:
    """Modules of the notations ``text`` uses (see :data:`NOTATION_MODULES`)."""
    body = re.sub(r"--[^\n]*|/-.*?-/", " ", text, flags=re.S)
    return {m for mark, m in NOTATION_MODULES.items() if mark in body}


def register_instance_modules(type_class: str, *modules: str) -> None:
    """Modules providing instances of ``type_class`` (for narrowed imports)."""
    INSTANCE_MODULES[type_class] = tuple(dict.fromkeys(
        [*INSTANCE_MODULES.get(type_class, ()), *modules]))


def instance_modules(output: str) -> set[str]:
    """Modules for the type classes Lean ``failed to synthesize`` in ``output``."""
    out: set[str] = set()
    # the class is the head, or (dot notation on its argument, `volume.IsNegInvariant`)
    # the last capitalized part of the first word
    for word in re.findall(r"failed to synthesize(?: instance of type class)?\s+(?:@)?"
                           r"([^\W\d][\w.]*)", output):
        for part in reversed(word.split(".")):
            if part[:1].isupper():
                out.update(INSTANCE_MODULES.get(part, ()))
                break
    return out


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


#: how a type is written -> the word Mathlib's files use for it
_TYPE_WORDS = {"ℤ": "Int", "ℕ": "Nat", "ℚ": "Rat", "ℝ": "Real", "ℂ": "Complex", "→": "Pi",
               "×": "Prod", "⊕": "Sum"}
_INSTANCE_FILES: dict[tuple[str, str], list[tuple[str, str]]] = {}
#: path parts that say nothing about the type a file is about
_GENERIC = {"Mathlib", "Data", "Algebra", "Analysis", "Order", "Topology", "Basic", "Defs",
            "Logic", "Tactic", "Init", "Group", "Instances", "Lemmas"}
#: an operation's class -> the structures whose instances provide it (tried in order when
#: no instance of the class itself is found for the type: `-x` in a submodule comes from
#: its `AddCommGroup`)
STRONGER_CLASSES: dict[str, tuple[str, ...]] = {
    "Neg": ("AddCommGroup", "AddGroup", "AddSubgroupClass", "Ring"),
    "Sub": ("AddCommGroup", "AddGroup", "AddSubgroupClass", "Ring"),
    "Add": ("AddCommMonoid", "AddCommGroup", "AddSubmonoidClass", "Semiring"),
    "Zero": ("AddCommMonoid", "AddCommGroup", "AddSubmonoidClass", "Semiring"),
    "Mul": ("CommMonoid", "Monoid", "Semiring", "Ring"),
    "One": ("CommMonoid", "Monoid", "Semiring", "Ring"),
    "Inv": ("CommGroup", "Group", "Field", "DivisionRing"),
    "Div": ("CommGroup", "Group", "Field", "DivisionRing"),
    "SMul": ("Module", "MulAction", "DistribMulAction"),
}


def missing_instances(output: str) -> list[tuple[str, str]]:
    """``(class, type text)`` for each instance Lean ``failed to synthesize`` in ``output``
    (``("LocallyFiniteOrder", "(Fin n → ℤ)")``)."""
    out = []
    for word, rest in re.findall(r"failed to synthesize(?: instance of type class)?\s+(?:@)?"
                                 r"([^\W\d][\w.]*)([^\n]*)", output):
        cls = next((p for p in reversed(word.split(".")) if p[:1].isupper()), "")
        if cls and (cls, rest.strip()) not in out:
            out.append((cls, rest.strip()))
    return out


def search_instances(cls: str, type_text: str, mathlib: Any, limit: int = 3) -> list[str]:
    """Mathlib modules that declare an instance of ``cls`` and are, by their path, about a
    type in ``type_text`` (``LocallyFiniteOrder (Fin n → ℤ)``: ``Mathlib.Data.Pi.Interval``,
    ``Mathlib.Data.Int.Interval``). Instances have no name an index of names could list;
    this reads the source tree ``mathlib`` (slow: used only when nothing else was found)."""
    from pathlib import Path

    root = Path(mathlib)
    if not (root / "Mathlib").is_dir() or not cls:
        return []
    key = (str(root), cls)
    if key not in _INSTANCE_FILES:
        found: list[tuple[str, str]] = []
        want = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|scoped|local|protected)"
                          r"\s+)*instance\b[^\n]*(?:\n[ \t]+[^\n]*)?", re.M)
        word = re.compile(rf"(?<![\w.]){re.escape(cls)}(?![\w])")
        for f in sorted((root / "Mathlib").rglob("*.lean")):
            try:
                text = f.read_text(encoding="utf-8")
            except OSError:
                continue
            if cls not in text:
                continue
            hits = [m.group(0) for m in want.finditer(text) if word.search(m.group(0))]
            if hits:
                found.append((".".join(f.relative_to(root).with_suffix("").parts),
                              " ".join(hits)))
        _INSTANCE_FILES[key] = found
    words = {_TYPE_WORDS.get(w, w) for w in re.findall(r"[^\W\d]\w*|[ℤℕℚℝℂ→×⊕]", type_text)}
    words = {w for w in words if w[:1].isupper()} - _GENERIC
    scored = []
    for module, _ in _INSTANCE_FILES[key]:
        parts = set(module.split("."))
        n = len(words & parts)
        if n:
            scored.append((-n, len(module), module))
    return [m for _, _, m in sorted(scored)[:limit]]


#: additive word -> the multiplicative word `@[to_additive]` made it from
_ADDITIVE = {"add": "mul", "neg": "inv", "sub": "div", "zero": "one", "nsmul": "pow",
             "zsmul": "zpow", "vadd": "smul", "sum": "prod", "smul": "pow"}


def multiplicative_names(name: str) -> set[str]:
    """The names ``name`` may have been generated from by ``@[to_additive]``
    (``integral_add_right_eq_self`` from ``integral_mul_right_eq_self``): such a name is
    declared nowhere in the source text, so an index of the source does not have it."""
    space, _, short = name.rpartition(".")
    words = short.split("_")
    spots = [i for i, w in enumerate(words) if w in _ADDITIVE]
    out: set[str] = set()
    for mask_ in range(1, 2 ** min(len(spots), 6)):
        new = list(words)
        for bit, i in enumerate(spots[:6]):
            if mask_ >> bit & 1:
                new[i] = _ADDITIVE[words[i]]
        out.add((space + "." if space else "") + "_".join(new))
    return out


def nested_opens(opens: list[str], index: dict[str, Any]) -> list[str]:
    """``opens`` and, as Lean reads ``open Turing PartrecToTM2``, each namespace found
    inside another opened one (``Turing.PartrecToTM2``), when Mathlib has names there."""
    if len(opens) < 2:
        return list(opens)
    spaces: set[str] = set()
    for k in index.get("names", {}):
        parts = k.split(".")
        for i in range(2, len(parts)):
            spaces.add(".".join(parts[:i]))
    out = list(opens)
    for a in opens:
        for b in opens:
            if a != b and f"{a}.{b}" in spaces and f"{a}.{b}" not in out:
                out.append(f"{a}.{b}")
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


def _declared_namespaces(text: str) -> set[str]:
    """Namespaces the file itself declares (``namespace A`` then ``namespace B``: A, A.B)."""
    out: set[str] = set()
    stack: list[str] = []
    for m in re.finditer(r"^\s*(namespace|end)\b\s*(\S*)", text, re.M):
        if m.group(1) == "namespace":
            stack.extend(m.group(2).split("."))
            for k in range(1, len(stack) + 1):
                out.add(".".join(stack[:k]))
        elif stack and m.group(2) and m.group(2).split(".")[-1] == stack[-1]:
            del stack[-len(m.group(2).split(".")):]
    return out


def dot_candidates(text: str) -> set[str]:
    """``T.f`` for each ``h.f`` in a proof where ``h : T …`` is a hypothesis whose type is
    written (a binder or ``have h : T``): the lemma that dot notation reaches, which the
    file never names (``he.div`` with ``he : HasDerivAt …`` is ``HasDerivAt.div``)."""
    from .source import _tokens, body_local_types, local_types, parse_source

    out: set[str] = set()
    try:
        decls = parse_source(text).declarations
    except Exception:  # noqa: BLE001 - a reading aid; never fatal
        return out
    for d in decls:
        loc = local_types(d)
        loc.update({k: v for k, v in body_local_types(d.body).items() if v})
        heads = {v for v in loc.values() if v}
        tokens = _tokens(d.body)
        for tok in tokens:
            parts = tok.split(".")
            head = loc.get(parts[0], "")
            if len(parts) >= 2 and head:
                out.add(f"{head}.{parts[1]}")
            # Mathlib's naming convention: `hasDerivAt_const` concludes `HasDerivAt …`
            first = parts[-1].split("_")[0]
            if "_" in parts[-1] and first[:1].islower() and any(c.isupper() for c in first):
                heads.add(first[0].upper() + first[1:])
        # fields used on a term's result, `(hasDerivAt_id t).sub_const s` or `h.mul`, tried
        # on every head (a name that does not exist only finds no module)
        fields = set(re.findall(r"\)\.([^\W\d][\w']*)", d.body))
        local = {*loc, *body_local_types(d.body)}
        fields |= {t.split(".")[1] for t in tokens if "." in t and t.split(".")[0] in local}
        out |= {f"{h}.{f}" for h in heads for f in fields}
    return out


def field_modules(output: str, text: str, index: dict[str, Any]) -> set[str]:
    """For Lean's "Invalid field `f`" errors: the modules of ``T.f`` for every type head
    ``T`` of a hypothesis in ``text`` (dot notation on a hypothesis Lean could not resolve
    because the lemma's module is not imported)."""
    from .source import body_local_types, local_types, parse_source

    fields = set(re.findall(r"Invalid field [`'‘]([^`'’]+)[`'’]", output))
    if not fields:
        return set()
    heads: set[str] = set()
    try:
        for d in parse_source(text).declarations:
            heads |= {v for v in local_types(d).values() if v}
            heads |= {v for v in body_local_types(d.body).values() if v}
    except Exception:  # noqa: BLE001
        return set()
    table = index.get("names", {})
    out: set[str] = set()
    for f in fields:
        found = {table[f"{h}.{f}"][0] for h in heads if f"{h}.{f}" in table}
        # the field of a term that is not a hypothesis (`(ContDiff.contDiffAt hF).foo`):
        # the few Mathlib names ending in `.foo`
        out |= found or modules_by_suffix({f}, index)
    return out


_NO_THEOREMS = re.compile(
    r"No theorems found for [`'‘]([^`'’]+)[`'’] in order to prove [`'‘]([^\W\d]\w*)")


def fun_prop_modules(output: str, index: dict[str, Any], limit: int = 3) -> set[str]:
    """For ``fun_prop``'s "No theorems found for `Real.exp` in order to prove `ContDiff …`":
    the modules of the Mathlib lemmas named for that function and that property
    (``Real.contDiff_exp``), whose ``@[fun_prop]`` attribute the module did not import."""
    table = index.get("names", {})
    out: set[str] = set()
    for func, prop in set(_NO_THEOREMS.findall(output)):
        space, _, short = func.rpartition(".")
        want = prop[:1].lower() + prop[1:]
        hits = sorted((v[0] for k, v in table.items()
                       if k.startswith(space + ".") and want in k.rsplit(".", 1)[-1]
                       and short in k.rsplit(".", 1)[-1].split("_")), key=len)
        out.update(hits[:limit])
    return out


def minimal_imports(text: str, project: Any = None) -> list[str]:
    """``import`` lines for ``text`` without ``import Mathlib`` (see the module docstring)."""
    from ..mathlib_index import load_index

    index = load_index(project)
    body = re.sub(r"--[^\n]*|/-.*?-/", " ", text, flags=re.S)
    names = set(_IDENT.findall(body)) | dot_candidates(text)
    opens = nested_opens(_opens(text), index)
    mods = modules_for(names, index, opens)
    own = _declared_namespaces(text)
    mods |= namespace_modules([ns for ns in opens if ns not in own and ns != "_root_"
                               and any(k.startswith(ns + ".") for k in index.get("names", {}))
                               ], index)
    tactics = {m for t, m in TACTIC_MODULES.items() if m and re.search(rf"\b{re.escape(t)}\b",
                                                                        body)}
    keep = [ln.split()[1] for ln in text.splitlines()
            if ln.startswith("import ") and len(ln.split()) > 1 and ln.split()[1] != "Mathlib"]
    return sorted({*BASE, *mods, *tactics, *notation_modules(text), *keep} - {"Init"})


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


__all__ = ["BASE", "INSTANCE_MODULES", "TACTIC_MODULES", "dot_candidates", "field_modules",
           "fun_prop_modules", "notation_modules", "NOTATION_MODULES", "nested_opens",
           "multiplicative_names", "missing_instances", "search_instances",
           "STRONGER_CLASSES",
           "instance_modules", "minimal_imports",
           "modules_by_suffix", "modules_for", "register_instance_modules", "unknown_names",
           "with_imports"]
