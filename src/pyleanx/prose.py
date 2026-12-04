"""A written proof read back as prose: ``pl.prose(theorem)``.

Proofs built from ``pl.let``, ``pl.claim`` and ``pl.conclude`` read like a textbook:

    Theorem. For all x ∈ ℝ: sin² x + cos² x = 1.
    Proof.
      1. Let f(t) = sin² t + cos² t.
      2. f is differentiable.
      3. f′(t) = 0 for all t.  (sin′ = cos, cos′ = −sin)
      4. f(x) = f(0), since a differentiable function with derivative 0 is constant.
      5. f(0) = 1.  (sin 0 = 0, cos 0 = 1)
      Hence sin² x + cos² x = 1. ∎

This is a *view* of the proof that Lean checks, step by step: every printed step is a
``have`` in the Lean source, and the ∎ line reports the verification result only when one
is supplied. Other tactics are shown as Lean text.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .expr import FALSE, Expr, Logic, NotP, Quant, Var
from .proofs import (
    CaseSplit,
    Chain,
    Choose,
    Claim,
    Conclude,
    Fix,
    InductionOn,
    Let,
    Name,
    Steps,
    Suffices,
    SupposeNot,
    Tactic,
    Take,
    TermApp,
)

_WRITTEN = (Claim, Conclude, Let, Fix, Take, Choose, SupposeNot, CaseSplit, InductionOn, Chain,
            Suffices)

if TYPE_CHECKING:
    from .backend.interface import VerificationResult
    from .theorem import Theorem

_SUP = str.maketrans("0123456789+-n", "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻ⁿ")
_SUB = str.maketrans("0123456789nikm", "₀₁₂₃₄₅₆₇₈₉ₙᵢₖₘ")
_SYMBOLS = {
    "angle": "∠", "parallel": "∥", "perp": "⊥", "sim": "∼", "triangle": "△", "neg": "¬", "in": "∈",
    "notin": "∉", "forall": "∀", "exists": "∃", "le": "≤", "leq": "≤", "ge": "≥", "geq": "≥",
    "ne": "≠", "neq": "≠", "cdot": "·", "times": "×", "mapsto": "↦", "to": "→", "pi": "π",
    "Longrightarrow": "⟹", "Rightarrow": "⇒", "iff": "⟺", "land": "∧", "lor": "∨",
    "wedge": "∧", "vee": "∨", "sum": "∑", "prod": "∏", "int": "∫", "infty": "∞",
    "oint": "∮", "cong": "≅", "setminus": "∖", "partial": "∂",
    "lvert": "|", "rvert": "|", "lVert": "‖", "rVert": "‖", "bmod": "mod", "quad": " ",
    "qquad": " ", "alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "epsilon": "ε",
    "theta": "θ", "varepsilon": "ε", "mid": "∣", "varphi": "φ", "lambda": "λ", "mu": "μ",
    "sigma": "σ", "phi": "φ", "omega": "ω", "xi": "ξ", "eta": "η", "zeta": "ζ", "psi": "ψ",
    "chi": "χ", "nu": "ν", "tau": "τ", "rho": "ρ", "kappa": "κ", "bigcup": "⋃", "subseteq": "⊆",
    "cup": "∪", "cap": "∩", "dots": "…", "ldots": "…", "cdots": "⋯",
}
_BB = {"R": "ℝ", "N": "ℕ", "Z": "ℤ", "Q": "ℚ", "C": "ℂ"}


def _group(s: str, i: int) -> tuple[str, int]:
    """The ``{…}`` group starting at ``s[i]`` (or one character), and the index after it."""
    if i < len(s) and s[i] == "{":
        depth = 0
        for j in range(i, len(s)):
            depth += {"{": 1, "}": -1}.get(s[j], 0)
            if depth == 0:
                return s[i + 1:j], j + 1
        return s[i + 1:], len(s)
    return (s[i], i + 1) if i < len(s) else ("", i)


_KEPT = 0xE100
_TEX_ESCAPES = (("\\textbackslash{}", "\\"), ("\\^{}", "^"), ("\\~{}", "~"), ("\\_", "_"),
                ("\\#", "#"), ("\\%", "%"), ("\\&", "&"), ("\\$", "$"), ("\\{", "{"),
                ("\\}", "}"))


def _untex(s: str) -> str:
    """The Lean text that :mod:`pyleanx.render.latex` escaped for ``\\texttt``."""
    for tex, ch in _TEX_ESCAPES:
        s = s.replace(tex, ch)
    return s


def _atomic(t: str) -> bool:
    return bool(re.fullmatch(r"[\w′|∠]+|\(.*\)|\|.*\|", t)) and " " not in t.strip("()|")


def latex_text(s: str) -> str:
    """Unicode text for the LaTeX PyLeanX produces (display only)."""
    out: list[str] = []
    kept: list[str] = []  # Lean text: one private-use character each until the end
    i = 0
    while i < len(s):
        c = s[i]
        if c == "\\":
            m = re.match(r"\\([A-Za-z]+)|\\(.)", s[i:])
            assert m is not None
            cmd = m.group(1) or m.group(2)
            i += m.end()
            if cmd in ("left", "right"):
                continue
            if cmd == "frac":
                num, i = _group(s, i)
                den, i = _group(s, i)
                n, d = latex_text(num), latex_text(den)
                # a denominator like 2t is a product: 2/(2t), not 2/2t
                d_ok = _atomic(d) and not re.fullmatch(r"\d+[^\d(|].*", d)
                out.append(f"{n if _atomic(n) else f'({n})'}/{d if d_ok else f'({d})'}")
            elif cmd == "sqrt":
                arg, i = _group(s, i)
                a = latex_text(arg)
                out.append(f"√{a}" if re.fullmatch(r"\w|\d+|\(.*\)", a) else f"√({a})")
            elif cmd == "texttt":  # Lean text (pl.lean_term): shown as written
                arg, i = _group(s, i)
                out.append(chr(_KEPT + len(kept)))
                kept.append(_untex(arg))
            elif cmd in ("text", "operatorname", "mathrm", "mathbf", "mathcal"):
                arg, i = _group(s, i)
                out.append(latex_text(arg) if "\\" in arg and cmd != "text" else arg)
            elif cmd == "mathbb":
                arg, i = _group(s, i)
                out.append(_BB.get(arg, arg))
            elif cmd == "bar":
                arg, i = _group(s, i)
                out.append(latex_text(arg) + "̄")
            elif cmd in ("hat", "widehat"):  # f̂ (combining circumflex)
                arg, i = _group(s, i)
                a = latex_text(arg)
                out.append(a + "̂" if len(a) == 1 else f"({a})^")
            elif cmd == "overline":
                arg, i = _group(s, i)
                out.append(f"segment {latex_text(arg)}")
            elif cmd in (",", ";", " ", "!"):
                out.append(" " if cmd != "!" else "")
            elif cmd in _SYMBOLS:
                out.append(_SYMBOLS[cmd])
            else:
                out.append(cmd)  # \sin, \cos, \log, \exp …
            continue
        if c in "^_":
            arg, i = _group(s, i + 1)
            t = latex_text(arg)
            if c == "^" and re.fullmatch(r"[0-9+\-n]+", t):
                out.append(t.translate(_SUP))
            elif c == "_" and re.fullmatch(r"[0-9nikm]+", t):
                out.append(t.translate(_SUB))
            else:
                out.append(f"{c}{t}" if _atomic(t) else f"{c}({t})")
            continue
        if c in "{}":
            i += 1
            continue
        out.append(c)
        i += 1
    text = re.sub(r"\s+", " ", "".join(out)).strip()
    text = re.sub(r"\((sin|cos|tan) (\w+)\)([²³⁴])", r"\1\3 \2", text)  # (sin x)² → sin² x
    text = re.sub(r"\|\s*([^|]*?)\s*\|", r"|\1|", text)  # | AD | → |AD|
    text = re.sub(r"‖\s*([^‖]*?)\s*‖", r"‖\1‖", text)  # ‖ z ‖ → ‖z‖
    text = re.sub(r"([∠△]) ", r"\1", text).replace("'", "′")
    text = re.sub(r"¬ ?(\w+) collinear", r"\1 is a triangle", text)
    # casts are implicit in writing: (k + 1 : ℝ) x → (k + 1)x, (n : ℝ) x → nx
    text = re.sub(r"\((\w+) : [ℝℚℤℕ]\)", r"\1", text)
    text = re.sub(r"\(([^():]+) : [ℝℚℤℕ]\)", r"(\1)", text)
    text = re.sub(r"(?<![A-Za-z])([A-Za-z]) ([A-Za-z])(?![A-Za-z])", r"\1\2", text)  # a b → ab
    text = re.sub(r"(?<![\w.])(\d+) ([A-Za-z](?![A-Za-z])|\()", r"\1\2", text)  # 2 k → 2k
    text = re.sub(r"(?<![A-Za-z])([A-Za-z]) \(", r"\1(", text)  # k (n + 1) → k(n + 1)
    text = re.sub(r"\) ([A-Za-z])(?![A-Za-z])", r")\1", text)  # (1 + k) x → (1 + k)x
    text = text.replace(") (", ")(")  # (2k + 1) (k + 1) → (2k + 1)(k + 1)
    text = re.sub(r"(?<![A-Za-z])([A-Za-z]) ([A-Za-z])(?![A-Za-z])", r"\1\2", text)
    for k, lean in enumerate(kept):
        text = text.replace(chr(_KEPT + k), lean)
    return text


def plain(e: Expr, functions: tuple[str, ...] = ()) -> str:
    """Readable one-line text for an expression (from its LaTeX display): sin² x, f′(t),
    ∠ABC, AD/AB, √(ab), ∀ t ∈ ℝ. Display only; Lean checks the expression itself."""
    del functions  # function application already prints as f(x)
    words = getattr(e, "words", "")
    if words:  # Lean text given with its reading
        return str(words)
    return latex_text(e.to_latex())


def _fact_text(t: Any, hyps: dict[str, str], fns: tuple[str, ...] = ()) -> str:
    if isinstance(t, Name):
        if t.label:
            return t.label
        if t.name in hyps:
            return f"{hyps[t.name]} ({t.name})"
        return t.name
    if isinstance(t, TermApp):
        return _fact_text(t.fn, hyps, fns)
    if isinstance(t, Expr):
        return plain(t, fns)
    return str(t)


@dataclass
class ProseStep:
    """One printed step. ``blocks`` hold nested proofs (cases, induction, a claim's
    own proof): each is ``(heading text, heading LaTeX-markdown, steps)``."""

    kind: str  # let | claim | conclude | fix | take | choose | suppose | cases | induction
    #            | chain | suffices | lean
    text: str  # plain text of the sentence (without number or reason)
    latex: str  # markdown with $…$ maths ("" for Lean steps)
    reason: str = ""  # the note, else the cited facts in words
    name: str = ""
    blocks: list[tuple[str, str, list[ProseStep]]] = field(default_factory=list)


def _sentence(s: ProseStep, md: bool) -> str:
    body = s.latex if md else s.text
    reason = s.reason
    if s.kind == "words":  # a Lean tactic in words: already a sentence
        if not reason:
            return body
        return f"{body} — *{reason}*" if md else f"{body}  ({reason})"
    if s.kind == "conclude":
        tail = f" ({reason})" if reason else ""
        return f"{body}{tail}."
    if md:
        tail = f" — *{reason}*" if reason else ""
        return f"{body}.{tail}"
    tail = f"  ({reason})" if reason else ""
    return f"{body}.{tail}"


def _lines(steps: list[ProseStep], prefix: str, depth: int, md: bool, top: bool,
           start: int = 0) -> list[str]:
    """Numbered lines; the blocks of one step continue its numbering (3.1, 3.2 in case 1,
    3.3 in case 2), so every printed number names one step."""
    out: list[str] = []
    pad = ("   " if md else "  ") * depth + ("" if md else "  ")
    n = start
    for s in steps:
        if s.kind == "conclude":
            end = " ∎" if top else ""
            text = _sentence(s, md)
            out.append(("\n" if md and top else "") + f"{pad}{text}{end}")
            continue
        n += 1
        num = f"{prefix}{n}"
        if s.kind == "lean":
            out.append(f"{pad}{num}. " + (f"Lean: `{s.text}`" if md else f"[Lean] {s.text}"))
        else:
            out.append(f"{pad}{num}. {_sentence(s, md)}")
        done = 0
        for head_text, head_md, sub in s.blocks:
            inner = ("   " if md else "  ") * (depth + 1) + ("" if md else "  ")
            if head_text:
                out.append(f"{inner}{head_md if md else head_text}")
            out.extend(_lines(sub, f"{num}.", depth + 1, md, False, done))
            done += sum(1 for x in sub if x.kind != "conclude")
    return out


@dataclass
class Prose:
    """A theorem and its written proof, ready to read (``print`` or Jupyter)."""

    name: str
    statement: str
    statement_latex: str
    steps: list[ProseStep] = field(default_factory=list)
    avoid: tuple[str, ...] = ()
    status: str = ""  # "" when no verification result was supplied
    statement_md: str = ""  # markdown of the statement when it is laid out as a list

    def __str__(self) -> str:
        out = [f"Theorem ({self.name}). {self.statement}", "Proof."]
        out.extend(_lines(self.steps, "", 0, False, True))
        if self.avoid:
            out.append("  Without using: " + ", ".join(self.avoid) + ".")
        out.append(self.status or "  (not yet checked by Lean: call .verify())")
        return "\n".join(out)

    def to_markdown(self) -> str:
        return _hide_casts(self._markdown())

    def _markdown(self) -> str:
        stated = self.statement_md or f"${self.statement_latex}$"
        out = [f"**Theorem** (`{self.name}`). {stated}", "", "*Proof.*", ""]
        lines = _lines(self.steps, "", 0, True, True)
        for k, nxt in enumerate(lines[1:]):
            if nxt.startswith(" ") and nxt.strip():  # a sub-step: on its own line
                lines[k] += "  "
        out.extend(lines)
        if self.avoid:
            out.append("\nWithout using: " + ", ".join(f"`{a}`" for a in self.avoid) + ".")
        status: list[str] = []
        for line in self.status.strip().splitlines():
            line = line.strip()
            if line.startswith("• "):  # explanations of a rejection: a list, not code
                if status and not status[-1].startswith("- "):
                    status.append("")
                line = "- " + line[2:]
            status.append(line)
        out.append("\n" + ("\n".join(status) or "*Not yet checked by Lean.*"))
        return "\n".join(out)

    def _repr_markdown_(self) -> str:
        return self.to_markdown()


# the cast's own parentheses: nothing between them opens or closes another pair
_CAST = re.compile(r"\\left\(((?:(?! : \\mathbb|\\left\(|\\right\)).)+?) : "
                   r"\\mathbb\{[RQZNC]\}\\right\)")


def _hide_casts(text: str) -> str:
    """Written proofs show ``(n : ℝ)`` as ``n``, as a book does (Lean keeps the cast)."""
    return _CAST.sub(r"\1", text)


def _m(e: Expr) -> str:
    from .terms import LeanTerm

    if isinstance(e, LeanTerm) and e.words:  # Lean text with its reading: the words
        return _md_words(e.words)
    if isinstance(e, LeanTerm) and "`" not in e.text:  # Lean text: code, which wraps
        return f"`{plain(e)}`"
    return f"${e.to_latex()}$"


def _md_words(words: str) -> str:
    """Words with `code` spans, safe as markdown: ``_ * $`` outside the spans escaped."""
    parts = words.split("`")
    for k in range(0, len(parts), 2):
        parts[k] = re.sub(r"([_*$\[\]<])", r"\\\1", parts[k])
    return "`".join(parts)


def _conjuncts(text: str) -> list[str]:
    """``A ∧ B ∧ C`` split at the conjunctions outside brackets and binders."""
    depth, parts, start = 0, [], 0
    for i, ch in enumerate(text):
        depth += (ch in "(⟨[{") - (ch in ")⟩]}")
        if depth:
            continue
        if ch in "→↔∨":  # a weaker connective: not a conjunction
            return [text.strip()]
        if ch in "∀∃λ∑∏∫" or text.startswith("fun ", i):
            break  # a binder takes the rest
        if ch == "∧":
            parts.append(text[start:i].strip())
            start = i + 1
    parts.append(text[start:].strip())
    return parts


def _let_texts(t: Let) -> tuple[str, str]:
    from .terms import Lam

    v = t.var.name
    if isinstance(t.value, Lam):
        args = ", ".join(x.name for x in t.value.vars)
        return (f"Let {v}({args}) = {plain(t.value.body)}",
                f"Let ${v}({args}) = {t.value.body.to_latex()}$")
    words = getattr(t.value, "words", "")
    if words:  # Lean text given with its reading: words, not a formula
        return f"Let {v} = {words}", f"Let ${v}$ = {_md_words(words)}"
    return f"Let {v} = {plain(t.value)}", f"Let ${v} = {t.value.to_latex()}$"


def _sort_text(s: Any) -> tuple[str, str]:
    from .render.latex import latex_sort

    tex = latex_sort(s)
    return latex_text(tex), tex


def _var_list(vs: tuple[Var, ...]) -> tuple[str, str]:
    groups: dict[tuple[str, str], list[str]] = {}
    for v in vs:
        groups.setdefault(_sort_text(v.sort), []).append(v.name)
    text = ", ".join(f"{', '.join(ns)} ∈ {st}" for (st, _), ns in groups.items())
    tex = ", ".join(f"${', '.join(ns)} \\in {sl}$" for (_, sl), ns in groups.items())
    return text, tex


def _peel_forall(target: Expr | None, fixed: tuple[Var, ...]) -> Expr | None:
    from .binders import substitute

    for v in fixed:
        if not (isinstance(target, Quant) and target.kind == "forall" and target.vars):
            return None
        first, rest = target.vars[0], target.vars[1:]
        body = substitute(target.body, {first.uid: v})
        target = Quant("forall", rest, body) if rest else body
    return target


def _peel_implies(target: Expr | None, n: int) -> Expr | None:
    for _ in range(n):
        if isinstance(target, Logic) and target.op == "implies":
            target = target.rhs
        elif isinstance(target, NotP):
            target = FALSE
        else:
            return None
    return target


def _instantiate_exists(target: Expr | None, ws: tuple[Expr, ...]) -> Expr | None:
    from .binders import substitute

    for w in ws:
        if not (isinstance(target, Quant) and target.kind == "exists" and target.vars):
            return None
        first, rest = target.vars[0], target.vars[1:]
        body = substitute(target.body, {first.uid: w})
        target = Quant("exists", rest, body) if rest else body
    return target


class _Reader:
    def __init__(self, hyps: dict[str, str]) -> None:
        self.hyps = dict(hyps)
        self.labels: dict[str, str] = {}  # step name -> printed number ("3.1")
        self.prefix = ""

    def fact(self, f: Any) -> str:
        if isinstance(f, Name) and not f.label and f.name in self.labels:
            return f"by step {self.labels[f.name]}"
        return _fact_text(f, self.hyps)

    def reason(self, facts: tuple[Any, ...], note: str) -> str:
        # a family cited by one description ("CPCTC") is named once
        return note or ", ".join(dict.fromkeys(self.fact(f) for f in facts))

    def block(self, t: Tactic | None, target: Expr | None,
              prefix: str | None = None, start: int = 0) -> list[ProseStep]:
        saved = self.prefix
        if prefix is not None:
            self.prefix = prefix
        out: list[ProseStep] = []
        n = start
        for s in _steps(t):
            if not isinstance(s, _WRITTEN):  # a Lean tactic: in words
                for st in self.lean(s):
                    n += 1
                    if st.name:
                        self.labels[st.name] = f"{self.prefix}{n}"
                    out.append(st)
                target = None
                continue
            if not isinstance(s, Conclude):
                n += 1
            here = f"{self.prefix}{n}"
            for nm in (getattr(s, "name", ""),):
                if nm and isinstance(s, (Claim, Chain)):
                    self.labels[nm] = here
            self.here = here
            step, target = self.step(s, target)
            out.append(step)
        self.prefix = saved
        return out

    def lean(self, s: Tactic) -> list[ProseStep]:
        """A Lean tactic as sentences (:func:`pyleanx.reading.sketch.tactic_steps`); the
        tactic text itself when it cannot be read."""
        text = str(s)
        try:
            from .reading.sketch import tactic_steps

            out = [self._worded(k) for k in tactic_steps(text)]
        except Exception:  # noqa: BLE001 - the prose must never fail
            out = []
        return out or [ProseStep("lean", text.replace("\n", "; "), "")]

    def _worded(self, k: Any) -> ProseStep:
        words = k.words or f"`{k.text}`"
        used = set(re.findall(r"[^\W\d][\w'₀-₉]*", k.text))
        cited = [f"{n} is step {num}" for n, num in self.labels.items()
                 if n in used and not k.children]
        st = ProseStep("words", words, _md_words(words), ", ".join(cited), k.label)
        if k.children:
            st.blocks.append(("", "", [self._worded(c) for c in k.children]))
        return st

    def step(self, s: Tactic, target: Expr | None) -> tuple[ProseStep, Expr | None]:
        if isinstance(s, Let):
            text, tex = _let_texts(s)
            return ProseStep("let", text, tex, s.note), target
        if isinstance(s, Claim):
            self.hyps[s.name] = plain(s.prop)
            st = ProseStep("claim", plain(s.prop), _m(s.prop), self.reason(s.facts, s.note),
                           s.name)
            if s.proof is not None and _is_written(s.proof):
                st.reason = s.note
                st.blocks.append(("Proof.", "*Proof.*",
                                  self.block(s.proof, s.prop, f"{self.here}.")))
            elif s.proof is not None and not st.reason:  # proved by Lean tactics
                how = self.block(s.proof, s.prop, f"{self.here}.")
                if len(how) == 1 and how[0].kind == "words" and not how[0].blocks:
                    one = how[0].text.rstrip(".")
                    st.reason = one[:1].lower() + one[1:]
                elif how and all(h.kind == "words" for h in how):
                    st.blocks.append(("Proof.", "*Proof.*", how))
            return st, target
        if isinstance(s, Conclude):
            reason = self.reason(s.facts, s.note)
            if target is not None and target._key() == FALSE._key():
                text, tex = "This is a contradiction", "This is a contradiction"
            elif target is not None and len(getattr(target, "words", "")) <= _RESTATED:
                text, tex = f"Hence {plain(target)}", f"Hence {_m(target)}"
            else:
                text, tex = "This proves the claim", "This proves the claim"
            return ProseStep("conclude", text, tex, reason), target
        if isinstance(s, Fix):
            vt, vtex = _var_list(s.vars)
            ht = " and ".join(plain(p) for _, p in s.hyps)
            htex = " and ".join(_m(p) for _, p in s.hyps)
            for n, p in s.hyps:
                self.hyps[n] = plain(p)
            if s.vars and s.hyps:
                text, tex = f"Let {vt} with {ht}", f"Let {vtex} with {htex}"
            elif s.vars:
                text, tex = f"Let {vt} be arbitrary", f"Let {vtex} be arbitrary"
            else:
                text, tex = f"Assume {ht}", f"Assume {htex}"
            new = _peel_implies(_peel_forall(target, s.vars), len(s.hyps))
            return ProseStep("fix", text, tex, s.note), new
        if isinstance(s, Take):
            names = (target.vars if isinstance(target, Quant) and target.kind == "exists"
                     else ())
            parts, tparts = [], []
            for i, w in enumerate(s.witnesses):
                if i < len(names) and plain(w) != names[i].name:
                    parts.append(f"{names[i].name} = {plain(w)}")
                    tparts.append(f"${names[i].name} = {w.to_latex()}$")
                else:
                    parts.append(plain(w))
                    tparts.append(_m(w))
            new = _instantiate_exists(target, s.witnesses)
            text, tex = "Take " + ", ".join(parts), "Take " + ", ".join(tparts)
            note = s.note
            if s.such_that is not None:
                text += f"; then {plain(s.such_that)}"
                tex += f"; then {_m(s.such_that)}"
                note = self.reason(s.facts, s.note)
                if isinstance(new, Logic) and new.op == "and":
                    new = new.rhs
            return ProseStep("take", text, tex, note), new
        if isinstance(s, Choose):
            vt = ", ".join(v.name for v in s.vars)
            conj: list[Expr] = []
            rest = s.prop
            for _ in s.names[:-1]:  # "hφ hlim" names the parts of a conjunction
                if isinstance(rest, Logic) and rest.op == "and":
                    conj.append(rest.lhs)
                    rest = rest.rhs
            conj.append(rest)
            if len(conj) == len(s.names):
                self.hyps.update({n: plain(p) for n, p in zip(s.names, conj, strict=True)})
            else:
                self.hyps.update({n: plain(s.prop) for n in s.names})
            return ProseStep("choose", f"Choose {vt} such that {plain(s.prop)}",
                             f"Choose ${vt}$ such that {_m(s.prop)}",
                             self.reason(s.facts, s.note)), target
        if isinstance(s, SupposeNot):
            if s.prop is not None:
                self.hyps[s.name] = plain(s.prop)
                text, tex = plain(s.prop), _m(s.prop)
            elif target is not None:
                text, tex = f"¬({plain(target)})", f"$\\neg({target.to_latex()})$"
            else:
                text, tex = "the claim is false", "the claim is false"
            return ProseStep("suppose", f"Suppose, for contradiction, that {text}",
                             f"Suppose, for contradiction, that {tex}", s.note), FALSE
        if isinstance(s, CaseSplit):
            props = [c.prop for c in s.cases]
            st = ProseStep("cases",
                           "Either " + " or ".join(plain(p) for p in props),
                           "Either " + " or ".join(_m(p) for p in props),
                           self.reason(s.facts, s.note))
            here = self.here
            done = 0
            for i, c in enumerate(s.cases, start=1):
                self.hyps[c.name] = plain(c.prop)
                note = f" ({c.note})" if c.note else ""
                sub = self.block(c.body, target, f"{here}.", done)
                done += sum(1 for x in sub if x.kind != "conclude")
                st.blocks.append((f"Case {i}: {plain(c.prop)}.{note}",
                                  f"*Case {i}:* {_m(c.prop)}.{note}", sub))
            return st, target
        if isinstance(s, InductionOn):
            from .binders import substitute
            from .expr import _lift

            nv, kv = s.var, s.k
            here = self.here
            zero = _lift(0) if nv.sort is None else _lit0(nv.sort)
            p0 = substitute(target, {nv.uid: zero}) if target is not None else None
            pk = substitute(target, {nv.uid: kv}) if target is not None else None
            pk1 = substitute(target, {nv.uid: kv + 1}) if target is not None else None
            if pk is not None:
                self.hyps[s.ih] = plain(pk)
            st = ProseStep("induction", f"We use induction on {nv.name}",
                           f"We use induction on ${nv.name}$", s.note)
            st.blocks.append(
                ("Base case" + (f": {plain(p0)}." if p0 is not None else "."),
                 "*Base case*" + (f": {_m(p0)}." if p0 is not None else "."),
                 self.block(s.base, p0, f"{here}.")))
            head = (f"Inductive step: assume {plain(pk)} ({s.ih}); we show {plain(pk1)}."
                    if pk is not None and pk1 is not None else
                    f"Inductive step: assume the claim for {kv.name} ({s.ih}).")
            head_md = (f"*Inductive step:* assume {_m(pk)} ({s.ih}); we show {_m(pk1)}."
                       if pk is not None and pk1 is not None else head)
            done = sum(1 for x in st.blocks[0][2] if x.kind != "conclude")
            st.blocks.append((head, head_md, self.block(s.step, pk1, f"{here}.", done)))
            return st, target
        if isinstance(s, Chain):
            parts = [plain(s.first)]
            tparts = [s.first.to_latex()]
            reasons = []
            for rel, e, facts, note in s.links:
                r = self.reason(facts, note)
                parts.append(f"{rel} {plain(e)}" + (f" ({r})" if r else ""))
                tparts.append(f"{_TEX_REL[rel]} {e.to_latex()}" + (
                    f" \\quad \\text{{({_tex_escape(r)})}}" if r else ""))
                reasons.append(r)
            stmt = s.statement()
            self.hyps[s.name] = plain(stmt)
            text = " ".join(parts)
            tex = "$" + " ".join(tparts) + "$"
            return ProseStep("chain", text, tex, "", s.name), target
        if isinstance(s, Suffices):
            return ProseStep("suffices", f"It suffices to show {plain(s.prop)}",
                             f"It suffices to show {_m(s.prop)}",
                             self.reason(s.facts, s.note)), s.prop
        return ProseStep("lean", str(s).replace("\n", "; "), ""), None


_TEX_REL = {"=": "=", "≤": r"\le", "<": "<", "≥": r"\ge", ">": ">"}


def _tex_escape(s: str) -> str:
    return re.sub(r"([{}%$&#_])", r"\\\1", s)


def _lit0(sort: Any) -> Expr:
    from .expr import _lit

    return _lit(0, sort)


def _is_written(t: Tactic) -> bool:
    return any(isinstance(s, _WRITTEN) for s in _steps(t))


def _steps(t: Tactic | None) -> list[Tactic]:
    if t is None:
        return []
    if isinstance(t, Steps):
        return [x for s in t.tactics for x in _steps(s)]
    return [t]


def _statement(thm: Theorem) -> str:
    from .render.lean import theorem_type_params

    hyps = [plain(h.prop) for h in thm.assumptions]
    stmt = plain(thm.conclusion)
    if hyps:
        stmt = "if " + ", ".join(hyps) + ", then " + stmt
    lead = []
    for p in theorem_type_params(thm):
        what = p.label or ("type with " + ", ".join(p.classes) if p.classes else "type")
        lead.append(f"every {what} {p.lean}")
    if thm.variables:
        lead.append("all " + _var_list(thm.variables)[0])
    if lead:
        return f"For {' and '.join(lead)}: {stmt}."
    return stmt[0].upper() + stmt[1:] + "."


#: a goal stated in more words than this is not repeated by the closing "Hence …"
_RESTATED = 80


def _named_statement(thm: Theorem, names: bool = True) -> tuple[str, str]:
    """The statement with one hypothesis per line (text, markdown), named when the proof
    cites hypotheses by name."""
    from .render.lean import theorem_type_params
    from .terms import LeanTerm

    lead, lead_md = [], []
    for p in theorem_type_params(thm):
        what = p.label or ("type with " + ", ".join(p.classes) if p.classes else "type")
        lead.append(f"every {what} {p.lean}")
        lead_md.append(f"every {what} `{p.lean}`")
    if thm.variables:
        vt, vtex = _var_list(thm.variables)
        lead.append("all " + vt)
        lead_md.append("all " + vtex)
    c = thm.conclusion
    parts = _conjuncts(plain(c)) if isinstance(c, LeanTerm) else [plain(c)]
    if len(parts) > 2:
        concl = "all of:" + "".join(f"\n    • {p}" for p in parts)
        concl_md = "all of:\n\n" + "\n".join(f"- `{p}`" for p in parts)
    else:
        concl, concl_md = plain(c) + ".", _m(c) + "."
    text = f"For {' and '.join(lead)}" if lead else ""
    md = f"For {' and '.join(lead_md)}" if lead_md else ""
    if thm.assumptions:
        text += (", assume" if lead else "Assume") + "".join(
            f"\n    {h.name + ': ' if names else '• '}{plain(h.prop)}"
            for h in thm.assumptions) + "\n  Then "
        md += (", assume" if lead else "Assume") + "\n\n" + "\n".join(
            f"- {'`' + h.name + '`: ' if names else ''}{_m(h.prop)}"
            for h in thm.assumptions) + "\n\nThen "
    elif lead:
        text, md = text + ": ", md + ": "
    if not text:  # no variables and no hypotheses: the conclusion starts the sentence
        concl, concl_md = concl[:1].upper() + concl[1:], concl_md[:1].upper() + concl_md[1:]
    return text + concl, md + concl_md


def prose(thm: Theorem, result: VerificationResult | None = None) -> Prose:
    """The theorem's proof as readable steps; pass ``thm.verify()``'s result to include
    Lean's verdict. Only ``verified`` results are reported as checked."""
    hyps = {h.name: plain(h.prop) for h in thm.assumptions}
    out = Prose(thm.name, _statement(thm), thm.to_latex(),
                avoid=tuple(getattr(thm, "avoid", ())))
    if any(not isinstance(s, _WRITTEN) for s in _steps(thm.proof)):
        # Lean tactics cite the hypotheses by name: the statement lists them with names
        out.statement, out.statement_md = _named_statement(thm)
    elif any(getattr(p, "words", "")
             for p in (thm.conclusion, *(h.prop for h in thm.assumptions))):
        # sentences do not fit one formula: one hypothesis per line
        out.statement, out.statement_md = _named_statement(thm, names=False)
    out.steps = _Reader(hyps).block(thm.proof, thm.conclusion)
    if result is not None:
        if result.verified:
            axioms = ", ".join(getattr(result, "axioms", ()) or ()) or "none"
            where = (" in the running REPL; .verify() archives it"
                     if getattr(result, "backend", "") == "repl" else "")
            out.status = f"  ✔ Checked by Lean{where} (axioms: {axioms})."
        else:
            out.status = f"  ✘ Lean did not accept this proof ({result.status.value})."
            try:
                from .diagnose import explain_failure

                why = explain_failure(thm, result)
            except Exception:  # noqa: BLE001 - the prose must never fail
                why = []
            if why:
                out.status += "".join(f"\n    • {w}" for w in why)
    return out
