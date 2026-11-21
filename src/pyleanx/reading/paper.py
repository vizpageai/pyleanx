"""Where a Lean proof sits in a paper: candidate passages, by shared vocabulary.

    paper = Paper.from_tex("paper/main.tex")          # \\input{sections/…} are followed
    for c in paper.connect(p):                         # p: a LeanProof
        print(c.score, c.block.where, c.block.title, c.block.excerpt())

A paper's LaTeX is split into blocks: each theorem/lemma/proposition/corollary/
definition environment, and each labelled equation with the paragraph around it, with its
section. A Lean proof is described by words from its name (``exists_tame_volterra_
majorant`` -> exists, tame, volterra, majorant), its statement, its hypotheses and the
library facts it uses (``integral_eq_sub_of_hasDerivAt`` -> integral, derivative, …).
Blocks are ranked by TF-IDF cosine similarity.

These are **suggestions** for a reader, not verified correspondences: nothing checks that
a passage and a Lean theorem state the same thing (a formal statement and a sentence of
a paper cannot be compared by a machine without trusting it). The scores and the shared
words are shown so the reader can judge.
"""

from __future__ import annotations

import math
import re
from collections import Counter
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

_ENVS = ("theorem", "lemma", "proposition", "corollary", "definition", "remark")
_STOP = set("""a an the of is are and or to in on for by with its it be as at that this
when if then from so we our let all any every there which such where these those since
also not no one two let into over under each than only both more most must can may
holds hold have has show shows given using use used proof theorem lemma follows thus
hence therefore case cases mathbb mathrm left right frac le ge leq geq int sum cdot
mathcal operatorname text label ref eqref cite begin end equation align quad qquad
exists forall le lt ge gt eq ne iff imp and not mk""".split())
#: Lean/Mathlib abbreviations and the words a paper uses for them
_SYNONYMS = {"deriv": "derivative", "fderiv": "derivative", "hasderivat": "derivative",
             "integrable": "integrable", "intervalintegral": "integral",
             "setintegral": "integral", "contdiff": "smooth", "le": "", "lt": "",
             "monotone": "monotone", "antitone": "monotone", "exp": "exponential",
             "log": "logarithm", "sqrt": "root", "norm": "norm", "volume": "measure",
             "gronwall": "gronwall", "cutoff": "cutoff", "dyadic": "dyadic"}


def _words(text: str) -> list[str]:
    """Lower-case words of text or of Lean names (camelCase and snake_case split)."""
    t = re.sub(r"\\[a-zA-Z]+", " ", text)                     # LaTeX commands
    t = re.sub(r"([a-z])([A-Z])", r"\1 \2", t)                 # camelCase
    out = []
    for w in re.findall(r"[A-Za-z]{3,}", t.replace("_", " ").replace(".", " ")):
        w = w.lower()
        w = _SYNONYMS.get(w, w)
        if w and w not in _STOP:
            out.append(_stem(w))
    return out


def _stem(w: str) -> str:
    for suf in ("ations", "ation", "ings", "ing", "ness", "ities", "ity", "ies", "es", "s"):
        if w.endswith(suf) and len(w) - len(suf) >= 4:
            return w[: -len(suf)] + ("y" if suf in ("ies", "ities") else "")
    return w


@dataclass(frozen=True)
class Block:
    """A passage of the paper: a statement environment or a labelled equation."""

    kind: str                 # lemma, theorem, …, or "equation"
    label: str
    title: str                # the environment's optional [title]
    section: str
    text: str                 # LaTeX source of the block (with context for equations)
    file: str = ""
    line: int = 0

    @property
    def where(self) -> str:
        lbl = f" ({self.label})" if self.label else ""
        return f"{self.section}: {self.kind}{lbl}"

    def excerpt(self, n: int = 240) -> str:
        t = " ".join(self.text.split())
        return t if len(t) <= n else t[:n - 1] + "…"


@dataclass(frozen=True)
class Connection:
    block: Block
    score: float
    shared: tuple[str, ...]   # the words both sides use (most informative first)


@dataclass
class Paper:
    blocks: list[Block]
    _idf: dict[str, float] = field(default_factory=dict, repr=False)

    @classmethod
    def from_tex(cls, path: str | Path) -> Paper:
        """Read a paper from its main ``.tex`` file (``\\input``/``\\include`` followed)."""
        root = Path(path)
        blocks: list[Block] = []
        for file, text in _expand(root):
            blocks.extend(split(text, file))
        return cls(blocks)

    @classmethod
    def from_text(cls, text: str, file: str = "") -> Paper:
        return cls(split(text, file))

    def idf(self) -> dict[str, float]:
        if not self._idf:
            n = len(self.blocks) or 1
            df: Counter[str] = Counter()
            for b in self.blocks:
                df.update(set(_words(b.title + " " + b.text)))
            self._idf = {w: math.log((n + 1) / (c + 0.5)) for w, c in df.items()}
        return self._idf

    def connect(self, proof: Any, top: int = 3, minimum: float = 0.05) -> list[Connection]:
        """The passages that share the most informative words with ``proof`` (a LeanProof
        or any text), best first."""
        idf = self.idf()
        query: dict[str, float] = {}
        for text, weight in weighted_description(proof):
            for w in _words(text):
                query[w] = query.get(w, 0.0) + weight
        qv = {w: c * idf.get(w, 0.0) for w, c in query.items() if w in idf}
        qn = math.sqrt(sum(v * v for v in qv.values())) or 1.0
        found: list[Connection] = []
        for b in self.blocks:
            words = Counter(_words(b.title + " " + b.text))
            bv = {w: c * idf.get(w, 0.0) for w, c in words.items()}
            bn = math.sqrt(sum(v * v for v in bv.values())) or 1.0
            dot = sum(qv[w] * bv.get(w, 0.0) for w in qv)
            score = dot / (qn * bn)
            if score >= minimum:
                shared = sorted((w for w in qv if w in bv), key=lambda w: -qv[w] * bv[w])
                found.append(Connection(b, round(score, 3), tuple(shared[:8])))
        found.sort(key=lambda c: -c.score)
        return found[:top]


def weighted_description(proof: Any) -> list[tuple[str, float]]:
    """(text, weight): the theorem's own name says most about it (4), its statement and
    hypotheses (1), the library facts it uses least (0.5: they are often generic)."""
    if isinstance(proof, str):
        return [(proof, 1.0)]
    name = proof.name.split(".")[-1]
    out = [(name, 4.0), (proof.statement, 1.0)]
    g = getattr(proof, "initial", None)
    if g is not None:
        out += [(h.type, 1.0) for h in g.hyps]
    out += [(u.split(".")[-1], 0.5) for u in getattr(proof, "used", ())]
    return out


def describe(proof: Any) -> str:
    """The words a Lean proof is matched by: its name (twice: the most telling), its
    statement, its hypotheses' types and the names of the library facts it used."""
    if isinstance(proof, str):
        return proof
    name = proof.name.split(".")[-1]
    parts = [name, name, proof.statement]
    g = getattr(proof, "initial", None)
    if g is not None:
        parts += [h.type for h in g.hyps]
    parts += [u.split(".")[-1] for u in getattr(proof, "used", ())]
    return " ".join(parts)


def _expand(path: Path, seen: set[Path] | None = None) -> Iterable[tuple[str, str]]:
    seen = seen or set()
    if path.suffix != ".tex":
        path = path.with_suffix(".tex")
    if path in seen or not path.exists():
        return
    seen.add(path)
    text = path.read_text(encoding="utf-8", errors="replace")
    parts = re.split(r"\\(?:input|include)\{([^}]+)\}", text)
    for k, chunk in enumerate(parts):
        if k % 2 == 0:
            yield str(path), chunk
        else:
            yield from _expand(path.parent / chunk, seen)


def split(text: str, file: str = "") -> list[Block]:
    """The statement environments and labelled equations of LaTeX ``text``."""
    text = re.sub(r"(?<!\\)%[^\n]*", "", text)                 # comments
    out: list[Block] = []
    sections = [(m.start(), m.group(2)) for m in
                re.finditer(r"\\(sub)*section\*?\{([^}]*)\}", text)]

    def section_at(pos: int) -> str:
        cur = ""
        for p, title in sections:
            if p <= pos:
                cur = title
        return cur

    def line_at(pos: int) -> int:
        return text.count("\n", 0, pos) + 1

    env = "|".join(_ENVS)
    for m in re.finditer(rf"\\begin\{{({env})\}}(\[[^\]]*\])?(.*?)\\end\{{\1\}}", text, re.S):
        body = m.group(3)
        label = re.search(r"\\label\{([^}]*)\}", body)
        out.append(Block(m.group(1), label.group(1) if label else "",
                         (m.group(2) or "").strip("[]"), section_at(m.start()), body.strip(),
                         file, line_at(m.start())))
    # proofs: labelled after the statement they prove, "proof:<label>" (from a reference
    # in the proof's title, else the statement just before it)
    for m in re.finditer(r"\\begin\{proof\}(\[(?:[^\[\]]|\[[^\]]*\])*\])?(.*?)\\end\{proof\}",
                         text, re.S):
        title = (m.group(1) or "").strip("[]")
        refs = re.findall(r"\\(?:eq)?ref\{([^}]*)\}", title)
        target = refs[0] if refs else ""
        if not target:
            prior = [b for b in out if b.kind in _ENVS and b.line <= line_at(m.start())]
            target = prior[-1].label if prior else ""
        plabel = f"proof:{target}" if target else f"proof@{line_at(m.start())}"
        clean = re.sub(r"\\(?:eq)?ref\{([^}]*)\}", r"\1", title)
        out.append(Block("proof", plabel, " ".join(clean.split()), section_at(m.start()),
                         m.group(2).strip(),
                         file, line_at(m.start())))
    for m in re.finditer(r"\\begin\{(equation|align)\*?\}(.*?)\\end\{\1\*?\}", text, re.S):
        label = re.search(r"\\label\{([^}]*)\}", m.group(2))
        if label is None:
            continue
        before = text[max(0, m.start() - 600):m.start()]
        after = text[m.end():m.end() + 400]
        context = before.split("\n\n")[-1] + m.group(0) + after.split("\n\n")[0]
        out.append(Block("equation", label.group(1), "", section_at(m.start()),
                         context.strip(), file, line_at(m.start())))
    return out


__all__ = ["Block", "Connection", "Paper", "describe", "split"]
