"""A Lean statement and a Lean proof in words, from the source text alone.

    statement_words("{d : Datum} (hd : Admissible d)", "∃ s : Solution, Classical d s")
    # 'For every d : Datum with Admissible d (hd): there is s : Solution with Classical d s.'
    for step in sketch(decl, index):                  # decl: a source.Declaration
        print(step.number, step.words)

:func:`sketch` reads a tactic proof the way a reader skims it: one step per tactic at the
proof's own indentation, a nested proof (``have h : T := by …``, a ``·`` case) as the
step's sub-steps, each step said in words with the declarations it cites. Without Lean it
cannot know the goals; what a step *proves* is only shown when the source writes it
(``have h : T``, ``suffices``, ``show``, ``calc``). For the goals before and after every
step, and certificates for automation, elaborate the file with
:func:`pyleanx.reading.read_lean`.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any

from .notation import math
from .source import Declaration, SourceIndex, binder_groups, mask, top_level
from .steps import AUTOMATION, is_fact

_QUANT = re.compile(r"[∀∃]|∃!|\bfun\b|λ")


# ------------------------------------------------------------------------------------
# statements in words

def _split_top(s: str, op: str) -> list[str]:
    """``s`` split at ``op`` outside brackets and before any quantifier (whose body runs to
    the end of the text)."""
    parts, depth, start, i = [], 0, 0, 0
    opens, closes = "([{⦃⟨", ")]}⦄⟩"
    while i < len(s):
        c = s[i]
        if c in opens:
            depth += 1
        elif c in closes:
            depth = max(0, depth - 1)
        elif depth == 0:
            if c in "∀∃λ" or s.startswith("fun ", i):
                break
            if s.startswith(op, i):
                parts.append(s[start:i])
                i += len(op)
                start = i
                continue
        i += 1
    parts.append(s[start:])
    return [p.strip() for p in parts]


def _strip_parens(s: str) -> str:
    s = s.strip()
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        for i, c in enumerate(s):
            depth += c == "("
            depth -= c == ")"
            if depth == 0 and i < len(s) - 1:
                return s
        s = s[1:-1].strip()
    return s


def _binder_text(b: str) -> str:
    """``x y : ℝ`` / ``(x : ℝ) (h : 0 < x)`` / ``x ∈ S`` / ``ε > 0`` as words."""
    b = " ".join(b.split())
    if b.startswith(("(", "{", "⦃", "[")):
        groups = binder_groups(b)
        data = [f"{', '.join(n.split())} : {math(t)}" for n, t, _ in groups
                if not is_fact(n.split()[0] if n else "", t)]
        facts = [math(t) for n, t, _ in groups if n and is_fact(n.split()[0], t)]
        out = ", ".join(data)
        return out + (f" with {' and '.join(facts)}" if facts else "")
    m = re.match(r"(.+?)\s*(∈|∉|⊆|<|>|≤|≥|≠)\s*(.+)", b)
    if m and ":" not in m.group(1):
        return f"{', '.join(m.group(1).split())} {m.group(2)} {math(m.group(3))}"
    if ":" in b:
        names, ty = b.split(":", 1)
        return f"{', '.join(names.split())} : {math(ty.strip())}"
    return ", ".join(b.split())


def prop_words(s: str) -> str:
    """A Lean proposition as an English sentence fragment (logic in words, the atoms as
    mathematical text)."""
    s = _strip_parens(" ".join(s.split()))
    if not s:
        return ""
    if s.startswith("∀ᵐ"):
        # ∀ᵐ x ∂μ, P : "for almost every x (μ), P"
        k = top_level(s, re.compile(r","))
        if k >= 0:
            var, _, measure = s[2:k].partition("∂")
            where = f" ({math(_strip_parens(measure.strip()))})" if measure.strip() else ""
            return f"for almost every {_binder_text(var.strip())}{where}, " \
                   f"{prop_words(s[k + 1:])}"
    for q, word in (("∃!", "there is exactly one"), ("∀", "for every"), ("∃", "there is")):
        if s.startswith(q):
            k = top_level(s, re.compile(r","))
            if k < 0:
                break
            binder, body = s[len(q):k].strip(), s[k + 1:].strip()
            inner = prop_words(body)
            if word == "for every":
                # ∀ x, A → B : "for every x with A, B"
                parts = _split_top(body, "→")
                if len(parts) > 1:
                    hyps = " and ".join(prop_words(p) for p in parts[:-1])
                    return f"for every {_binder_text(binder)} with {hyps}, " \
                           f"{prop_words(parts[-1])}"
                return f"for every {_binder_text(binder)}, {inner}"
            conj = _split_top(body, "∧")
            if len(conj) > 1:
                return f"{word} {_binder_text(binder)} such that " + _and(conj)
            return f"{word} {_binder_text(binder)} such that {inner}"
    for op, fmt in (("↔", "{0} if and only if {1}"),):
        parts = _split_top(s, op)
        if len(parts) == 2:
            return fmt.format(prop_words(parts[0]), prop_words(parts[1]))
    parts = _split_top(s, "→")
    if len(parts) > 1:
        hyps = " and ".join(prop_words(p) for p in parts[:-1])
        return f"if {hyps}, then {prop_words(parts[-1])}"
    parts = _split_top(s, "∨")
    if len(parts) > 1:
        return "either " + " or ".join(prop_words(p) for p in parts)
    parts = _split_top(s, "∧")
    if len(parts) > 1:
        return _and(parts)
    if s.startswith("¬"):
        return f"not ({prop_words(s[1:])})"
    if s == "False":
        return "a contradiction"
    return f"`{math(s)}`"


def _and(parts: list[str]) -> str:
    words = [prop_words(p) for p in parts]
    return ", ".join(words[:-1]) + " and " + words[-1] if len(words) > 1 else words[0]


def statement_words(binders: str, statement: str) -> str:
    """What a theorem says, in words: its arguments (data, then hypotheses), then its
    statement (see :func:`prop_words`)."""
    groups = binder_groups(binders)
    data = [(n, t) for n, t, br in groups if br != "[" and n and not is_fact(n.split()[0], t)]
    facts = [(n, t) for n, t, br in groups if br != "[" and n and is_fact(n.split()[0], t)]
    head = ""
    if data:
        head = "For every " + "; ".join(f"{', '.join(n.split())} : {math(t)}"
                                        for n, t in data)
    if facts:
        hyp = " and ".join(f"{prop_words(t)} ({', '.join(n.split())})" for n, t in facts)
        head = (head + " with " if head else "If ") + hyp
    body = prop_words(statement) if statement else ""
    if not head:
        return _sentence(body)
    return _sentence(f"{head}: {body}") if body else _sentence(head)


def _sentence(s: str, cap: bool = True) -> str:
    s = s.strip()
    if not s:
        return s
    s = s[0].upper() + s[1:] if cap and not s.startswith("`") else s
    return s if s.endswith(".") else s + "."


def definition_words(d: Declaration) -> str:
    """A definition in words: a ``Prop``-valued definition is a condition (its body read
    as a proposition), a structure lists its fields, any other definition its formula."""
    args = " ".join(n for g in binder_groups(d.binders) if g[2] != "[" for n in g[0].split()
                    if n)
    name = d.short + (f" {args}" if args else "")
    if d.kind == "structure":
        return f"A {d.short} consists of: " + ", ".join(
            f"{f.short} : {math(f.statement)}" for f in _fields_of(d)) + "."
    body = re.sub(r"^\s*by\b", "", d.body).strip()
    if d.statement.strip() == "Prop":
        return _sentence(f"`{name}` holds when {prop_words(body)}", cap=False)
    if d.kind == "field":
        return f"field of type `{math(d.statement)}`"
    return _sentence(f"`{name} := {math(body)}`", cap=False) if body else ""


def _fields_of(d: Declaration) -> list[Declaration]:
    from .source import _fields

    return list(_fields(d))


# ------------------------------------------------------------------------------------
# proof sketches

@dataclass
class SketchStep:
    """One step of a proof, read from its source."""

    kind: str                  # assume, obtain, claim, take, reduce, conclude, cases,
    #                            contradiction, define, rewrite, automation, compute, other
    tactic: str                # the tactic keyword (or "term")
    text: str                  # the Lean text of the step (its nested proof excluded)
    words: str                 # the step in words
    line: int
    cites: tuple[str, ...] = ()        # project declarations cited
    library: tuple[str, ...] = ()      # other declarations cited
    children: list[SketchStep] = field(default_factory=list)
    label: str = ""            # the name a step introduces (have h …)
    claim: str = ""            # the proposition a step states, when written
    number: str = ""
    source: str = ""           # the step's full Lean text (nested proof included), its
    #                            lines re-indented relative to the step's first line

    def walk(self) -> list[SketchStep]:
        out = [self]
        for c in self.children:
            out.extend(c.walk())
        return out

    def to_json(self) -> dict[str, Any]:
        return {"number": self.number, "kind": self.kind, "tactic": self.tactic,
                "text": self.text, "words": self.words, "line": self.line,
                "cites": list(self.cites), "library": list(self.library),
                "label": self.label, "claim": self.claim,
                "children": [c.to_json() for c in self.children]}


def sketch(decl: Declaration, index: SourceIndex | None = None) -> list[SketchStep]:
    """The proof (or definition body) of ``decl`` as steps in words."""
    body, _ = mask(decl.body)
    original = decl.body
    stripped = body.lstrip()
    lead = len(body) - len(stripped)
    first_line = decl.body_line + body[:lead].count("\n")
    if stripped.startswith("by"):
        after = stripped[2:]
        lines = after.split("\n")
        o_lines = original.lstrip()[2:].split("\n")
        steps = _block(lines, o_lines, first_line, decl, index)
    else:
        steps = [_term_step(" ".join(original.split()), first_line, decl, index)]
    _number(steps, "")
    return steps


def tactic_steps(text: str) -> list[SketchStep]:
    """Lean tactic text (one tactic or several lines of them) as steps in words.

    No source index is used, so no name is resolved to a declaration. This is what
    :func:`pyleanx.prose` shows for the steps of a proof that are Lean tactics."""
    from typing import cast

    masked, _ = mask(text)
    steps = _block(["", *masked.split("\n")], ["", *text.split("\n")], 0,
                   cast("Declaration", None), None, arms=True)
    _number(steps, "")
    return steps


def _number(steps: list[SketchStep], prefix: str) -> None:
    for k, s in enumerate(steps, 1):
        s.number = f"{prefix}{k}"
        _number(s.children, s.number + ".")


def _block(lines: list[str], o_lines: list[str], first_line: int, decl: Declaration,
           index: SourceIndex | None, arms: bool = False) -> list[SketchStep]:
    """Steps of a tactic block given as lines (masked + original), the first possibly on
    the line of ``by``. With ``arms``, an alternative ``| pattern => …`` is a case with
    its own steps (otherwise one step, which :mod:`.structure` reads itself)."""
    items: list[tuple[int, int, list[str], list[str]]] = []   # (line, indent, masked, orig)
    base: int | None = None
    for k, (ln, ol) in enumerate(zip(lines, o_lines, strict=False)):
        if not ln.strip():
            continue
        if k == 0:
            items.append((first_line, 0, [ln.strip()], [ol.strip()]))
            continue
        ind = len(ln) - len(ln.lstrip())
        if base is None:
            base = ind
        if ind <= base or not items:
            items.append((first_line + k, ind, [ln.strip()], [ol.strip()]))
        else:
            items[-1][2].append(ln)
            items[-1][3].append(ol)
    out: list[SketchStep] = []
    for line, ind, masked, orig in items:
        out.extend(_steps_of(masked, orig, line, decl, index, ind, arms))
    return out


def _steps_of(masked: list[str], orig: list[str], line: int, decl: Declaration,
              index: SourceIndex | None, ind: int = 0, arms: bool = False
              ) -> list[SketchStep]:
    first = masked[0]
    source = "\n".join([orig[0], *(ln[ind:] if not ln[:ind].strip() else ln.lstrip()
                                   for ln in orig[1:])]).rstrip()
    if first.startswith(("·", ".")) and not first.startswith(".."):
        # a case: its own block, indented by the bullet
        # the bullet's content keeps its column, so that continuation lines of its first
        # step stay inside that step
        after = first[1:]
        col = " " * (ind + 1 + len(after) - len(after.lstrip()))
        steps = _block(["", col + after.strip(), *masked[1:]],
                       ["", col + orig[0][1:].strip(), *orig[1:]], line - 1, decl, index,
                       arms)
        return [SketchStep("cases", "·", _short(orig[0]), "Case:", line, children=steps,
                           source=source)]
    arm = re.match(r"\|\s*(.+?)\s*=>", first) if arms else None
    if arm:
        # one alternative of `cases … with` / `induction … with` / `match`: its own block
        rest_ind = [len(ln) - len(ln.lstrip()) for ln in masked[1:] if ln.strip()]
        col = " " * (min(rest_ind) if rest_ind else ind + 2)
        after, o_after = first[arm.end():].strip(), orig[0][arm.end():].strip()
        steps = _block(["", col + after if after else "", *masked[1:]],
                       ["", col + o_after if after else "", *orig[1:]], line - 1, decl, index,
                       arms)
        return [SketchStep("cases", "|", _short(orig[0]), f"Case {arm.group(1)}:", line,
                           children=steps, source=source)]
    text = "\n".join(masked)
    otext = "\n".join(orig)
    # a nested proof after `:= by` / `by` at the end of the first line
    nested: list[SketchStep] = []
    m = re.search(r"(?::=\s*by|\bby)\s*$", first)
    head_text = otext
    if m and len(masked) > 1:
        nested = _block(["", *masked[1:]], ["", *orig[1:]], line, decl, index, arms)
        head_text = orig[0]
    out = _classify(text, head_text, line, decl, index, nested)
    out.source = source
    return [out]


def _short(s: str, n: int = 160) -> str:
    s = " ".join(s.split())
    return s if len(s) <= n else s[: n - 1] + "…"


def _cites(text: str, decl: Declaration, index: SourceIndex | None
           ) -> tuple[tuple[str, ...], tuple[str, ...]]:
    if index is None:
        return (), ()
    from .source import _tokens, body_local_types, local_types

    local = local_types(decl)
    local.update(body_local_types(decl.body))
    proj: list[str] = []
    lib: list[str] = []
    for tok in _tokens(text):
        first = tok.split(".")[0]
        if first in local and "." not in tok:
            continue
        for hit in index.resolve(tok, decl, local if first in local else None):
            if hit == decl.name:
                continue
            d = index.decls.get(hit)
            if d is not None:
                if d.kind == "theorem" and hit not in proj:
                    proj.append(hit)
            elif hit not in lib:
                lib.append(hit)
    return tuple(proj), tuple(lib)


def _names_of(pattern: str) -> str:
    names = [w for w in re.findall(r"[^\W\d][\w'₀-₉]*", pattern) if w not in ("rfl", "_")]
    return ", ".join(names)


def _classify(text: str, head_text: str, line: int, decl: Declaration,
              index: SourceIndex | None, nested: list[SketchStep]) -> SketchStep:
    t = " ".join(text.split())
    tac = re.match(r"[^\s⟨(\[]+", t)
    tactic = tac.group(0) if tac else t[:10]
    rest = t[len(tactic):].strip()
    cites, lib = _cites(head_text if nested else text, decl, index)
    cite_txt = _cite_words(cites, lib)

    def step(kind: str, words: str, label: str = "", claim: str = "") -> SketchStep:
        return SketchStep(kind, tactic, _short(head_text if nested else text, 400), words,
                          line, cites, lib, nested, label, claim)

    if tactic in ("intro", "intros", "rintro"):
        return step("assume", f"Let {_names_of(rest) or 'the variables'} be given "
                              f"(and assume what they satisfy).")
    if tactic in ("obtain", "rcases", "choose"):
        pat, _, src = rest.partition(":=") if tactic == "obtain" else (rest, "", rest)
        if tactic == "rcases":
            src, _, pat = rest.partition(" with ")
        if tactic == "choose":
            pat, _, src = rest.partition(" using ")
        alts = "|" in pat
        what = f"`{_short(src.strip(), 120)}`" if src.strip() else "the hypotheses"
        if alts:
            return step("cases", f"Split into cases according to {what}{cite_txt}.")
        return step("obtain", f"From {what}{cite_txt}, obtain {_names_of(pat)}.")
    if tactic in ("have", "haveI", "have'", "replace", "suffices", "show"):
        name, args, claim = _have_parts(rest)
        how = _how(t, nested, cite_txt)
        if tactic == "suffices":
            return step("reduce", f"It suffices to show {prop_words(claim)}{how}.", name,
                        claim)
        if tactic == "show":
            return step("reduce", f"We show {prop_words(rest.split(' from ')[0])}{how}.")
        lead = f"for {_binder_text(args)}, " if args else ""
        if not claim:
            rhs = t.split(":=", 1)[1].strip() if ":=" in t else ""
            return step("claim", f"Let {name} be `{_short(math(rhs), 160)}`{cite_txt}.", name)
        return step("claim", f"We have {name}: {lead}{prop_words(claim)}{how}.", name, claim)
    if tactic == "generalize":
        return step("define", f"Give a name to an expression: `{_short(math(rest), 160)}`.")
    if tactic == "change":
        goal, _, at = rest.partition(" at ")
        return step("rewrite", f"Restate {at.strip() or 'the goal'} as "
                               f"`{_short(math(goal), 160)}` (the same by definition).")
    if tactic in ("ext", "funext", "ext1"):
        return step("reduce", "It suffices to prove the equality at each argument or "
                              f"component{f' ({_names_of(rest)})' if rest else ''}.")
    if tactic in ("let", "set", "letI"):
        m = re.match(r"([^\W\d][\w'₀-₉]*)", rest)
        name = m.group(1) if m else ""
        defn = rest.split(":=", 1)[1].strip() if ":=" in rest else rest
        return step("define", f"Define {name} := `{_short(math(defn), 160)}`.", name)
    if tactic in ("refine", "refine'", "use", "exists", "existsi", "constructor"):
        if tactic == "constructor":
            return step("cases", "Prove each part of the statement.")
        if tactic in ("use", "exists", "existsi"):
            return step("take", f"Take `{_short(math(rest), 160)}`{cite_txt}.")
        holes = rest.count("?_")
        return step("take", f"Provide `{_short(math(rest), 160)}`{cite_txt}"
                            + (f"; {holes} part{'s' if holes > 1 else ''} (?_) "
                               f"remain{'' if holes > 1 else 's'} to be shown."
                               if holes else "."))
    if tactic in ("exact", "exacts"):
        return step("conclude", f"This follows from `{_short(math(rest), 160)}`{cite_txt}.")
    if tactic in ("apply", "apply_rules"):
        return step("reduce", f"Apply `{_short(math(rest), 120)}`{cite_txt}: it remains to "
                              f"prove its hypotheses.")
    if tactic in ("by_contra", "by_contra!", "by_contra'"):
        return step("contradiction", f"Suppose the statement fails ({_names_of(rest) or 'h'})"
                                     f"; we derive a contradiction.")
    if tactic in ("exfalso",):
        return step("contradiction", "We derive a contradiction.")
    if tactic in ("by_cases",):
        return step("cases", f"Distinguish whether {prop_words(rest.split(':', 1)[-1])}.")
    if tactic in ("cases", "induction", "match", "interval_cases", "fin_cases", "split_ifs"):
        word = "induction on" if tactic == "induction" else "cases on"
        return step("cases", f"By {word} `{_short(rest.removesuffix(' with'), 80)}`.")
    if tactic == "calc":
        return step("compute", f"Compute: {_calc_words(text)}{cite_txt}.")
    if tactic in ("rw", "rwa", "rewrite", "simp_rw", "nth_rw", "nth_rewrite", "erw"):
        return step("rewrite", f"Rewrite with `{_short(rest, 160)}`{cite_txt}.")
    if tactic in ("filter_upwards",):
        return step("reduce", f"It suffices to check the property at each point "
                              f"(eventually / almost everywhere), using "
                              f"{_short(rest, 120)}{cite_txt}.")
    if tactic in ("push_neg", "push"):
        return step("rewrite", "Push the negation inside.")
    if tactic in ("specialize",):
        return step("claim", f"Specialise `{_short(rest, 120)}`.")
    if tactic in ("unfold", "dsimp", "delta", "change", "simp only"):
        return step("rewrite", f"Unfold `{_short(rest, 120)}`.")
    if tactic in ("classical", "skip", "norm_num1"):
        return step("other", "(Use classical logic.)" if tactic == "classical" else "")
    if tactic in ("gcongr",):
        return step("reduce", f"Compare the two sides part by part (monotonicity){cite_txt}.")
    if tactic in AUTOMATION or tactic.rstrip("?!") in AUTOMATION:
        base = tactic.rstrip("?!")
        return step("automation", f"Conclude by {AUTOMATION[base]} (`{tactic}`){cite_txt}.")
    if tactic.startswith("<;>") or ";" in tactic:
        return step("other", f"`{_short(t, 160)}`")
    return step("other", f"`{_short(t, 160)}`{cite_txt}")


def _have_parts(rest: str) -> tuple[str, str, str]:
    """``h (n : ℕ) : T := …`` -> ("h", "(n : ℕ)", "T"); no type -> claim ""."""
    end = top_level(rest, re.compile(r":=|from|by"))
    head = rest if end < 0 else rest[:end]
    colon = top_level(head, re.compile(r":(?!=)"))
    before, claim = (head, "") if colon < 0 else (head[:colon], head[colon + 1:])
    m = re.match(r"\s*([^\W\d][\w'₀-₉]*)?", before)
    name = (m.group(1) if m else None) or "this"
    args = before[m.end():].strip() if m else ""
    return name, args, claim.strip()


def _how(t: str, nested: list[SketchStep], cite_txt: str) -> str:
    if nested:
        return cite_txt
    if ":=" in t:
        rhs = t.split(":=", 1)[1].strip()
        if rhs.startswith("by "):
            tac = rhs[3:].split()[0] if rhs[3:].split() else ""
            if tac.rstrip("?!") in AUTOMATION:
                return f", by {AUTOMATION[tac.rstrip('?!')]} (`{_short(rhs[3:], 80)}`)" + cite_txt
            return f", by `{_short(rhs[3:], 100)}`{cite_txt}"
        return f", from `{_short(math(rhs), 120)}`{cite_txt}"
    return cite_txt


def _cite_words(cites: tuple[str, ...], lib: tuple[str, ...]) -> str:
    out = []
    if cites:
        out.append("using " + ", ".join(f"[{c.split('.')[-1]}]" for c in cites[:6]))
    if lib:
        out.append(("using " if not cites else "and ") + ", ".join(
            f"`{c}`" for c in lib[:4]))
    return f" ({' '.join(out)})" if out else ""


def _calc_words(text: str) -> str:
    rels = re.findall(r"_\s*(=|≤|<|≥|>)\s*([^:]+?)\s*:=", text)
    first = re.match(r"calc\s+(.*?)\s*(=|≤|<|≥|>)", " ".join(text.split()))
    if not first:
        return "a chain of (in)equalities"
    chain = f"`{math(first.group(1))}` {first.group(2)} …"
    if rels:
        chain = f"`{math(first.group(1))}` " + " ".join(f"{r} `{math(e)}`"
                                                        for r, e in rels[-2:])
    return chain


def _term_step(t: str, line: int, decl: Declaration, index: SourceIndex | None
               ) -> SketchStep:
    cites, lib = _cites(t, decl, index)
    cite_txt = _cite_words(cites, lib)
    if t.startswith("⟨"):
        words = f"Give each part: `{_short(math(t), 200)}`{cite_txt}."
    elif t.startswith(("fun ", "λ")):
        words = f"Given the arguments, `{_short(math(t), 200)}`{cite_txt}."
    elif decl.kind == "theorem":
        words = f"Directly from `{_short(math(t), 200)}`{cite_txt}."
    else:
        words = f"`{_short(math(t), 200)}`"
    return SketchStep("conclude" if decl.kind == "theorem" else "define", "term", _short(t, 400),
                      words, line, cites, lib)


def sketch_text(steps: list[SketchStep], indent: str = "  ") -> str:
    lines: list[str] = []
    for s in steps:
        for st in [s]:
            depth = st.number.count(".")
            if st.words:
                lines.append(f"{indent * depth}{st.number}. {st.words}  [line {st.line}]")
            if st.children:
                lines.append(sketch_text(st.children, indent))
    return "\n".join(x for x in lines if x)


__all__ = ["SketchStep", "definition_words", "prop_words", "sketch", "sketch_text",
           "statement_words"]
