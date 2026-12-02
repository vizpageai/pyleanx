"""Lean developments read from their source text: declarations, statements, what uses what.

    idx = SourceIndex.load("lean/OAI/Analysis/VlasovMaxwell", root="lean")
    d = idx["OAI.RVM.global_classical_solution"]
    d.statement                 # "∃ s : Solution, Classical d s ∧ …"
    idx.uses(d.name).proof      # project declarations its proof cites
    idx.used_by(d.name)         # where it is cited

This needs no Lean: a development of hundreds of files is indexed in seconds, so its
structure can be explained before (or without) elaborating it. It is a *reading* of the
text, not Lean's elaboration: names are resolved the way Lean resolves them in the common
cases (current namespaces, ``open``, the namespace of the declaration's own name, dot
notation on a hypothesis whose type is written in a binder, a field of the result of a
resolved lemma), and a name it cannot resolve is reported as unresolved, never guessed.
What a statement *means* and whether a proof is correct is Lean's business
(:func:`pyleanx.reading.read_lean` elaborates a file and records what Lean reports).
"""

from __future__ import annotations

import dataclasses
import re
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

#: Lean commands that start a new top-level command when written at column 0
_COMMAND = re.compile(
    r"^(?:@\[|private\b|protected\b|noncomputable\b|nonrec\b|partial\b|unsafe\b|scoped\b|"
    r"theorem\b|lemma\b|def\b|abbrev\b|instance\b|structure\b|class\b|inductive\b|opaque\b|"
    r"axiom\b|example\b|namespace\b|end\b|section\b|open\b|variable\b|universe\b|"
    r"set_option\b|attribute\b|#|export\b|alias\b|irreducible_def\b|local\b|macro\b|"
    r"macro_rules\b|syntax\b|notation\b|infix[lr]?\b|prefix\b|postfix\b|elab\b|"
    r"initialize\b|mutual\b|import\b|deriving\b|omit\b|include\b|add_decl_doc\b)")
_DECL = re.compile(
    r"^(?P<mods>(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|"
    r"unsafe|scoped)\s+)*)(?P<kw>theorem|lemma|def|abbrev|instance|structure|class|"
    r"inductive|opaque|axiom|example|irreducible_def)\b\s*(?P<rest>.*)", re.S)
_KIND = {"lemma": "theorem", "irreducible_def": "def", "abbrev": "def", "class": "structure"}
_OPEN_BRACKETS = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩", "⟪": "⟫"}
_CLOSE_BRACKETS = set(_OPEN_BRACKETS.values())
_IDENT = re.compile(r"(?<![\w.'`!?₀-₉])(@?)([^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)*)")
#: words of Lean syntax and the tactic language (never names of declarations)
KEYWORDS = frozenset("""fun by have show from at with then else if let in do match this
Type Prop Sort using only generalizing calc obtain rcases rintro intro intros refine
exact apply constructor use exists cases induction case next all_goals any_goals first
try repeat simp simp_all simpa rw rwa nth_rw erw norm_num linarith nlinarith positivity
ring ring_nf field_simp gcongr bound omega decide aesop tauto push_neg push_cast norm_cast
exact_mod_cast filter_upwards refine' set unfold dsimp change show_term specialize
by_contra by_cases contrapose exfalso absurd left right rfl trivial split_ifs congr
convert ext funext measurability continuity fun_prop interval_cases fin_cases choose lift
subst symm trans when where open namespace end section variable theorem lemma def
abbrev instance structure class inductive noncomputable private protected sorry admit
classical infer_instance assumption contradiction suffices clear rename_i haveI letI
existsi Or And Not True False Iff Eq Ne mod_cast linear_combination polyrith positivity
norm_num1 simp_rw simp? exact? apply? field_simp nlinarith! linarith! push Not""".split())


# ------------------------------------------------------------------------------------
# lexing: comments masked, positions kept

@dataclass(frozen=True)
class DocComment:
    start: int   # 1-based first line
    end: int     # 1-based last line
    text: str
    module: bool  # /-! … -/


def mask(text: str) -> tuple[str, list[DocComment]]:
    """``text`` with comments and string contents replaced by spaces (line breaks kept, so
    lines and columns are unchanged), and the doc comments found."""
    out = list(text)
    docs: list[DocComment] = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            for k in range(i, j):
                out[k] = " "
            i = j
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            body = text[i:j]
            if body.startswith(("/--", "/-!")):
                start = text.count("\n", 0, i) + 1
                inner = body[3:-2] if body.endswith("-/") else body[3:]
                docs.append(DocComment(start, start + body.count("\n"),
                                       " ".join(inner.split()), body.startswith("/-!")))
            for k in range(i, j):
                if out[k] != "\n":
                    out[k] = " "
            i = j
        elif c == '"' and (i == 0 or text[i - 1] != "'"):
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            for k in range(i + 1, min(j, n)):
                if out[k] != "\n":
                    out[k] = " "
            i = j + 1
        else:
            i += 1
    return "".join(out), docs


def top_level(text: str, stop: re.Pattern[str]) -> int:
    """Position of the first match of ``stop`` outside every bracket in ``text`` (-1)."""
    depth = 0
    i = 0
    while i < len(text):
        c = text[i]
        if c in _OPEN_BRACKETS:
            depth += 1
        elif c in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0:
            m = stop.match(text, i)
            if m:
                return i
        i += 1
    return -1


# ------------------------------------------------------------------------------------
# declarations

@dataclass
class Declaration:
    """One declaration as written in the source."""

    name: str                 # full name, e.g. OAI.RVM.Admissible.population_increment
    kind: str                 # theorem, def, structure, instance, inductive, axiom, field, …
    namespace: str            # the namespace it was declared in (OAI.RVM)
    module: str               # OAI.Analysis.VlasovMaxwell.Continuation.Bootstrap
    file: str
    line: int                 # first line of the declaration (after its doc comment)
    end_line: int
    binders: str              # the arguments before the type: "{d : Datum} (hd : Admissible d)"
    statement: str            # its type: what a theorem states, a definition's type
    body: str                 # the proof / definition after := (or the fields after where)
    doc: str = ""
    attributes: tuple[str, ...] = ()
    private: bool = False
    opens: tuple[str, ...] = ()
    body_line: int = 0        # the line the body starts on
    variables: str = ""       # the section `variable` binders in scope
    scoped: tuple[str, ...] = ()   # namespaces opened with `open scoped` (notation only)
    local_instances: tuple[str, ...] = ()   # `attribute [local instance] name` in scope
    included: tuple[str, ...] = ()   # section variables made arguments by `include`
    omitted: tuple[str, ...] = ()    # section variables / instances left out by `omit`
    fields: bool = False      # the body is the fields written after `where`

    @property
    def short(self) -> str:
        return self.name.split(".")[-1]

    @property
    def is_theorem(self) -> bool:
        return self.kind == "theorem"

    @property
    def tactic(self) -> bool:
        return self.body.lstrip().startswith("by")

    @property
    def size(self) -> int:
        return self.end_line - self.line + 1

    def signature(self) -> str:
        """``name binders : statement``, one line."""
        b = " ".join(self.binders.split())
        s = " ".join(self.statement.split())
        return f"{self.name}{' ' + b if b else ''}{' : ' + s if s else ''}"

    def hypotheses(self) -> list[tuple[str, str, str]]:
        """The binders as (names, type, bracket) triples: ``(hd : Admissible d)`` ->
        ("hd", "Admissible d", "(")."""
        return binder_groups(self.binders)

    def to_json(self) -> dict[str, Any]:
        return {"name": self.name, "kind": self.kind, "namespace": self.namespace,
                "module": self.module, "file": self.file, "line": self.line,
                "end_line": self.end_line, "binders": self.binders,
                "statement": self.statement, "doc": self.doc,
                "attributes": list(self.attributes), "private": self.private,
                "variables": self.variables}


def binder_groups(binders: str, untyped: bool = False) -> list[tuple[str, str, str]]:
    """``(names, type, bracket)`` for each binder group. A group that gives no type
    (``{α β}``) is left out unless ``untyped``, where its type is ``""``."""
    out: list[tuple[str, str, str]] = []
    i, s = 0, binders
    while i < len(s):
        c = s[i]
        if c in "([{⦃":
            depth, j = 1, i + 1
            while j < len(s) and depth:
                if s[j] in _OPEN_BRACKETS:
                    depth += 1
                elif s[j] in _CLOSE_BRACKETS:
                    depth -= 1
                j += 1
            inner = s[i + 1:j - 1]
            k = top_level(inner, re.compile(r":(?!=)"))
            if k >= 0:
                typ = inner[k + 1:]
                # `(s : Set E := Set.univ)`: the default value is for callers, not the type
                d = top_level(typ, re.compile(r":="))
                out.append((inner[:k].strip(), " ".join((typ if d < 0 else typ[:d]).split()), c))
            elif c == "[":
                out.append(("", " ".join(inner.split()), c))
            elif untyped and inner.strip():
                out.append((" ".join(inner.split()), "", c))
            i = j
        else:
            i += 1
    return out


@dataclass
class SourceFile:
    module: str
    path: str
    imports: list[str]
    doc: str                              # module doc comments (/-! … -/), joined
    declarations: list[Declaration] = field(default_factory=list)


def parse_source(text: str, module: str = "", path: str = "") -> SourceFile:
    """The declarations of one Lean file (see the module docstring)."""
    masked, docs = mask(text)
    lines = masked.split("\n")
    src_lines = text.split("\n")
    imports = [m.group(1) for m in re.finditer(r"^import\s+(\S+)", masked, re.M)]
    starts = [k for k, ln in enumerate(lines) if ln and not ln[0].isspace()
              and _COMMAND.match(ln)]
    # attributes / modifiers on their own line belong to the next command
    merged: list[int] = []
    for k in starts:
        if merged and re.fullmatch(r"(?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable)"
                                   r"\s*)+", "\n".join(lines[merged[-1]:k]).strip() or "x"):
            continue
        merged.append(k)
    sf = SourceFile(module, path, imports, " ".join(d.text for d in docs if d.module))
    stack: list[tuple[str, str]] = []           # ("ns"|"sec", name)
    opens: list[list[str]] = [[]]               # per scope
    variables: list[list[str]] = [[]]           # `variable` binders, per scope
    local_inst: list[list[str]] = [[]]          # `attribute [local instance] x`, per scope
    next_inst: list[str] = []                   # `attribute [local instance] x in`
    included: list[list[str]] = [[]]            # `include h`, per scope
    next_incl: list[str] = []                   # `include h in`
    next_omit: list[str] = []                   # `omit [Inst] h in`
    pending: list[str] = []                     # `open … in`
    for idx, k in enumerate(merged):
        end = (merged[idx + 1] if idx + 1 < len(merged) else len(lines)) - 1
        while end > k and not lines[end].strip():
            end -= 1
        chunk = "\n".join(lines[k:end + 1])
        head = chunk.lstrip()
        if m := re.match(r"namespace\s+(\S+)", head):
            for part in m.group(1).split("."):
                stack.append(("ns", part))
                opens.append([])
                variables.append([])
                local_inst.append([])
                included.append([])
            continue
        if m := re.match(r"(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$", head):
            stack.append(("sec", m.group(1) or ""))
            opens.append([])
            variables.append([])
            local_inst.append([])
            included.append([])
            continue
        if m := re.match(r"(include|omit)\s+([^\n]+?)\s*$", head):
            # `include h` makes a section variable an argument of what follows although
            # its statement does not mention it; `omit` leaves one out; `… in`: the next
            # declaration only
            items = re.findall(r"\[[^\]]*\]|[^\s\[\]]+", m.group(2))
            scoped_to_next = bool(items) and items[-1] == "in"
            items = [" ".join(i.strip("[]").split()) for i in items if i != "in"]
            if m.group(1) == "include":
                (next_incl if scoped_to_next else included[-1]).extend(items)
            elif scoped_to_next:
                next_omit.extend(items)
            continue
        if m := re.match(r"attribute\s*\[local instance\]\s+([^\n]+?)\s*$", head):
            given = m.group(1).split()
            if given and given[-1] == "in":     # for the next declaration only
                next_inst = given[:-1]
            else:
                local_inst[-1].extend(given)
            continue
        if m := re.match(r"end(?:\s+(\S+))?\s*$", head):
            count = len(m.group(1).split(".")) if m.group(1) and stack and \
                stack[-1][0] == "ns" else 1
            for _ in range(count):
                if stack:
                    stack.pop()
                    opens.pop()
                    variables.pop()
                    local_inst.pop()
                    included.pop()
            continue
        if m := re.match(r"open\s+(scoped\s+)?(.*)", head, re.S):
            # `open scoped X` activates X's notation and instances, not its names
            mark = "scoped " if m.group(1) else ""
            names: list[str] = []
            # a declaration written with a little indentation after the `open` is in this
            # chunk (commands are found at column 0): it starts on its own line
            opened, decl_after = m.group(2), None
            later = re.search(r"\n[ \t]+(?=(?:@\[|(?:private|protected|noncomputable)\s+)*"
                              r"(?:theorem|lemma|def|abbrev|instance|structure|inductive)\b)",
                              opened)
            if later and not re.search(r"(?<![\w.])in\s*$", opened[:later.start()]):
                opened, decl_after = opened[:later.start()], later
            # `open A (x y)` opens only x and y of A: kept as the one entry "A (x y)"
            listed = re.sub(r"(\S+)\s*\(([^()]*)\)",
                            lambda g: g.group(1) + "\x00" + "\x01".join(g.group(2).split()),
                            opened)
            for w in listed.split():
                if "\x00" in w:
                    ns_, ids = w.split("\x00")
                    names.append(f"{ns_} ({' '.join(ids.split(chr(1)))})")
                    continue
                if w in ("hiding", "renaming") or w.startswith("("):
                    break
                if w == "in":
                    pending = [mark + x for x in names]
                    names = []
                    break
                names.append(w)
            ns_now = ".".join(n for kd, n in stack if kd == "ns")
            opens[-1].extend(mark + _qualify_open(w, ns_now) for w in names)
            if decl_after is not None:
                # the declaration after the `open`, read as its own command
                before = head[:m.start(2) + decl_after.end()]
                k = k + before.count("\n")
                chunk = head[m.start(2) + decl_after.end():]
                head = chunk
            elif pending and "\n" in head.strip():
                # `open X in` followed by the declaration on the next lines of the chunk
                rest = head.split("\n", 1)[1]
                k = k + 1
                head = rest.lstrip()
                chunk = rest
            else:
                continue
        if m := re.match(r"variable\s+(.*)", head, re.S):
            variables[-1].append(" ".join(m.group(1).split()))
            continue
        dm = _DECL.match(head)
        if not dm:
            pending = []
            continue
        ns = ".".join(n for kd, n in stack if kd == "ns")
        every = [o for scope in opens for o in scope] + [
            ("scoped " + _qualify_open(w[7:], ns)) if w.startswith("scoped ")
            else _qualify_open(w, ns) for w in pending]
        all_opens = tuple(dict.fromkeys(o for o in every if not o.startswith("scoped ")))
        scoped = tuple(dict.fromkeys(o[7:] for o in every if o.startswith("scoped ")))
        pending = []
        decl = _declaration(dm, ns, module, path, k + 1, end + 1, all_opens, docs, lines)
        if decl is None:
            continue
        if scoped:
            decl = dataclasses.replace(decl, scoped=scoped)
        if any(local_inst) or next_inst:
            decl = dataclasses.replace(decl, local_instances=tuple(dict.fromkeys(
                [*(n for scope in local_inst for n in scope), *next_inst])))
        next_inst = []
        if any(included) or next_incl or next_omit:
            decl = dataclasses.replace(
                decl, included=tuple(dict.fromkeys(
                    [*(n for scope in included for n in scope), *next_incl])),
                omitted=tuple(next_omit))
        next_incl, next_omit = [], []
        in_scope = " ".join(v for scope in variables for v in scope)
        if in_scope:
            decl = dataclasses.replace(decl, variables=in_scope)
        # keep the original text (masked comments are gone, strings restored)
        sf.declarations.append(decl)
        if decl.kind == "structure":
            sf.declarations.extend(_fields(decl))
    del src_lines
    return sf


def _qualify_open(name: str, ns: str) -> str:
    return name[len("_root_."):] if name.startswith("_root_.") else name


def _declaration(dm: re.Match[str], ns: str, module: str, path: str, line: int, end: int,
                 opens: tuple[str, ...], docs: list[DocComment], lines: list[str]
                 ) -> Declaration | None:
    mods, kw, rest = dm.group("mods"), dm.group("kw"), dm.group("rest")
    kind = _KIND.get(kw, kw)
    attributes = tuple(a.strip() for a in re.findall(r"@\[([^\]]*)\]", mods))
    private = "private" in mods.split()
    name = ""
    if kw not in ("example",):
        m = re.match(r"(?!⟨)([^\s:(\[{⦃]+)", rest)
        if m and not (kw == "instance" and m.group(1) in (":",)):
            name = m.group(1)
            rest = rest[m.end():]
    if not name:
        if kw != "instance":
            return None
        name = f"instance@{line}"
    # a match alternative `| pat => …` ends the header (an absolute value `|x| ≤ …` not)
    stop = re.compile(r":=|\bwhere\b|^\s*\|(?=(?:[^()⟨⟩\[\]\n]|[(⟨\[][^()⟨⟩\[\]\n]*"
                      r"[)⟩\]])*=>)", re.M)
    k = top_level(rest, stop)
    # `… → let f := value ⏎ P f := by …`: the `:=` of a `let` inside the statement is
    # not where the proof starts
    while k >= 0 and rest.startswith(":=", k) and _LET_BEFORE.search(rest[:k]):
        nxt = top_level(rest[k + 2:], stop)
        k = -1 if nxt < 0 else k + 2 + nxt
    if k >= 0 and not rest.startswith((":=", "where"), k) and re.search(
            r"(?<![\w.])with\s*$", rest[:k]):
        # the alternatives of a `match … with` written in the statement are part of it
        nxt = top_level(rest[k:], re.compile(r":="))
        k = -1 if nxt < 0 else k + nxt
    header, body = (rest, "") if k < 0 else (rest[:k], rest[k:])
    fields = body.startswith("where")
    if body.startswith(":="):
        body = body[2:]
    elif fields:
        body = body[5:]
    colon = top_level(header, re.compile(r":(?!=)"))
    binders, statement = (header, "") if colon < 0 else (header[:colon], header[colon + 1:])
    # `{ a := x ⏎ b := y }`: fields written one per line need a comma once on one line
    statement = re.sub(r"([^,{\s(])[ \t]*\n(?=[ \t]*[^\W\d][\w.']*[ \t]*:=)", r"\1,\n",
                       statement)
    # a `let` in the statement ends at its line; written on one line it needs the `;`
    statement = _close_lets(statement)
    if kind == "structure":
        # `structure S (params) extends T where` : no type after the binders
        binders = re.split(r"\bextends\b", binders)[0]
    rooted = name.startswith("_root_.")
    full = name[len("_root_."):] if rooted else (f"{ns}.{name}" if ns else name)
    doc = ""
    for d in docs:
        if not d.module and d.end < line and all(not lines[j].strip()
                                                 for j in range(d.end, line - 1)):
            doc = d.text
    body_line = line + header.count("\n") + (0 if k < 0 else 0)
    return Declaration(full, kind, ns, module, path, line, end, binders.strip(),
                       statement.strip(), body.strip("\n"), doc, attributes, private, opens,
                       body_line, fields=fields)


def _close_lets(text: str) -> str:
    """``let x := value`` ends where its lines end: the lines after it that are indented
    deeper than the ``let`` itself belong to the value. A ``;`` is put there, so the text
    still reads the same once on one line."""
    lines = text.split("\n")
    k = 0
    while k < len(lines):
        m = re.match(r"^((?:[^\n]*[\s(,→])?)let\s[^;]*:=", lines[k])
        if m is None or lines[k].rstrip().endswith(";"):
            k += 1
            continue
        column = len(m.group(1))
        last = k
        while last + 1 < len(lines) and lines[last + 1].strip() and \
                len(lines[last + 1]) - len(lines[last + 1].lstrip()) > column:
            last += 1
        if last + 1 < len(lines) and any(ln.strip() for ln in lines[last + 1:]):
            lines[last] = lines[last].rstrip() + ";"
        k = last + 1
    return "\n".join(lines)


_LET_BEFORE = re.compile(r"(?:^|[\s(→,])let\s+[^\n:=]*(?::(?!=)[^\n=]*)?$")


def _fields(decl: Declaration) -> Iterator[Declaration]:
    body = decl.body
    indent = None
    for off, raw in enumerate(body.split("\n")):
        if not raw.strip():
            continue
        cur = len(raw) - len(raw.lstrip())
        if indent is None:
            indent = cur
        if cur != indent:
            continue
        m = re.match(r"\s*([^\W\d][\w'₀-₉]*(?:\s+[^\W\d][\w'₀-₉]*)*)\s*:\s*(.+)", raw)
        if not m or m.group(1) in ("deriving", "mk"):
            continue
        for fname in m.group(1).split():
            yield Declaration(f"{decl.name}.{fname}", "field", decl.name, decl.module,
                              decl.file, decl.body_line + off, decl.body_line + off, "",
                              m.group(2).strip(), "", "", (), decl.private, decl.opens)


# ------------------------------------------------------------------------------------
# the index of a development

@dataclass(frozen=True)
class Uses:
    """What a declaration cites, resolved to full names."""

    statement: tuple[str, ...]   # project declarations its statement mentions (definitions)
    proof: tuple[str, ...]       # project declarations its proof / definition body cites
    library: tuple[str, ...]     # other names (Mathlib, core) its proof cites, as resolved
    unresolved: tuple[str, ...]  # names that are neither local nor found


class SourceIndex:
    """The declarations of a Lean development, and what uses what (see module docstring)."""

    def __init__(self, files: Iterable[SourceFile], library: Mapping[str, Any] | None = None
                 ) -> None:
        self.files: dict[str, SourceFile] = {f.module: f for f in files}
        self.decls: dict[str, Declaration] = {}
        for f in self.files.values():
            for d in f.declarations:
                self.decls.setdefault(d.name, d)
        self.library: Mapping[str, Any] = library or {}
        self._uses: dict[str, Uses] = {}
        self._used_by: dict[str, list[str]] | None = None

    # ---- loading
    @classmethod
    def load(cls, *paths: str | Path, root: str | Path | None = None,
             library: Mapping[str, Any] | None = None) -> SourceIndex:
        """Index every ``.lean`` file under ``paths``. ``root`` is the directory module
        names are relative to (``lean`` for ``lean/OAI/X.lean`` -> ``OAI.X``); by default
        each path's parent. ``library``: names known outside the development (e.g.
        ``mathlib_index.load_index()["names"]``) so citations of them are resolved."""
        files: list[SourceFile] = []
        for p in paths:
            p = Path(p)
            base = Path(root) if root else (p.parent if p.is_dir() else p.parent)
            for f in sorted(p.rglob("*.lean")) if p.is_dir() else [p]:
                module = ".".join(f.resolve().relative_to(base.resolve())
                                  .with_suffix("").parts)
                files.append(parse_source(f.read_text(encoding="utf-8"), module, str(f)))
        return cls(files, library)

    @classmethod
    def from_text(cls, text: str, module: str = "Main", library: Mapping[str, Any] | None
                  = None) -> SourceIndex:
        return cls([parse_source(text, module)], library)

    # ---- access
    def __getitem__(self, name: str) -> Declaration:
        return self.decls[self.find(name)]

    def __contains__(self, name: str) -> bool:
        return self._find(name) is not None

    def __iter__(self) -> Iterator[Declaration]:
        return iter(self.decls.values())

    def __len__(self) -> int:
        return len(self.decls)

    def find(self, name: str) -> str:
        """Full name of ``name`` (a full name, or a unique suffix such as
        ``global_classical_solution`` or ``RVM.q``)."""
        hit = self._find(name)
        if hit is None:
            cands = self.search(name) or [
                n for w in re.split(r"[\s_.]+", name) if len(w) >= 4
                for n in self.search(w)][:5]
            hint = f"; did you mean {', '.join(cands[:5])}?" if cands else ""
            raise KeyError(f"no declaration {name!r} in this development{hint}")
        return hit

    def _find(self, name: str) -> str | None:
        if name in self.decls:
            return name
        hits = [n for n in self.decls if n.endswith("." + name)]
        return hits[0] if len(hits) == 1 else None

    def search(self, words: str, limit: int = 20) -> list[str]:
        """Declarations whose name contains every word of ``words`` (case-insensitive)."""
        ws = [w.lower() for w in re.split(r"[\s_.]+", words) if w]
        return [n for n in self.decls if all(w in n.lower() for w in ws)][:limit]

    # ---- name resolution
    def resolve(self, token: str, decl: Declaration, local: Mapping[str, str] | None = None
                ) -> list[str]:
        """Project (or library) declarations that ``token`` refers to in ``decl``: the
        constant itself and, for dot notation, each field / lemma reached."""
        local = local or {}
        parts = token.split(".")
        found: list[str] = []
        if parts[0] in local:
            head = local[parts[0]]
            cur = self._lookup(head, decl) if head else None
            rest = parts[1:]
        else:
            cur, rest = None, parts
            for k in range(len(parts), 0, -1):
                hit = self._lookup(".".join(parts[:k]), decl)
                if hit:
                    found.append(hit)
                    cur, rest = hit, parts[k:]
                    break
            else:
                return []
            if not rest:
                return found
            # dot notation continues from the type of what was found
            cur = self._result_type(cur)
        for p in rest:
            if cur is None:
                break
            hit = self._member(cur, p)
            if not hit:
                break
            found.append(hit)
            cur = self._result_type(hit)
        return found

    def _known(self, name: str) -> bool:
        return name in self.decls or name in self.library

    def _lookup(self, name: str, decl: Declaration) -> str | None:
        if name.startswith("_root_."):
            name = name[7:]
            return name if self._known(name) else None
        spaces = _prefixes(decl.namespace)
        own = decl.name.rsplit(".", 1)[0] if "." in decl.name else ""
        if own and own != decl.namespace:
            spaces = _prefixes(own) + spaces
        for sp in spaces:
            cand = f"{sp}.{name}" if sp else name
            if self._known(cand):
                return cand
        for o in decl.opens:
            if " (" in o:                      # `open A (x y)`: only the listed names
                o, _, ids = o.partition(" (")
                if name.split(".")[0] not in ids.rstrip(")").split():
                    continue
            for sp in [*_prefixes(decl.namespace)[:-1], ""]:
                full_o = f"{sp}.{o}" if sp else o
                cand = f"{full_o}.{name}"
                if self._known(cand):
                    return cand
        return name if self._known(name) else None

    def _member(self, type_name: str, member: str) -> str | None:
        cand = f"{type_name}.{member}"
        return cand if self._known(cand) else None

    def _result_type(self, name: str) -> str | None:
        """The (resolved) head of the type of ``name``: for dot notation on its result."""
        d = self.decls.get(name)
        if d is None:
            return None
        stmt = conclusion(d.statement)
        m = _IDENT.search(stmt)
        if not m:
            return None
        hit = self._lookup(m.group(2), d)
        return hit if hit and self.decls.get(hit, None) is not None and \
            self.decls[hit].kind in ("def", "structure", "inductive", "opaque") else hit

    # ---- uses
    def uses(self, name: str) -> Uses:
        name = self.find(name)
        if name not in self._uses:
            self._uses[name] = self._compute_uses(self.decls[name])
        return self._uses[name]

    def _compute_uses(self, d: Declaration) -> Uses:
        local = local_types(d)
        stmt: list[str] = []
        for tok in _tokens(d.binders + "\n" + d.statement):
            if tok.split(".")[0] in local and tok not in self.decls:
                continue
            for hit in self.resolve(tok, d):
                if hit in self.decls and hit != d.name and hit not in stmt:
                    stmt.append(hit)
        proof: list[str] = []
        lib: list[str] = []
        unresolved: list[str] = []
        body_locals = dict(local)
        for k, v in body_local_types(d.body).items():
            if v or k not in body_locals:      # an untyped rebinding keeps the type
                body_locals[k] = v
        for tok in _tokens(d.body):
            first = tok.split(".")[0]
            if first in KEYWORDS:
                continue
            hits = self.resolve(tok, d, body_locals if first in body_locals else None)
            if not hits:
                if (first not in body_locals and ("." in tok or "_" in tok)
                        and tok not in unresolved):
                    unresolved.append(tok)
                continue
            for hit in hits:
                if hit == d.name:
                    continue
                target = proof if hit in self.decls else lib
                if hit not in target:
                    target.append(hit)
        return Uses(tuple(stmt), tuple(proof), tuple(lib), tuple(unresolved))

    def used_by(self, name: str) -> list[str]:
        name = self.find(name)
        if self._used_by is None:
            rev: dict[str, list[str]] = defaultdict(list)
            for d in self.decls.values():
                u = self.uses(d.name)
                for t in dict.fromkeys((*u.statement, *u.proof)):
                    rev[t].append(d.name)
            self._used_by = dict(rev)
        return list(self._used_by.get(name, []))

    def closure(self, name: str, depth: int | None = None, statements: bool = False
                ) -> dict[str, int]:
        """Every project declaration ``name`` depends on, with its distance (BFS)."""
        name = self.find(name)
        dist = {name: 0}
        frontier = [name]
        while frontier:
            nxt = []
            for n in frontier:
                if depth is not None and dist[n] >= depth:
                    continue
                u = self.uses(n)
                for t in (*u.proof, *(u.statement if statements else ())):
                    if t not in dist:
                        dist[t] = dist[n] + 1
                        nxt.append(t)
            frontier = nxt
        return dist

    def roots(self, k: int | None = 20, within: str = "") -> list[tuple[str, int]]:
        """The development's candidate main results: theorems that no other declaration of
        the index uses, with how many theorems each needs (largest first). In an unfamiliar
        repository these are where to start reading. ``within`` keeps the theorems whose
        module or name contains that text (one part of a repository)."""
        out = []
        for d in self.decls.values():
            if d.kind != "theorem" or self.used_by(d.name):
                continue
            if within and within not in d.module and within not in d.name:
                continue
            need = sum(self.decls[n].kind == "theorem" for n in self.closure(d.name))
            out.append((d.name, need))
        out.sort(key=lambda x: (-x[1], x[0]))
        return out[:k] if k is not None else out

    def cover(self, within: str = "", share: float = 0.95, k: int = 12
              ) -> list[tuple[str, int, int]]:
        """Main results that together need most of the development: of the :meth:`roots`,
        the one needing the most theorems, then the one adding the most theorems not yet
        needed, and so on, until ``share`` of the theorems any root needs are covered (or
        ``k`` are chosen). Each item is (theorem, theorems it needs, theorems it adds).
        A development with several main theorems is read from these, together
        (``Blueprint(index, [names…])``)."""
        need = {n: {m for m in self.closure(n) if self.decls[m].kind == "theorem"}
                for n, _ in self.roots(None, within)}
        everything: set[str] = set().union(*need.values()) if need else set()
        got: set[str] = set()
        out: list[tuple[str, int, int]] = []
        while need and len(out) < k and len(got) < share * len(everything):
            best = max(need, key=lambda n: (len(need[n] - got), -len(need[n]), n))
            add = len(need[best] - got)
            if not add:
                break
            out.append((best, len(need[best]), add))
            got |= need.pop(best)
        return out

    def overview(self) -> dict[str, Any]:
        """What the indexed source contains: files, lines, declarations by kind, and what a
        reader must know before trusting it: ``sorry``/``admit`` left in proofs and the
        ``axiom``s it declares (Lean's audit of a built theorem reports these as well)."""
        kinds = Counter(d.kind for d in self.decls.values())
        unfinished = []
        for d in self.decls.values():
            body, _ = mask(d.body)
            if re.search(r"(?<![\w.'])(sorry|admit)(?![\w'])", body):
                unfinished.append(d.name)
        lines = sum(d.size for d in self.decls.values())
        return {"files": len(self.files), "declarations": len(self.decls),
                "lines": lines, "kinds": dict(kinds.most_common()),
                "sorry": unfinished,
                "axioms": [d.name for d in self.decls.values() if d.kind == "axiom"]}

    def to_json(self) -> dict[str, Any]:
        return {"files": {m: {"path": f.path, "imports": f.imports, "doc": f.doc,
                              "declarations": [d.name for d in f.declarations]}
                          for m, f in self.files.items()},
                "declarations": {n: d.to_json() for n, d in self.decls.items()}}


def _prefixes(ns: str) -> list[str]:
    """``A.B`` -> ["A.B", "A", ""] (Lean tries the innermost namespace first)."""
    parts = ns.split(".") if ns else []
    return [".".join(parts[:k]) for k in range(len(parts), 0, -1)] + [""]


def _tokens(text: str) -> list[str]:
    out: list[str] = []
    masked, _ = mask(text)
    for m in _IDENT.finditer(masked):
        tok = m.group(2)
        if tok not in out:
            out.append(tok)
    return out


def conclusion(statement: str) -> str:
    """What a statement concludes: after its leading ``∀ …,`` and its top-level arrows."""
    s = " ".join(statement.split())
    while True:
        m = re.match(r"^∀\s", s)
        if m:
            k = top_level(s, re.compile(r","))
            if k < 0:
                break
            s = s[k + 1:].strip()
            continue
        k = _last_arrow(s)
        if k < 0:
            break
        s = s[k + 1:].strip()
    return s


def _last_arrow(s: str) -> int:
    depth, last = 0, -1
    for i, c in enumerate(s):
        if c in _OPEN_BRACKETS:
            depth += 1
        elif c in _CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif c == "→" and depth == 0:
            last = i
            # an arrow inside a quantifier body ends the scan at the quantifier
        elif c in "∃" and depth == 0:
            break
    return last


def local_types(d: Declaration) -> dict[str, str]:
    """Binder name -> the head of its type (``hd`` -> ``Admissible``); ``""`` when the type
    has no named head. The section ``variable``s in scope count as binders."""
    out: dict[str, str] = {}
    for names, ty, _ in (*binder_groups(d.variables), *d.hypotheses()):
        m = _IDENT.search(ty)
        head = m.group(2) if m and m.start() == 0 else ""
        for n in names.split():
            out[n] = head
    return out


_HAVE = re.compile(r"\b(?:have|haveI|let|set|obtain)\s+([^\W\d][\w'₀-₉]*)\s*(?:\([^)]*\)\s*)*"
                   r":\s*([^\W\d][\w'.₀-₉]*)?")
_BOUND = re.compile(r"(?:\bfun|\bintro|\brintro|∀|∃|\bλ|\bcases\b.*\bwith)[ \t]+([^=,:;<]*?)"
                    r"(?:=>|,|:|$)", re.M)
_WORD = re.compile(r"[^\W\d][\w'₀-₉]*")
_ANON_ALL = re.compile(r"⟨[^\n]*⟩")
#: what may stand between a binding keyword and the pattern it binds
_BINDS = re.compile(r"(?:\b(?:obtain|rintro|intro|fun|λ|have|haveI|let|with)\b|\|)"
                    r"[ \t\w'₀-₉_⟨⟩(),|@-]*$")


def _patterns(masked: str) -> Iterator[str]:
    """The ``⟨…⟩`` groups of a proof that bind names (``obtain ⟨x, hx⟩ := …``,
    ``rintro ⟨a, b⟩``, ``fun ⟨a, b⟩ => …``, ``| ⟨a, b⟩ => …``), outermost only. An
    anonymous constructor in a term (``exact ⟨Foo.bar, baz⟩``) binds nothing: the names
    in it are citations."""
    i, n = 0, len(masked)
    while i < n:
        if masked[i] != "⟨":
            i += 1
            continue
        depth, j = 1, i + 1
        while j < n and depth:
            depth += (masked[j] == "⟨") - (masked[j] == "⟩")
            j += 1
        line = masked.rfind("\n", 0, i) + 1
        if _BINDS.search(masked[line:i]):
            yield masked[i:j]
        i = j


def body_local_types(body: str) -> dict[str, str]:
    """Names a proof introduces (``have h : T``, ``obtain ⟨a, b⟩``, ``intro x``, ``fun x``),
    with the head of their type when it is written."""
    out: dict[str, str] = {}
    masked, _ = mask(body)
    for m in _HAVE.finditer(masked):
        out.setdefault(m.group(1), m.group(2) or "")
    for m in _BOUND.finditer(masked):
        for w in re.findall(r"[^\W\d][\w'₀-₉]*", m.group(1)):
            out.setdefault(w, "")
    for group in _patterns(masked):
        for w in _WORD.findall(group):
            if w != "rfl":
                out.setdefault(w, "")
    for m in re.finditer(r"\b(?:with|intro|intros|rintro|ext|case|next)[ \t]+([^\n;<=]*)",
                         masked):
        for w in _WORD.findall(_ANON_ALL.sub(" ", m.group(1))):
            if w != "rfl":
                out.setdefault(w, "")
    for m in re.finditer(r"\b(?:fun|λ)\s+([^=]*)=>", masked):
        for w in re.findall(r"[^\W\d][\w'₀-₉]*", m.group(1)):
            out.setdefault(w, "")
    return out


__all__ = ["Declaration", "DocComment", "SourceFile", "SourceIndex", "Uses",
           "binder_groups", "body_local_types", "conclusion", "local_types", "mask",
           "parse_source", "top_level"]
