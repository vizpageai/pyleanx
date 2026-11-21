"""What each step of a Lean proof does, read from how it changes the goals.

A tactic is classified by its *effect*, which Lean reports (the goals before and after
it), with the tactic's name only to tell apart effects that look alike:

=================  ===================================================================
kind               effect
=================  ===================================================================
``assume``         new variables or hypotheses from the goal (``intro``, ``rintro``)
``have``           a new fact in the context (``have``, ``haveI``, ``specialize``…)
``obtain``         a fact taken apart into its pieces (``obtain``, ``rcases``, ``choose``)
``define``         a local definition (``let``, ``set``)
``rewrite``        the goal replaced by an equivalent one (``rw``, ``simp``, ``norm_num``…)
``rewrite_hyp``    a hypothesis replaced (``rw … at h``, ``simp at h``)
``reduce``         the goal reduced to other goals by a lemma (``apply``, ``refine``…)
``split``          the goal split into several (``constructor``, ``cases``, ``induction``)
``witness``        a witness for an ∃ goal (``use``, ``refine ⟨w, ?_⟩``, ``exists``)
``contradiction``  the goal becomes ``False`` (``by_contra``, ``exfalso``)
``close``          the goal is proved (automation, ``exact``, ``rfl``, …)
``calc``           a chain of (in)equalities
``rule``           one rule inside ``rw [...]`` (part of its parent's rewrite)
``noise``          the ``rfl`` that ``rw`` tries after its rules, when it does not close
``other``          anything else (shown as Lean text)
=================  ===================================================================

Nothing here re-proves anything: the steps are Lean's, and so are the goals.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any

from .goals import GoalState, Hyp, parse_goal

#: tactic names that close a goal by search, and how a reader would say it
AUTOMATION: dict[str, str] = {
    "linarith": "linear arithmetic",
    "nlinarith": "nonlinear arithmetic",
    "positivity": "positivity (each part is positive or nonnegative)",
    "polyrith": "a polynomial identity",
    "linear_combination": "a linear combination of the hypotheses",
    "ring": "algebra (ring identities)",
    "ring1": "algebra (ring identities)",
    "ring_nf": "algebraic normalisation",
    "field_simp": "clearing denominators",
    "norm_num": "numerical computation",
    "simp": "simplification",
    "simp_all": "simplification with all hypotheses",
    "simpa": "simplification",
    "omega": "integer arithmetic",
    "decide": "a finite check",
    "aesop": "automated search",
    "tauto": "propositional logic",
    "grind": "automated reasoning",
    "fun_prop": "the rules for continuity, differentiability and measurability",
    "continuity": "the rules for continuity",
    "measurability": "the rules for measurability",
    "gcongr": "monotonicity of each part",
    "bound": "bounding each part",
    "exact_mod_cast": "a cast of a known fact",
    "norm_cast": "moving casts",
    "push_cast": "moving casts",
    "assumption": "a hypothesis",
    "rfl": "definition (both sides are the same)",
    "trivial": "a trivial fact",
    "contradiction": "contradictory hypotheses",
    "infer_instance": "type-class inference",
}
_RW = {"rw", "rewrite", "rwa", "simp_rw", "nth_rewrite", "nth_rw", "erw", "rw_mod_cast"}
_INTRO = {"intro", "intros", "rintro", "introv", "fun", "rintros"}
_HAVE = {"have", "haveI", "specialize", "replace", "lift", "have'", "observe"}
_OBTAIN = {"obtain", "rcases", "cases'", "choose", "rcases'"}
_DEFINE = {"let", "set", "letI", "generalize"}
_REWRITE = {"rw", "rewrite", "rwa", "simp", "simp_rw", "norm_num", "field_simp", "ring_nf",
            "unfold", "dsimp", "push_cast", "push_neg", "show", "change", "conv", "simp_all",
            "erw", "nth_rewrite", "nth_rw", "norm_cast", "delta", "calc", "convert",
            "simpa", "rw_mod_cast", "beta_reduce", "unfold_let", "split_ifs", "mod_cast"}
_REDUCE = {"apply", "refine", "refine'", "exact", "convert", "gcongr", "apply_rules",
           "trans", "calc", "filter_upwards", "apply_fun", "congr", "ext", "funext",
           "suffices", "rel"}
_SPLIT = {"constructor", "cases", "rcases", "induction", "by_cases", "split", "refine",
          "obtain", "interval_cases", "fin_cases", "match", "induction'", "split_ands",
          "refine'", "constructorm", "and_intros", "ext"}
_WITNESS = {"use", "exists", "refine", "exact", "existsi", "refine'", "constructor"}
_CONTRA = {"by_contra", "by_contra!", "exfalso", "by_contra'", "absurd", "contrapose",
           "contrapose!", "push_neg"}
_IDENT = re.compile(r"[A-Za-z_Ͱ-Ͽἀ-῿][\w'₀-₉Ͱ-Ͽ!?.]*")


def head(text: str) -> str:
    """The tactic's name (``simp only [...]`` -> ``simp``, ``· exact h`` -> ``exact``)."""
    t = text.strip().lstrip("·").strip()
    while True:     # wrappers: the tactic is what they wrap
        u = re.sub(r"^(?:on_goal \d+ =>|case \S+ =>|next =>|\(\s*)", "", t).strip()
        if u == t:
            break
        t = u
    m = re.match(r"[A-Za-z_][\w'!?]*", t)
    return m.group(0) if m else t[:1]


#: tactics that run other tactics: what they did is what their successful part did
COMBINATORS = {"first", "all_goals", "any_goals", "focus", "try", "repeat", "repeat'",
               "iterate", "solve", "<;>", ";"}


@dataclass(frozen=True)
class Step:
    """One tactic, read: its kind, what it introduced or changed, and what it cited."""

    index: int
    text: str
    line: int
    column: int
    depth: int
    tactic: str
    kind: str
    before: GoalState | None          # the goal the step works on (the first one)
    after: tuple[GoalState, ...]      # the goals it leaves in its place
    others: int                       # goals that were waiting and are untouched
    introduced: tuple[Hyp, ...] = ()  # new hypotheses / variables
    changed: tuple[tuple[str, str, str], ...] = ()   # (name, old type, new type)
    cites: tuple[str, ...] = ()       # local hypotheses named in the step's text
    uses: tuple[str, ...] = ()        # lemmas/definitions Lean reports it used
    parent: int | None = None         # the step whose sub-proof this step belongs to
    proof_state: int | None = None    # Lean REPL proof state before the step (if known)
    extra: dict[str, Any] = field(default_factory=dict, compare=False)

    @property
    def closes(self) -> bool:
        return not self.after

    @property
    def automation(self) -> str | None:
        """How the step's automation would be said, if it closes by automation."""
        if self.closes and self.tactic in AUTOMATION:
            return AUTOMATION[self.tactic]
        return None


def _new_hyps(before: GoalState, after: GoalState) -> tuple[tuple[Hyp, ...],
                                                         tuple[tuple[str, str, str], ...]]:
    old = before.types()
    seen: set[str] = set()
    new: list[Hyp] = []
    changed: list[tuple[str, str, str]] = []
    for h in after.hyps:
        fresh = tuple(n for n in h.names if n not in old)
        if fresh:
            new.append(Hyp(fresh, h.type, h.value))
        for n in h.names:
            if n in old and old[n] != h.type and n not in seen:
                changed.append((n, old[n], h.type))
            seen.add(n)
    return tuple(new), tuple(changed)


_RELATIONS = ("=", "≠", "<", ">", "≤", "≥", "∈", "∉", "⊆", "⊂", "∀", "∃", "∧", "∨", "¬",
              "↔", "∣", "≡", "=ᵐ", "→ False", "True", "False")


def is_fact(name: str, typ: str) -> bool:
    """Is the hypothesis a fact (a proof of a proposition) rather than a variable?

    Lean's display does not say; this reads the type: a relation or a logical connective
    makes it a fact, and so does Lean's naming convention ``h…`` for anything that is not a
    type, a set or a function space."""
    t = typ.strip()
    if t in _TYPES or t.startswith(("Type", "Sort")) or t == "Prop" or \
            t.split(" ", 1)[0] in _TYPE_HEADS:
        return False                     # a type (ℝ≥0∞ has a ≥ in its name, not a relation)
    if any(r in t for r in _RELATIONS):
        return True
    if "→" in t:
        return False                     # a function space (an implication has a relation)
    # Lean's convention: hypotheses are named h, h₁, hx, hABC, …
    return len(name) > 1 and name[0] == "h"


#: types (not propositions) that a variable commonly has
_TYPES = {"ℕ", "ℤ", "ℚ", "ℝ", "ℂ", "Bool", "ℝ≥0", "ℝ≥0∞", "ENNReal", "NNReal"}
_TYPE_HEADS = {"Fin", "Set", "Finset", "List", "Multiset", "EuclideanSpace", "Matrix",
               "Polynomial", "MeasureTheory.Measure", "Measure", "Filter", "Option"}


def cited_names(text: str, context: GoalState | None) -> tuple[str, ...]:
    """Local hypotheses that are facts (see :func:`is_fact`), mentioned in the step's text."""
    if context is None:
        return ()
    names = {n for h in context.hyps for n in h.names if is_fact(n, h.type)}
    out: list[str] = []
    for tok in _IDENT.findall(text):
        base = tok.split(".")[0]
        if base in names and base not in out:
            out.append(base)
    return tuple(out)


def classify(tactic: str, text: str, before: GoalState | None,
             produced: tuple[GoalState, ...]) -> str:
    """The step's kind (see the module docstring)."""
    if before is None:
        return "other"
    if not produced:
        return "close"
    if tactic == "calc":
        return "calc"
    first = produced[0]
    if first.target.strip() == "False" and before.target.strip() != "False":
        return "contradiction"
    new, changed = _new_hyps(before, first)
    if tactic in _INTRO and new:
        return "assume"
    if tactic in _DEFINE and new:
        return "define"
    if tactic in _OBTAIN and new and len(produced) == 1:
        return "obtain"
    if tactic in _HAVE and new:
        return "have"
    if len(produced) > 1:
        return "split"
    if before.target.lstrip().startswith("∃") and tactic in _WITNESS and \
            not first.target.lstrip().startswith("∃"):
        return "witness"
    if new and tactic in ("have", "obtain", "rcases", "cases", "set", "let"):
        return "have"
    if first.target != before.target:
        if tactic in _REDUCE:
            return "reduce"
        return "rewrite"
    if changed:
        return "rewrite_hyp"
    if new:
        return "have"
    return "other"


def read_steps(raw_steps: list[dict[str, Any]] | tuple[Any, ...]) -> list[Step]:
    """Read Lean's steps (``pyleanx.explain`` step records or dicts with ``text``,
    ``line``, ``column``, ``depth``, ``goals_before``, ``goals_after``, ``uses``)."""
    def get(s: Any, k: str, default: Any = None) -> Any:
        return s.get(k, default) if isinstance(s, dict) else getattr(s, k, default)

    out: list[Step] = []
    open_parents: list[tuple[int, int]] = []     # (depth, index) of enclosing steps
    for i, s in enumerate(raw_steps):
        before_all = list(get(s, "goals_before", ()) or ())
        after_all = list(get(s, "goals_after", ()) or ())
        before = parse_goal(before_all[0]) if before_all else None
        rest = before_all[1:]
        # the goals that were waiting come back unchanged at the end of goals_after
        if rest and len(after_all) >= len(rest) and after_all[len(after_all) - len(rest):] == rest:
            produced = tuple(parse_goal(g) for g in after_all[:len(after_all) - len(rest)])
        else:
            produced = tuple(parse_goal(g) for g in after_all)
            rest = []
        text = get(s, "text", "")
        tac = head(text)
        kind = classify(tac, text, before, produced)
        depth0 = int(get(s, "depth", 0) or 0)
        while open_parents and open_parents[-1][0] >= depth0:
            open_parents.pop()
        parent_step = out[open_parents[-1][1]] if open_parents else None
        if text.startswith("rfl (attempted by rw") and produced:
            kind = "noise"
        elif text.strip() in (";", "<;>", "·"):
            kind = "noise"                 # separators: their parts are steps of their own
        elif parent_step is not None and parent_step.tactic == "calc" and ":=" in text \
                and tac not in AUTOMATION:
            kind, tac = "rule", "calc_step"   # one link of the chain (shown with the calc)
        elif text.startswith("rfl (attempted by rw"):
            kind, tac = "rule", "rfl"      # closes: part of the rewrite that encloses it
        elif parent_step is not None and parent_step.tactic in _RW and depth0 > 0 \
                and parent_step.text.strip() != text.strip():
            kind, tac = "rule", "rule"
        new, changed = _new_hyps(before, produced[0]) if before and produced else ((), ())
        depth = int(get(s, "depth", 0) or 0)
        while open_parents and open_parents[-1][0] >= depth:
            open_parents.pop()
        parent = open_parents[-1][1] if open_parents else None
        out.append(Step(i, text, int(get(s, "line", 0) or 0), int(get(s, "column", 0) or 0),
                        depth, tac, kind, before, produced, len(rest), new, changed,
                        cited_names(text, before), tuple(get(s, "uses", ()) or ()), parent,
                        get(s, "proof_state")))
        open_parents.append((depth, i))
    return out


__all__ = ["AUTOMATION", "Step", "classify", "cited_names", "head", "read_steps"]
