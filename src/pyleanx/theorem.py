"""Theorem declarations and their lifecycle: declare -> prove -> to_lean -> verify."""

from __future__ import annotations

import inspect
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import TYPE_CHECKING, Any

from ._origin import Origin, caller_origin, resolve_annotations
from .binders import check_scope, contains_untyped_literal
from .errors import ScopeError, SortError, TacticError
from .expr import Expr, Var, _as_prop, make_var
from .names import validate_identifier, validate_namespace, validate_qualified_name
from .proofs import Tactic
from .types import Sort as SortT
from .types import validate_type_text

if TYPE_CHECKING:
    from .backend.interface import VerificationResult
    from .project import LeanProject


@dataclass(frozen=True, eq=False)
class Hypothesis:
    """A named, ordered assumption ``(name : prop)``."""

    name: str
    prop: Expr
    origin: Origin | None = None

    def __post_init__(self) -> None:
        validate_identifier(self.name, "hypothesis name")
        _as_prop(self.prop, f"hypothesis {self.name}")


def _normalize_assumptions(assumptions: Any) -> tuple[Hypothesis, ...]:
    if assumptions is None:
        return ()
    items: list[Hypothesis] = []
    if isinstance(assumptions, Mapping):
        for k, v in assumptions.items():
            items.append(Hypothesis(k, v))
        return tuple(items)
    if isinstance(assumptions, (Expr, Hypothesis)):
        assumptions = [assumptions]
    for i, a in enumerate(assumptions, start=1):
        if isinstance(a, Hypothesis):
            items.append(a)
        elif isinstance(a, tuple) and len(a) == 2 and isinstance(a[0], str):
            items.append(Hypothesis(a[0], a[1]))
        elif isinstance(a, Expr):
            items.append(Hypothesis(f"h{i}", a))
        else:
            raise SortError(f"assumption #{i} must be a proposition or Hypothesis, got {a!r}")
    return tuple(items)


def _avoid_names(avoid: Iterable[Any]) -> tuple[str, ...]:
    """Lemma names a proof must not use (``Theorem(avoid=[an.sin_sq_add_cos_sq])``)."""
    from .proofs import Name, _term

    if isinstance(avoid, (str, Name)) or hasattr(type(avoid), "__pyleanx_term__"):
        avoid = [avoid]
    out: list[str] = []
    for a in avoid:
        t = _term(a)
        if not isinstance(t, Name):
            raise TacticError(f"avoid= takes lemma names, got {a!r}")
        if t.name not in out:
            out.append(t.name)
    return tuple(out)


def _avoid_imports(avoid: Iterable[Any]) -> list[str]:
    from .proofs import Name

    if isinstance(avoid, (str, Name)) or hasattr(type(avoid), "__pyleanx_term__"):
        avoid = [avoid]
    return [i for a in avoid if isinstance(a, Name) for i in a.imports]


class Theorem:
    """A theorem statement plus (optionally) a proof.

    ``Theorem(name, variables=[x, y], assumptions=[...], conclusion=prop)``

    The statement is closed over ``variables`` (rendered as explicit binders) and
    ``assumptions`` (rendered as named hypotheses, in order).
    """

    def __init__(
        self,
        name: str,
        variables: Sequence[Var] = (),
        assumptions: Any = None,
        conclusion: Expr | None = None,
        *,
        imports: Iterable[str] = (),
        proof: Tactic | None = None,
        avoid: Iterable[Any] = (),
        opens: Iterable[str] = (),
        instances: Iterable[str] = (),
        implicit: Iterable[Any] = (),
        namespace: str = "",
        local_instances: Iterable[str] = (),
        type_params: Iterable[Any] = (),
        order: Iterable[str] = (),
    ) -> None:
        self.name = validate_identifier(name, "theorem name")
        #: namespaces opened for this theorem alone (``open A B in``), so that a statement
        #: written in a library's own terms (``Datum``, its scoped notation) elaborates
        #: (``"scoped X"`` opens only X's scoped notation and instances: ``open scoped X in``)
        self.opens: tuple[str, ...] = tuple(_validate_open(o) for o in opens)
        #: instance arguments that are not a structure on a type parameter, as Lean text:
        #: ``instances=["NeZero d", "Fact (0 < n)"]`` renders ``[NeZero d] [Fact (0 < n)]``
        #: after the variables (a type parameter's own classes go on ``pl.type_param``)
        self.instances: tuple[str, ...] = tuple(validate_type_text(i) for i in instances)
        #: the namespace the statement and proof are read in (``namespace A.B … end A.B``
        #: around the theorem, which itself keeps its name: ``theorem _root_.name``). A
        #: name of ``A.B`` then wins over one at the root (``Field``), as in a file of A.B;
        #: with ``opens`` the two would be ambiguous.
        self.namespace: str = validate_namespace(namespace, "namespace") if namespace \
            else ""
        #: instances a library's file makes available only locally
        #: (``attribute [local instance] name``); needed again wherever its statements are read
        self.local_instances: tuple[str, ...] = tuple(
            validate_qualified_name(i, "local instance") for i in local_instances)
        #: type parameters (``pl.type_param``) that no variable has as its type but the
        #: statement's Lean text mentions (``Computable fun l : List α => …``); those of
        #: the variables are found by themselves
        self.type_params: tuple[Any, ...] = tuple(type_params)
        for t in self.type_params:
            if getattr(t, "kind", "") != "param":
                raise SortError(f"type_params: {t!r} is not a pl.type_param")
        self.variables: tuple[Var, ...] = tuple(variables)
        #: variables Lean is to infer (``{i j : Fin n}`` instead of ``(i j : Fin n)``): the
        #: statement is the same, but a lemma applied later, or what ``wlog … generalizing``
        #: gives, then takes them without being told
        names = [getattr(v, "name", v) for v in implicit]
        unknown = [n for n in names if n not in {v.name for v in self.variables}]
        if unknown:
            raise SortError(f"implicit: {unknown} are not variables of {name}")
        self.implicit: tuple[str, ...] = tuple(dict.fromkeys(names))
        self.assumptions: tuple[Hypothesis, ...] = _normalize_assumptions(assumptions)
        if conclusion is None:
            raise SortError("Theorem needs a conclusion proposition")
        self.conclusion: Expr = _as_prop(conclusion, f"conclusion of {name}")
        self.avoid: tuple[str, ...] = _avoid_names(avoid)
        # An avoided lemma's module is imported, so `simp [-lemma]` can name it.
        imports = list(dict.fromkeys([*imports, *_avoid_imports(avoid)]))
        self.imports: tuple[str, ...] = tuple(
            validate_qualified_name(i, "import module") for i in imports
        )
        #: the order of the arguments, when it is not "variables, instances, hypotheses":
        #: names of variables, hypotheses and type parameters, and instances as
        #: ``"[NeZero b]"``. A variable's type may mention a hypothesis (``c : Active hb t``),
        #: an instance may be needed by a later variable's type, and tactics such as
        #: ``induction`` generalize what depends on their target in this order. Arguments
        #: not listed follow, in the usual order.
        self.order: tuple[str, ...] = tuple(order)
        known = {v.name for v in self.variables} | {h.name for h in self.assumptions} | {
            f"[{i}]" for i in self.instances} | {
            getattr(t, "lean", "") for t in self.type_params}
        stray = [o for o in self.order if o not in known and not _is_type_param_name(o, self)]
        if stray:
            raise SortError(f"order: {stray} are not arguments of {name}")
        self.origin = caller_origin()
        self.proof: Tactic | None = None
        #: for steps without an explicit proof, the alternatives Lean found to work
        #: (step tag -> indices; see :meth:`pin`). Part of the canonical form.
        self.pins: dict[str, tuple[int, ...]] = {}
        self.validate_statement()
        if proof is not None:
            self.prove(proof)

    # ------------------------------------------------------------------ statement
    def validate_statement(self) -> None:
        names: dict[str, Var] = {}
        for v in self.variables:
            if not isinstance(v, Var):
                raise ScopeError(f"{self.name}: variables must be pl.symbol(s), got {v!r}")
            if v.name in names:
                same = names[v.name].uid == v.uid
                raise ScopeError(
                    f"{self.name}: variable {v.name!r} "
                    + ("listed twice" if same else "declared twice with different objects")
                )
            names[v.name] = v
        hyp_names: set[str] = set()
        for h in self.assumptions:
            if h.name in names or h.name in hyp_names or h.name == self.name:
                raise ScopeError(f"{self.name}: hypothesis name {h.name!r} is already used")
            hyp_names.add(h.name)
            check_scope(h.prop, names, f"{self.name}, hypothesis {h.name}")
        check_scope(self.conclusion, names, f"{self.name}, conclusion")
        for part in [self.conclusion, *(h.prop for h in self.assumptions)]:
            if contains_untyped_literal(part):
                raise SortError(f"{self.name}: statement contains a literal with no inferable sort")

    # ------------------------------------------------------------------ proof
    def prove(self, tactic: Tactic) -> Theorem:
        """Attach a proof script (does NOT verify). Returns ``self`` for chaining."""
        if not isinstance(tactic, Tactic):
            raise TacticError(
                f"prove() expects a tactic such as pl.ring() or pl.steps(...), got {tactic!r}"
            )
        from .proofs import check_cited_names, resolve_similarly, with_avoid

        resolved = resolve_similarly(tactic, {h.name: h.prop for h in self.assumptions})
        assert resolved is not None
        check_cited_names(resolved, (h.name for h in self.assumptions), self.name)
        self.proof = with_avoid(resolved, self.avoid)
        self.pins = {}  # they described the previous proof
        return self

    # ------------------------------------------------------------------ rendering
    def to_lean(self, project: LeanProject | None = None, *, audit: bool = True) -> str:
        """Deterministic Lean source for this theorem (pure; never runs Lean)."""
        from .render.lean import render_module

        mode = project.import_mode if project is not None else "minimal"
        extra = project.extra_imports if project is not None else ()
        uni = project.unicode_types if project is not None else False
        return render_module([self], import_mode=mode, extra_imports=extra, audit=audit,
                             unicode_types=uni).source

    def canonical(self) -> Any:
        data = {
            "name": self.name,
            "variables": [v.canonical() for v in self.variables],
            "assumptions": [[h.name, h.prop.canonical()] for h in self.assumptions],
            "conclusion": self.conclusion.canonical(),
            "proof": self.proof.canonical() if self.proof is not None else None,
            "imports": list(self.imports),
        }
        if self.avoid:  # absent when unused (keeps older canonical forms stable)
            data["avoid"] = list(self.avoid)
        if self.opens:  # absent when unused (keeps older canonical forms stable)
            data["opens"] = list(self.opens)
        if self.instances:
            data["instances"] = list(self.instances)
        if self.implicit:
            data["implicit"] = list(self.implicit)
        if self.type_params:
            data["type_params"] = [t.canonical() for t in self.type_params]
        if self.order:
            data["order"] = list(self.order)
        if self.namespace:
            data["namespace"] = self.namespace
        if self.local_instances:
            data["local_instances"] = list(self.local_instances)
        if self.pins:  # absent when unused (keeps older canonical forms stable)
            data["pins"] = [[k, list(v)] for k, v in sorted(self.pins.items())]
        from .defs import theorem_definitions

        defs = theorem_definitions(self)
        if defs:  # absent for definition-free theorems (keeps old canonical forms stable)
            data["definitions"] = [d.canonical() for d in defs]
        return data

    # ------------------------------------------------------------------ verification
    def verify(
        self,
        project: LeanProject | str | None = None,
        *,
        use_cache: bool = True,
        timeout: float | None = None,
    ) -> VerificationResult:
        """Check the *current* proof with Lean and audit its axioms."""
        from .backend.interface import get_checker

        return get_checker("batch")([self], project=project, use_cache=use_cache,
                                    timeout=timeout)[0]

    def check(self, project: LeanProject | str | None = None, *,
              timeout: float | None = None) -> VerificationResult:
        """Fast check in the persistent Lean REPL (seconds after the first run).

        The same Lean source, error attribution and ``#print axioms`` audit as
        :meth:`verify`; the result says ``backend="repl"`` and is not archived.
        """
        from .backend.interface import get_checker

        return get_checker("repl")([self], project=project, timeout=timeout)[0]

    def pin(self, project: LeanProject | str | None = None, *, fast: bool = False,
            timeout: float | None = None) -> Any:
        """Search once: record which alternative Lean used for each automatic step.

        One Lean run in which every alternative of every step without an explicit proof
        reports itself when it succeeds. If Lean accepts the proof, the steps are
        *pinned*: from now on the theorem is rendered, checked and fingerprinted with
        those alternatives only, so later checks skip the search. ``fast=True`` uses the
        persistent REPL (:meth:`check`). Returns a :class:`~pyleanx.pins.PinReport`;
        the pinned proof is verified by :meth:`verify` as usual. Call :meth:`unpin`
        after changing the proof.
        """
        from .pins import pin

        return pin([self], project, fast=fast, timeout=timeout)[0]

    def unpin(self) -> None:
        """Forget the pins: every step searches among all its alternatives again."""
        self.pins = {}

    def sanity_check(self, samples: int = 300, seed: int = 0) -> Any:
        """Try the statement and each step on random numbers (no Lean; proves nothing).

        Reports a step that is false on a sample meeting every hypothesis, so a wrong step
        is found in a second instead of after a Lean run. See :mod:`pyleanx.numeric`.
        """
        from .numeric import sanity_check

        return sanity_check(self, samples=samples, seed=seed)

    def derivation(self) -> Any:
        """The proof's steps and what each cites (see :mod:`pyleanx.derivation`)."""
        from .derivation import derivation

        return derivation(self)

    def prose(self, result: VerificationResult | None = None) -> Any:
        """The proof as readable steps (see :func:`pyleanx.prose`)."""
        from .prose import prose

        return prose(self, result)

    def __repr__(self) -> str:
        state = "proved-script" if self.proof is not None else "no proof"
        return f"<pl.Theorem {self.name} ({state})>"

    def same_statement_as(self, declaration: Any, *, imports: Iterable[str] = (),
                          project: LeanProject | str | None = None,
                          timeout: float | None = None) -> Any:
        """Ask Lean whether this statement is definitionally ``declaration``'s statement.

        ``declaration`` is a name (``"OAI.RVM.global_classical_solution"``) or a binding
        from ``pyleanx.lib``. Returns a :class:`~pyleanx.faithful.SameStatement` (truthy
        when Lean proved the two propositions equal by ``rfl``).
        """
        from .faithful import same_statement

        return same_statement(self, declaration, imports=imports, project=project,
                              timeout=timeout)

    def auto_prove(self, *hints: Any, project: LeanProject | str | None = None,
                   timeout: float | None = None, library_search: bool = True) -> Any:
        """Find a closing tactic automatically and attach it as an explicit proof.

        Tries ``pl.auto``'s strategies (with ``hints``) as separate candidates in one batch
        Lean run, attaches the first that Lean verifies, and returns the
        :class:`~pyleanx.agent.ProofAttempt`. The attached proof is a concrete tactic, so
        later ``verify()`` calls are reproducible.
        """
        from . import proofs as P
        from .agent.search import try_proofs

        terms = P._terms(hints)
        cands: list[Tactic] = [P.Rfl(), P.Ring(), P.NormNum(lemmas=terms),
                               P.Simp(lemmas=terms), P.Linarith(lemmas=terms), P.Positivity(),
                               P.Nlinarith(lemmas=terms),
                               P.Auto(hints=terms, library_search=library_search)]
        return try_proofs(self, cands, project, timeout=timeout)  # attaches the winner

    def session(self, project: LeanProject | str | None = None, **kwargs: Any) -> Any:
        """Interactive proof session (goals, apply, undo) on a persistent Lean REPL.

        Needs ``pip install 'pyleanx[interactive]'``. Sessions never verify by
        themselves; ``session.verify()`` runs the batch check and axiom audit.
        """
        from .session import ProofSession

        return ProofSession(self, project, **kwargs)

    def to_latex(self) -> str:
        """Typeset statement (display only): binders, hypotheses ⟹ conclusion."""
        from .render.latex import theorem_to_latex

        return theorem_to_latex(self)

    def _repr_markdown_(self) -> str:  # Jupyter: typeset statement + collapsible Lean
        from .render.latex import theorem_markdown

        return theorem_markdown(self, self.to_lean(audit=False))


def theorem(
    fn: Callable[..., Expr] | None = None,
    *,
    proof: Tactic | None = None,
    name: str | None = None,
    assumptions: Callable[..., Any] | None = None,
    imports: Iterable[str] = (),
) -> Any:
    """Declare a theorem from a function; parameters + sort annotations are the variables.

        @pl.theorem(proof=pl.ring())
        def square_identity(x: pl.Real, y: pl.Real):
            return (x + y)**2 == x**2 + 2*x*y + y**2

    The function is called once, with fresh symbols, to build the statement (ordinary
    Python execution, not source parsing). ``assumptions`` may be a function of the same
    variables returning a list/dict of propositions. Returns a :class:`Theorem`.
    """

    def build(f: Callable[..., Expr]) -> Theorem:
        try:
            hints = resolve_annotations(f)
        except Exception as exc:  # noqa: BLE001 - unresolved annotation names
            raise SortError(f"@theorem {f.__name__}: cannot evaluate annotations: {exc}") from exc
        origin = Origin(f.__code__.co_filename, f.__code__.co_firstlineno)
        variables = []
        for pname, param in inspect.signature(f).parameters.items():
            if param.kind not in (param.POSITIONAL_ONLY, param.POSITIONAL_OR_KEYWORD):
                raise SortError(f"@theorem {f.__name__}: *args/**kwargs are not supported")
            sort = hints.get(pname)
            if not isinstance(sort, SortT):
                raise SortError(
                    f"@theorem {f.__name__}: parameter {pname!r} needs a sort annotation "
                    "such as `x: pl.Real`"
                )
            variables.append(make_var(pname, sort, origin))
        conclusion = f(*variables)
        hyps = assumptions(*variables) if assumptions is not None else None
        thm = Theorem(name or f.__name__, variables, hyps, conclusion, imports=imports,
                      proof=proof)
        thm.origin = origin
        thm.__doc__ = f.__doc__
        return thm

    return build(fn) if fn is not None else build


def _is_type_param_name(name: str, thm: Any) -> bool:
    """Is ``name`` a type parameter that a variable's sort of ``thm`` mentions?"""
    from .types import type_params

    return any(t.lean == name for t in type_params([v.sort for v in thm.variables]))


def _validate_open(o: str) -> str:
    """``"A.B"``, ``"scoped A.B"``, or ``"A.B (x y)"`` (only ``x`` and ``y`` of ``A.B``)."""
    if isinstance(o, str) and o.startswith("scoped "):
        return "scoped " + validate_namespace(o[len("scoped "):].strip(),
                                                   "opened namespace")
    if isinstance(o, str) and o.endswith(")") and " (" in o:
        ns, _, ids = o[:-1].partition(" (")
        names = [validate_qualified_name(n, "opened name") for n in ids.split()]
        if not names:
            raise ValueError(f"open {o!r}: list the names to open")
        return f"{validate_namespace(ns.strip(), 'opened namespace')} ({' '.join(names)})"
    return validate_namespace(o, "opened namespace")


def open_lines(opens: Iterable[str]) -> list[str]:
    """``open A B in`` / ``open scoped C in`` lines for a theorem's ``opens``."""
    only = [o for o in opens if o.endswith(")")]
    plain = [o for o in opens if not o.startswith("scoped ") and o not in only]
    scoped = [o[len("scoped "):] for o in opens if o.startswith("scoped ")]
    return ([f"open {' '.join(plain)} in"] if plain else []) + (
        [f"open scoped {' '.join(scoped)} in"] if scoped else []) + [
        f"open {o} in" for o in only]
