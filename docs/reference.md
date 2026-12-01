# Python reference

Generated from the docstrings. For a guided overview with examples, see the
[API guide](api.md).

## Core

::: pyleanx.theorem
    options:
      members: [Theorem, Hypothesis, theorem]

::: pyleanx.binders
    options:
      members: [symbol, symbols, prop_symbol, free_vars]

::: pyleanx.expr
    options:
      members: [Expr, Var, Func, Eq, Ne, Le, Lt, Ge, Gt, Not, And, Or, Implies, Iff, Forall,
                Exists, cast, nat, integer, real, rat, sqrt, exp, log]

::: pyleanx.types
    options:
      members: [Sort, register_sort]

## Proofs

::: pyleanx.proofs
    options:
      members: [ring, omega, positivity, rfl, decide, constructor, assumption, linarith,
                nlinarith, norm_num, simp, intro, exact, apply, rw, rev, use, steps,
                branches, raw_tactic, ref, hyp, Name]

## The core: statements, derivations, justification, packs

See [The core](core.md) for how these fit together.

::: pyleanx.ops
    options:
      members: [free_vars, substitute, exchange, same, subterms, sorts, symbols, vocabulary]

::: pyleanx.derivation
    options:
      members: [derivation, Derivation, Node]

::: pyleanx.justify
    options:
      members: [Step, Rule, Pack, add_rule, register_pack, alternatives, rules, packs_using,
                active_packs, Goal, Certifier, register_certifier, unregister_certifier,
                certifiers, certificates, register_nonneg]

::: pyleanx.certifiers
    options:
      members: [enable, disable, facts]

::: pyleanx.pack
    options:
      members: [domain_pack, DomainPack]

::: pyleanx.packs
    options:
      members: [load_plugins, BUILTIN]

## Verification

::: pyleanx.backend.interface
    options:
      members: [VerificationResult, Status, Diagnostic]

::: pyleanx.backend.subprocess_backend
    options:
      members: [verify_all]

::: pyleanx.backend.repl_check
    options:
      members: [check_all]

::: pyleanx.numeric
    options:
      members: [sanity_check, SanityReport, Finding, Construction, register_function,
                register_apply, register_sampler, register_bigop, register_construction]

::: pyleanx.diagnose
    options:
      members: [explain_failure, suggest_facts]

::: pyleanx.fact_search
    options:
      members: [fact, search_facts, register_domain, domains]

::: pyleanx.backend.audit
    options:
      members: [AxiomPolicy]

::: pyleanx.project
    options:
      members: [LeanProject, find_project]

## Interactive sessions

::: pyleanx.session
    options:
      members: [ProofSession, StepResult, Goals]

## Mathlib

::: pyleanx.algebra

::: pyleanx.analysis

::: pyleanx.geometry

::: pyleanx.infoview
    options:
      members: [infoview, DeclView, DeclViews, Binder]

::: pyleanx.bank
    options:
      members: [TheoremBank, BankEntry, Formalization, BankError, VersionMismatchError,
                CrossSystemError]

## Reading Lean

::: pyleanx.reading.session
    options:
      members: [read_lean]

::: pyleanx.reading.source
    options:
      members: [SourceIndex, Declaration]

::: pyleanx.reading.blueprint
    options:
      members: [Blueprint]

::: pyleanx.reading.structure
    options:
      members: [restructure, Restructured, verify_rewrites]

::: pyleanx.reading.restate
    options:
      members: [restate, Restatement]

::: pyleanx.reading.comparator
    options:
      members: [read_challenges, compare_statements]

## Agents

::: pyleanx.agent
