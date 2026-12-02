"""Every n > 1 has a prime factor, with a home-made definition of "prime".

The definition and the proof follow a Lean original line by line:

    def IsPrime (n : Nat) := 1 < n ∧ ∀ k, 1 < k → k < n → ¬ k ∣ n

    theorem exists_prime_factor : ∀ n, 1 < n → ∃ k, IsPrime k ∧ k ∣ n := by
      intro n h1
      by_cases hprime : IsPrime n
      · grind [Nat.dvd_refl]
      · obtain ⟨k, _⟩ : ∃ k, 1 < k ∧ k < n ∧ k ∣ n := by simp_all [IsPrime]
        obtain ⟨p, _, _⟩ := exists_prime_factor k (by grind)
        grind [Nat.dvd_trans]

The theorem cites itself for the smaller number k: Lean accepts that because k < n.

Run:  python examples/prime_factor.py
"""

import pyleanx as pl
from pyleanx import numbers as nt

n, k = pl.symbols("n k", pl.Nat)


@pl.define(returns=pl.Prop)
def IsPrime(n: pl.Nat):  # noqa: N802 - the name of the Lean original
    """n > 1, and no k strictly between 1 and n divides n."""
    return pl.And(1 < n, pl.Forall(k, pl.Implies(1 < k, k < n, pl.Not(nt.divides(k, n)))))


exists_prime_factor = pl.Theorem(
    "exists_prime_factor", [],
    conclusion=pl.Forall(n, pl.Implies(
        1 < n, pl.Exists(k, pl.And(IsPrime(k), nt.divides(k, n))))),
    proof=pl.proof(
        pl.intro("n", "h1"),
        # Either n is prime ...
        pl.by_cases("hprime", IsPrime(n)),
        pl.branches(
            pl.grind("Nat.dvd_refl"),
            # ... or it has a divisor k with 1 < k < n, and k has a prime factor
            pl.proof(
                pl.claim(pl.Exists(k, pl.And(1 < k, k < n, nt.divides(k, n))), name="hk",
                         proof=pl.simp_all("IsPrime")),
                pl.obtain("k _", "hk"),
                pl.obtain("p _ _", pl.lean_term("exists_prime_factor k (by grind)")),
                pl.grind("Nat.dvd_trans")))))


if __name__ == "__main__":
    print(exists_prime_factor.to_lean())
    result = exists_prime_factor.verify()
    print(f"verified={result.verified}; axioms: {result.axioms}")
    raise SystemExit(0 if result.verified else 1)
