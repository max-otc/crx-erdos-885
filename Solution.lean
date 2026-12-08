module

public import AbcCond

/-!
# Proofs of the theorems of `Challenge.lean`

Each theorem is proved from the development in `AbcCond`.
-/

@[expose] public section

open Nat Set Finset

namespace Erdos885

/--
For integer $n \geq 1$ we define the factor difference set of $n$ by
$D(n) = \{|a-b| : n=ab\}$.
-/
def factorDifferenceSet (n : ℕ) : Set ℕ :=
  {d | ∃ a b : ℕ, n = a * b ∧ (d : ℤ) = |(a : ℤ) - b|}

/-- Erdős Problem 885 has a negative answer: it is not true that for every $k \geq 1$ there are
$k$ distinct positive integers $N_1, \ldots, N_k$ whose factor difference sets have at least $k$ common
elements.

The conclusion is the negation of formal-conjectures `Erdos885.erdos_885`, whose statement is copied verbatim; the hypothesis is described in the module documentation. -/
theorem not_erdos_885_of_uniformSquares4
    (hu : ∃ B : ℕ, ∀ d : Fin 4 → ℕ, Function.Injective d →
      ∀ X : Finset ℚ, (∀ x ∈ X, ∀ j, IsSquare ((d j : ℚ) ^ 2 + 4 * x)) → X.card ≤ B) :
    ¬ ∀ k ≥ 1,
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k :=
  AbcCond.Erdos885.not_erdos_885_of_uniform hu

end Erdos885
