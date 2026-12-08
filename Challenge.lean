module

public import Mathlib

/-!
# Erdős Problem 885 (negative answer) from a uniform bound for points on curves of genus 5

Each theorem in this file proves a statement of formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`) from a hypothesis.

The hypothesis is a uniform bound: there is `B` such that for all distinct natural numbers
`d₁, …, d₄`, at most `B` rational numbers `x` make every `dⱼ ^ 2 + 4x` a square. These `x` are rational
points of the curve `yⱼ ^ 2 = dⱼ ^ 2 + 4x` (`j = 1, …, 4`) of genus 5, so the bound follows from the
Bombieri–Lang conjecture by Caporaso, Harris and Mazur (J. Amer. Math. Soc. 10 (1997)); Alon, Angel,
Benjamini and Lubetzky (Israel J. Math. 188 (2012)) use the same consequence. It is open.

The definitions `Erdos885.factorDifferenceSet` and the formal-conjectures statements are copied verbatim from
formal-conjectures (Apache-2.0), files `FormalConjectures/ErdosProblems/885.lean`, with the same names. The hypothesis is written out in
each theorem.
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
  sorry

end Erdos885
