module

public import Mathlib
public import Alpoge.UniformBombieriLang

/-!
# Erdős Problem 885 (negative answer) from L. Alpöge's uniform Bombieri–Lang statement

L. Alpöge released Lean statements of results he announced, without their proofs, on 7 December 2026
(https://alpo.ge/statements_only.tar.gz). Each theorem in this file proves an implication from one of
those statements, `UniformBombieriLang.Statement`, to statements of formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`). No theorem proves
`UniformBombieriLang.Statement`: it is a hypothesis of each theorem.

`UniformBombieriLang.Statement` is a uniform form of the Bombieri–Lang conjecture in three parts
(`Uniform`, `Lang`, `Count`). The proofs use only `Count`: let `k` be algebraically closed of
characteristic zero, `N ≤ σ`, `t ⊆ k` algebraically independent over `ℚ`, `K ⊆ k` a field of degree
at most `σ` over `ℚ(t)`, and `X ⊆ k^N` the zero set of polynomials of total degree at most `σ`. If
every point of `X`, over every extension field of `k`, generates a field of general type over `k`
(`BirationalTypes.GeneralType`), then `X` has at most `ack 23 (σ + 1)` points with all coordinates
in `K` (`ack` is the Ackermann function).

`UniformBombieriLang.Statement` is imported, with the definitions it uses, from `Alpoge/UniformBombieriLang.lean`: his file
`UniformBombieriLang.lean` (SHA-256 `67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4`) with the module header. The file is not part of this
repository; `fetch-alpoge.sh` downloads it and checks the hash. The definitions and statements copied
from formal-conjectures (`FormalConjectures/ErdosProblems/885.lean`) are verbatim; each theorem is named after its formal-conjectures
statement, with the suffix `_of_statement`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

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

The conclusion is the negation of formal-conjectures `Erdos885.erdos_885`, whose statement is copied verbatim; the hypothesis is
`UniformBombieriLang.Statement`. -/
theorem not_erdos_885_of_statement (h : UniformBombieriLang.Statement) :
    ¬ ∀ k ≥ 1,
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = k ∧
      (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k :=
  sorry

end Erdos885
