module

public import Mathlib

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

The text from the first `set_option` to `end UniformBombieriLang` is copied byte for byte from his file
`UniformBombieriLang.lean`
(SHA-256 `67d4daeeba9253703487c9841615dcdecb04a47f4baf911fb9728593e371ede4`), with two changes: this module header replaces `import Mathlib`, and his closing
declaration `theorem statement : Statement := sorry` is omitted. The definitions and statements copied
from formal-conjectures (`FormalConjectures/ErdosProblems/885.lean`) are verbatim; each theorem is named after its formal-conjectures
statement, with the suffix `_of_statement`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformBombieriLang

noncomputable section

namespace DynamicalSetting

open MvPolynomial Filter Topology

section basics

variable {k : Type} [Field k] {ι : Type}

def Closed (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}

def Irred (U Z : Set (ι → k)) : Prop :=
  Closed U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0

end basics

end DynamicalSetting

end

noncomputable section

namespace BirationalTypes

open MvPolynomial DynamicalSetting

section forms

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def Regular {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def GeneralType : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z i)

end forms

end BirationalTypes

end

noncomputable section

namespace UniformBounds.GeneralPosition

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes

section

variable {k : Type} [Field k] {N : ℕ}

def CutOutInWeight (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}

def Dominates (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GeneralType k W

def points (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ K}

end

end UniformBounds.GeneralPosition

end

namespace UniformPoints.PointBounds

open MvPolynomial IntermediateField DynamicalSetting BirationalTypes UniformBounds.GeneralPosition Set

def Uniformly (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), CutOutInWeight σ X → p (ack 23 (σ + 1)) (K : Set k) X

def Uniform : Prop := Uniformly fun B K X => (∃ e, Dominates e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ points K X, eval x P = 0

def Lang : Prop := Uniformly fun B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ points K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight B Z ∧ ∀ e, ¬ Dominates e Z

def Count : Prop := Uniformly fun {k _ N} B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → GeneralType k (adjoin k (range ξ))) → (points K X).encard ≤ B

end UniformPoints.PointBounds

def Statement : Prop :=
  UniformPoints.PointBounds.Uniform ∧ UniformPoints.PointBounds.Lang ∧ UniformPoints.PointBounds.Count

end UniformBombieriLang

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
