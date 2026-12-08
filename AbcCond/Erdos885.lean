module

public import Mathlib

@[expose] public section

/-!
# Erdős Problem 885 fails under a uniform bound for four square conditions

`not_erdos_885_of_uniform` proves that `UniformSquares4` implies the negation of the
formal-conjectures statement `Erdos885.erdos_885` (copied verbatim as `FCStatement`).

`UniformSquares4`: there is one `B` such that, for every four distinct naturals `d₀, …, d₃`,
at most `B` rationals `x` make every `d_j ^ 2 + 4 * x` a rational square. It is the special
case of Caporaso–Harris–Mazur uniformity for the genus-5 curves `y_j ^ 2 = d_j ^ 2 + 4 * x`.
`uniformSquares4_iff` gives the equivalent `Set.ncard` form.

The proof: `d ∈ D(N)` with `N = a * b` gives `d ^ 2 + 4 * N = (a + b) ^ 2`. If `N₁ < … < N_k`
share `k ≥ B + 4` common elements, four distinct common elements give `k > B` rationals `x`.

The step Lang's conjecture ⇒ Caporaso–Harris–Mazur ⇒ `UniformSquares4` is mathematics in the
paper (`erdos-885-uniform-mordell.tex`), not Lean. `UniformMordellCount.Statement` is stated
for `SmoothCurve` schemes with genus defined by Kähler differentials; building the genus-5
curve and its genus in that language has no short Lean path.
-/

namespace AbcCond.Erdos885

open Nat Set Finset in
/-- `Erdos885.factorDifferenceSet`, copied verbatim from formal-conjectures. -/
def FCFactorDifferenceSet (n : ℕ) : Set ℕ :=
  {d | ∃ a b : ℕ, n = a * b ∧ (d : ℤ) = |(a : ℤ) - b|}

open Nat Set Finset in
/-- The formal-conjectures statement `Erdos885.erdos_885`, copied verbatim. -/
def FCStatement : Prop :=
  ∀ k ≥ 1,
    ∃ Ns : Finset ℕ,
      (∀ n ∈ Ns, 1 ≤ n) ∧
      Ns.card = k ∧
      (⋂ n ∈ Ns, FCFactorDifferenceSet n).ncard ≥ k

/-- Uniform bound: every finite set of rationals `x` with `d_j ^ 2 + 4 * x` a square for four
distinct naturals `d_j` has at most `B` elements. -/
def UniformSquares4 : Prop :=
  ∃ B : ℕ, ∀ d : Fin 4 → ℕ, Function.Injective d →
    ∀ X : Finset ℚ, (∀ x ∈ X, ∀ j, IsSquare ((d j : ℚ) ^ 2 + 4 * x)) → X.card ≤ B

/-- `UniformSquares4` in `Set.ncard` form: the solution set is finite with at most `B`
elements. -/
theorem uniformSquares4_iff : UniformSquares4 ↔
    ∃ B : ℕ, ∀ d : Fin 4 → ℕ, Function.Injective d →
      {x : ℚ | ∀ j, IsSquare ((d j : ℚ) ^ 2 + 4 * x)}.ncard ≤ B ∧
      {x : ℚ | ∀ j, IsSquare ((d j : ℚ) ^ 2 + 4 * x)}.Finite := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, fun d hd => ?_⟩
    set S := {x : ℚ | ∀ j, IsSquare ((d j : ℚ) ^ 2 + 4 * x)}
    have hfin : S.Finite := by
      by_contra hinf
      obtain ⟨X, hXS, hXcard⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
      have := hB d hd X (fun x hx => hXS hx)
      omega
    refine ⟨?_, hfin⟩
    have h := hB d hd hfin.toFinset (fun x hx => (hfin.mem_toFinset).1 hx)
    rwa [← Set.ncard_eq_toFinset_card S hfin] at h
  · rintro ⟨B, hB⟩
    refine ⟨B, fun d hd X hX => ?_⟩
    obtain ⟨hcard, hfin⟩ := hB d hd
    calc X.card = (X : Set ℚ).ncard := (Set.ncard_coe_finset X).symm
      _ ≤ _ := Set.ncard_le_ncard (fun x hx => hX x hx) hfin
      _ ≤ B := hcard

/-- `d ∈ D(n)` gives `d ^ 2 + 4 * n = (a + b) ^ 2` for the factorisation `n = a * b`. -/
lemma isSquare_of_mem {n d : ℕ} (h : d ∈ FCFactorDifferenceSet n) :
    IsSquare ((d : ℚ) ^ 2 + 4 * (n : ℚ)) := by
  obtain ⟨a, b, rfl, hd⟩ := h
  refine ⟨(a : ℚ) + b, ?_⟩
  have h2 : ((d : ℤ)) ^ 2 = ((a : ℤ) - b) ^ 2 := by rw [hd, sq_abs]
  have h3 := congrArg (Int.cast : ℤ → ℚ) h2
  push_cast at h3
  push_cast
  rw [h3]
  ring

/-- `UniformSquares4` implies the negation of Erdős Problem 885. -/
theorem not_erdos_885_of_uniform (h : UniformSquares4) : ¬ FCStatement := by
  classical
  intro hFC
  obtain ⟨B, hB⟩ := h
  obtain ⟨Ns, -, hcard, hS⟩ := hFC (B + 4) (by omega)
  set S := ⋂ n ∈ Ns, FCFactorDifferenceSet n with hSdef
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  have h4 : 4 ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card S hfin]
    omega
  -- four distinct common elements
  let e := hfin.toFinset.orderEmbOfFin rfl
  let d : Fin 4 → ℕ := fun j => e (Fin.castLE h4 j)
  have hd : Function.Injective d :=
    e.injective.comp (Fin.castLE_injective h4)
  have hdS : ∀ j, d j ∈ S := fun j =>
    (hfin.mem_toFinset).1 (Finset.orderEmbOfFin_mem _ _ _)
  -- the `N ∈ Ns`, read as rationals
  let X : Finset ℚ := Ns.image (fun n : ℕ => (n : ℚ))
  have hXcard : X.card = B + 4 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, hcard]
  have hX : ∀ x ∈ X, ∀ j, IsSquare ((d j : ℚ) ^ 2 + 4 * x) := by
    intro x hx j
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    exact isSquare_of_mem (Set.mem_iInter₂.1 (hdS j) n hn)
  have := hB d hd X hX
  omega

end AbcCond.Erdos885
