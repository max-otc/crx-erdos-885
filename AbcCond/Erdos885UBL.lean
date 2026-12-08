module

public import AbcCond.Erdos885
public import AbcCond.FourSquaresUBL

@[expose] public section

/-!
# Erdős Problem 885 from the uniform Bombieri–Lang statement

`erdos_885_of_uniformBombieriLang` proves the negation of the formal-conjectures statement
`Erdos885.erdos_885` (copied verbatim as `AbcCond.Erdos885.FCStatement`) from
`UniformBombieriLang.Statement`, stated by L. Alpöge.

`uniformSquares4_of_uniformBombieriLang` gives `UniformSquares4` with `B = ack 23 6`: the map
`x ↦ 4 x` sends the rationals `x` with every `d_j ^ 2 + 4 x` a square to rationals `x'` with every
`x' + d_j ^ 2` a square, and `FourSquaresUBL.card_le_of_uniformBombieriLang` bounds those.
-/

namespace AbcCond.Erdos885UBL

open AbcCond.Erdos885

/-- `UniformSquares4` from the uniform Bombieri–Lang statement, with `B = ack 23 6`. -/
theorem uniformSquares4_of_uniformBombieriLang (h : UniformBombieriLang.Statement) :
    UniformSquares4 := by
  refine ⟨ack 23 6, fun d hd X hX => ?_⟩
  let s : Fin 4 → ℚ := fun j => (d j : ℚ) ^ 2
  have hs : Function.Injective s := by
    intro i j hij
    apply hd
    have h2 : (d i : ℚ) ^ 2 = (d j : ℚ) ^ 2 := hij
    have h3 := (sq_eq_sq₀ (by positivity) (by positivity)).1 h2
    exact_mod_cast h3
  have hcard := FourSquaresUBL.card_le_of_uniformBombieriLang h s hs
    (X.image fun x => 4 * x) (by
      intro y hy j
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have h1 := hX x hx j
      rwa [add_comm] at h1)
  rwa [Finset.card_image_of_injective _ (mul_right_injective₀ (by norm_num : (4 : ℚ) ≠ 0))]
    at hcard

/-- Erdős Problem 885 has a negative answer under the uniform Bombieri–Lang statement. -/
theorem erdos_885_of_uniformBombieriLang (h : UniformBombieriLang.Statement) : ¬ FCStatement :=
  not_erdos_885_of_uniform (uniformSquares4_of_uniformBombieriLang h)

/-- The same from `UniformBombieriLang.statement`; its proof is not released (`sorryAx`). -/
theorem erdos_885 : ¬ FCStatement :=
  erdos_885_of_uniformBombieriLang UniformBombieriLang.statement

end AbcCond.Erdos885UBL
