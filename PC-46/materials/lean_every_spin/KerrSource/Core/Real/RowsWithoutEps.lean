import KerrSource.Core.Setup.Rows

/-! # The rows 0 to 5 on `S` do not contain `ε'` -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

theorem vec7 {α : Type*} (a0 a1 a2 a3 a4 a5 b c : α) (i : Fin 7) (hi : i.1 < 6) :
    (![a0, a1, a2, a3, a4, a5, b] : Fin 7 → α) i = (![a0, a1, a2, a3, a4, a5, c] : Fin 7 → α) i := by
  have key : ∀ d : α, ∀ j : Fin 7, (![a0, a1, a2, a3, a4, a5, d] : Fin 7 → α) j =
      if j.1 = 0 then a0 else if j.1 = 1 then a1 else if j.1 = 2 then a2 else if j.1 = 3 then a3 else if j.1 = 4 then a4 else if j.1 = 5 then a5 else d := by
    intro d j
    fin_cases j <;> simp
  rw [key b i, key c i]
  have : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by omega
  rcases this with h | h | h | h | h | h <;> simp [h]

theorem rows_ep {B : Type*} [CommRing B] [Algebra ℝ B] (K : ℕ) (x : BA B) (a b : B) (i : Fin 7) (hi : i.1 < 6) :
    x.rows K a i = x.rows K b i := by
  delta BA.rows
  exact vec7 _ _ _ _ _ _ _ _ i hi

end ExA

end KerrPerfectFluid
