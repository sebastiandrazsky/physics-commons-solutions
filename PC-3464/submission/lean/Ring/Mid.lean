import Ring.Red
/-! From potentials to the divergence identity `Σ ∂_i (W_i g ∂_i K) = …` and to the Maxwell equation. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ring5
namespace Sm
open Matrix
variable {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
theorem dkc (f : Sm Ω) : dk hΩ 1 (dk hΩ 0 f) = dk hΩ 0 (dk hΩ 1 f) := der_comm hΩ (0, 1) (1, 0) f
theorem dk_two (i) : dk hΩ i 2 = 0 := (dk hΩ i).map_natCast 2
variable (A B : Fin 3 → Sm Ω) (K g : Mt Ω) (W : Fin 2 → Sm Ω)
/-- `(A × ∂_j A)_n` -/
noncomputable def cr (j : Fin 2) (n : Fin 3) : Sm Ω := A (n + 1) * dk hΩ j (A (n + 2)) - A (n + 2) * dk hΩ j (A (n + 1))
noncomputable def Jc (i : Fin 2) (n : Fin 3) : Sm Ω := ∑ k, K n k * dk hΩ i (A k)
noncomputable def Qf (j : Fin 2) (m n : Fin 3) : Sm Ω := -(2 * A m * dk hΩ j (B n)) + B n * dk hΩ j (A m) + A m * cr hΩ A j n
/-- `det (A, ∂_u A, ∂_v A)` -/
noncomputable def Dt : Sm Ω := A 0 * (dk hΩ 0 (A 1) * dk hΩ 1 (A 2) - dk hΩ 0 (A 2) * dk hΩ 1 (A 1))
  + A 1 * (dk hΩ 0 (A 2) * dk hΩ 1 (A 0) - dk hΩ 0 (A 0) * dk hΩ 1 (A 2)) + A 2 * (dk hΩ 0 (A 0) * dk hΩ 1 (A 1) - dk hΩ 0 (A 1) * dk hΩ 1 (A 0))
/-- Relation between the dual potentials `B` and `A`. -/
structure MB : Prop where
  v : ∀ n, dk hΩ 1 (B n) = -(W 0 * Jc hΩ A K 0 n) + cr hΩ A 1 n
  u : ∀ n, dk hΩ 0 (B n) = W 1 * Jc hΩ A K 1 n + cr hΩ A 0 n
variable {A B K g W}
theorem tel (h : MB hΩ A B K W) (m n : Fin 3) : dk hΩ 0 (Qf hΩ A B 1 m n) - dk hΩ 1 (Qf hΩ A B 0 m n) =
    3 * (W 0 * dk hΩ 0 (A m) * Jc hΩ A K 0 n + W 1 * dk hΩ 1 (A m) * Jc hΩ A K 1 n) + if m = n then 2 * Dt hΩ A else 0 := by
  have e : dk hΩ 0 (Qf hΩ A B 1 m n) - dk hΩ 1 (Qf hΩ A B 0 m n) =
      -(3 * (dk hΩ 0 (A m) * dk hΩ 1 (B n) - dk hΩ 1 (A m) * dk hΩ 0 (B n))) + dk hΩ 0 (A m) * cr hΩ A 1 n - dk hΩ 1 (A m) * cr hΩ A 0 n
      + 2 * A m * (dk hΩ 0 (A (n + 1)) * dk hΩ 1 (A (n + 2)) - dk hΩ 0 (A (n + 2)) * dk hΩ 1 (A (n + 1))) := by
    simp only [Qf, cr, map_add, map_neg, map_sub, Derivation.leibniz, smul_eq_mul, dk_two, dkc]; ring
  rw [e, h.v, h.u]
  have key : (if m = n then 2 * Dt hΩ A else 0) = -2 * (dk hΩ 0 (A m) * cr hΩ A 1 n - dk hΩ 1 (A m) * cr hΩ A 0 n)
      + 2 * A m * (dk hΩ 0 (A (n + 1)) * dk hΩ 1 (A (n + 2)) - dk hΩ 0 (A (n + 2)) * dk hΩ 1 (A (n + 1))) := by
    have f1 : ((0 : Fin 3) + 1) = 1 := by decide
    have f2 : ((0 : Fin 3) + 2) = 2 := by decide
    have f3 : ((1 : Fin 3) + 1) = 2 := by decide
    have f4 : ((1 : Fin 3) + 2) = 0 := by decide
    have f5 : ((2 : Fin 3) + 1) = 0 := by decide
    have f6 : ((2 : Fin 3) + 2) = 1 := by decide
    have hc : ∀ j, cr hΩ A j 0 = A 1 * dk hΩ j (A 2) - A 2 * dk hΩ j (A 1) ∧ cr hΩ A j 1 = A 2 * dk hΩ j (A 0) - A 0 * dk hΩ j (A 2)
        ∧ cr hΩ A j 2 = A 0 * dk hΩ j (A 1) - A 1 * dk hΩ j (A 0) := fun j => by
      simp only [cr, f1, f2, f3, f4, f5, f6, and_self]
    have g : (∀ m, (if m = (0 : Fin 3) then 2 * Dt hΩ A else 0) = -2 * (dk hΩ 0 (A m) * cr hΩ A 1 0 - dk hΩ 1 (A m) * cr hΩ A 0 0)
      + 2 * A m * (dk hΩ 0 (A 1) * dk hΩ 1 (A 2) - dk hΩ 0 (A 2) * dk hΩ 1 (A 1))) ∧
      (∀ m, (if m = (1 : Fin 3) then 2 * Dt hΩ A else 0) = -2 * (dk hΩ 0 (A m) * cr hΩ A 1 1 - dk hΩ 1 (A m) * cr hΩ A 0 1)
      + 2 * A m * (dk hΩ 0 (A 2) * dk hΩ 1 (A 0) - dk hΩ 0 (A 0) * dk hΩ 1 (A 2))) ∧
      (∀ m, (if m = (2 : Fin 3) then 2 * Dt hΩ A else 0) = -2 * (dk hΩ 0 (A m) * cr hΩ A 1 2 - dk hΩ 1 (A m) * cr hΩ A 0 2)
      + 2 * A m * (dk hΩ 0 (A 0) * dk hΩ 1 (A 1) - dk hΩ 0 (A 1) * dk hΩ 1 (A 0))) := by
      simp only [(hc _).1, (hc _).2.1, (hc _).2.2, Fin.forall_fin_succ, Fin.isValue, Dt]
      simp
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ring
    have q : ∀ n : Fin 3, n = 0 ∨ n = 1 ∨ n = 2 := by decide
    rcases q n with h | h | h <;> subst h
    · rw [f1, f2]; exact g.1 m
    · rw [f3, f4]; exact g.2.1 m
    · rw [f5, f6]; exact g.2.2 m
  rw [key]; ring
/-- Potentials for `g ∂K`: `Y` for the entry `(m,n)`. -/
structure PY (Y : Sm Ω) (m n : Fin 3) : Prop where
  v : dk hΩ 1 Y = -XX hΩ g K W 0 m n + Qf hΩ A B 1 m n
  u : dk hΩ 0 Y = XX hΩ g K W 1 m n + Qf hΩ A B 0 m n
structure PZ (Y : Sm Ω) (m n : Fin 3) : Prop where
  v : dk hΩ 1 Y = -XX hΩ g K W 0 m m + Qf hΩ A B 1 m m - (-XX hΩ g K W 0 n n + Qf hΩ A B 1 n n)
  u : dk hΩ 0 Y = XX hΩ g K W 1 m m + Qf hΩ A B 0 m m - (XX hΩ g K W 1 n n + Qf hΩ A B 0 n n)
variable (A K g W) in
/-- `Σ ∂_i (W_i g ∂_i K) - 3 Σ W_i ∂_i A ⊗ K ∂_i A` -/
noncomputable def EE (m n : Fin 3) : Sm Ω := ∑ i, dk hΩ i (XX hΩ g K W i m n) - 3 * ∑ i, W i * dk hΩ i (A m) * Jc hΩ A K i n
theorem PY.ee (h : MB hΩ A B K W) {Y m n} (hy : PY hΩ (A := A) (B := B) (K := K) (g := g) (W := W) Y m n) (hmn : m ≠ n) : EE hΩ A K g W m n = 0 := by
  have t := tel hΩ h m n
  rw [if_neg hmn] at t
  have a := congrArg (dk hΩ 0) hy.v
  have b := congrArg (dk hΩ 1) hy.u
  rw [dkc] at b
  simp only [map_add, map_neg] at a b
  simp only [EE, Fin.sum_univ_two]
  linear_combination a - b + t
theorem PZ.ee (h : MB hΩ A B K W) {Y m n} (hy : PZ hΩ (A := A) (B := B) (K := K) (g := g) (W := W) Y m n) : EE hΩ A K g W m m = EE hΩ A K g W n n := by
  have t := tel hΩ h m m
  have t' := tel hΩ h n n
  rw [if_pos rfl] at t t'
  have a := congrArg (dk hΩ 0) hy.v
  have b := congrArg (dk hΩ 1) hy.u
  rw [dkc] at b
  simp only [map_add, map_neg, map_sub] at a b
  simp only [EE, Fin.sum_univ_two]
  linear_combination a - b + t - t'
theorem three {z : Sm Ω} (h : 3 * z = 0) : z = 0 := by
  ext p
  have := congrArg (fun f : Sm Ω => f p) h
  simp only [mul_ap, zero_ap] at this
  rw [show (3 : Sm Ω) p = 3 from ofNat_ap 3 p] at this
  rw [zero_ap]; linarith
/-- The divergence identity used in `ein_ii`. -/
theorem hM_of (h : MB hΩ A B K W) {Y01 Y02 Y12 Y21 Y10 Y20 Z1 Z2 : Sm Ω}
    (y01 : PY hΩ (A := A) (B := B) (K := K) (g := g) (W := W) Y01 0 1) (y02 : PY hΩ (A := A) (B := B) (K := K) (g := g) (W := W) Y02 0 2)
    (y12 : PY hΩ (A := A) (B := B) (K := K) (g := g) (W := W) Y12 1 2) (y21 : PY hΩ (A := A) (B := B) (K := K) (g := g) (W := W) Y21 2 1)
    (y10 : PY hΩ (A := A) (B := B) (K := K) (g := g) (W := W) Y10 1 0) (y20 : PY hΩ (A := A) (B := B) (K := K) (g := g) (W := W) Y20 2 0)
    (z1 : PZ hΩ (A := A) (B := B) (K := K) (g := g) (W := W) Z1 1 2) (z2 : PZ hΩ (A := A) (B := B) (K := K) (g := g) (W := W) Z2 0 1)
    (htr : ∑ i, dk hΩ i (∑ m, XX hΩ g K W i m m) = 0) (m n : Fin 3) :
    ∑ i, dk hΩ i (XX hΩ g K W i m n) =
      3 * ∑ i, W i * dk hΩ i (A m) * ∑ k, K n k * dk hΩ i (A k) - if m = n then ∑ i, W i * Ph hΩ K A i i else 0 := by
  have o : ∀ m n, m ≠ n → EE hΩ A K g W m n = 0 := by
    intro m n hmn
    match m, n with
    | 0, 0 => exact absurd rfl hmn
    | 0, 1 => exact y01.ee hΩ h hmn
    | 0, 2 => exact y02.ee hΩ h hmn
    | 1, 0 => exact y10.ee hΩ h hmn
    | 1, 1 => exact absurd rfl hmn
    | 1, 2 => exact y12.ee hΩ h hmn
    | 2, 0 => exact y20.ee hΩ h hmn
    | 2, 1 => exact y21.ee hΩ h hmn
    | 2, 2 => exact absurd rfl hmn
  have e1 := z1.ee hΩ h
  have e2 := z2.ee hΩ h
  have tr : EE hΩ A K g W 0 0 + EE hΩ A K g W 1 1 + EE hΩ A K g W 2 2 = -(3 * ∑ i, W i * Ph hΩ K A i i) := by
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, map_add] at htr
    simp only [EE, Jc, Ph, Fin.sum_univ_three, Fin.sum_univ_two]
    linear_combination htr
  have e0 : EE hΩ A K g W 0 0 = -∑ i, W i * Ph hΩ K A i i := by
    have := three (z := EE hΩ A K g W 0 0 + ∑ i, W i * Ph hΩ K A i i) (by linear_combination tr + e1 + 2 * e2)
    linear_combination this
  have f : ∀ m n, EE hΩ A K g W m n = -if m = n then ∑ i, W i * Ph hΩ K A i i else 0 := by
    intro m n
    by_cases hmn : m = n
    · subst hmn; rw [if_pos rfl]
      match m with
      | 0 => exact e0
      | 1 => rw [← e2, e0]
      | 2 => rw [← e1, ← e2, e0]
    · rw [if_neg hmn, o m n hmn, neg_zero]
  have := f m n
  rw [EE] at this
  simp only [Jc] at this
  linear_combination this
/-- Maxwell equation, Killing components. -/
theorem max_i (h : MB hΩ A B K W) (n : Fin 3) : dk hΩ 0 (W 0 * Jc hΩ A K 0 n) + dk hΩ 1 (W 1 * Jc hΩ A K 1 n) =
    2 * (dk hΩ 0 (A (n + 1)) * dk hΩ 1 (A (n + 2)) - dk hΩ 0 (A (n + 2)) * dk hΩ 1 (A (n + 1))) := by
  have a := congrArg (dk hΩ 0) (h.v n)
  have b := congrArg (dk hΩ 1) (h.u n)
  rw [dkc] at b
  simp only [cr, map_add, map_neg, map_sub, Derivation.leibniz, smul_eq_mul, dkc] at a b
  simp only [Derivation.leibniz, smul_eq_mul]
  linear_combination a - b
end Sm
end Ring5
