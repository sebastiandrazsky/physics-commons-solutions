import Ring.Block
/-! The `(m,n)` components of the Einstein equation follow from a divergence identity for `g ∂K`. -/
set_option linter.unusedSimpArgs false
namespace Ring5
namespace Sm
open Matrix
variable {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
abbrev Mt (Ω : Set (ℝ × ℝ)) := Matrix (Fin 3) (Fin 3) (Sm Ω)
/-- Entrywise derivative. -/
noncomputable def dM (i : Fin 2) (A : Mt Ω) : Mt Ω := A.map (dk hΩ i)
theorem dM_ap (i) (A : Mt Ω) (m n) : dM hΩ i A m n = dk hΩ i (A m n) := rfl
theorem dM_mul (i) (A B : Mt Ω) : dM hΩ i (A * B) = dM hΩ i A * B + A * dM hΩ i B := by
  ext1 m n
  simp only [dM_ap, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_three, map_add, Derivation.leibniz, smul_eq_mul]; ring
theorem dM_one (i) : dM hΩ i (1 : Mt Ω) = 0 := by
  ext1 m n
  simp only [dM_ap, Matrix.one_apply, Matrix.zero_apply]; split_ifs <;> simp
/-- `W g ∂K`. -/
noncomputable def XX (g K : Mt Ω) (W : Fin 2 → Sm Ω) (i : Fin 2) : Mt Ω := W i • (g * dM hΩ i K)
section
variable {g K : Mt Ω} (h1 : g * K = 1)
include h1
theorem h1' : K * g = 1 := mul_eq_one_comm.1 h1
theorem gdK (i) : g * dM hΩ i K = -(dM hΩ i g * K) := by
  have := dM_mul hΩ i g K
  rw [h1, dM_one] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm
theorem gdKg (i) : g * dM hΩ i K * g = -dM hΩ i g := by
  rw [gdK hΩ h1, Matrix.neg_mul, Matrix.mul_assoc, h1' h1, Matrix.mul_one]
theorem XX_div (W : Fin 2 → Sm Ω) (i) (m n) :
    ∑ l, dk hΩ i (XX hΩ g K W i m l) * g l n = -dk hΩ i (W i * dk hΩ i (g m n)) + W i * (dM hΩ i g * K * dM hΩ i g) m n := by
  have a1 : XX hΩ g K W i * g = -(W i • dM hΩ i g) := by
    rw [XX, Matrix.smul_mul, gdKg hΩ h1, smul_neg]
  have a2 : XX hΩ g K W i * dM hΩ i g = -(W i • (dM hΩ i g * K * dM hΩ i g)) := by
    rw [XX, Matrix.smul_mul, gdK hΩ h1, Matrix.neg_mul, smul_neg]
  have a3 := dM_mul hΩ i (XX hΩ g K W i) g
  rw [a1, a2] at a3
  have a4 := congrFun (congrFun a3 m) n
  rw [Matrix.add_apply, Matrix.mul_apply] at a4
  simp only [dM_ap, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, map_neg] at a4
  linear_combination -a4
end
theorem c32 : algebraMap ℝ (Sm Ω) (3 / 2) = 3 * half := by
  ext p; show (3 / 2 : ℝ) = (3 : Sm Ω) p * (1 / 2 : ℝ); rw [ofNat_ap]; norm_num
theorem c16 : algebraMap ℝ (Sm Ω) (1 / 6) * 6 = 1 := by
  ext p; show (1 / 6 : ℝ) * (6 : Sm Ω) p = 1; rw [ofNat_ap]; norm_num
/-- Right-hand side of the Einstein equation. -/
noncomputable def rhs (g K : Mt Ω) (h H : Fin 2 → Sm Ω) (a : Fin 3 → Sm Ω) (b c : Fin 5) : Sm Ω :=
  algebraMap ℝ _ (3 / 2) * (FF hΩ K H a b c - algebraMap ℝ _ (1 / 6) * blk g h b c * fsSq hΩ (blk K H) (vec a))

theorem ein_ii {g K : Mt Ω} (h1 : g * K = 1) (hg : gᵀ = g) (hK : Kᵀ = K) {h H W : Fin 2 → Sm Ω} {V V' : Sm Ω} (hV : V' * V = 1)
    (hW : ∀ i, V * H i = W i) (hS : ∀ i, dk hΩ i V = V * SS hΩ g K h H i) (a : Fin 3 → Sm Ω)
    (hM : ∀ m n, ∑ i, dk hΩ i (XX hΩ g K W i m n) =
      3 * ∑ i, W i * dk hΩ i (a m) * ∑ k, K n k * dk hΩ i (a k) - if m = n then ∑ i, W i * Ph hΩ K a i i else 0) (m n) :
    ricci hΩ (blk g h) (blk K H) (io m) (io n) = rhs hΩ g K h H a (io m) (io n) := by
  have hs : ∀ i, (dM hΩ i g * K * dM hΩ i g)ᵀ = dM hΩ i g * K * dM hΩ i g := fun i => by
    have : (dM hΩ i g)ᵀ = dM hΩ i g := by
      ext1 m n; exact congrArg _ (congrFun (congrFun hg m) n)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, this, hK, Matrix.mul_assoc]
  have hPP : ∀ i m n, ∑ l, dk hΩ i (g m l) * PP hΩ g K i l n = half * (dM hΩ i g * K * dM hΩ i g) m n := fun i m n => by
    simp only [PP, Matrix.mul_apply, dM_ap, Fin.sum_univ_three]; ring
  have e1 : ricci hΩ (blk g h) (blk K H) (io m) (io n) =
      ∑ i, (dk hΩ i (-(half * H i * dk hΩ i (g m n))) + SS hΩ g K h H i * (-(half * H i * dk hΩ i (g m n)))
      + half * H i * (dM hΩ i g * K * dM hΩ i g) m n) := by
    rw [ric_ii]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, hPP, hPP, show (dM hΩ i g * K * dM hΩ i g) n m = (dM hΩ i g * K * dM hΩ i g) m n from congrFun (congrFun (hs i) m) n]
    linear_combination half * H i * (dM hΩ i g * K * dM hΩ i g) m n * two_half (Ω := Ω)
  have e2 : V * ricci hΩ (blk g h) (blk K H) (io m) (io n) = half * ∑ i, ∑ l, dk hΩ i (XX hΩ g K W i m l) * g l n := by
    rw [e1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [XX_div hΩ h1, ← hW i]
    have hh : dk hΩ i (half : Sm Ω) = 0 := (dk hΩ i).map_algebraMap _
    simp only [map_neg, Derivation.leibniz, smul_eq_mul, hh, hS i]; ring
  have e3 : ∑ i, ∑ l, dk hΩ i (XX hΩ g K W i m l) * g l n =
      3 * ∑ i, W i * dk hΩ i (a m) * dk hΩ i (a n) - (∑ i, W i * Ph hΩ K a i i) * g m n := by
    have hkg : ∀ i, ∑ l, (∑ k, K l k * dk hΩ i (a k)) * g l n = dk hΩ i (a n) := fun i => by
      have q : ∀ k, ∑ l, K l k * g l n = if k = n then 1 else 0 := fun k => by
        have := congrFun (congrFun (h1' h1) k) n
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        rw [← this]; exact Finset.sum_congr rfl fun l _ => by rw [show K l k = K k l from congrFun (congrFun hK k) l]
      calc _ = ∑ k, dk hΩ i (a k) * ∑ l, K l k * g l n := by simp only [Fin.sum_univ_three]; ring
        _ = _ := by simp [q]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hM]
    calc _ = 3 * ∑ i, W i * dk hΩ i (a m) * (∑ l, (∑ k, K l k * dk hΩ i (a k)) * g l n)
          - ∑ l, (if m = l then ∑ i, W i * Ph hΩ K a i i else 0) * g l n := by
            simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
      _ = _ := by simp only [hkg]; simp
  have e4 : V * rhs hΩ g K h H a (io m) (io n) = half * (3 * ∑ i, W i * dk hΩ i (a m) * dk hΩ i (a n) - (∑ i, W i * Ph hΩ K a i i) * g m n) := by
    rw [rhs, FF_ii, fsSq_eq, blk_ii, c32]
    simp only [Fin.sum_univ_two, ← hW]
    linear_combination -(half * V * g m n * (H 0 * Ph hΩ K a 0 0 + H 1 * Ph hΩ K a 1 1)) * c16 (Ω := Ω)
  have e5 : V * ricci hΩ (blk g h) (blk K H) (io m) (io n) = V * rhs hΩ g K h H a (io m) (io n) := by rw [e2, e3, e4]
  linear_combination V' * e5 - (ricci hΩ (blk g h) (blk K H) (io m) (io n) - rhs hΩ g K h H a (io m) (io n)) * hV
end Sm
end Ring5
