import KerrSource.Core.Equation.RestrictionBounds

/-! # Formal identities for `∂_y` and `PP`, and first derivatives in the core -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

variable {fx : Fx}

/-! ## Multiplication by `ζ`, `η` -/

theorem zeR_eq : zeR = PowerSeries.C (PowerSeries.X : PowerSeries ℝ) := by
  refine FR.ext fun a b => ?_
  rw [zeR, cf_mkF, cf, PowerSeries.coeff_C]
  by_cases hb : b = 0 <;> by_cases ha : a = 1 <;> simp [ha, hb, PowerSeries.coeff_X]
theorem etR_eq : etR = PowerSeries.X := by
  refine FR.ext fun a b => ?_
  rw [etR, cf_mkF, cf, PowerSeries.coeff_X]
  by_cases hb : b = 1 <;> by_cases ha : a = 0 <;> simp [ha, hb, PowerSeries.coeff_one]
theorem cf_ze_s (F : FR) (a b : ℕ) : cf (zeR * F) (a + 1) b = cf F a b := by
  rw [zeR_eq, cf, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]; rfl
theorem cf_ze_0 (F : FR) (b : ℕ) : cf (zeR * F) 0 b = 0 := by
  rw [zeR_eq, cf, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
theorem cf_et_s (F : FR) (a b : ℕ) : cf (etR * F) a (b + 1) = cf F a b := by
  rw [etR_eq, cf, PowerSeries.coeff_succ_X_mul]; rfl
theorem cf_et_0 (F : FR) (a : ℕ) : cf (etR * F) a 0 = 0 := by
  rw [etR_eq, cf, PowerSeries.coeff_zero_X_mul, map_zero]

/-! ## Division by `η - ζ` -/

/-- Twice the negative of `dvR G`. -/
def sH (H : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := ∑ i ∈ Finset.range (b + 1), H (a + 1 + i) (b - i)
theorem cf_dv (G : FR) (a b : ℕ) : cf (dvR G) a b = -(1 / 2) * sH (fun a b => cf G a b - cf G b a) a b := by
  rw [dvR, cf_mkF]; rfl
theorem sH_succ (H : ℕ → ℕ → ℝ) (a b : ℕ) : sH H a (b + 1) = H (a + 1) (b + 1) + sH H (a + 1) b := by
  unfold sH
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show a + 1 + (i + 1) = a + 1 + 1 + i by ring, show b + 1 - (i + 1) = b - i by omega]
theorem sH_zero (H : ℕ → ℕ → ℝ) (a : ℕ) : sH H a 0 = H (a + 1) 0 := by simp [sH]
/-- The sum over a whole antidiagonal vanishes. -/
theorem sH_anti {H : ℕ → ℕ → ℝ} (hH : ∀ a b, H a b = -H b a) (b : ℕ) : H 0 (b + 1) + sH H 0 b = 0 := by
  have h1 : H 0 (b + 1) + sH H 0 b = ∑ i ∈ Finset.range (b + 2), H i (b + 1 - i) := by
    rw [Finset.sum_range_succ', add_comm]
    unfold sH
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show 0 + 1 + i = i + 1 by ring, show b + 1 - (i + 1) = b - i by omega]
  have h2 : ∑ i ∈ Finset.range (b + 2), H i (b + 1 - i) = -∑ i ∈ Finset.range (b + 2), H i (b + 1 - i) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show b + 2 - 1 - i = b + 1 - i by omega, show b + 1 - (b + 1 - i) = i by omega, hH]
  rw [h1]; linarith
/-- The quotient is symmetric. -/
theorem sH_symm {H : ℕ → ℕ → ℝ} (hH : ∀ a b, H a b = -H b a) (a b : ℕ) : sH H a b = sH H b a := by
  have key : ∀ d b, sH H (b + d) b = sH H b (b + d) := by
    intro d
    induction d using Nat.twoStepInduction with
    | zero => intro b; rfl
    | one =>
      intro b
      rw [show sH H b (b + 1) = _ from sH_succ H b b, show H (b + 1) (b + 1) = 0 by linarith [hH (b + 1) (b + 1)], zero_add]
    | more d ih _ =>
      intro b
      have h1 := ih (b + 1)
      rw [show b + (d + 2) = (b + 1 + d) + 1 by ring, sH_succ H b (b + 1 + d), ← h1, sH_succ H (b + 1 + d) b, hH (b + 1) (b + 1 + d + 1)]
      ring
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact (key d a).symm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact key d b
/-- `(η - ζ) dv G` is the antisymmetric part of `G`. -/
theorem dv_spec (G : FR) (a b : ℕ) : cf (etR * dvR G) a b - cf (zeR * dvR G) a b = 1 / 2 * (cf G a b - cf G b a) := by
  have hH : ∀ a b, (fun a b => cf G a b - cf G b a) a b = -(fun a b => cf G a b - cf G b a) b a := fun a b => (neg_sub _ _).symm
  rcases a with _ | a <;> rcases b with _ | b
  · rw [cf_et_0, cf_ze_0]; ring
  · rw [cf_et_s, cf_ze_0, cf_dv]; 
    have h1 : (cf G 0 (b + 1) - cf G (b + 1) 0) + sH (fun a b => cf G a b - cf G b a) 0 b = 0 := sH_anti hH b
    linarith
  · rw [cf_et_0, cf_ze_s, cf_dv, sH_zero]; ring
  · rw [cf_et_s, cf_ze_s, cf_dv, cf_dv, sH_succ]; ring

/-! ## `∂_y` and `PP` of a symmetric field -/

theorem cf_V (F : Fld) (a b : ℕ) : cf (V F).1 a b = a * cf F.1 a b := cf_mkF (fun a b => a * cf F.1 a b) a b
theorem cf_Vb (F : Fld) (a b : ℕ) : cf (Vb F).1 a b = b * cf F.1 a b := cf_mkF (fun a b => b * cf F.1 a b) a b
theorem cf_Dz (F : Fld) (a b : ℕ) : cf (Dz F).1 a b = (a + 1) * cf F.1 (a + 1) b := cf_mkF (fun a b => (a + 1) * cf F.1 (a + 1) b) a b
theorem cf_Dn (F : Fld) (a b : ℕ) : cf (Dn F).1 a b = (b + 1) * cf F.1 a (b + 1) := cf_mkF (fun a b => (b + 1) * cf F.1 a (b + 1)) a b
theorem dY_val (F : Fld) : (dY F).1 = dvR (DzR F.1 - DnR F.1) := rfl
theorem cf_PP (F : Fld) (a b : ℕ) : cf (PP F).1 a b =
    if a ≤ b then cf (dY F).1 a b - (a + 1) * cf F.1 (a + 1) (b + 1) else 0 :=
  cf_mkF (fun a b => if a ≤ b then cf (dvR (DzR F.1 - DnR F.1)) a b - (a + 1) * cf F.1 (a + 1) (b + 1) else 0) a b
theorem dY_symm (F : Fld) (a b : ℕ) : cf (dY F).1 a b = cf (dY F).1 b a := by
  rw [dY_val, cf_dv, cf_dv, sH_symm (fun a b => by ring)]
theorem fld_ext {F G : Fld} (h : ∀ a b, cf F.1 a b = cf G.1 a b) : F = G := Subtype.ext (FR.ext h)
theorem cf_subF (F G : Fld) (a b : ℕ) : cf (F - G).1 a b = cf F.1 a b - cf G.1 a b := cf_sub F.1 G.1 a b

/-- `(η - ζ) ∂_y F = ∂_ζ F - ∂_η F`. -/
theorem dY_spec (F : Fld) (hF : Sym F) : et * dY F - ze * dY F = Dz F - Dn F := by
  refine fld_ext fun a b => ?_
  rw [cf_subF, cf_subF]
  have h := dv_spec (DzR F.1 - DnR F.1) a b
  rw [← dY_val, cf_sub, cf_sub] at h
  refine h.trans ?_
  have h1 := cf_Dz F a b
  have h2 := cf_Dn F a b
  have h3 := cf_Dz F b a
  have h4 := cf_Dn F b a
  rw [show cf (DzR F.1) a b = _ from h1, show cf (DnR F.1) a b = _ from h2, show cf (DzR F.1) b a = _ from h3,
    show cf (DnR F.1) b a = _ from h4, h1, h2, hF.1 (b + 1) a, hF.1 b (a + 1)]
  ring
theorem V_eq (F : Fld) : V F = ze * Dz F ∧ Vb F = et * Dn F := by
  constructor <;> refine fld_ext fun a b => ?_
  · rw [cf_V]; rcases a with _ | a
    · rw [show cf (ze * Dz F).1 0 b = 0 from cf_ze_0 _ b]; simp
    · rw [show cf (ze * Dz F).1 (a + 1) b = _ from cf_ze_s _ a b, cf_Dz]; push_cast; ring
  · rw [cf_Vb]; rcases b with _ | b
    · rw [show cf (et * Dn F).1 a 0 = 0 from cf_et_0 _ a]; simp
    · rw [show cf (et * Dn F).1 a (b + 1) = _ from cf_et_s _ a b, cf_Dn]; push_cast; ring
/-- `Q = ρ ∂_y F - V_F`, the field with `ρ PP F = Q^≥` and `(η - ζ) Q = ζ (V_F - V̄_F)`. -/
def QF (F : Fld) : Fld := rhF * dY F - V F
theorem QF_spec (F : Fld) (hF : Sym F) : et * QF F = ze * (QF F + V F - Vb F) := by
  have h := dY_spec F hF
  obtain ⟨h1, h2⟩ := V_eq F
  unfold QF rhF
  rw [h1, h2]
  linear_combination (ze * et) * h
theorem cf_rh (F : Fld) (a b : ℕ) : cf (rhF * F).1 a b = if 1 ≤ a ∧ 1 ≤ b then cf F.1 (a - 1) (b - 1) else 0 := by
  have h0 : (rhF * F).1 = zeR * (etR * F.1) := by show (zeR * etR) * F.1 = _; ring
  rw [h0]
  rcases a with _ | a <;> rcases b with _ | b
  · rw [cf_ze_0]; simp
  · rw [cf_ze_0]; simp
  · rw [cf_ze_s, cf_et_0]; simp
  · rw [cf_ze_s, cf_et_s]; simp
theorem rh_PP (F : Fld) : rhF * PP F = po (QF F) := by
  refine fld_ext fun a b => ?_
  rw [show cf (po (QF F)).1 a b = _ from cf_mkF (fun a b => if a ≤ b then cf (QF F).1 a b else 0) a b]
  unfold QF
  rw [cf_rh, cf_subF, cf_rh, cf_V]
  by_cases h : 1 ≤ a ∧ 1 ≤ b
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h.2
    rw [if_pos h, if_pos h, cf_PP]
    simp only [Nat.add_sub_cancel, Nat.add_le_add_iff_right]
    split <;> push_cast <;> ring
  · rw [if_neg h, if_neg h]
    split
    · have : a = 0 := by omega
      simp [this]
    · rfl

/-! ## First derivatives in the core -/

/-- Comparison of two core norms after an injective shift of the indices. -/
theorem co_shift (p : Par fx) (F G : Mu Fld) (c : ℝ≥0∞) (g : ℕ × ℕ → ℕ × ℕ) (hg : Function.Injective g)
    (h : ∀ k < p.N, ∀ q : ℕ × ℕ, ENNReal.ofReal (|cf (PowerSeries.coeff k F).1 q.1 q.2| * 6 ^ min q.1 q.2 * p.Z ^ ((q.1 - q.2) + (q.2 - q.1))) ≤
      c * ENNReal.ofReal (|cf (PowerSeries.coeff k G).1 (g q).1 (g q).2| * 6 ^ min (g q).1 (g q).2 *
        p.Z ^ (((g q).1 - (g q).2) + ((g q).2 - (g q).1)))) : ‖p.co F‖ₑ ≤ c * ‖p.co G‖ₑ := by
  rw [co_norm, co_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ((ENNReal.tsum_le_tsum fun q => h k (Finset.mem_range.1 hk) q).trans ?_) _
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comp_le_tsum_of_injective hg (fun q : ℕ × ℕ => c * ENNReal.ofReal (|cf (PowerSeries.coeff k G).1 q.1 q.2| *
    6 ^ min q.1 q.2 * p.Z ^ ((q.1 - q.2) + (q.2 - q.1))))
/-- The weight of the core. -/
theorem wt_shift {Z : ℝ} (hZ : 6 ≤ Z) (a b : ℕ) : (6:ℝ) ^ min a b * Z ^ ((a - b) + (b - a)) ≤
    Z * (6 ^ min (a + 1) b * Z ^ ((a + 1 - b) + (b - (a + 1)))) := by
  have hZ0 : 0 < Z := by linarith
  rcases Nat.lt_or_ge a b with h | h
  · obtain ⟨n, rfl⟩ : ∃ n, b = a + (n + 1) := ⟨b - a - 1, by omega⟩
    rw [min_eq_left (by omega), min_eq_left (by omega), show a - (a + (n + 1)) + (a + (n + 1) - a) = n + 1 by omega,
      show a + 1 - (a + (n + 1)) + (a + (n + 1) - (a + 1)) = n by omega, pow_succ, pow_succ]
    have : 0 ≤ (6:ℝ) ^ a * Z ^ n * Z := by positivity
    nlinarith
  · rw [min_eq_right h, min_eq_right (by omega), show b - a = 0 by omega, show b - (a + 1) = 0 by omega, show a + 1 - b = a - b + 1 by omega,
      add_zero, add_zero, pow_succ]
    have : 0 ≤ (6:ℝ) ^ b * Z ^ (a - b) := by positivity
    have h2 : 1 ≤ Z * Z := by nlinarith
    nlinarith
theorem Z_le_Ro (p : Par fx) : p.Z ≤ p.Ro := by
  have h := p.Ro_pos; have h1 := fx.θle; unfold Rd.Z; nlinarith
theorem co_Dz (p : Par fx) (F : Mu Fld) : ‖p.co (mc Dz F)‖ₑ ≤ ENNReal.ofReal p.Ro * ‖p.co (mc V F)‖ₑ := by
  refine co_shift p _ _ _ (fun q => (q.1 + 1, q.2)) (fun q r h => by simpa [Prod.ext_iff] using h) fun k _ q => ?_
  rw [← ENNReal.ofReal_mul p.Ro_pos.le, coeff_mc, coeff_mc, cf_Dz, cf_V]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := (wt_shift p.Zge q.1 q.2).trans (mul_le_mul_of_nonneg_right (Z_le_Ro p) (by have := p.Zge; positivity))
  push_cast
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ((q.1 + 1) * cf (PowerSeries.coeff k F).1 (q.1 + 1) q.2))
  convert h2 using 1 <;> ring
theorem co_Dn (p : Par fx) (F : Mu Fld) : ‖p.co (mc Dn F)‖ₑ ≤ ENNReal.ofReal p.Ro * ‖p.co (mc Vb F)‖ₑ := by
  refine co_shift p _ _ _ (fun q => (q.1, q.2 + 1)) (fun q r h => by simpa [Prod.ext_iff] using h) fun k _ q => ?_
  rw [← ENNReal.ofReal_mul p.Ro_pos.le, coeff_mc, coeff_mc, cf_Dn, cf_Vb]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := (wt_shift p.Zge q.2 q.1).trans (mul_le_mul_of_nonneg_right (Z_le_Ro p) (by have := p.Zge; positivity))
  push_cast
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ((q.2 + 1) * cf (PowerSeries.coeff k F).1 q.1 (q.2 + 1)))
  rw [min_comm q.1, min_comm q.1, add_comm (q.1 - q.2), add_comm (q.1 - (q.2 + 1))]
  convert h2 using 1 <;> ring

end RestrAux

end

end ExA

end KerrPerfectFluid
