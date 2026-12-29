import KerrSource.Core.Equation.SurfaceModeBound

/-! # Values on `S`: the sum over the harmonics -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

variable {fx : Fx}

section C5

variable (p : Par fx) (u : Pth p.toRd) {δ : ℝ≥0}

theorem DTg_le : gN (wR p) ab (DT (1 + g5 p u)) ≤ p.pN u := by
  refine le_trans (ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_) (g5_le p u)
  rw [map_add DT, D_one iT DT DT_mul, zero_add, DT_co]
  show wR p j * |(j:ℝ) * ((g5 p u).co q).co j| ≤ om p.Ro p.ri j * pw 5 j * |((g5 p u).co q).co j|
  have h2 : pw 5 j = pw 3 j * (1 + |(j:ℝ)|) := by
    unfold pw; rw [show 5 = 3 + 2 by norm_num, pow_add, Real.sq_sqrt (by positivity)]
  have h3 : |(j:ℝ)| ≤ pw 5 j := by
    rw [h2]; have := (pw_laws 3).1 j; have := abs_nonneg (j:ℝ); nlinarith
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (wR_le p j) h3 (abs_nonneg _) (p.om_pos j).le) (abs_nonneg _)
theorem omg_le (h : p.pN u ≤ 1) : gN (wR p) ab (omg p u) ≤ 3 := by
  have hg := gd_wR p
  have h1 : gN (wR p) ab (1 + gi5 p u) ≤ 1 + 1 := (gN_add hg.w0 _ _).trans (add_le_add (gN_one_le hg.one)
    ((gN_serP hg (cst_toPT p 5 le_rfl) _).trans ((ser_le_pN u).2.2.trans h)))
  have h0 : gN (wR p) ab (1 : p.PT 3) ≤ 1 := gN_one_le hg.one
  rw [omg_eq]
  calc _ ≤ 1 + (1 + 1) * (1:ℝ≥0∞) := (gN_add hg.w0 _ _).trans (add_le_add h0 ((gN_mul hg.w0 hg.wm hg.sm _ _).trans
        (mul_le_mul' ((gN_iT p _ _).trans_le h1) ((DTg_le p u).trans h))))
    _ = 3 := by norm_num
theorem bd_wR (F : Mu Fld) : gN (wR p) ab (p.bd u 5 le_rfl F) ≤ ‖p.bd u 0 (by norm_num) F‖ₑ := by
  rw [show ‖p.bd u 0 (by norm_num) F‖ₑ = _ from p.at_norm u 0 (by norm_num) F ⟨1, by norm_num⟩]
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
  rw [show ((p.bd u 5 le_rfl F).co q).co j = _ from p.at_ph u 5 le_rfl F ⟨1, by norm_num⟩ q j]
  exact mul_le_mul_of_nonneg_right ((wR_le p j).trans (le_mul_of_one_le_right (p.om_pos j).le ((pw_laws 0).1 j))) (abs_nonneg _)
/-- All orders of one harmonic. -/
theorem harm_le (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 4) (F : Mu Fld) (d : ℕ) :
    ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k * |rS (PowerSeries.coeff k F).1 d|) ≤
      ‖p.bd u 0 (by norm_num) F‖ₑ * (ENNReal.ofReal (2 * p.Ro⁻¹) ^ d * 3) := by
  have hg := gd_wR p
  have hR := p.Ro_pos
  have h0 : p.pN u < 1 := hs.path.trans_lt (by
    rw [← ENNReal.coe_one]; exact ENNReal.coe_lt_coe.2 (by rw [← NNReal.coe_lt_coe, NNReal.coe_one]; linarith))
  have h1 : gN (wR p) ab (iT (((Ub p u 5 le_rfl)⁻¹ : (p.PT 5)ˣ) : p.PT 5)) ≤ ENNReal.ofReal (2 * p.Ro⁻¹) := by
    rw [gN_iT]
    refine (Pz_le hg (cst_toPT p 5 le_rfl) hs (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2 : wR p (-1) = p.Ro⁻¹ := zpow_neg_one _
    have h3 := δ.coe_nonneg
    rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (inv_pos.2 hR).le
  set Y := iT (p.bd u 5 le_rfl F) * (iT (((Ub p u 5 le_rfl)⁻¹ : (p.PT 5)ˣ) : p.PT 5) ^ d * omg p u) with hY
  have h2 : ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k * |rS (PowerSeries.coeff k F).1 d|) ≤ gN (wR p) ab Y := by
    have h3 : ∀ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k * |rS (PowerSeries.coeff k F).1 d|) ≤ gL (wR p) ab (Y.co (0, 0, k)) := fun k hk => by
      have h4 := extr p u h0 F d k (Finset.mem_range.1 hk)
      rw [coL_apply, ← hY] at h4
      have h5 : nn (wR p) ab 0 ((Y.co (0, 0, k)).co 0) = ENNReal.ofReal (p.ν ^ k * |rS (PowerSeries.coeff k F).1 d|) := by
        unfold nn
        rw [hg.w1, one_mul, h4]
        show ENNReal.ofReal |_| = _
        rw [abs_mul, abs_of_nonneg (pow_nonneg p.νnn k)]
      rw [← h5]
      exact ENNReal.le_tsum (f := fun j => nn (wR p) ab j ((Y.co (0, 0, k)).co j)) 0
    refine (Finset.sum_le_sum h3).trans ?_
    rw [gN_eq]
    calc _ = ∑ q ∈ (Finset.range p.N).map ⟨fun k => ((0, 0, k) : Ix), fun a b h => by simpa using h⟩, gL (wR p) ab (Y.co q) := by
          rw [Finset.sum_map]; rfl
      _ ≤ _ := ENNReal.sum_le_tsum _
  refine h2.trans ((gN_mul hg.w0 hg.wm hg.sm _ _).trans (mul_le_mul' ((gN_iT p _ _).trans_le (bd_wR p u F))
    ((gN_mul hg.w0 hg.wm hg.sm _ _).trans (mul_le_mul' ((gN_pow hg.w0 hg.wm hg.one hg.sm _ _).trans (pow_le_pow_left' h1 _)) (omg_le p u h0.le)))))
theorem sumZ : ∑' d : ℤ, ENNReal.ofReal ((1 + |(d:ℝ)|) * (1 / 2) ^ d.natAbs) < ⊤ := by
  have h1 : Summable fun n : ℕ => (1 + (n:ℝ)) * (1 / 2 : ℝ) ^ n := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
    have h3 := summable_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
    refine (h3.add h2).congr fun n => ?_
    ring
  have h2 : Summable fun d : ℤ => (1 + |(d:ℝ)|) * (1 / 2 : ℝ) ^ d.natAbs := by
    refine Summable.of_nat_of_neg ?_ ?_
    · refine h1.congr fun n => ?_; simp
    · refine h1.congr fun n => ?_; simp
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => by positivity) h2]
  exact ENNReal.ofReal_lt_top
theorem bC_le (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 4) (F : Mu Fld) (hF : SymS p.N F) :
    p.bC F ≤ 3 * (∑' d : ℤ, ENNReal.ofReal ((1 + |(d:ℝ)|) * (1 / 2) ^ d.natAbs)) * ‖p.bd u 0 (by norm_num) F‖ₑ := by
  have hZ := p.Zge
  have hZ0 : 0 < p.Z := by linarith
  have hR := p.Ro_pos
  unfold Par.bC
  calc _ = ∑' d : ℤ, ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) *
        ENNReal.ofReal ((1 + |(d:ℝ)|) * |rS (PowerSeries.coeff k F).1 d| * p.Z ^ d.natAbs) := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun k _ => ENNReal.tsum_mul_left.symm
    _ ≤ ∑' d : ℤ, 3 * ‖p.bd u 0 (by norm_num) F‖ₑ * ENNReal.ofReal ((1 + |(d:ℝ)|) * (1 / 2) ^ d.natAbs) := by
        refine ENNReal.tsum_le_tsum fun d => ?_
        have h1 : ∀ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ENNReal.ofReal ((1 + |(d:ℝ)|) * |rS (PowerSeries.coeff k F).1 d| * p.Z ^ d.natAbs) =
            ENNReal.ofReal ((1 + |(d:ℝ)|) * p.Z ^ d.natAbs) * ENNReal.ofReal (p.ν ^ k * |rS (PowerSeries.coeff k F).1 (d.natAbs : ℤ)|) := fun k hk => by
          have h2 : rS (PowerSeries.coeff k F).1 d = rS (PowerSeries.coeff k F).1 (d.natAbs : ℤ) := by
            rcases Int.natAbs_eq d with h | h
            · rw [← h]
            · conv_lhs => rw [h]
              exact ((hF k (Finset.mem_range.1 hk)).1 _).symm
          rw [← ENNReal.ofReal_mul (pow_nonneg p.νnn k), ← ENNReal.ofReal_mul (by positivity), h2]
          congr 1; ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
        refine (mul_le_mul_right (harm_le p u hs hd F d.natAbs) _).trans ?_
        have h3 : ENNReal.ofReal ((1 + |(d:ℝ)|) * p.Z ^ d.natAbs) * ENNReal.ofReal (2 * p.Ro⁻¹) ^ d.natAbs ≤
            ENNReal.ofReal ((1 + |(d:ℝ)|) * (1 / 2) ^ d.natAbs) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← mul_pow]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity))
          have h4 : p.Z * (2 * p.Ro⁻¹) = 2 * fx.θ := by unfold Rd.Z; field_simp
          rw [h4]; linarith [fx.θle]
        calc _ = 3 * ‖p.bd u 0 (by norm_num) F‖ₑ * (ENNReal.ofReal ((1 + |(d:ℝ)|) * p.Z ^ d.natAbs) * ENNReal.ofReal (2 * p.Ro⁻¹) ^ d.natAbs) := by ring
          _ ≤ _ := mul_le_mul_right h3 _
    _ = _ := by rw [ENNReal.tsum_mul_left]; ring

end C5

end RestrAux

end

end ExA

end KerrPerfectFluid
