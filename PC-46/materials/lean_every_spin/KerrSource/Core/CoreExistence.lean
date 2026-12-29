import KerrSource.Core.Steps
import KerrSource.Analysis.Reduction

/-! # `CoreExistence` and `ScaledExistence` hold -/

open Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

/-- **The core statement.** -/
theorem coreExistence : ExB.CoreExistence := by
  obtain ⟨fx⟩ := fx_exists
  obtain ⟨w, ho, hw⟩ := formal_exists fx.ht fx.b fx.lead
  obtain ⟨C, hC⟩ := path_exists fx
  obtain ⟨δm, hδm, HT⟩ := core_of_bounded fx
  obtain ⟨δ, R1, hδ, hδle, hδR, H⟩ := apriori fx δm hδm
  -- the radius
  have hθ := fx.θpos
  let Ro : ℝ := max (6 / fx.θ) (max C (max R1 (2 * C / δ + 1)))
  have hR : 6 ≤ fx.θ * Ro := by
    have h : 6 / fx.θ ≤ Ro := le_max_left _ _
    rw [div_le_iff₀ hθ] at h; linarith
  have hCR : (C : ℝ) ≤ Ro := (le_max_left _ _).trans (le_max_right _ _)
  have hR1 : (R1 : ℝ) ≤ Ro := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR2 : 2 * (C : ℝ) / δ + 1 ≤ Ro := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let R : Rd fx := ⟨Ro, hR⟩
  have hRpos : 0 < Ro := R.Ro_pos
  obtain ⟨u, hu, hadp⟩ := hC R hCR w ho fun n => (hw n).toAdm
  let ϖ : ℝ := min 1 δ
  have hϖ : 0 < ϖ := lt_min one_pos (by exact_mod_cast hδ)
  obtain ⟨r0, ν0, hr0, hone, hν0, hν1, hap⟩ := H Ro ϖ hR1 hϖ (min_le_right _ _)
  -- the size of the path at `ν = 0`
  have hpath : (C : ℝ≥0∞) * ENNReal.ofReal Ro⁻¹ ≤ δ / 2 := by
    have hδ' : (0:ℝ) < δ := by exact_mod_cast hδ
    have h : (C : ℝ) * Ro⁻¹ ≤ δ / 2 := by
      have h3 : 2 * (C : ℝ) / δ ≤ Ro := by linarith
      rw [div_le_iff₀ hδ'] at h3
      rw [← div_eq_mul_inv, div_le_iff₀ hRpos]; linarith
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C), ← ENNReal.ofReal_coe_nnreal (p := δ),
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal h
  have hRδ : Ro⁻¹ ≤ δ := by
    have h1 : (1:ℝ) ≤ δ * R1 := by exact_mod_cast hδR
    rw [inv_le_iff_one_le_mul₀ hRpos]
    exact h1.trans (mul_le_mul_of_nonneg_left hR1 δ.2)
  have hle : (δ : ℝ) ≤ δm := by exact_mod_cast hδle
  refine HT w ho hw R ϖ ν0 hϖ (min_le_left _ _) (by exact_mod_cast hν0) (by exact_mod_cast hν1) u r0 hone ?_
  intro N h5
  let p : Par fx := ⟨R, ϖ, 0, N, hϖ, min_le_left _ _, le_rfl, zero_le_one, h5⟩
  obtain ⟨c1, c2, c3, c4⟩ := size_cont p u w (hw N) ho
  have hmem : (ν0 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨ν0.2, by exact_mod_cast hν1⟩
  have key := boot c1 c2 (ν0 := ν0) hr0 hδ (by rw [c3]; exact zero_le) (by rw [c4]; exact hu.trans hpath) (fun ν hν hf hg =>
    hap (p.wν ν) rfl rfl u w ⟨⟨hw N, ho, hadp ϖ ν N hϖ (min_le_left _ _) ν.2.1 ν.2.2 h5⟩, ⟨hRδ, min_le_right _ _, hg⟩, hf, hν⟩)
    ⟨ν0, hmem⟩ le_rfl
  exact ⟨key.1, ⟨hRδ.trans hle, (min_le_right _ _).trans hle, key.2.trans (by exact_mod_cast hδle)⟩⟩

theorem scaledExistence_e : ScaledExistence := ExB.scaledExistence_of_core coreExistence

end ExA

end KerrPerfectFluid
