import Jellium.Final

/-!
# The potential is determined by the charges

If two potentials of the same set `X` both satisfy property 4 of `FinalStatement`, they differ by a
constant. So no outer field of any shape can be hidden in the potential.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

open Sanity

/-- Property 4 determines the potential of `X` up to a constant: no trap of any shape is left. -/
theorem unique_of_L1 {X : Set E3} {Φ₁ Φ₂ : E3 → ℝ} (h1 : IsPotential X Φ₁) (h2 : IsPotential X Φ₂)
    (hX : IsClosed X) {C₁ C₂ : ℝ} (b1 : ∀ p : E3, (∫ x in ball p 1, |Φ₁ x|) ≤ C₁)
    (b2 : ∀ p : E3, (∫ x in ball p 1, |Φ₂ x|) ≤ C₂) : ∃ c : ℝ, ∀ x, Φ₁ x = Φ₂ x + c := by
  have hh := h1.sub_continuous h2 hX
  have hw := h1.sub_weaklyHarmonic h2
  set h : E3 → ℝ := fun x => Φ₁ x - Φ₂ x with hdef
  obtain ⟨M, hM⟩ := rho_contDiff.continuous.bounded_above_of_compact_support rho_compact
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hloc : ∀ {f : E3 → ℝ}, LocallyIntegrable f → ∀ p : E3, IntegrableOn (fun x => |f x|) (ball p 1) :=
    fun hf p => ((hf.integrableOn_isCompact (isCompact_closedBall p 1)).mono_set
      ball_subset_closedBall).abs
  have hb : ∀ x, |h x| ≤ (4 * π)⁻¹ * (8 * (M * (C₁ + C₂))) := by
    intro x
    have h3 := mean_value hh hw x (ε := 1 / 2) (by norm_num)
    have e : ∫ w, h (x - (1 / 2 : ℝ) • w) * rho w = 8 * ∫ y, h (x - y) * rho ((2 : ℝ) • y) := by
      have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E3)
        (fun y => h (x - y) * rho ((2 : ℝ) • y)) (R := 2) (by norm_num)
      rw [finrank_euclideanSpace_fin] at this
      norm_num [smul_smul] at this ⊢
      exact this
    have e2 : ∫ y, h (x - y) * rho ((2 : ℝ) • y) = ∫ y, h y * rho ((2 : ℝ) • (x - y)) := by
      rw [← integral_sub_left_eq_self (fun y => h y * rho ((2 : ℝ) • (x - y))) volume x]
      simp
    have e3 : ‖∫ y, h y * rho ((2 : ℝ) • (x - y))‖ ≤ M * (C₁ + C₂) := by
      have hsup : ∀ y, y ∉ ball x 1 → h y * rho ((2 : ℝ) • (x - y)) = 0 := by
        intro y hy
        rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
        rw [rho_outer (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith), mul_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsup]
      have i1 := hloc h1.locallyIntegrable x
      have i2 := hloc h2.locallyIntegrable x
      calc ‖∫ y in ball x 1, h y * rho ((2 : ℝ) • (x - y))‖
          ≤ ∫ y in ball x 1, M * (|Φ₁ y| + |Φ₂ y|) := by
            refine norm_integral_le_of_norm_le ((i1.add i2).const_mul M) (.of_forall fun y => ?_)
            rw [norm_mul, mul_comm]
            exact mul_le_mul (hM _) (abs_sub _ _) (norm_nonneg _) hM0
        _ = M * ((∫ y in ball x 1, |Φ₁ y|) + ∫ y in ball x 1, |Φ₂ y|) := by
            rw [integral_const_mul, integral_add i1 i2]
        _ ≤ M * (C₁ + C₂) := by gcongr; exacts [b1 x, b2 x]
    rw [e, e2] at h3
    have h4 : 4 * π * |h x| ≤ 8 * (M * (C₁ + C₂)) := by
      have h5 : ‖8 * ∫ y, h y * rho ((2 : ℝ) • (x - y))‖ = 4 * π * |h x| := by
        rw [h3, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      rw [← h5, norm_mul, Real.norm_of_nonneg (by norm_num)]
      gcongr
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact h4
  refine ⟨h 0, fun x => ?_⟩
  have := hw.eq_of_bounded hh hb x 0
  simp only [hdef] at this ⊢
  linarith

/-- Two potentials with which `X` satisfies the clauses of `FinalStatement` differ by a constant. -/
theorem final_potential_unique {X : Set E3} {Φ₁ Φ₂ : E3 → ℝ} (h1 : IsEquilibrium X Φ₁ 0)
    (h2 : IsEquilibrium X Φ₂ 0) {C₁ C₂ : ℝ} (b1 : ∀ p : E3, (∫ x in ball p 1, |Φ₁ x|) ≤ C₁)
    (b2 : ∀ p : E3, (∫ x in ball p 1, |Φ₂ x|) ≤ C₂) : ∃ c : ℝ, ∀ x, Φ₁ x = Φ₂ x + c := by
  obtain ⟨δ, hδ, hs⟩ := h1.separated
  exact unique_of_L1 h1.isPotential h2.isPotential
    (isClosed_of_pairwise_le_dist hδ fun x hx y hy hxy => hs x hx y hy hxy) b1 b2

end Jellium
