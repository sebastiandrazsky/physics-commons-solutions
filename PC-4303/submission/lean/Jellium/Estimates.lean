import Jellium.Minimizer
import Jellium.Newton
import Jellium.Chart
import Jellium.EstimatesAux4

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-- Uniform estimates for minimizers: separation, no holes, and a potential
that is bounded above at a fixed distance from the charges. -/
theorem ground_estimates : ∃ δ R C n₀ : ℝ, 0 < δ ∧ 0 < R ∧ 0 < C ∧ 1 ≤ n₀ ∧
    ∀ n ≥ n₀, ∀ X : Finset E4, IsGround n X →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) ∧
      (∀ z : E4, ‖z‖ = n → ∃ x ∈ X, dist x z ≤ R) ∧
      (∀ z : E4, ‖z‖ = n → (∀ x ∈ X, 1 / 2 ≤ dist x z) → potS n X z ≤ C) := by
  refine ⟨1 / 7, 101, 1200, 100, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n hn X hX
  have hn1 : 1 ≤ n := by linarith
  exact ⟨fun x hx y hy hxy => ground_separated hn1 hX hx hy hxy,
    fun z hz => ground_no_hole hn hX hz, fun z hz hU => ground_upper hn1 hX hz hU⟩

/-- Uniform local `L¹` bound for the chart potential around a charge. -/
theorem chartPot_L1_bound (ρ : ℝ) (hρ : 0 < ρ) : ∃ K : ℝ, ∀ n ≥ (1 : ℝ), ∀ X : Finset E4,
    IsGround n X → ∀ a ∈ X, ∀ T : E3 →ₗᵢ[ℝ] E4, IsFrame a T →
      IntegrableOn (chartPot n a T X) (ball 0 ρ) ∧
      ∫ ξ in ball 0 ρ, |chartPot n a T X ξ| ≤ K := by
  refine ⟨volume.real (ball (0 : E3) ρ) * (3 / (2 * ρ) + 4 * π / 3 * ρ ^ 2), ?_⟩
  intro n hn X hX a ha T hT
  have hn0 : 0 < n := by linarith
  have han := hX.1 a ha
  have hi := integrableOn_chartPot hn0 han hT hX.1 0 ρ
  refine ⟨hi, ?_⟩
  have h1 : ∫ ξ in ball 0 ρ, |chartPot n a T X ξ| ≤
      ∫ ξ in ball 0 ρ, (chartPot n a T X ξ + 4 * π / 3 * ‖ξ‖ ^ 2) := by
    refine setIntegral_mono_on_ae hi.abs (hi.add (integrableOn_sq _ _ _)) measurableSet_ball ?_
    filter_upwards [ae_chartPot_lower hn han hT hX] with ξ hξ _
    have h2 : 0 ≤ 2 * π / 3 * ‖ξ‖ ^ 2 := by positivity
    have h3 : 4 * π / 3 * ‖ξ‖ ^ 2 = 2 * (2 * π / 3 * ‖ξ‖ ^ 2) := by ring
    rw [h3]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hv := vol_real_ball_pos (0 : E3) hρ
  have h4 : ⨍ ξ in ball 0 ρ, (chartPot n a T X ξ + 4 * π / 3 * ‖ξ‖ ^ 2) ≤
      3 / (2 * ρ) + 4 * π / 3 * ρ ^ 2 := by
    rw [setAverage_add' hi (integrableOn_sq _ _ _)]
    exact add_le_add (setAverage_chartPot_le hn hT hX ha hρ)
      (setAverage_sq_le (by positivity) hρ)
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hv] at h4
  exact h1.trans h4

end Jellium
