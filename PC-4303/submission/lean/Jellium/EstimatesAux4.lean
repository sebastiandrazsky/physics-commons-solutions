import Jellium.EstimatesAux3

/-!
No large holes: every point of the sphere is within a fixed distance of a charge.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff

namespace Jellium

/-- Lower bound for the curvature term. -/
theorem mfac_mul_sq_le {n : ℝ} (hn : 0 < n) {ξ : E3} (hξ : ‖ξ‖ ≤ 2 * n) :
    mfac n ξ * ‖ξ‖ ^ 2 ≤ muS n * (mfac n ξ - 1) := by
  have h1 := mfac_sq hn ξ
  have hm := one_le_mfac n ξ
  have h2 : ‖ξ‖ ^ 2 = 4 * n ^ 2 * (mfac n ξ ^ 2 - 1) := by
    rw [h1]; field_simp; ring
  have h3 : mfac n ξ ^ 2 ≤ 2 := by
    have h4 : ‖ξ‖ ^ 2 ≤ 4 * n ^ 2 := by nlinarith [norm_nonneg ξ]
    have h5 : ‖ξ‖ ^ 2 / (4 * n ^ 2) ≤ 1 := (div_le_one (by positivity)).2 h4
    linarith
  have h6 : mfac n ξ * (mfac n ξ + 1) ≤ 4 := by nlinarith
  have hπ := Real.pi_gt_three
  have h7 : 0 ≤ n ^ 2 * (mfac n ξ - 1) := mul_nonneg (by positivity) (by linarith)
  rw [h2, muS]
  have h8 : 0 ≤ (4 * π / 3 - mfac n ξ * (mfac n ξ + 1)) * (n ^ 2 * (mfac n ξ - 1)) :=
    mul_nonneg (by linarith) h7
  nlinarith

/-- Tangent-line bound for `t ↦ t²` as a function of `1/t`. -/
theorem sq_lower {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    4 / 3 * ρ ^ 2 - 16 / 27 * ρ ^ 3 * (1 / t) ≤ t ^ 2 := by
  have h : 0 ≤ (t - 2 * ρ / 3) ^ 2 * (t + 4 * ρ / 3) := by positivity
  have h2 : t ^ 2 - (4 / 3 * ρ ^ 2 - 16 / 27 * ρ ^ 3 * (1 / t)) =
      (t - 2 * ρ / 3) ^ 2 * (t + 4 * ρ / 3) / t := by
    field_simp; ring
  have h3 : 0 ≤ (t - 2 * ρ / 3) ^ 2 * (t + 4 * ρ / 3) / t := by positivity
  linarith

/-- Step (4): no holes. -/
theorem ground_no_hole {n : ℝ} (hn : 100 ≤ n) {X : Finset E4} (hX : IsGround n X) {z : E4}
    (hz : ‖z‖ = n) : ∃ x ∈ X, dist x z ≤ 101 := by
  by_contra hcon
  push Not at hcon
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  obtain ⟨T, hT⟩ := exists_isFrame z (ne_zero_of_norm hn1 hz)
  have hzX : z ∉ X := fun h => by
    have := hcon z h
    rw [dist_self] at this
    linarith
  have h0 : 0 ≤ chartPot n z T X 0 := by
    rw [chartPot_zero hn0]; exact hX.potS_nonneg hn1 hz hzX
  have havg : ⨍ ξ in ball (0 : E3) 100, chartPot n z T X ξ = chartPot n z T X 0 := by
    refine setAverage_chartPot_eq hn0 hz hT hX.1 0 (by norm_num) fun η hη => ?_
    have h1 := hcon _ hη
    have h2 := dist_chart_center_le hn0 hz hT η
    rw [dist_zero_left]
    linarith
  have hle : ⨍ ξ in ball (0 : E3) 100, chartPot n z T X ξ ≤
      ⨍ ξ in ball (0 : E3) 100, npot {0} (fun _ => 16 / 27 * 100 ^ 3)
        (1200 - 4 / 3 * 100 ^ 2) ξ := by
    refine setAverage_mono' (by norm_num) (integrableOn_chartPot hn0 hz hT hX.1 _ _)
      (integrableOn_npot _ _ _ _ _) ?_
    filter_upwards [ae_notMem_finset {0}] with ξ hξ hb
    have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 (by simpa using hξ)
    have hξ1 : ‖ξ‖ < 100 := by simpa using hb
    have h1 : potS n X (chart n z T ξ) ≤ 1200 := by
      refine ground_upper hn1 hX (norm_chart hn0 hz hT ξ) fun x hx => ?_
      have h2 := hcon x hx
      have h3 := dist_chart_center_le hn0 hz hT ξ
      have h4 := dist_triangle x (chart n z T ξ) z
      linarith
    rw [potS_chart] at h1
    have h2 := mfac_mul_sq_le hn0 (ξ := ξ) (by linarith)
    have h3 : mfac n ξ * (chartPot n z T X ξ + ‖ξ‖ ^ 2) ≤ 1200 := by linarith
    have h4 : chartPot n z T X ξ + ‖ξ‖ ^ 2 ≤ 1200 := by
      by_contra hlt
      push Not at hlt
      nlinarith [one_le_mfac n ξ]
    have h5 := sq_lower hξ0 (ρ := 100) (by norm_num)
    rw [npot, Finset.sum_singleton, dist_zero_right]
    linarith
  have h6 := setAverage_npot_le {0} (fun _ => 16 / 27 * 100 ^ 3) (fun _ => by norm_num)
    (1200 - 4 / 3 * 100 ^ 2) 0 (ρ := 100) (by norm_num)
  have h7 : npot {0} (fun _ => 16 / 27 * 100 ^ 3) (1200 - 4 / 3 * 100 ^ 2) (0 : E3) =
      1200 - 4 / 3 * 100 ^ 2 := by simp [npot]
  rw [h7] at h6
  norm_num at h6 hle
  linarith

end Jellium
