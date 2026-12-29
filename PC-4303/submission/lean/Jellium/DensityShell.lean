import Jellium.Defs

/-!
A bound for the integrals of `|Φ|` over all unit balls gives a bound of order `r²` for the integral
over the shell `r ≤ |x - p| ≤ r + 1`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal

namespace Jellium
namespace Density

lemma vol_ball (p : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball p r) = 4 * π / 3 * r ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  ring

lemma vol_closedBall (p : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall p r) = 4 * π / 3 * r ^ 3 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]
  ring

lemma intOn_ball {Φ : E3 → ℝ} (hΦ : LocallyIntegrable Φ) (p : E3) (r : ℝ) :
    IntegrableOn Φ (closedBall p r) :=
  hΦ.integrableOn_isCompact (isCompact_closedBall p r)

theorem shell_bound {Φ : E3 → ℝ} (hΦ : LocallyIntegrable Φ) {C : ℝ}
    (hC : ∀ p, ∫ x in ball p 1, |Φ x| ≤ C) (p : E3) {r : ℝ} (hr : 1 ≤ r) :
    ∫ x in closedBall p (r + 1) \ ball p r, |Φ x| ≤ 27 * C * r ^ 2 := by
  have hC0 : 0 ≤ C := (integral_nonneg fun x => abs_nonneg _).trans (hC p)
  set S := closedBall p (r + 1) \ ball p r with hS
  set S' := ball p (r + 2) \ closedBall p (r - 1) with hS'
  have hSm : MeasurableSet S := measurableSet_closedBall.diff measurableSet_ball
  have hSm' : MeasurableSet S' := measurableSet_ball.diff measurableSet_closedBall
  have hi : IntegrableOn Φ S := (intOn_ball hΦ p (r + 1)).mono_set sdiff_subset
  -- volume of the thick shell
  have hv : volume.real S' ≤ 4 * π / 3 * (27 * r ^ 2) := by
    rw [hS', measureReal_sdiff (closedBall_subset_ball (by linarith)) measurableSet_closedBall
      measure_ball_lt_top.ne, vol_ball p (by linarith), vol_closedBall p (by linarith),
      ← mul_sub]
    have : 0 < π := Real.pi_pos
    gcongr
    nlinarith
  have hvt : volume S' ≠ ⊤ := (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne
  -- Fubini
  let k : E3 → E3 → ℝ≥0∞ := fun x y => ‖Φ x‖ₑ * (ball x 1).indicator 1 y
  have hk : AEMeasurable (Function.uncurry k) ((volume.restrict S).prod volume) := by
    have h1 : AEMeasurable (fun z : E3 × E3 => ‖Φ z.1‖ₑ) ((volume.restrict S).prod volume) :=
      hi.aestronglyMeasurable.enorm.comp_fst
    have h2 : MeasurableSet {z : E3 × E3 | dist z.2 z.1 < 1} :=
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
    have h3 : Measurable ({z : E3 × E3 | dist z.2 z.1 < 1}.indicator (1 : E3 × E3 → ℝ≥0∞)) :=
      measurable_one.indicator h2
    exact h1.mul h3.aemeasurable
  have h1 : ∫⁻ x in S, ∫⁻ y, k x y = (∫⁻ x in S, ‖Φ x‖ₑ) * ENNReal.ofReal (4 * π / 3) := by
    rw [← lintegral_mul_const'' _ hi.aestronglyMeasurable.enorm]
    refine lintegral_congr fun x => ?_
    have : volume (ball x 1) = ENNReal.ofReal (4 * π / 3) := by
      rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := x) (r := 1)).ne]
      congr 1
      simpa [Measure.real] using vol_ball x zero_le_one
    simp only [k]
    rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_ball),
      lintegral_indicator_one measurableSet_ball, this]
  have h2 : ∀ y, ∫⁻ x in S, k x y ≤ S'.indicator (fun _ => ENNReal.ofReal C) y := by
    intro y
    have h3 : ∀ x, k x y = (ball y 1).indicator (fun x => ‖Φ x‖ₑ) x := by
      intro x
      by_cases h : dist x y < 1
      · have h' : dist y x < 1 := by rwa [dist_comm]
        simp [k, h, h']
      · have h' : ¬ dist y x < 1 := by rwa [dist_comm]
        simp [k, h, h']
    simp_rw [h3]
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
    by_cases hy : y ∈ S'
    · rw [indicator_of_mem hy]
      have hib : IntegrableOn Φ (ball y 1) := (intOn_ball hΦ y 1).mono_set ball_subset_closedBall
      calc ∫⁻ x in ball y 1 ∩ S, ‖Φ x‖ₑ ≤ ∫⁻ x in ball y 1, ‖Φ x‖ₑ :=
            lintegral_mono_set inter_subset_left
        _ = ENNReal.ofReal (∫ x in ball y 1, ‖Φ x‖) :=
            (ofReal_integral_norm_eq_lintegral_enorm hib).symm
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC y)
    · rw [indicator_of_notMem hy]
      have : ball y 1 ∩ S = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => hy ?_
        have h4 : dist x y < 1 := hx.1
        have h5 : dist x p ≤ r + 1 := hx.2.1
        have h6 : r ≤ dist x p := not_lt.1 hx.2.2
        have h7 := dist_triangle_left y p x
        have h8 := dist_triangle x y p
        exact ⟨by rw [mem_ball]; linarith, by rw [mem_closedBall]; linarith⟩
      simp [this]
  have h3 : (∫⁻ x in S, ‖Φ x‖ₑ) * ENNReal.ofReal (4 * π / 3) ≤ ENNReal.ofReal C * volume S' := by
    rw [← h1, lintegral_lintegral_swap hk]
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_indicator hSm', setLIntegral_const]
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvt) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0,
    ENNReal.toReal_ofReal (by positivity)] at h4
  have h5 : ∫ x in S, |Φ x| = (∫⁻ x in S, ‖Φ x‖ₑ).toReal := by
    simpa only [Real.norm_eq_abs] using integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable
  rw [h5]
  have h6 : C * (volume S').toReal ≤ C * (4 * π / 3 * (27 * r ^ 2)) :=
    mul_le_mul_of_nonneg_left hv hC0
  have h7 : 0 < 4 * π / 3 := by positivity
  refine le_of_mul_le_mul_right ?_ h7
  linarith

end Density
end Jellium
