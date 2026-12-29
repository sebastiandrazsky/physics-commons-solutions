import Jellium.Defs
import Jellium.NewtonAux

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

theorem integrableOn_inv_dist (c η : E3) (ρ : ℝ) :
    IntegrableOn (fun ξ => 1 / dist ξ η) (ball c ρ) := by
  have h0 : LocallyIntegrable (fun x : E3 => 1 / ‖x‖) := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp) ?_ ?_
    · refine .of_forall fun x => ?_
      rw [Real.rpow_neg_one, one_mul, one_div, norm_inv, norm_norm]
    · exact (measurable_const.div measurable_norm).aestronglyMeasurable
  have h1 : IntegrableOn (fun x : E3 => 1 / ‖x‖) (ball (c - η) ρ) :=
    (h0.integrableOn_isCompact (isCompact_closedBall (c - η) ρ)).mono_set ball_subset_closedBall
  have h2 := ((measurePreserving_sub_right volume η).integrableOn_comp_preimage
    (measurableEmbedding_subRight η)).2 h1
  have h3 : (fun ξ : E3 => ξ - η) ⁻¹' ball (c - η) ρ = ball c ρ := by
    ext ξ; simp
  rw [h3] at h2
  exact h2.congr (.of_forall fun ξ => by simp [dist_eq_norm])

namespace NewtonAux

/-- The potential of a ball depends only on the distance to the centre. -/
lemma integral_ball (c η : E3) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ ξ in ball c ρ, 1 / dist ξ η = 2 * π * ∫ t in (-ρ)..ρ,
      (√(ρ ^ 2 + dist c η ^ 2 - 2 * t * dist c η) - |t - dist c η|) := by
  set d := dist c η with hd
  set w : E3 := EuclideanSpace.single 0 d with hw
  have hn : ‖η - c‖ = ‖w‖ := by
    have : ‖w‖ = ‖d‖ := by simp [hw]
    rw [this, Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
  set L : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ ((η - c) - w))ᗮ.reflection with hL
  have hLv : L (η - c) = w := Submodule.reflection_sub hn
  have hmp : MeasurePreserving (fun ξ : E3 => L (ξ - c)) :=
    L.measurePreserving.comp (measurePreserving_sub_right volume c)
  have hme : MeasurableEmbedding (fun ξ : E3 => L (ξ - c)) :=
    L.toHomeomorph.measurableEmbedding.comp (measurableEmbedding_subRight c)
  have hpre : (fun ξ : E3 => L (ξ - c)) ⁻¹' ball 0 ρ = ball c ρ := by
    ext ξ
    rw [mem_preimage, mem_ball_zero_iff, L.norm_map, mem_ball_iff_norm]
  have hdist : ∀ ξ : E3, dist (L (ξ - c)) w = dist ξ η := fun ξ => by
    rw [← hLv, L.dist_map, dist_sub_right]
  rw [← integral_axis hρ d (integrableOn_inv_dist _ _ _),
    ← hmp.setIntegral_preimage_emb hme (fun ξ => 1 / dist ξ w), hpre]
  simp only [hdist]

lemma average_ball (c η : E3) {ρ : ℝ} (hρ : 0 < ρ) :
    ⨍ ξ in ball c ρ, 1 / dist ξ η = (3 / (2 * ρ ^ 3)) * ∫ t in (-ρ)..ρ,
      (√(ρ ^ 2 + dist c η ^ 2 - 2 * t * dist c η) - |t - dist c η|) := by
  have hv : (volume : Measure E3).real (ball c ρ) = ρ ^ 3 * (π * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal (by positivity)]
  rw [setAverage_eq, integral_ball c η hρ, hv, smul_eq_mul]
  have := Real.pi_pos.ne'
  field_simp
  ring

lemma average_inside (c η : E3) {ρ : ℝ} (hρ : 0 < ρ) (h : dist c η ≤ ρ) :
    ⨍ ξ in ball c ρ, 1 / dist ξ η = (3 / (2 * ρ ^ 3)) * (ρ ^ 2 - dist c η ^ 2 / 3) := by
  rw [average_ball c η hρ, line_inside hρ dist_nonneg h]

end NewtonAux

open NewtonAux

/-- Newton: the mean of `1/|ξ-η|` over a ball not containing `η` is the value at the centre. -/
theorem average_inv_dist_eq (c η : E3) {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ dist c η) :
    ⨍ ξ in ball c ρ, 1 / dist ξ η = 1 / dist c η := by
  have hd : 0 < dist c η := hρ.trans_le h
  rw [average_ball c η hρ, line_outside hρ h]
  field_simp

theorem average_inv_dist_le (c η : E3) {ρ : ℝ} (hρ : 0 < ρ) (h : c ≠ η) :
    ⨍ ξ in ball c ρ, 1 / dist ξ η ≤ 1 / dist c η := by
  rcases le_total ρ (dist c η) with h' | h'
  · exact (average_inv_dist_eq c η hρ h').le
  · have hd : 0 < dist c η := dist_pos.2 h
    rw [average_inside c η hρ h', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hd]
    nlinarith [mul_nonneg (sq_nonneg (ρ - dist c η)) (by positivity : 0 ≤ 2 * ρ + dist c η)]

theorem average_inv_dist_le' (c η : E3) {ρ : ℝ} (hρ : 0 < ρ) :
    ⨍ ξ in ball c ρ, 1 / dist ξ η ≤ 3 / (2 * ρ) := by
  rcases le_total ρ (dist c η) with h' | h'
  · rw [average_inv_dist_eq c η hρ h', div_le_div_iff₀ (hρ.trans_le h') (by positivity)]
    linarith
  · rw [average_inside c η hρ h', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hρ.le (sq_nonneg (dist c η))]

end Jellium
