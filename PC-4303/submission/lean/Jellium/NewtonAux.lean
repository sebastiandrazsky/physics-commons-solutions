import Jellium.Defs

/-! One- and two-dimensional integrals and cylindrical slicing for Newton's theorem. -/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff

namespace Jellium
namespace NewtonAux

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Radial integral over a disc of radius `s` at height `h`. -/
lemma disc_integral (h : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ r in (0 : ℝ)..s, r * (1 / √(h ^ 2 + r ^ 2)) = √(h ^ 2 + s ^ 2) - |h| := by
  have hc : ContinuousOn (fun r : ℝ => √(h ^ 2 + r ^ 2)) (Icc 0 s) := by fun_prop
  have hd : ∀ r ∈ Ioo (0 : ℝ) s,
      HasDerivAt (fun r : ℝ => √(h ^ 2 + r ^ 2)) (r * (1 / √(h ^ 2 + r ^ 2))) r := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hpos : 0 < h ^ 2 + r ^ 2 := by positivity
    have h1 : HasDerivAt (fun r : ℝ => h ^ 2 + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (h ^ 2)
    convert h1.sqrt hpos.ne' using 1
    have : √(h ^ 2 + r ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp
  have hi : IntervalIntegrable (fun r : ℝ => r * (1 / √(h ^ 2 + r ^ 2))) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
    refine intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun r hr => ?_
    have := hr.1.le
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc hd hi]
  simp [Real.sqrt_sq_eq_abs]

/-- The kernel in cylindrical coordinates. -/
noncomputable def ker (ρ d t r : ℝ) : ℝ :=
  if t ^ 2 + r ^ 2 < ρ ^ 2 then 1 / √((t - d) ^ 2 + r ^ 2) else 0

lemma radial_two (f : ℝ → ℝ) :
    ∫ y : E2, f ‖y‖ = 2 * π * ∫ r in Ioi (0 : ℝ), r * f r := by
  rw [integral_fun_norm_addHaar volume f]
  have : (volume : Measure E2).real (ball 0 1) = π := by
    simp [Measure.real, Real.pi_pos.le]
  rw [this]
  simp [mul_assoc]

lemma inner_integral (ρ d t : ℝ) :
    ∫ y : E2, ker ρ d t ‖y‖ =
      if t ^ 2 < ρ ^ 2 then 2 * π * (√(ρ ^ 2 + d ^ 2 - 2 * t * d) - |t - d|) else 0 := by
  rw [radial_two (ker ρ d t)]
  split_ifs with ht
  · congr 1
    set s := √(ρ ^ 2 - t ^ 2) with hs
    have hs2 : s ^ 2 = ρ ^ 2 - t ^ 2 := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have h1 : ∫ r in Ioi (0 : ℝ), r * ker ρ d t r =
        ∫ r in Ioi (0 : ℝ), (Iio s).indicator (fun r => r * (1 / √((t - d) ^ 2 + r ^ 2))) r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : (0 : ℝ) < r := hr
      by_cases h : r < s
      · have : t ^ 2 + r ^ 2 < ρ ^ 2 := by nlinarith
        simp [ker, h, this]
      · have : ¬ t ^ 2 + r ^ 2 < ρ ^ 2 := by push Not at h ⊢; nlinarith
        simp [ker, h, this]
    rw [h1, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs0, disc_integral _ hs0]
    congr 2
    rw [hs2]; ring
  · have : ∀ r, ker ρ d t r = 0 := fun r => by
      have : ¬ t ^ 2 + r ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg r]
      simp [ker, this]
    simp [this]

/-- Splitting of `ℝ³` as `ℝ × ℝ²`. -/
noncomputable def split : E3 ≃ᵐ ℝ × E2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

lemma split_mp : MeasurePreserving split (volume : Measure E3) volume := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact h3.comp (h2.comp h1)

lemma split_fst (ξ : E3) : (split ξ).1 = ξ 0 := rfl

lemma split_snd (ξ : E3) : ‖(split ξ).2‖ ^ 2 = ξ 1 ^ 2 + ξ 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rfl

lemma ker_split (ρ d : ℝ) (hρ : 0 < ρ) (ξ : E3) :
    ker ρ d (split ξ).1 ‖(split ξ).2‖ =
      (ball (0 : E3) ρ).indicator (fun ξ => 1 / dist ξ (EuclideanSpace.single 0 d)) ξ := by
  have hd : dist ξ (EuclideanSpace.single 0 d) = √((ξ 0 - d) ^ 2 + (ξ 1 ^ 2 + ξ 2 ^ 2)) := by
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_three, Real.dist_eq, sq_abs, add_assoc]
  have hm : ξ ∈ ball (0 : E3) ρ ↔ ξ 0 ^ 2 + (ξ 1 ^ 2 + ξ 2 ^ 2) < ρ ^ 2 := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hρ.le, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, add_assoc]
  rw [ker, split_snd, split_fst]
  by_cases h : ξ ∈ ball (0 : E3) ρ
  · rw [ite_eq_left (hm.1 h), indicator_of_mem h, hd]
  · rw [ite_eq_right (fun h' => h (hm.2 h')), indicator_of_notMem h]

/-- Integral over a ball centred at `0`, singularity on the first axis. -/
lemma integral_axis {ρ : ℝ} (hρ : 0 < ρ) (d : ℝ)
    (hint : IntegrableOn (fun ξ : E3 => 1 / dist ξ (EuclideanSpace.single 0 d)) (ball 0 ρ)) :
    ∫ ξ in ball (0 : E3) ρ, 1 / dist ξ (EuclideanSpace.single 0 d) =
      2 * π * ∫ t in (-ρ)..ρ, (√(ρ ^ 2 + d ^ 2 - 2 * t * d) - |t - d|) := by
  have hi : Integrable (fun p : ℝ × E2 => ker ρ d p.1 ‖p.2‖) (volume.prod volume) := by
    have := (split_mp.integrable_comp_emb split.measurableEmbedding
      (g := fun p : ℝ × E2 => ker ρ d p.1 ‖p.2‖)).1 ?_
    · exact this
    · refine (integrable_indicator_iff measurableSet_ball).2 hint |>.congr ?_
      exact .of_forall fun ξ => (ker_split ρ d hρ ξ).symm
  rw [← integral_indicator measurableSet_ball]
  calc _ = ∫ ξ : E3, (fun p : ℝ × E2 => ker ρ d p.1 ‖p.2‖) (split ξ) :=
        integral_congr_ae (.of_forall fun ξ => (ker_split ρ d hρ ξ).symm)
    _ = ∫ p : ℝ × E2, ker ρ d p.1 ‖p.2‖ :=
        split_mp.integral_comp split.measurableEmbedding (fun p : ℝ × E2 => ker ρ d p.1 ‖p.2‖)
    _ = ∫ t : ℝ, ∫ y : E2, ker ρ d t ‖y‖ := integral_prod _ hi
    _ = ∫ t : ℝ, (Ioo (-ρ) ρ).indicator
          (fun t => 2 * π * (√(ρ ^ 2 + d ^ 2 - 2 * t * d) - |t - d|)) t := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [inner_integral]
        by_cases h : t ∈ Ioo (-ρ) ρ
        · rw [indicator_of_mem h, ite_eq_left (sq_lt_sq' h.1 h.2)]
        · rw [indicator_of_notMem h, ite_eq_right]
          exact fun h' => h (abs_lt_of_sq_lt_sq' h' hρ.le)
    _ = _ := by
        rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]

lemma integral_abs_sub {ρ d : ℝ} (hρ : 0 < ρ) :
    ∫ t in (-ρ)..ρ, |t - d| = ((ρ - d) * |ρ - d| + (ρ + d) * |ρ + d|) / 2 := by
  have hd : ∀ t ∈ Ioo (-ρ) ρ \ {d}, HasDerivAt (fun t => (t - d) * |t - d| / 2) |t - d| t := by
    intro t ht
    have h0 : t - d ≠ 0 := sub_ne_zero.2 ht.2
    have h1 : HasDerivAt (fun t : ℝ => t - d) 1 t := (hasDerivAt_id t).sub_const d
    have h2 := ((h1.mul ((hasDerivAt_abs h0).comp t h1)).div_const 2)
    refine HasDerivAt.congr_deriv h2 ?_
    simp only [Function.comp_apply]
    rcases lt_or_gt_of_ne h0 with h | h
    · rw [abs_of_neg h, sign_neg h, SignType.coe_neg_one]; ring
    · rw [abs_of_pos h, sign_pos h, SignType.coe_one]; ring
  rw [integral_eq_of_hasDerivAt_off_countable_of_le (fun t => (t - d) * |t - d| / 2) _
    (by linarith) (countable_singleton d) (by fun_prop) hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [show -ρ - d = -(ρ + d) by ring, abs_neg]
  ring

lemma integral_sqrt {ρ d : ℝ} (hρ : 0 < ρ) (hd0 : 0 < d) :
    ∫ t in (-ρ)..ρ, √(ρ ^ 2 + d ^ 2 - 2 * t * d) = ((ρ + d) ^ 3 - |ρ - d| ^ 3) / (3 * d) := by
  have hd : ∀ t ∈ Ioo (-ρ) ρ, HasDerivAt
      (fun t => -((ρ ^ 2 + d ^ 2 - 2 * t * d) * √(ρ ^ 2 + d ^ 2 - 2 * t * d)) / (3 * d))
      (√(ρ ^ 2 + d ^ 2 - 2 * t * d)) t := by
    intro t ht
    have hpos : 0 < ρ ^ 2 + d ^ 2 - 2 * t * d := by nlinarith [ht.2, sq_nonneg (ρ - d)]
    have h1 : HasDerivAt (fun t : ℝ => ρ ^ 2 + d ^ 2 - 2 * t * d) (-(2 * d)) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).mul_const d).const_sub (ρ ^ 2 + d ^ 2)
    convert ((h1.mul (h1.sqrt hpos.ne')).neg).div_const (3 * d) using 1
    have h2 : √(ρ ^ 2 + d ^ 2 - 2 * t * d) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have h3 := Real.sq_sqrt hpos.le
    set u := √(ρ ^ 2 + d ^ 2 - 2 * t * d)
    rw [← h3]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) (by fun_prop) hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : √(ρ ^ 2 + d ^ 2 - 2 * ρ * d) = |ρ - d| := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; ring
  have h2 : √(ρ ^ 2 + d ^ 2 - 2 * -ρ * d) = ρ + d := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ + d)]; congr 1; ring
  rw [h1, h2]
  have h3 : |ρ - d| ^ 3 = (ρ - d) ^ 2 * |ρ - d| := by rw [pow_succ, sq_abs]
  rw [h3]
  ring

/-- Outside the ball. -/
lemma line_outside {ρ d : ℝ} (hρ : 0 < ρ) (h : ρ ≤ d) :
    ∫ t in (-ρ)..ρ, (√(ρ ^ 2 + d ^ 2 - 2 * t * d) - |t - d|) = 2 * ρ ^ 3 / (3 * d) := by
  have hd : 0 < d := hρ.trans_le h
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_sqrt hρ hd, integral_abs_sub hρ,
    abs_of_nonpos (by linarith : ρ - d ≤ 0), abs_of_pos (by linarith : 0 < ρ + d)]
  field_simp
  ring

/-- Inside the ball. -/
lemma line_inside {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) (h : d ≤ ρ) :
    ∫ t in (-ρ)..ρ, (√(ρ ^ 2 + d ^ 2 - 2 * t * d) - |t - d|) = ρ ^ 2 - d ^ 2 / 3 := by
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_abs_sub hρ,
    abs_of_nonneg (by linarith : 0 ≤ ρ - d), abs_of_pos (by linarith : 0 < ρ + d)]
  rcases hd.eq_or_lt with rfl | hd
  · simp [Real.sqrt_sq hρ.le]
    ring
  · rw [integral_sqrt hρ hd, abs_of_nonneg (by linarith : 0 ≤ ρ - d)]
    field_simp
    ring

end NewtonAux
end Jellium
