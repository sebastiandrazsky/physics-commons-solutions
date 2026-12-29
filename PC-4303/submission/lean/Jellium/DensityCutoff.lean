import Jellium.FundamentalAux

/-!
Smooth cut-offs that are `1` on `closedBall p r`, `0` outside `ball p (r + 1)`, and whose Laplacian
is bounded by a constant that depends neither on `p` nor on `r`.
They are convolutions of the indicator of `ball p (r + 1/2)` with a fixed bump function.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff Convolution
open Laplacian

namespace Jellium
namespace Density

/-- Convolution of the indicator function of `B` with `g`. -/
noncomputable def cv (B : Set E3) (g : E3 → ℝ) : E3 → ℝ :=
  (B.indicator fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

lemma cv_apply (B : Set E3) (g : E3 → ℝ) (x : E3) :
    cv B g x = ∫ t, B.indicator (fun _ => (1 : ℝ)) (x - t) * g t := by
  rw [cv, convolution_lsmul_swap]
  rfl

lemma locInt_ind {B : Set E3} (hB : MeasurableSet B) :
    LocallyIntegrable (B.indicator fun _ => (1 : ℝ)) :=
  (locallyIntegrable_const (1 : ℝ)).indicator hB

lemma cv_contDiff {B : Set E3} (hB : MeasurableSet B) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : ContDiff ℝ ∞ (cv B g) :=
  hc.contDiff_convolution_right _ (locInt_ind hB) hg

lemma pd_cv {B : Set E3} (hB : MeasurableSet B) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i : Fin 3) : Fund.pd (cv B g) i = cv B (Fund.pd g i) := by
  funext x
  have h1 := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (locInt_ind hB)
    (hg.of_le (by simp)) x
  unfold Fund.pd cv
  rw [h1.fderiv, convolution_precompR_apply _ (locInt_ind hB) (hc.fderiv ℝ)
    (hg.continuous_fderiv (by simp))]

lemma abs_cv_le {B : Set E3} {g : E3 → ℝ} (hg : Integrable g) (x : E3) :
    |cv B g x| ≤ ∫ t, |g t| := by
  rw [cv_apply, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg.abs (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases h : x - t ∈ B <;> simp [h]

/-- The cut-off functions. -/
theorem exists_cutoff : ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : E3) (r : ℝ), 0 < r → ∃ χ : E3 → ℝ,
    ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ (∀ x, dist x p ≤ r → χ x = 1) ∧
    (∀ x, r + 1 ≤ dist x p → χ x = 0) ∧ ∀ x, |Δ χ x| ≤ K := by
  let b : ContDiffBump (0 : E3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let η : E3 → ℝ := b.normed volume
  have hη : ContDiff ℝ ∞ η := b.contDiff_normed
  have hc : HasCompactSupport η := b.hasCompactSupport_normed
  have hη0 : ∀ t, 0 ≤ η t := b.nonneg_normed
  have hη1 : ∫ t, η t = 1 := b.integral_normed
  have hηi : Integrable η := b.integrable_normed
  have hηs : ∀ t, η t ≠ 0 → ‖t‖ < 1 / 2 := fun t ht => by
    have : t ∈ Function.support η := ht
    rw [b.support_normed_eq] at this
    exact mem_ball_zero_iff.1 this
  refine ⟨∑ i, ∫ t, |Fund.pd (Fund.pd η i) i t|,
    Finset.sum_nonneg fun i _ => integral_nonneg fun t => abs_nonneg _, fun p r hr => ?_⟩
  have hB : MeasurableSet (ball p (r + 1 / 2)) := measurableSet_ball
  refine ⟨cv (ball p (r + 1 / 2)) η, cv_contDiff hB hη hc, fun x => ?_, fun x => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x => ?_⟩
  · rw [cv_apply]
    exact integral_nonneg fun t => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (hη0 t)
  · refine (le_abs_self _).trans ((abs_cv_le hηi x).trans ?_)
    simp_rw [abs_of_nonneg (hη0 _)]
    exact hη1.le
  · rw [cv_apply]
    refine Eq.trans ?_ hη1
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : η t = 0
    · simp [ht]
    · have h1 := hηs t ht
      have h2 : x - t ∈ ball p (r + 1 / 2) := by
        rw [mem_ball]
        have h3 := dist_triangle (x - t) x p
        have h4 : dist (x - t) x = ‖t‖ := by simp
        linarith
      change (ball p (r + 1 / 2)).indicator _ (x - t) * η t = η t
      rw [indicator_of_mem h2, one_mul]
  · rw [cv_apply]
    refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
    by_cases ht : η t = 0
    · simp [ht]
    · have h1 := hηs t ht
      have h2 : x - t ∉ ball p (r + 1 / 2) := by
        rw [mem_ball]
        have h3 := dist_triangle x (x - t) p
        have h4 : dist x (x - t) = ‖t‖ := by simp
        linarith
      change (ball p (r + 1 / 2)).indicator _ (x - t) * η t = 0
      rw [indicator_of_notMem h2, zero_mul]
  · rw [Fund.lap_apply (cv_contDiff hB hη hc)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h1 := Fund.pd_contDiff hη i
    have h2 := Fund.pd_support hc i
    rw [pd_cv hB hη hc, pd_cv hB h1 h2]
    exact abs_cv_le ((Fund.pd_contDiff h1 i).continuous.integrable_of_hasCompactSupport
      (Fund.pd_support h2 i)) x

end Density
end Jellium
