import Jellium.Defs

/-! Green's identity against a test function, and the regularized Newton kernel. -/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium
namespace Fund

/-- Standard basis vector of `ℝ³`. -/
noncomputable abbrev ee (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- First partial derivative. -/
noncomputable def pd (φ : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ := fderiv ℝ φ x (ee i)

lemma pd_contDiff {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) : ContDiff ℝ ∞ (pd φ i) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma pd_support {φ : E3 → ℝ} (hc : HasCompactSupport φ) (i : Fin 3) :
    HasCompactSupport (pd φ i) := hc.fderiv_apply (𝕜 := ℝ) (ee i)

lemma pd_hasLineDerivAt {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) (x : E3) :
    HasLineDerivAt ℝ φ (pd φ i x) x (ee i) :=
  ((hφ.differentiable (by simp)) x).hasFDerivAt.hasLineDerivAt _

lemma lap_apply {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : E3) :
    Δ φ x = ∑ i, pd (pd φ i) i x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have h2 : pd (pd φ i) i x = fderiv ℝ (fderiv ℝ φ) x (ee i) (ee i) := by
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h2, iteratedFDeriv_two_apply]
  simp

lemma lap_continuous {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (Δ φ) := by
  have : Δ φ = fun x => ∑ i, pd (pd φ i) i x := funext (lap_apply hφ)
  rw [this]
  exact continuous_finsetSum _ fun i _ => (pd_contDiff (pd_contDiff hφ i) i).continuous

lemma lap_support {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    HasCompactSupport (Δ φ) := by
  refine hc.mono' fun x hx => ?_
  by_contra h
  apply hx
  rw [lap_apply hφ]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : tsupport (pd (pd φ i) i) ⊆ tsupport φ :=
    (tsupport_fderiv_apply_subset ℝ (ee i)).trans (tsupport_fderiv_apply_subset ℝ (ee i))
  exact image_eq_zero_of_notMem_tsupport fun hh => h (h1 hh)

lemma parts {f f' g : E3 → ℝ} (i : Fin 3) (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ x, HasLineDerivAt ℝ f (f' x) x (ee i)) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    ∫ x, f x * pd g i x = - ∫ x, f' x * g x := by
  have hgc := hg.continuous
  have hpc := (pd_contDiff hg i).continuous
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := ee i)
    ((hf'.mul hgc).integrable_of_hasCompactSupport hc.mul_left)
    ((hf.mul hpc).integrable_of_hasCompactSupport (pd_support hc i).mul_left)
    ((hf.mul hgc).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hd x) (fun x _ => pd_hasLineDerivAt hg i x)

/-- Integration by parts, twice. -/
lemma green {u : E3 → ℝ} {u' u'' : Fin 3 → E3 → ℝ} (hu : Continuous u)
    (hu' : ∀ i, Continuous (u' i)) (hu'' : ∀ i, Continuous (u'' i))
    (h1 : ∀ i x, HasLineDerivAt ℝ u (u' i x) x (ee i))
    (h2 : ∀ i x, HasLineDerivAt ℝ (u' i) (u'' i x) x (ee i))
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, u x * Δ φ x = ∫ x, (∑ i, u'' i x) * φ x := by
  have hp i := pd_contDiff hφ i
  simp only [lap_apply hφ, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [parts i hu (hu' i) (h1 i) (hp i) (pd_support hc i),
      parts i (hu' i) (hu'' i) (h2 i) hφ hc, neg_neg]
  · exact fun i _ => ((hu'' i).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun i _ => (hu.mul (pd_contDiff (hp i) i).continuous).integrable_of_hasCompactSupport
      (pd_support (pd_support hc i) i).mul_left

/-- Derivative of a coordinate along a basis vector. -/
lemma line_coord (i : Fin 3) (x y : E3) :
    HasLineDerivAt ℝ (fun z : E3 => (z - y) i) 1 x (ee i) := by
  have : HasDerivAt (fun t : ℝ => x i + t - y i) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x i)).sub_const (y i)
  refine HasDerivAt.congr_deriv (this.congr_of_eventuallyEq (.of_forall fun t => ?_)) rfl
  simp

/-- Derivative of the squared distance along a basis vector. -/
lemma line_normSq (i : Fin 3) (x y : E3) :
    HasLineDerivAt ℝ (fun z : E3 => ‖z - y‖ ^ 2) (2 * (x - y) i) x (ee i) := by
  have h : HasFDerivAt (fun z : E3 => ‖z - y‖ ^ 2) _ x :=
    ((hasFDerivAt_id x).sub_const y).norm_sq
  convert h.hasLineDerivAt (ee i) using 1
  simp [EuclideanSpace.inner_single_right]

end Fund
end Jellium
