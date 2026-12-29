import Jellium.LimitPotAux1

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-! Auxiliary facts for `exists_limit_potential`, part 2: finite sums of Newtonian kernels. -/

/-- Potential of the charges `a η` at the points `η` of `Y`, plus a constant. -/
noncomputable def lpPot (Y : Finset E3) (a : E3 → ℝ) (c : ℝ) (ξ : E3) : ℝ :=
  ∑ η ∈ Y, a η * (1 / dist ξ η) + c

open Classical in
theorem lpPot_eq_erase (Y : Finset E3) (a : E3 → ℝ) (c : ℝ) (ξ : E3) :
    ∑ η ∈ Y.erase ξ, a η / dist ξ η + c = lpPot Y a c ξ := by
  rw [lpPot, Finset.sum_erase _ (by simp)]
  simp only [mul_one_div]

theorem lpPot_split (Y : Finset E3) (a χ : E3 → ℝ) (c : ℝ) (ξ : E3) :
    lpPot Y a c ξ = lpPot Y (fun η => χ η * a η) 0 ξ + lpPot Y (fun η => (1 - χ η) * a η) c ξ := by
  simp only [lpPot, add_zero]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun η _ => by ring

theorem lpPot_integrableOn (Y : Finset E3) (a : E3 → ℝ) (c : ℝ) (p : E3) (r : ℝ) :
    IntegrableOn (lpPot Y a c) (ball p r) := by
  unfold lpPot
  refine Integrable.add (integrable_finsetSum _ fun η _ => ?_)
    (integrableOn_const measure_ball_lt_top.ne)
  exact (integrableOn_inv_dist p η r).const_mul (a η)

theorem lpPot_locallyIntegrable (Y : Finset E3) (a : E3 → ℝ) (c : ℝ) :
    LocallyIntegrable (lpPot Y a c) := fun p =>
  ⟨ball p 1, ball_mem_nhds p one_pos, lpPot_integrableOn Y a c p 1⟩

theorem lpPot_mean (Y : Finset E3) (a : E3 → ℝ) (c : ℝ) (p : E3) {r : ℝ} (hr : 0 < r)
    (h : ∀ η ∈ Y, a η ≠ 0 → r ≤ dist p η) : ⨍ ξ in ball p r, lpPot Y a c ξ = lpPot Y a c p := by
  have hv : volume.real (ball p r) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne).ne'
  unfold lpPot
  rw [setAverage_eq, integral_add (integrable_finsetSum _ fun η _ =>
      (integrableOn_inv_dist p η r).const_mul (a η)) (integrableOn_const measure_ball_lt_top.ne),
    integral_finsetSum _ fun η _ => (integrableOn_inv_dist p η r).const_mul (a η),
    setIntegral_const, smul_add, smul_smul, inv_mul_cancel₀ hv, one_smul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun η hη => ?_
  rw [integral_const_mul]
  by_cases h0 : a η = 0
  · simp [h0]
  · have := average_inv_dist_eq p η hr (h η hη h0)
    rw [setAverage_eq, smul_eq_mul] at this
    rw [← this, smul_eq_mul]
    ring

theorem lp_integral_inv_dist_le (η : E3) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ ξ in ball (0 : E3) ρ, 1 / dist ξ η ≤ volume.real (ball (0 : E3) ρ) * (3 / (2 * ρ)) := by
  have hv : 0 < volume.real (ball (0 : E3) ρ) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hρ).ne' measure_ball_lt_top.ne
  have := average_inv_dist_le' 0 η hρ
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hv] at this
  exact this

theorem lpPot_integral_le (Y : Finset E3) (a : E3 → ℝ) (ha : ∀ η, 0 ≤ a η) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ ξ in ball (0 : E3) ρ, |lpPot Y a 0 ξ| ≤
      (∑ η ∈ Y, a η) * (volume.real (ball (0 : E3) ρ) * (3 / (2 * ρ))) := by
  have h0 : ∀ ξ, |lpPot Y a 0 ξ| = ∑ η ∈ Y, a η * (1 / dist ξ η) := by
    intro ξ
    rw [lpPot, add_zero, abs_of_nonneg]
    exact Finset.sum_nonneg fun η _ => mul_nonneg (ha η) (by positivity)
  simp only [h0]
  rw [integral_finsetSum _ fun η _ => (integrableOn_inv_dist 0 η ρ).const_mul (a η),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun η _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (lp_integral_inv_dist_le η hρ) (ha η)

theorem lp_integrable_mul {f φ : E3 → ℝ} (hf : LocallyIntegrable f) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : Integrable (fun x => f x * Δ φ x) := by
  have := hf.integrable_smul_right_of_hasCompactSupport (lp_laplacian_continuous hφ)
    (lp_laplacian_hasCompactSupport hc)
  simpa only [smul_eq_mul] using this

theorem lp_locallyIntegrable_inv_dist (η : E3) :
    LocallyIntegrable (fun ξ : E3 => 1 / dist ξ η) := fun p =>
  ⟨ball p 1, ball_mem_nhds p one_pos, integrableOn_inv_dist p η 1⟩

theorem lpPot_laplacian (Y : Finset E3) (a : E3 → ℝ) (c : ℝ) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∫ x, lpPot Y a c x * Δ φ x = -(4 * π) * ∑ η ∈ Y, a η * φ η := by
  have hi : ∀ η, Integrable (fun x => a η * (1 / dist x η * Δ φ x)) := fun η =>
    (lp_integrable_mul (lp_locallyIntegrable_inv_dist η) hφ hc).const_mul _
  have hi2 : Integrable (fun x => c * Δ φ x) :=
    ((lp_laplacian_continuous hφ).integrable_of_hasCompactSupport
      (lp_laplacian_hasCompactSupport hc)).const_mul _
  have e : ∀ x, lpPot Y a c x * Δ φ x = ∑ η ∈ Y, a η * (1 / dist x η * Δ φ x) + c * Δ φ x := by
    intro x
    rw [lpPot, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun η _ => by ring
  simp only [e]
  rw [integral_add (integrable_finsetSum _ fun η _ => hi η) hi2,
    integral_finsetSum _ fun η _ => hi η, integral_const_mul, lp_integral_laplacian hφ hc,
    mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [integral_const_mul, integral_inv_dist_mul_laplacian φ hφ hc η]
  ring

theorem lpPot_continuousAt (Y : Finset E3) (a : E3 → ℝ) (c : ℝ) {x : E3} (hx : x ∉ Y) :
    ContinuousAt (lpPot Y a c) x := by
  unfold lpPot
  refine ContinuousAt.add (tendsto_finsetSum _ fun η hη => ?_) continuousAt_const
  have : dist x η ≠ 0 := dist_ne_zero.2 fun h => hx (h ▸ hη)
  exact continuousAt_const.mul
    (continuousAt_const.div (continuous_id.dist continuous_const).continuousAt this)

open Classical in
/-- Removing the singular term at a charge `z` with weight one. -/
theorem lpPot_tendsto_finitePart (Y : Finset E3) (a : E3 → ℝ) (c : ℝ) {z : E3} (hz : z ∈ Y)
    (ha : a z = 1) :
    Tendsto (fun x => lpPot Y a c x - 1 / dist x z) (𝓝[≠] z) (𝓝 (lpPot Y a c z)) := by
  have e : ∀ x, lpPot Y a c x - 1 / dist x z = lpPot (Y.erase z) a c x := by
    intro x
    rw [lpPot, lpPot, ← Finset.add_sum_erase _ _ hz, ha]
    ring
  have e2 : lpPot Y a c z = lpPot (Y.erase z) a c z := by
    rw [← e]; simp
  simp only [e]
  rw [e2]
  exact (lpPot_continuousAt (Y.erase z) a c (Finset.notMem_erase z Y)).continuousWithinAt

/-! ### The truncated kernel -/

/-- `1/t` for `t ≥ r`, continuous, zero at `0`. -/
noncomputable def lpKer (r t : ℝ) : ℝ := t / (max t r) ^ 2

theorem lpKer_continuous {r : ℝ} (hr : 0 < r) : Continuous (lpKer r) := by
  unfold lpKer
  refine continuous_id.div (by fun_prop) fun t => ?_
  have : 0 < max t r := lt_max_of_lt_right hr
  positivity

theorem lpKer_zero (r : ℝ) : lpKer r 0 = 0 := by simp [lpKer]

theorem lpKer_of_le {r t : ℝ} (hr : 0 < r) (h : r ≤ t) : lpKer r t = 1 / t := by
  have : 0 < t := hr.trans_le h
  rw [lpKer, max_eq_left h]
  field_simp

theorem lpKer_nonneg {r t : ℝ} (ht : 0 ≤ t) : 0 ≤ lpKer r t := by
  unfold lpKer; positivity

theorem lpKer_le {r t : ℝ} (hr : 0 < r) : lpKer r t ≤ 1 / r := by
  have h : 0 < max t r := lt_max_of_lt_right hr
  rw [lpKer, div_le_div_iff₀ (by positivity) hr, one_mul, sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hr.le h.le

theorem lp_ker_uniform (l : Ultrafilter ℕ) {q : ℕ → E3 → ℝ} {χ : E3 → ℝ} {R r : ℝ}
    (hq : TendstoUniformlyOn q (fun _ => 1) l (closedBall 0 R))
    (hχ : Continuous χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1) (hr : 0 < r)
    {ξ : ℕ → E3} {x : E3} (hξ : Tendsto ξ l (𝓝 x)) :
    TendstoUniformlyOn (fun k η => χ η * q k η * lpKer r (dist (ξ k) η))
      (fun η => χ η * lpKer r (dist x η)) l (closedBall 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff] at hq ⊢
  intro ε hε
  have hcont : Continuous (Function.uncurry fun p η : E3 => χ η * lpKer r (dist p η)) := by
    have := lpKer_continuous hr
    fun_prop
  obtain ⟨v, hv, hv2⟩ := (isCompact_closedBall (0 : E3) R).mem_uniformity_of_prod
    (s := univ) hcont.continuousOn (mem_univ x) (Metric.dist_mem_uniformity (half_pos hε))
  rw [nhdsWithin_univ] at hv
  filter_upwards [hq (ε / 2 * r) (by positivity), hξ hv] with k hk1 hk2 η hη
  have a1 := hk1 η hη
  have a2 : dist (χ η * lpKer r (dist (ξ k) η)) (χ η * lpKer r (dist x η)) < ε / 2 :=
    hv2 _ hk2 η hη
  rw [Real.dist_eq] at a1 a2 ⊢
  have b0 : 0 ≤ χ η * lpKer r (dist (ξ k) η) := mul_nonneg (h0 η) (lpKer_nonneg dist_nonneg)
  have b1 : χ η * lpKer r (dist (ξ k) η) ≤ 1 / r := by
    calc _ ≤ 1 * (1 / r) := mul_le_mul (h1 η) (lpKer_le hr) (lpKer_nonneg dist_nonneg) zero_le_one
      _ = 1 / r := one_mul _
  have e : χ η * lpKer r (dist x η) - χ η * q k η * lpKer r (dist (ξ k) η) =
      (χ η * lpKer r (dist (ξ k) η)) * (1 - q k η) -
      (χ η * lpKer r (dist (ξ k) η) - χ η * lpKer r (dist x η)) := by ring
  rw [e]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_of_nonneg b0]
  have b2 : χ η * lpKer r (dist (ξ k) η) * |1 - q k η| ≤ 1 / r * (ε / 2 * r) :=
    mul_le_mul b1 a1.le (abs_nonneg _) (by positivity)
  have b3 : 1 / r * (ε / 2 * r) = ε / 2 := by field_simp
  linarith

end Jellium
