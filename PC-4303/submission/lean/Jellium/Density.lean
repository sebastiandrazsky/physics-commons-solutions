import Jellium.DensityCutoff
import Jellium.DensityShell
import Jellium.LimitPotAux3

/-!
An equilibrium configuration whose potential is bounded in `L¹` over unit balls has density one:
the number of charges in a ball of radius `r ≥ 1` differs from its volume by at most `C' r²`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium
namespace Density

/-- A separated set has finitely many points in every closed ball. -/
theorem finite_inter {X : Set E3} (hs : ∃ δ > 0, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y)
    (p : E3) (r : ℝ) : (X ∩ closedBall p r).Finite := by
  obtain ⟨δ, hδ, h⟩ := hs
  refine (lp_finite hδ h (dist p 0 + r)).subset (inter_subset_inter_right _ fun x hx => ?_)
  rw [mem_closedBall] at hx ⊢
  linarith [dist_triangle x p 0]

/-- The Poisson equation tested with a cut-off function. -/
theorem test_bound {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} (h : IsEquilibrium X Φ μ) {C : ℝ}
    (hC : ∀ p, ∫ x in ball p 1, |Φ x| ≤ C) {K : ℝ} (hK : 0 ≤ K) {p : E3} {r : ℝ} (hr : 1 ≤ r)
    {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (h1 : ∀ x, dist x p ≤ r → χ x = 1)
    (h0 : ∀ x, r + 1 ≤ dist x p → χ x = 0) (hL : ∀ x, |Δ χ x| ≤ K) :
    |∑ᶠ x ∈ X, χ x - ∫ x, χ x| ≤ 27 * K * C * r ^ 2 := by
  have hc : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall p (r + 1)) fun x hx => h0 x ?_
    rw [mem_closedBall, not_le] at hx
    exact hx.le
  set S := closedBall p (r + 1) \ ball p r with hS
  have hSm : MeasurableSet S := measurableSet_closedBall.diff measurableSet_ball
  have hz : ∀ x, x ∉ S → Δ χ x = 0 := by
    intro x hx
    by_cases hxr : dist x p < r
    · have : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hxr)] with y hy
        exact h1 y (mem_ball.1 hy).le
      rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds]
      simp
    · have hx2 : r + 1 < dist x p := by
        by_contra h'
        exact hx ⟨mem_closedBall.2 (not_lt.1 h'), hxr⟩
      have : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
          hx2] with y hy
        exact h0 y (le_of_lt hy)
      rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds]
      simp
  have hi : IntegrableOn Φ S := (intOn_ball h.locallyIntegrable p (r + 1)).mono_set sdiff_subset
  have e1 : ∫ x, Φ x * Δ χ x = ∫ x in S, Φ x * Δ χ x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [hz x hx, mul_zero]
  have e2 : |∫ x, Φ x * Δ χ x| ≤ K * (27 * C * r ^ 2) := by
    rw [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (shell_bound h.locallyIntegrable hC p hr) hK)
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi.abs.const_mul K) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hL x) (abs_nonneg _)
  have e3 := h.poisson χ hχ hc
  have e4 : 4 * π * |∑ᶠ x ∈ X, χ x - ∫ x, χ x| ≤ K * (27 * C * r ^ 2) := by
    rw [← abs_of_pos (show (0 : ℝ) < 4 * π by positivity), ← abs_mul, ← e3, abs_neg]
    exact e2
  have e5 : (1 : ℝ) ≤ 4 * π := by linarith [Real.pi_gt_three]
  have e6 := mul_le_mul_of_nonneg_right e5 (abs_nonneg (∑ᶠ x ∈ X, χ x - ∫ x, χ x))
  linarith

/-- Upper bound for closed balls and lower bound for open balls. -/
theorem count_bounds {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} (h : IsEquilibrium X Φ μ)
    (H : ∃ C, ∀ p, ∫ x in ball p 1, |Φ x| ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (p : E3) (r : ℝ), 1 ≤ r →
      ((X ∩ closedBall p r).ncard : ℝ) ≤ 4 * π / 3 * r ^ 3 + C' * r ^ 2 ∧
      4 * π / 3 * r ^ 3 - C' * r ^ 2 ≤ ((X ∩ ball p r).ncard : ℝ) := by
  obtain ⟨C, hC⟩ := H
  obtain ⟨K, hK, hcut⟩ := exists_cutoff
  have hC0 : 0 ≤ C := (integral_nonneg fun x => abs_nonneg _).trans (hC 0)
  have hπ := Real.pi_pos
  set M := 27 * K * C with hM
  have hM0 : 0 ≤ M := by positivity
  have hfin := finite_inter h.separated
  -- the two one-sided estimates with the cut-off of radius `s`
  have key : ∀ (p : E3) (s : ℝ), 1 ≤ s →
      ((X ∩ closedBall p s).ncard : ℝ) ≤ 4 * π / 3 * (s + 1) ^ 3 + M * s ^ 2 ∧
      4 * π / 3 * s ^ 3 - M * s ^ 2 ≤ ((X ∩ ball p (s + 1)).ncard : ℝ) := by
    intro p s hs
    obtain ⟨χ, hχ, hn, hle, h1, h0, hL⟩ := hcut p s (by linarith)
    have hb := abs_le.1 (test_bound h hC hK hs hχ h1 h0 hL)
    have hc : HasCompactSupport χ := by
      refine HasCompactSupport.intro (isCompact_closedBall p (s + 1)) fun x hx => h0 x ?_
      rw [mem_closedBall, not_le] at hx
      exact hx.le
    have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hc
    have hf2 : (X ∩ ball p (s + 1)).Finite :=
      (hfin p (s + 1)).subset (inter_subset_inter_right _ ball_subset_closedBall)
    have hsum : ∑ᶠ x ∈ X, χ x = ∑ x ∈ hf2.toFinset, χ x := by
      refine finsum_mem_eq_sum_of_inter_support_eq χ ?_
      ext x
      simp only [mem_inter_iff, Function.mem_support, Finite.coe_toFinset, mem_ball]
      refine ⟨fun hx => ⟨⟨hx.1, ?_⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
      by_contra h'
      exact hx.2 (h0 x (not_lt.1 h'))
    have iu : ∫ x, χ x ≤ 4 * π / 3 * (s + 1) ^ 3 := by
      rw [← vol_ball p (by linarith), ← integral_indicator_one measurableSet_ball]
      refine integral_mono hχi
        ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne))
        fun x => ?_
      by_cases hx : x ∈ ball p (s + 1)
      · rw [indicator_of_mem hx]
        exact hle x
      · rw [indicator_of_notMem hx, h0 x (not_lt.1 hx)]
    have il : 4 * π / 3 * s ^ 3 ≤ ∫ x, χ x := by
      rw [← vol_ball p (by linarith), ← integral_indicator_one measurableSet_ball]
      refine integral_mono ((integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne)) hχi fun x => ?_
      by_cases hx : x ∈ ball p s
      · rw [indicator_of_mem hx, h1 x (mem_ball.1 hx).le]
        rfl
      · rw [indicator_of_notMem hx]
        exact hn x
    have su : ∑ᶠ x ∈ X, χ x ≤ ((X ∩ ball p (s + 1)).ncard : ℝ) := by
      rw [hsum, ncard_eq_toFinset_card _ hf2]
      simpa using Finset.sum_le_card_nsmul hf2.toFinset χ 1 fun x _ => hle x
    have sl : ((X ∩ closedBall p s).ncard : ℝ) ≤ ∑ᶠ x ∈ X, χ x := by
      rw [hsum, ncard_eq_toFinset_card _ (hfin p s)]
      have hsub : (hfin p s).toFinset ⊆ hf2.toFinset := by
        intro x hx
        rw [Finite.mem_toFinset] at hx ⊢
        exact ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hn x)
      rw [Finset.sum_congr rfl fun x hx => h1 x (mem_closedBall.1
        ((Finite.mem_toFinset _).1 hx).2)]
      simp
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  refine ⟨M + 28 * π / 3, by positivity, fun p r hr => ⟨?_, ?_⟩⟩
  · refine (key p r hr).1.trans ?_
    have h2 : (r + 1) ^ 3 ≤ r ^ 3 + 7 * r ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * π / 3 by positivity)
    linarith
  · rcases lt_or_ge r 2 with h2 | h2
    · refine le_trans ?_ (Nat.cast_nonneg _)
      have h3 : r ^ 3 ≤ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * π / 3 by positivity)
      have h5 : 0 ≤ M * r ^ 2 := by positivity
      have h6 : 0 ≤ π * r ^ 2 := by positivity
      linarith
    · have h3 := (key p (r - 1) (by linarith)).2
      rw [sub_add_cancel] at h3
      refine le_trans ?_ h3
      have h4 : r ^ 3 - 7 * r ^ 2 ≤ (r - 1) ^ 3 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * π / 3 by positivity)
      have h6 : M * (r - 1) ^ 2 ≤ M * r ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hM0
      linarith

end Density

/-- **Density one.** If `(X, Φ)` is an equilibrium configuration and the integrals of `|Φ|` over all
unit balls have a common bound, then the number of points of `X` in the ball of radius `r ≥ 1`
around any point differs from the volume of the ball by at most `C' r²`. The sets that are counted
are finite, so `ncard` is the true number of points. -/
theorem density_one {X : Set E3} {Φ : E3 → ℝ} (h : IsEquilibrium X Φ 0)
    (H : ∃ C : ℝ, ∀ p : E3, ∫ x in ball p 1, |Φ x| ≤ C) :
    ∃ C' : ℝ, ∀ (p : E3) (r : ℝ), 1 ≤ r → (X ∩ ball p r).Finite ∧
      |((X ∩ ball p r).ncard : ℝ) - 4 * π / 3 * r ^ 3| ≤ C' * r ^ 2 := by
  obtain ⟨C', -, hC'⟩ := Density.count_bounds h H
  refine ⟨C', fun p r hr => ?_⟩
  have hfin := Density.finite_inter h.separated p r
  have hsub : X ∩ ball p r ⊆ X ∩ closedBall p r :=
    inter_subset_inter_right _ ball_subset_closedBall
  obtain ⟨h1, h2⟩ := hC' p r hr
  have h3 : ((X ∩ ball p r).ncard : ℝ) ≤ (X ∩ closedBall p r).ncard := by
    exact_mod_cast ncard_le_ncard hsub hfin
  exact ⟨hfin.subset hsub, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The same for closed balls. -/
theorem density_one_closedBall {X : Set E3} {Φ : E3 → ℝ} (h : IsEquilibrium X Φ 0)
    (H : ∃ C : ℝ, ∀ p : E3, ∫ x in ball p 1, |Φ x| ≤ C) :
    ∃ C' : ℝ, ∀ (p : E3) (r : ℝ), 1 ≤ r → (X ∩ closedBall p r).Finite ∧
      |((X ∩ closedBall p r).ncard : ℝ) - 4 * π / 3 * r ^ 3| ≤ C' * r ^ 2 := by
  obtain ⟨C', -, hC'⟩ := Density.count_bounds h H
  refine ⟨C', fun p r hr => ?_⟩
  have hfin := Density.finite_inter h.separated p r
  obtain ⟨h1, h2⟩ := hC' p r hr
  have h3 : ((X ∩ ball p r).ncard : ℝ) ≤ (X ∩ closedBall p r).ncard := by
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right _ ball_subset_closedBall) hfin
  exact ⟨hfin, abs_le.2 ⟨by linarith, by linarith⟩⟩

end Jellium
