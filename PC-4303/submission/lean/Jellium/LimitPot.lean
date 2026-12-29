import Jellium.LimitSet
import Jellium.Newton
import Jellium.Fundamental
import Jellium.LimitPotAux4

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

open Classical in
/-- Compactness for Newtonian potentials of separated positive charges with a local `L¹` bound.
`W k ξ = ∑ q_k(η)/|ξ-η| + c_k` (the sum omits `ξ` itself). -/
theorem exists_limit_potential (l : Ultrafilter ℕ) (Y : ℕ → Finset E3) (δ : ℝ) (hδ : 0 < δ)
    (hs : ∀ ρ > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ Y k, ∀ y ∈ Y k, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → x ≠ y →
      δ ≤ dist x y)
    (q : ℕ → E3 → ℝ) (hqc : ∀ k, Continuous (q k)) (hq0 : ∀ k η, 0 ≤ q k η)
    (hq : ∀ ρ, TendstoUniformlyOn q (fun _ => 1) l (closedBall 0 ρ))
    (c : ℕ → ℝ) (W : ℕ → E3 → ℝ)
    (hW : ∀ k ξ, W k ξ = ∑ η ∈ (Y k).erase ξ, q k η / dist ξ η + c k)
    (hL : ∀ ρ > 0, ∃ K, ∀ᶠ k in (l : Filter ℕ), ∫ ξ in ball 0 ρ, |W k ξ| ≤ K) :
    ∃ V : E3 → ℝ,
      (∀ ξ ∉ limSet l Y, Tendsto (fun k => W k ξ) l (𝓝 (V ξ))) ∧
      (∀ x ∈ limSet l Y, ∀ η : ℕ → E3, (∀ᶠ k in (l : Filter ℕ), η k ∈ Y k) →
        Tendsto η l (𝓝 x) → Tendsto (fun k => W k (η k)) l (𝓝 (V x))) ∧
      ContinuousOn V (limSet l Y)ᶜ ∧
      (∀ z ∈ limSet l Y, Tendsto (fun x => V x - 1 / dist x z) (𝓝[≠] z) (𝓝 (V z))) ∧
      LocallyIntegrable V ∧
      ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, V x * Δ φ x = -(4 * π) * ∑ᶠ x ∈ limSet l Y, φ x := by
  have hWe : ∀ k, W k = lpPot (Y k) (q k) (c k) := fun k => funext fun ξ => by
    rw [hW k ξ, lpPot_eq_erase]
  simp only [hWe] at hL ⊢
  have hloc := fun R (hR : 0 < R) => lp_local l hδ hs hq0 hq c hL hR
  -- every point is a limit of admissible sequences
  have hseq : ∀ x, ∃ ξ : ℕ → E3, Tendsto ξ l (𝓝 x) ∧
      (x ∉ limSet l Y ∨ ∀ᶠ k in (l : Filter ℕ), ξ k ∈ Y k) := by
    intro x
    by_cases hx : x ∈ limSet l Y
    · obtain ⟨ξ, h1, h2⟩ := lp_exists_seq l hx
      exact ⟨ξ, h1, Or.inr h2⟩
    · exact ⟨fun _ => x, tendsto_const_nhds, Or.inl hx⟩
  have hV : ∀ x, ∃ v : ℝ, ∀ ξ : ℕ → E3, Tendsto ξ l (𝓝 x) →
      (x ∉ limSet l Y ∨ ∀ᶠ k in (l : Filter ℕ), ξ k ∈ Y k) →
      Tendsto (fun k => lpPot (Y k) (q k) (c k) (ξ k)) l (𝓝 v) := by
    intro x
    obtain ⟨P, χ, g, -, -, -, -, h⟩ := hloc (‖x‖ + 1) (by positivity)
    exact ⟨_, h x (lt_add_one _)⟩
  choose V hV using hV
  -- local representation of `V`
  have hrep : ∀ R > 0, ∃ (P : Finset E3) (χ g : E3 → ℝ),
      (P : Set E3) = limSet l Y ∩ closedBall 0 (3 * R) ∧
      (∀ x, ‖x‖ ≤ 2 * R → χ x = 1) ∧ ContinuousOn g (closedBall 0 R) ∧
      (∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ closedBall 0 R →
        ∫ x, g x * Δ φ x = 0) ∧ ∀ x ∈ ball (0 : E3) R, V x = lpPot P χ 0 x + g x := by
    intro R hR
    obtain ⟨P, χ, g, h1, h2, h3, h4, h5⟩ := hloc R hR
    refine ⟨P, χ, g, h1, h2, h3, h4, fun x hx => ?_⟩
    obtain ⟨ξ, hξ, hor⟩ := hseq x
    exact tendsto_nhds_unique (hV x ξ hξ hor) (h5 x (by simpa using hx) ξ hξ hor)
  refine ⟨V, fun ξ hξ => hV ξ _ tendsto_const_nhds (Or.inl hξ),
    fun x _ η h1 h2 => hV x η h2 (Or.inr h1), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨P, χ, g, h1, -, h3, -, h5⟩ := hrep (‖x‖ + 1) (by positivity)
    have hxb : x ∈ ball (0 : E3) (‖x‖ + 1) := by simp
    have hxP : x ∉ P := fun h => hx (by
      have h' : x ∈ (P : Set E3) := h
      rw [h1] at h'
      exact h'.1)
    have hcg : ContinuousAt g x :=
      h3.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hxb) ball_subset_closedBall)
    refine (((lpPot_continuousAt P χ 0 hxP).add hcg).congr ?_).continuousWithinAt
    filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
    exact (h5 y hy).symm
  · intro z hz
    obtain ⟨P, χ, g, h1, h2, h3, -, h5⟩ := hrep (‖z‖ + 1) (by positivity)
    have hzb : z ∈ ball (0 : E3) (‖z‖ + 1) := by simp
    have hzP : z ∈ P := by
      have : z ∈ (P : Set E3) := by
        rw [h1]
        refine ⟨hz, ?_⟩
        rw [mem_closedBall, dist_zero_right]
        linarith [norm_nonneg z]
      exact this
    have hcg : ContinuousAt g z :=
      h3.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hzb) ball_subset_closedBall)
    have hlim := (lpPot_tendsto_finitePart P χ 0 hzP (h2 z (by linarith [norm_nonneg z]))).add
      (hcg.tendsto.mono_left nhdsWithin_le_nhds)
    rw [h5 z hzb]
    refine hlim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzb)] with y hy
    rw [h5 y hy]
    ring
  · intro x
    obtain ⟨P, χ, g, -, -, h3, -, h5⟩ := hrep (‖x‖ + 1) (by positivity)
    have hxb : x ∈ ball (0 : E3) (‖x‖ + 1) := by simp
    refine ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds hxb, ?_⟩
    refine IntegrableOn.congr_fun ?_ (fun y hy => (h5 y hy).symm) measurableSet_ball
    exact (lpPot_integrableOn P χ 0 0 _).add
      ((h3.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
  · intro φ hφ hc
    obtain ⟨R, hR, hsub⟩ : ∃ R > 0, tsupport φ ⊆ ball (0 : E3) R := by
      obtain ⟨R, hR, h⟩ := hc.isBounded.subset_ball_lt 0 0
      exact ⟨R, hR, h⟩
    obtain ⟨P, χ, g, h1, h2, h3, h4, h5⟩ := hrep R hR
    have hz : ∀ x, x ∉ ball (0 : E3) R → Δ φ x = 0 := fun x hx =>
      lp_laplacian_zero fun h => hx (hsub h)
    have hφ0 : ∀ x, x ∉ ball (0 : E3) R → φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
    have hgi : Integrable (fun x => g x * Δ φ x) := by
      rw [← integrableOn_iff_integrable_of_support_subset (s := closedBall (0 : E3) R)]
      · exact (h3.mul (lp_laplacian_continuous hφ).continuousOn).integrableOn_compact
          (isCompact_closedBall _ _)
      · intro x hx
        by_contra hcon
        exact hx (by simp [hz x fun h => hcon (ball_subset_closedBall h)])
    have e : ∀ x, V x * Δ φ x = lpPot P χ 0 x * Δ φ x + g x * Δ φ x := by
      intro x
      by_cases hx : x ∈ ball (0 : E3) R
      · rw [h5 x hx, add_mul]
      · simp [hz x hx]
    simp only [e]
    rw [integral_add (lp_integrable_mul (lpPot_locallyIntegrable P χ 0) hφ hc) hgi,
      h4 φ hφ hc (hsub.trans ball_subset_closedBall), add_zero, lpPot_laplacian P χ 0 hφ hc]
    congr 1
    rw [finsum_mem_eq_sum_of_inter_support_eq (t := P)]
    · refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ ball (0 : E3) R
      · rw [mem_ball, dist_zero_right] at hy
        rw [h2 y (by linarith), one_mul]
      · simp [hφ0 y hy]
    · rw [h1]
      ext y
      simp only [mem_inter_iff, mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨a, b⟩
        refine ⟨⟨a, ?_⟩, b⟩
        by_contra hcon
        refine b (hφ0 y fun h => hcon ?_)
        rw [mem_ball, dist_zero_right] at h
        linarith
      · rintro ⟨⟨a, -⟩, b⟩
        exact ⟨a, b⟩

end Jellium
