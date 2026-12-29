import Jellium.Estimates
import Jellium.LimitPot
import Jellium.LimitAux1

/-!
The limit potential `Φ = V + (2π/3)|ξ|²` along an ultrafilter, and its Poisson equation.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

theorem limit_laplacian_continuous {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (Δ φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h : Continuous (iteratedFDeriv ℝ 2 φ) := hφ.continuous_iteratedFDeriv (by norm_cast)
  fun_prop

theorem limit_laplacian_hasCompactSupport {φ : E3 → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (Δ φ) := by
  refine HasCompactSupport.intro hc fun x hx => ?_
  have h : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]
  simp

theorem limit_integrable_mul {f φ : E3 → ℝ} (hf : LocallyIntegrable f) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : Integrable (fun x => f x * Δ φ x) := by
  have := hf.integrable_smul_right_of_hasCompactSupport (limit_laplacian_continuous hφ)
    (limit_laplacian_hasCompactSupport hc)
  simpa only [smul_eq_mul] using this

/-- The background term in the Poisson equation. -/
theorem poisson_add_background {V : E3 → ℝ} (hV : LocallyIntegrable V) {S : Set E3} {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h : ∫ x, V x * Δ φ x = -(4 * π) * ∑ᶠ x ∈ S, φ x) :
    -∫ x, (V x + 2 * π / 3 * ‖x‖ ^ 2) * Δ φ x = 4 * π * (∑ᶠ x ∈ S, φ x - ∫ x, φ x) := by
  have hq : LocallyIntegrable (fun x : E3 => ‖x‖ ^ 2) :=
    (continuous_norm.pow 2).locallyIntegrable
  have h1 : ∀ x : E3, (V x + 2 * π / 3 * ‖x‖ ^ 2) * Δ φ x
      = V x * Δ φ x + 2 * π / 3 * (‖x‖ ^ 2 * Δ φ x) := fun x => by ring
  simp_rw [h1]
  rw [integral_add (limit_integrable_mul hV hφ hc)
    ((limit_integrable_mul hq hφ hc).const_mul _), integral_const_mul, h,
    integral_normSq_mul_laplacian φ hφ hc]
  ring

/-- Positions of the charges in the charts. -/
noncomputable def pts (n : ℕ → ℝ) (a : ℕ → E4) (T : ℕ → E3 →ₗᵢ[ℝ] E4) (X : ℕ → Finset E4) :
    ℕ → Finset E3 := fun k => pull (n k) (a k) (T k) (X k)

section
variable {l : Ultrafilter ℕ} {n : ℕ → ℝ} {X : ℕ → Finset E4} {a : ℕ → E4}
  {T : ℕ → E3 →ₗᵢ[ℝ] E4}

theorem eventually_mem_pts (hn : Tendsto n l atTop) (ha : ∀ k, ‖a k‖ = n k)
    (hT : ∀ k, IsFrame (a k) (T k)) :
    ∀ᶠ k in (l : Filter ℕ), ∀ ξ, ξ ∈ pts n a T X k ↔ chart (n k) (a k) (T k) ξ ∈ X k := by
  filter_upwards [hn.eventually_gt_atTop 0] with k hk ξ
  exact mem_pull hk (ha k) (hT k)

/-- Separation of the charges in the charts. -/
theorem pts_separated (hn : Tendsto n l atTop) (ha : ∀ k, ‖a k‖ = n k)
    (hT : ∀ k, IsFrame (a k) (T k)) {δ : ℝ}
    (hs : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ X k, ∀ y ∈ X k, x ≠ y → δ ≤ dist x y) :
    ∀ ρ > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ pts n a T X k, ∀ y ∈ pts n a T X k,
      ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → x ≠ y → δ ≤ dist x y := by
  intro ρ _
  filter_upwards [hs, eventually_mem_pts (X := X) hn ha hT, hn.eventually_gt_atTop 0]
    with k h1 h2 h3 x hx y hy _ _ hxy
  exact (h1 _ ((h2 x).1 hx) _ ((h2 y).1 hy)
    fun h => hxy (chart_injective h3 (ha k) (hT k) h)).trans (dist_chart_le h3 (ha k) (hT k) x y)

/-- A point is not in the limit set exactly when eventually no charge sits there or nearby; we
need only that no charge sits there. -/
theorem eventually_notMem_pts {x : E3} (hx : x ∉ limSet l (pts n a T X)) :
    ∀ᶠ k in (l : Filter ℕ), x ∉ pts n a T X k := by
  rw [Ultrafilter.eventually_not]
  intro h
  refine hx fun ε hε => h.mono fun k hk => ⟨x, hk, ?_⟩
  rwa [dist_self]

/-- The limit potential. -/
theorem exists_limit_phi (hn : Tendsto n l atTop) (hX : ∀ k, IsGround (n k) (X k))
    (haX : ∀ k, a k ∈ X k) (hT : ∀ k, IsFrame (a k) (T k)) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ X k, ∀ y ∈ X k, x ≠ y → δ ≤ dist x y) :
    ∃ Φ : E3 → ℝ,
      (∀ ξ ∉ limSet l (pts n a T X),
        Tendsto (fun k => potS (n k) (X k) (chart (n k) (a k) (T k) ξ)) l (𝓝 (Φ ξ))) ∧
      (∀ x ∈ limSet l (pts n a T X), ∀ η : ℕ → E3,
        (∀ᶠ k in (l : Filter ℕ), η k ∈ pts n a T X k) → Tendsto η l (𝓝 x) →
        Tendsto (fun k => potS (n k) (X k) (chart (n k) (a k) (T k) (η k))) l (𝓝 (Φ x))) ∧
      ContinuousOn Φ (limSet l (pts n a T X))ᶜ ∧
      (∀ z ∈ limSet l (pts n a T X),
        Tendsto (fun x => Φ x - 1 / dist x z) (𝓝[≠] z) (𝓝 (Φ z))) ∧
      LocallyIntegrable Φ ∧
      ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        -∫ x, Φ x * Δ φ x = 4 * π * (∑ᶠ x ∈ limSet l (pts n a T X), φ x - ∫ x, φ x) := by
  classical
  have ha : ∀ k, ‖a k‖ = n k := fun k => (hX k).1 _ (haX k)
  set Y := pts n a T X with hY
  set c : ℕ → ℝ := fun k => (if -a k ∈ X k then 1 / (2 * n k) else 0) - muS (n k) with hc
  set W : ℕ → E3 → ℝ := fun k ξ =>
    ∑ η ∈ (Y k).erase ξ, mfac (n k) η / dist ξ η + c k with hW
  have hWe : ∀ᶠ k in (l : Filter ℕ), W k = chartPot (n k) (a k) (T k) (X k) := by
    filter_upwards [hn.eventually_gt_atTop 0] with k hk
    funext ξ
    rw [chartPot_eq hk (ha k) (hT k) (hX k).1 ξ]
    simp only [hW, hc, hY, pts]
    ring
  obtain ⟨V, hV1, hV2, hV3, hV4, hV5, hV6⟩ := exists_limit_potential l Y δ hδ
    (pts_separated hn ha hT hs) (fun k => mfac (n k)) (fun k => continuous_mfac _)
    (fun k η => (mfac_pos _ _).le) (fun ρ => tendsto_mfac hn ρ) c W (fun k ξ => rfl) (by
      intro ρ hρ
      obtain ⟨K, hK⟩ := chartPot_L1_bound ρ hρ
      refine ⟨K, ?_⟩
      filter_upwards [hWe, hn.eventually_ge_atTop 1] with k h1 h2
      rw [h1]
      exact (hK (n k) h2 (X k) (hX k) (a k) (haX k) (T k) (hT k)).2)
  have key : ∀ (η : ℕ → E3) (x : E3), Tendsto η l (𝓝 x) →
      Tendsto (fun k => W k (η k)) l (𝓝 (V x)) →
      Tendsto (fun k => potS (n k) (X k) (chart (n k) (a k) (T k) (η k))) l
        (𝓝 (V x + 2 * π / 3 * ‖x‖ ^ 2)) := by
    intro η x hη hWx
    have h1 := ((tendsto_mfac_comp hn hη).mul hWx).add (tendsto_curv_comp hn hη)
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hWe] with k hk
    rw [potS_chart, hk]
  have hq : Continuous (fun x : E3 => 2 * π / 3 * ‖x‖ ^ 2) := by fun_prop
  refine ⟨fun x => V x + 2 * π / 3 * ‖x‖ ^ 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    exact key (fun _ => ξ) ξ tendsto_const_nhds (hV1 ξ hξ)
  · intro x hx η h1 h2
    exact key η x h2 (hV2 x hx η h1 h2)
  · exact hV3.add hq.continuousOn
  · intro z hz
    have h1 := (hV4 z hz).add (hq.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := z) (s := {z}ᶜ)))
    refine h1.congr fun x => ?_
    ring
  · exact hV5.add hq.locallyIntegrable
  · intro φ hφ hcφ
    exact poisson_add_background hV5 hφ hcφ (hV6 φ hφ hcφ)

end

end Jellium
