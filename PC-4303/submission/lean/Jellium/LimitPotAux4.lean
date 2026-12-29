import Jellium.LimitPotAux3

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-! Auxiliary facts for `exists_limit_potential`, part 4: the far field and the local statement. -/

/-- Limit of bounded equi-Lipschitz functions along an ultrafilter. -/
theorem lp_far_limit (l : Ultrafilter ℕ) {F : ℕ → E3 → ℝ} {M L R : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ᶠ k in (l : Filter ℕ), ∀ x, ‖x‖ ≤ R → |F k x| ≤ M)
    (hL : ∀ᶠ k in (l : Filter ℕ), ∀ c c', ‖c‖ ≤ R → ‖c'‖ ≤ R → |F k c - F k c'| ≤ L * dist c c') :
    ∃ g : E3 → ℝ, ContinuousOn g (closedBall 0 R) ∧
      (∀ ε > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x, ‖x‖ ≤ R → |F k x - g x| ≤ ε) ∧
      ∀ x, ‖x‖ < R → ∀ ξ : ℕ → E3, Tendsto ξ l (𝓝 x) →
        Tendsto (fun k => F k (ξ k)) l (𝓝 (g x)) := by
  have hex : ∀ x : E3, ∃ y : ℝ, ‖x‖ ≤ R → Tendsto (fun k => F k x) l (𝓝 y) := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · have hmem : ∀ᶠ k in (l : Filter ℕ), F k x ∈ Icc (-M) M := by
        filter_upwards [hb] with k hk
        exact abs_le.1 (hk x hx)
      obtain ⟨y, -, hy⟩ := (isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds'
        (l.map fun k => F k x) hmem
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using hex
  have hgL : ∀ c c', ‖c‖ ≤ R → ‖c'‖ ≤ R → |g c - g c'| ≤ L * dist c c' := by
    intro c c' hc hc'
    refine le_of_tendsto ((hg c hc).sub (hg c' hc')).abs ?_
    filter_upwards [hL] with k hk
    exact hk c c' hc hc'
  refine ⟨g, ?_, fun ε hε => lp_uniform l hL hgL hg hε, ?_⟩
  · have : LipschitzOnWith (Real.toNNReal L) g (closedBall 0 R) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, Real.coe_toNNReal _ hL0]
      exact hgL x y (by simpa using hx) (by simpa using hy)
    exact this.continuousOn
  · intro x hx ξ hξ
    have h1 : Tendsto (fun k => F k (ξ k) - F k x) l (𝓝 0) := by
      have h2 : Tendsto (fun k => L * dist (ξ k) x) l (𝓝 0) := by
        simpa using (tendsto_iff_dist_tendsto_zero.1 hξ).const_mul L
      refine squeeze_zero_norm' ?_ h2
      have h3 : ∀ᶠ k in (l : Filter ℕ), ‖ξ k‖ < R := hξ.norm.eventually_lt_const hx
      filter_upwards [hL, h3] with k hk hk3
      exact hk _ _ hk3.le hx.le
    have := h1.add (hg x hx.le)
    simpa using this

/-- A uniform limit of weakly harmonic functions is weakly harmonic. -/
theorem lp_far_laplacian (l : Ultrafilter ℕ) {F : ℕ → E3 → ℝ} {g : E3 → ℝ} {R : ℝ}
    (hF : ∀ k, LocallyIntegrable (F k)) (hg : ContinuousOn g (closedBall 0 R))
    (hu : ∀ ε > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x, ‖x‖ ≤ R → |F k x - g x| ≤ ε)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ closedBall 0 R) (h0 : ∀ k, ∫ x, F k x * Δ φ x = 0) :
    ∫ x, g x * Δ φ x = 0 := by
  have hΔ := lp_laplacian_continuous hφ
  have hz : ∀ x, x ∉ closedBall (0 : E3) R → Δ φ x = 0 := fun x hx =>
    lp_laplacian_zero fun h => hx (hs h)
  have hgi : Integrable (fun x => g x * Δ φ x) := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := closedBall (0 : E3) R)]
    · exact (hg.mul hΔ.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
    · intro x hx
      by_contra hcon
      exact hx (by simp [hz x hcon])
  have hai : Integrable (fun x => |Δ φ x|) :=
    (hΔ.integrable_of_hasCompactSupport (lp_laplacian_hasCompactSupport hc)).abs
  set A := ∫ x, |Δ φ x| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => abs_nonneg _
  have key : ∀ ε > 0, |∫ x, g x * Δ φ x| ≤ ε * A := by
    intro ε hε
    obtain ⟨k, hk⟩ := (hu ε hε).exists
    have e : ∫ x, g x * Δ φ x = ∫ x, (g x * Δ φ x - F k x * Δ φ x) := by
      rw [integral_sub hgi (lp_integrable_mul (hF k) hφ hc), h0 k, sub_zero]
    rw [e, hA, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hai.const_mul ε) (ae_of_all _ fun x => ?_)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    by_cases hx : x ∈ closedBall (0 : E3) R
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_sub_comm]
      exact hk x (by simpa using hx)
    · simp [hz x hx]
  have h1 : |∫ x, g x * Δ φ x| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / (A + 1)) (by positivity)
    refine this.trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact abs_nonpos_iff.1 h1

section
variable (l : Ultrafilter ℕ) {Y : ℕ → Finset E3} {δ : ℝ}

/-- `L¹` bound for the far field. -/
theorem lp_far_L1 {q : ℕ → E3 → ℝ} (hq0 : ∀ k η, 0 ≤ q k η) {c : ℕ → ℝ} {χ : E3 → ℝ} {R K N : ℝ}
    (hR : 0 < R) (h0 : ∀ x, 0 ≤ χ x)
    (hK : ∀ᶠ k in (l : Filter ℕ), ∫ ξ in ball 0 R, |lpPot (Y k) (q k) (c k) ξ| ≤ K)
    (hN : ∀ᶠ k in (l : Filter ℕ), ∑ η ∈ Y k, χ η * q k η ≤ N) :
    ∀ᶠ k in (l : Filter ℕ), ∫ ξ in ball 0 R,
      |lpPot (Y k) (fun η => (1 - χ η) * q k η) (c k) ξ| ≤
        K + N * (volume.real (ball (0 : E3) R) * (3 / (2 * R))) := by
  filter_upwards [hK, hN] with k hk1 hk2
  have a1 := lpPot_integral_le (Y k) (fun η => χ η * q k η)
    (fun η => mul_nonneg (h0 η) (hq0 k η)) hR
  have a2 : (∑ η ∈ Y k, χ η * q k η) * (volume.real (ball (0 : E3) R) * (3 / (2 * R))) ≤
      N * (volume.real (ball (0 : E3) R) * (3 / (2 * R))) :=
    mul_le_mul_of_nonneg_right hk2 (by positivity)
  have i1 := (lpPot_integrableOn (Y k) (q k) (c k) 0 R).abs
  have i2 := (lpPot_integrableOn (Y k) (fun η => χ η * q k η) 0 0 R).abs
  have i3 := (lpPot_integrableOn (Y k) (fun η => (1 - χ η) * q k η) (c k) 0 R).abs
  calc ∫ ξ in ball 0 R, |lpPot (Y k) (fun η => (1 - χ η) * q k η) (c k) ξ|
      ≤ ∫ ξ in ball 0 R, (|lpPot (Y k) (q k) (c k) ξ| +
          |lpPot (Y k) (fun η => χ η * q k η) 0 ξ|) := by
        refine integral_mono i3 (i1.add i2) fun ξ => ?_
        have e := lpPot_split (Y k) (q k) χ (c k) ξ
        have e' : lpPot (Y k) (fun η => (1 - χ η) * q k η) (c k) ξ =
          lpPot (Y k) (q k) (c k) ξ - lpPot (Y k) (fun η => χ η * q k η) 0 ξ := by linarith
        simp only [e']
        exact abs_sub _ _
    _ = _ := integral_add i1 i2
    _ ≤ _ := by linarith

/-- Mean value property of the far field. -/
theorem lp_far_mean {Z : Finset E3} {q χ : E3 → ℝ} {c R : ℝ}
    (hχ1 : ∀ x, ‖x‖ ≤ 2 * R → χ x = 1) {p : E3} {r : ℝ} (hr : 0 < r) (h : ‖p‖ + r ≤ 2 * R) :
    ⨍ ξ in ball p r, lpPot Z (fun η => (1 - χ η) * q η) c ξ =
      lpPot Z (fun η => (1 - χ η) * q η) c p := by
  refine lpPot_mean _ _ _ _ hr fun η _ hne => ?_
  have h1 : 2 * R < ‖η‖ := by
    by_contra hcon
    exact hne (by simp [hχ1 η (not_lt.1 hcon)])
  have := norm_le_norm_add_norm_sub p η
  rw [dist_eq_norm]
  linarith

/-- The far field is bounded and Lipschitz, uniformly in `k`. -/
theorem lp_far_estimates {q : ℕ → E3 → ℝ} {c : ℕ → ℝ} {χ : E3 → ℝ} {R M : ℝ} (hR : 0 < R)
    (hM0 : 0 ≤ M) (hχ1 : ∀ x, ‖x‖ ≤ 2 * R → χ x = 1)
    (hM : ∀ᶠ k in (l : Filter ℕ), ∫ ξ in ball 0 (2 * R),
      |lpPot (Y k) (fun η => (1 - χ η) * q k η) (c k) ξ| ≤ M) :
    ∃ M' L : ℝ, 0 ≤ L ∧ ∀ᶠ k in (l : Filter ℕ),
      (∀ x, ‖x‖ ≤ R → |lpPot (Y k) (fun η => (1 - χ η) * q k η) (c k) x| ≤ M') ∧
      (∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → |lpPot (Y k) (fun η => (1 - χ η) * q k η) (c k) x -
        lpPot (Y k) (fun η => (1 - χ η) * q k η) (c k) y| ≤ L * dist x y) := by
  have hv := lp_vol_pos
  set M' := M / ((R / 2) ^ 3 * volume.real (ball (0 : E3) 1)) with hM'
  have hM'0 : 0 ≤ M' := by positivity
  refine ⟨M', 6 * M' / (R / 2), by positivity, ?_⟩
  filter_upwards [hM] with k hk
  have hb : ∀ x, ‖x‖ ≤ R + R / 2 →
      |lpPot (Y k) (fun η => (1 - χ η) * q k η) (c k) x| ≤ M' := by
    intro x hx
    refine lp_bound (S := ball 0 (2 * R)) (half_pos hR) ?_ (lpPot_integrableOn _ _ _ _ _)
      (lp_far_mean hχ1 (half_pos hR) (by linarith)) hk
    refine ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith
  refine ⟨fun x hx => hb x (by linarith), fun x y hx hy => ?_⟩
  exact lp_lipschitz (half_pos hR) (fun p r _ _ _ => lpPot_integrableOn _ _ _ _ _)
    (fun p r hp hr hr2 => lp_far_mean hχ1 hr (by linarith)) hb hx hy

/-- The local form of the limit theorem, on the ball of radius `R`. -/
theorem lp_local (hδ : 0 < δ)
    (hs : ∀ ρ > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ Y k, ∀ y ∈ Y k, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → x ≠ y →
      δ ≤ dist x y)
    {q : ℕ → E3 → ℝ} (hq0 : ∀ k η, 0 ≤ q k η)
    (hq : ∀ ρ, TendstoUniformlyOn q (fun _ => 1) l (closedBall 0 ρ)) (c : ℕ → ℝ)
    (hL : ∀ ρ > 0, ∃ K, ∀ᶠ k in (l : Filter ℕ),
      ∫ ξ in ball 0 ρ, |lpPot (Y k) (q k) (c k) ξ| ≤ K) {R : ℝ} (hR : 0 < R) :
    ∃ (P : Finset E3) (χ g : E3 → ℝ), (P : Set E3) = limSet l Y ∩ closedBall 0 (3 * R) ∧
      (∀ x, ‖x‖ ≤ 2 * R → χ x = 1) ∧ ContinuousOn g (closedBall 0 R) ∧
      (∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ closedBall 0 R →
        ∫ x, g x * Δ φ x = 0) ∧
      ∀ x, ‖x‖ < R → ∀ ξ : ℕ → E3, Tendsto ξ l (𝓝 x) →
        (x ∉ limSet l Y ∨ ∀ᶠ k in (l : Filter ℕ), ξ k ∈ Y k) →
        Tendsto (fun k => lpPot (Y k) (q k) (c k) (ξ k)) l (𝓝 (lpPot P χ 0 x + g x)) := by
  obtain ⟨χ, hχ, h0, h1, hχ1, hχ0⟩ := lp_exists_cutoff hR
  have hfin := lp_finite hδ (limSet_separated l hs) (3 * R)
  obtain ⟨N, hN⟩ := lp_near_charge l hδ hs (hq (3 * R)) hχ h0 h1 hχ0
  obtain ⟨K, hK⟩ := hL (2 * R) (by positivity)
  have hM := lp_far_L1 l hq0 (by positivity : 0 < 2 * R) h0 hK hN
  set M := K + N * (volume.real (ball (0 : E3) (2 * R)) * (3 / (2 * (2 * R)))) with hMdef
  have hM0 : 0 ≤ M := by
    obtain ⟨k, hk⟩ := hM.exists
    exact (integral_nonneg fun x => abs_nonneg _).trans hk
  obtain ⟨M', L, hL0, hest⟩ := lp_far_estimates l hR hM0 hχ1 hM
  obtain ⟨g, hg1, hg2, hg3⟩ := lp_far_limit l hL0 (hest.mono fun k hk => hk.1)
    (hest.mono fun k hk => hk.2)
  refine ⟨hfin.toFinset, χ, g, hfin.coe_toFinset, hχ1, hg1, ?_, ?_⟩
  · intro φ hφ hc hsφ
    refine lp_far_laplacian l (fun k => lpPot_locallyIntegrable _ _ _) hg1 hg2 hφ hc hsφ fun k => ?_
    rw [lpPot_laplacian _ _ _ hφ hc]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun η _ => ?_)
    by_cases hη : ‖η‖ ≤ 2 * R
    · simp [hχ1 η hη]
    · have : φ η = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun h => hη ?_
        have := hsφ h
        rw [mem_closedBall, dist_zero_right] at this
        linarith
      simp [this]
  · intro x hx ξ hξ hor
    have a := lp_near_tendsto' l hδ hs (hq (3 * R)) hχ h0 h1 hχ0 hfin.coe_toFinset hξ hor
    refine (a.add (hg3 x hx ξ hξ)).congr fun k => ?_
    exact (lpPot_split (Y k) (q k) χ (c k) (ξ k)).symm

end

end Jellium
