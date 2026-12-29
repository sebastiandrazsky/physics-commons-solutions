import Jellium.LimitPotAux2

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-! Auxiliary facts for `exists_limit_potential`, part 3: convergence of the near field. -/

/-- A separated set has finitely many points in a ball. -/
theorem lp_finite {Λ : Set E3} {δ : ℝ} (hδ : 0 < δ) (h : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → δ ≤ dist x y)
    (ρ : ℝ) : (Λ ∩ closedBall 0 ρ).Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact (K := closedBall (0 : E3) ρ)
    hinf (isCompact_closedBall _ _) inter_subset_right
  rw [accPt_iff_nhds] at hx
  obtain ⟨y, ⟨hy1, hy2⟩, hyx⟩ := hx _ (ball_mem_nhds x (half_pos hδ))
  obtain ⟨z, ⟨hz1, hz2⟩, hzx⟩ := hx _ (ball_mem_nhds x (lt_min (half_pos hδ) (dist_pos.2 hyx)))
  rw [mem_ball] at hy1 hz1
  have hne : y ≠ z := by
    rintro rfl
    exact absurd (hz1.trans_le (min_le_right _ _)) (lt_irrefl _)
  have h1 := h y hy2.1 z hz2.1 hne
  have h2 := dist_triangle_right y z x
  have h3 := hz1.trans_le (min_le_left _ _)
  linarith

section
variable (l : Ultrafilter ℕ) {Y : ℕ → Finset E3} {δ : ℝ}

theorem lp_near_tendsto (hδ : 0 < δ)
    (hs : ∀ ρ > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ Y k, ∀ y ∈ Y k, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → x ≠ y →
      δ ≤ dist x y)
    {q : ℕ → E3 → ℝ} {χ : E3 → ℝ} {R r : ℝ}
    (hq : TendstoUniformlyOn q (fun _ => 1) l (closedBall 0 R))
    (hχ : Continuous χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (hχ0 : ∀ x, R ≤ ‖x‖ → χ x = 0) (hr : 0 < r)
    {P : Finset E3} (hP : (P : Set E3) = limSet l Y ∩ closedBall 0 R)
    {ξ : ℕ → E3} {x : E3} (hξ : Tendsto ξ l (𝓝 x))
    (hsep : ∀ᶠ k in (l : Filter ℕ), ∀ η ∈ Y k, η ≠ ξ k → r ≤ dist (ξ k) η)
    (hsepΛ : ∀ y ∈ limSet l Y, y ≠ x → r ≤ dist x y) :
    Tendsto (fun k => lpPot (Y k) (fun η => χ η * q k η) 0 (ξ k)) l (𝓝 (lpPot P χ 0 x)) := by
  have hf : Continuous fun η => χ η * lpKer r (dist x η) := by
    have := lpKer_continuous hr
    fun_prop
  have key := tendsto_sum_limSet l hδ hs (ρ := R)
    (F := fun k η => χ η * q k η * lpKer r (dist (ξ k) η))
    (f := fun η => χ η * lpKer r (dist x η)) hf (fun k y hy => by simp [hχ0 y hy])
    (fun y hy => by simp [hχ0 y hy]) (lp_ker_uniform l hq hχ h0 h1 hr hξ)
  have e : ∑ᶠ y ∈ limSet l Y, χ y * lpKer r (dist x y) = lpPot P χ 0 x := by
    rw [finsum_mem_eq_sum_of_inter_support_eq (t := P)]
    · rw [lpPot, add_zero]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy' : y ∈ limSet l Y := by
        have : y ∈ (P : Set E3) := hy
        rw [hP] at this
        exact this.1
      by_cases hyx : y = x
      · subst hyx; simp [lpKer_zero]
      · rw [lpKer_of_le hr (hsepΛ y hy' hyx)]
    · rw [hP]
      ext y
      simp only [mem_inter_iff, mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨a, b⟩
        refine ⟨⟨a, ?_⟩, b⟩
        by_contra hcon
        exact b (by simp [hχ0 y (not_le.1 hcon).le])
      · rintro ⟨⟨a, -⟩, b⟩
        exact ⟨a, b⟩
  rw [← e]
  refine key.congr' ?_
  filter_upwards [hsep] with k hk
  rw [lpPot, add_zero]
  refine Finset.sum_congr rfl fun η hη => ?_
  by_cases hyx : η = ξ k
  · subst hyx; simp [lpKer_zero]
  · rw [lpKer_of_le hr (hk η hη hyx)]

/-- Separation from a point outside the limit set. -/
theorem lp_sep_of_notMem {x : E3} (hx : x ∉ limSet l Y) {ξ : ℕ → E3} (hξ : Tendsto ξ l (𝓝 x)) :
    ∃ r > 0, (∀ᶠ k in (l : Filter ℕ), ∀ η ∈ Y k, η ≠ ξ k → r ≤ dist (ξ k) η) ∧
      (∀ y ∈ limSet l Y, y ≠ x → r ≤ dist x y) := by
  have hx' : ∃ ε > 0, ¬ ∀ᶠ k in (l : Filter ℕ), ∃ η ∈ Y k, dist η x < ε := by
    by_contra hcon
    push Not at hcon
    exact hx fun ε hε => hcon ε hε
  obtain ⟨ε, hε, h⟩ := hx'
  rw [← Ultrafilter.eventually_not] at h
  refine ⟨ε / 2, half_pos hε, ?_, ?_⟩
  · filter_upwards [h, hξ (ball_mem_nhds x (half_pos hε))] with k hk1 hk2 η hη _
    push Not at hk1
    have h1 := hk1 η hη
    have h2 : dist (ξ k) x < ε / 2 := hk2
    have h3 := dist_triangle_left η x (ξ k)
    linarith
  · intro y hy _
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk1, η, hη, hk2⟩ := (h.and (hy (ε / 2) (half_pos hε))).exists
    push Not at hk1
    have h1 := hk1 η hη
    have h3 := dist_triangle η y x
    rw [dist_comm y x] at h3
    linarith

/-- Separation from the charges near a limit point. -/
theorem lp_sep_of_mem (hδ : 0 < δ)
    (hs : ∀ ρ > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ Y k, ∀ y ∈ Y k, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → x ≠ y →
      δ ≤ dist x y) {x : E3} (hx : x ∈ limSet l Y) {ξ : ℕ → E3} (hξ : Tendsto ξ l (𝓝 x))
    (hξY : ∀ᶠ k in (l : Filter ℕ), ξ k ∈ Y k) :
    (∀ᶠ k in (l : Filter ℕ), ∀ η ∈ Y k, η ≠ ξ k → δ ≤ dist (ξ k) η) ∧
      (∀ y ∈ limSet l Y, y ≠ x → δ ≤ dist x y) := by
  refine ⟨?_, fun y hy hne => limSet_separated l hs x hx y hy hne.symm⟩
  filter_upwards [hs (‖x‖ + 1 + δ) (by positivity), hξY, hξ (ball_mem_nhds x one_pos)]
    with k hk1 hk2 hk3 η hη hne
  have h2 : dist (ξ k) x < 1 := hk3
  have h3 : ‖ξ k‖ ≤ ‖x‖ + 1 := by
    have := norm_le_norm_add_norm_sub' (ξ k) x
    rw [dist_eq_norm] at h2
    linarith
  by_cases h : ‖η‖ ≤ ‖x‖ + 1 + δ
  · exact hk1 _ hk2 η hη (by linarith) h hne.symm
  · push Not at h
    have := norm_le_norm_add_norm_sub (ξ k) η
    rw [dist_eq_norm]
    linarith

/-- Near-field convergence in both cases. -/
theorem lp_near_tendsto' (hδ : 0 < δ)
    (hs : ∀ ρ > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ Y k, ∀ y ∈ Y k, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → x ≠ y →
      δ ≤ dist x y)
    {q : ℕ → E3 → ℝ} {χ : E3 → ℝ} {R : ℝ}
    (hq : TendstoUniformlyOn q (fun _ => 1) l (closedBall 0 R))
    (hχ : Continuous χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (hχ0 : ∀ x, R ≤ ‖x‖ → χ x = 0)
    {P : Finset E3} (hP : (P : Set E3) = limSet l Y ∩ closedBall 0 R)
    {ξ : ℕ → E3} {x : E3} (hξ : Tendsto ξ l (𝓝 x))
    (hor : x ∉ limSet l Y ∨ ∀ᶠ k in (l : Filter ℕ), ξ k ∈ Y k) :
    Tendsto (fun k => lpPot (Y k) (fun η => χ η * q k η) 0 (ξ k)) l (𝓝 (lpPot P χ 0 x)) := by
  by_cases hx : x ∈ limSet l Y
  · obtain ⟨a, b⟩ := lp_sep_of_mem l hδ hs hx hξ (hor.resolve_left (not_not.2 hx))
    exact lp_near_tendsto l hδ hs hq hχ h0 h1 hχ0 hδ hP hξ a b
  · obtain ⟨r, hr, a, b⟩ := lp_sep_of_notMem l hx hξ
    exact lp_near_tendsto l hδ hs hq hχ h0 h1 hχ0 hr hP hξ a b

/-- Every limit point is the limit of charges. -/
theorem lp_exists_seq {x : E3} (hx : x ∈ limSet l Y) :
    ∃ ξ : ℕ → E3, Tendsto ξ l (𝓝 x) ∧ ∀ᶠ k in (l : Filter ℕ), ξ k ∈ Y k := by
  have h : ∀ k, ∃ y, (Y k).Nonempty → y ∈ Y k ∧ ∀ η ∈ Y k, dist y x ≤ dist η x := by
    intro k
    by_cases hk : (Y k).Nonempty
    · obtain ⟨y, hy, hy2⟩ := (Y k).exists_min_image (fun η => dist η x) hk
      exact ⟨y, fun _ => ⟨hy, hy2⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose ξ hξ using h
  refine ⟨ξ, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hx ε hε] with k hk
    obtain ⟨η, hη, h2⟩ := hk
    exact ((hξ k ⟨η, hη⟩).2 η hη).trans_lt h2
  · filter_upwards [hx 1 one_pos] with k hk
    obtain ⟨η, hη, -⟩ := hk
    exact (hξ k ⟨η, hη⟩).1

/-- The total near charge is bounded. -/
theorem lp_near_charge (hδ : 0 < δ)
    (hs : ∀ ρ > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ Y k, ∀ y ∈ Y k, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → x ≠ y →
      δ ≤ dist x y)
    {q : ℕ → E3 → ℝ} {χ : E3 → ℝ} {R : ℝ}
    (hq : TendstoUniformlyOn q (fun _ => 1) l (closedBall 0 R))
    (hχ : Continuous χ) (h0 : ∀ x, 0 ≤ χ x) (h1 : ∀ x, χ x ≤ 1)
    (hχ0 : ∀ x, R ≤ ‖x‖ → χ x = 0) :
    ∃ N, ∀ᶠ k in (l : Filter ℕ), ∑ η ∈ Y k, χ η * q k η ≤ N := by
  have key := tendsto_sum_limSet l hδ hs (ρ := R) (F := fun k η => χ η * q k η) (f := χ) hχ
    (fun k y hy => by simp [hχ0 y hy]) hχ0 (by
      rw [Metric.tendstoUniformlyOn_iff] at hq ⊢
      intro ε hε
      filter_upwards [hq ε hε] with k hk η hη
      have := hk η hη
      rw [Real.dist_eq] at this ⊢
      have e : χ η - χ η * q k η = χ η * (1 - q k η) := by ring
      rw [e, abs_mul, abs_of_nonneg (h0 η)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (h1 η)).trans_lt this)
  exact ⟨_, (key.eventually_lt_const (lt_add_one _)).mono fun k hk => hk.le⟩

end

end Jellium
