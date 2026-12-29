import Jellium.Defs

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-- Limit of finite point sets along an ultrafilter. -/
def limSet (l : Filter ℕ) (Y : ℕ → Finset E3) : Set E3 :=
  {x | ∀ ε > 0, ∀ᶠ k in l, ∃ η ∈ Y k, dist η x < ε}

section
variable (l : Ultrafilter ℕ) {Y : ℕ → Finset E3} {δ : ℝ}

theorem limSet_separated
    (hs : ∀ ρ > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ Y k, ∀ y ∈ Y k, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → x ≠ y →
      δ ≤ dist x y) :
    ∀ x ∈ limSet l Y, ∀ y ∈ limSet l Y, x ≠ y → δ ≤ dist x y := by
  intro x hx y hy hxy
  have hd : 0 < dist x y := dist_pos.2 hxy
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e > 0, e ≤ 1 ∧ e < dist x y / 2 ∧ e ≤ ε / 2 :=
    ⟨min 1 (min (dist x y / 4) (ε / 2)), by positivity, min_le_left _ _,
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨k, ⟨η, hη, hηx⟩, ⟨ζ, hζ, hζy⟩, hk⟩ :=
    ((hx e he0).and ((hy e he0).and (hs (‖x‖ + ‖y‖ + 1) (by positivity)))).exists
  have h1 : dist η ζ ≤ dist η x + dist x y + dist ζ y := by
    have := dist_triangle4 η x y ζ
    rwa [dist_comm y ζ] at this
  have h2 : dist x y ≤ dist η x + dist η ζ + dist ζ y := by
    have := dist_triangle4 x η ζ y
    rwa [dist_comm x η] at this
  have hne : η ≠ ζ := by
    rintro rfl
    rw [dist_self] at h2
    linarith
  have hnη : ‖η‖ ≤ ‖x‖ + ‖y‖ + 1 := by
    have := norm_le_norm_add_norm_sub' η x
    rw [← dist_eq_norm] at this
    linarith [norm_nonneg y]
  have hnζ : ‖ζ‖ ≤ ‖x‖ + ‖y‖ + 1 := by
    have := norm_le_norm_add_norm_sub' ζ y
    rw [← dist_eq_norm] at this
    linarith [norm_nonneg x]
  have := hk η hη ζ hζ hnη hnζ hne
  linarith

/-- Points of `Y k` in a compact set converge along the ultrafilter to a point of the limit set. -/
theorem exists_lim_of_mem {K : Set E3} (hK : IsCompact K) {η : ℕ → E3}
    (h : ∀ᶠ k in (l : Filter ℕ), η k ∈ Y k ∧ η k ∈ K) :
    ∃ x ∈ limSet l Y, x ∈ K ∧ Tendsto η l (𝓝 x) := by
  have hle : ((l.map η : Ultrafilter E3) : Filter E3) ≤ 𝓟 K := by
    rw [le_principal_iff]
    exact h.mono fun k hk => hk.2
  obtain ⟨x, hxK, hx⟩ := hK.ultrafilter_le_nhds _ hle
  have hx' : Tendsto η l (𝓝 x) := hx
  refine ⟨x, fun ε hε => ?_, hxK, hx'⟩
  filter_upwards [h, hx'.eventually (ball_mem_nhds x hε)] with k hk hk'
  exact ⟨η k, hk.1, hk'⟩

theorem exists_mem_limSet {K : Set E3} (hK : IsCompact K)
    (h : ∀ᶠ k in (l : Filter ℕ), ∃ η ∈ Y k, η ∈ K) : ∃ x ∈ limSet l Y, x ∈ K := by
  have h' : ∀ k, ∃ η : E3, (∃ η ∈ Y k, η ∈ K) → η ∈ Y k ∧ η ∈ K := by
    intro k
    by_cases hk : ∃ η ∈ Y k, η ∈ K
    · obtain ⟨η, h1, h2⟩ := hk
      exact ⟨η, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose η hη using h'
  obtain ⟨x, hx, hxK, -⟩ := exists_lim_of_mem l hK (h.mono fun k hk => hη k hk)
  exact ⟨x, hx, hxK⟩

/-- A separated set meets every closed ball in a finite set. -/
theorem finite_inter_closedBall_of_separated {S : Set E3} (hδ : 0 < δ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) (ρ : ℝ) :
    (S ∩ closedBall 0 ρ).Finite := by
  obtain ⟨t, -, ht, hcov⟩ :=
    (isCompact_closedBall (0 : E3) ρ).finite_cover_balls (half_pos hδ)
  refine (ht.biUnion (t := fun c => S ∩ ball c (δ / 2)) fun c _ => ?_).subset ?_
  · refine Set.Subsingleton.finite fun x hx y hy => ?_
    by_contra hne
    have h1 := hS x hx.1 y hy.1 hne
    have h2 := dist_triangle_right x y c
    have h3 := mem_ball.1 hx.2
    have h4 := mem_ball.1 hy.2
    linarith
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov hx.2)
    exact mem_iUnion₂.2 ⟨c, hc, hx.1, hxc⟩

/-- On every ball, `Y k` and the limit set are close to each other. -/
theorem limSet_close (hδ : 0 < δ)
    (hs : ∀ ρ > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ Y k, ∀ y ∈ Y k, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → x ≠ y →
      δ ≤ dist x y) (ρ ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in (l : Filter ℕ), (∀ x ∈ limSet l Y, ‖x‖ ≤ ρ → ∃ η ∈ Y k, dist η x < ε) ∧
      (∀ η ∈ Y k, ‖η‖ ≤ ρ → ∃ x ∈ limSet l Y, dist η x < ε) := by
  refine Filter.Eventually.and ?_ ?_
  · have hfin := finite_inter_closedBall_of_separated hδ (limSet_separated l hs) ρ
    have := (eventually_all_finite hfin (l := (l : Filter ℕ))
      (p := fun x k => ∃ η ∈ Y k, dist η x < ε)).2 fun x hx => hx.1 ε hε
    filter_upwards [this] with k hk x hx hxρ
    exact hk x ⟨hx, mem_closedBall_zero_iff.2 hxρ⟩
  · by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    have h' : ∀ k, ∃ η : E3, (¬ ∀ η ∈ Y k, ‖η‖ ≤ ρ → ∃ x ∈ limSet l Y, dist η x < ε) →
        (η ∈ Y k ∧ η ∈ closedBall (0 : E3) ρ) ∧ ∀ x ∈ limSet l Y, ε ≤ dist η x := by
      intro k
      by_cases hk : ∀ η ∈ Y k, ‖η‖ ≤ ρ → ∃ x ∈ limSet l Y, dist η x < ε
      · exact ⟨0, fun h => absurd hk h⟩
      · have hk' := hk
        push Not at hk'
        obtain ⟨η, h1, h2, h3⟩ := hk'
        exact ⟨η, fun _ => ⟨⟨h1, mem_closedBall_zero_iff.2 h2⟩, h3⟩⟩
    choose η hη using h'
    obtain ⟨x, hx, -, hlim⟩ := exists_lim_of_mem l (isCompact_closedBall (0 : E3) ρ)
      (hcon.mono fun k hk => (hη k hk).1)
    obtain ⟨k, hk1, hk2⟩ := (hcon.and (hlim.eventually (ball_mem_nhds x hε))).exists
    exact absurd (mem_ball.1 hk2) (not_lt.2 ((hη k hk1).2 x hx))

/-- For every point there are nearest points of `Y k`; for a limit point they converge to it. -/
theorem exists_nearest (Y : ℕ → Finset E3) :
    ∃ g : ℕ → E3 → E3, ∀ x ∈ limSet l Y,
      Tendsto (fun k => g k x) l (𝓝 x) ∧ ∀ᶠ k in (l : Filter ℕ), g k x ∈ Y k := by
  have h' : ∀ k x, ∃ η : E3, (Y k).Nonempty → η ∈ Y k ∧ ∀ ζ ∈ Y k, dist η x ≤ dist ζ x := by
    intro k x
    by_cases hk : (Y k).Nonempty
    · obtain ⟨η, h1, h2⟩ := (Y k).exists_min_image (fun ζ => dist ζ x) hk
      exact ⟨η, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose g hg using h'
  refine ⟨g, fun x hx => ⟨?_, ?_⟩⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hx ε hε] with k hk
    obtain ⟨ζ, hζ, hd⟩ := hk
    exact ((hg k x ⟨ζ, hζ⟩).2 ζ hζ).trans_lt hd
  · filter_upwards [hx 1 one_pos] with k hk
    obtain ⟨ζ, hζ, -⟩ := hk
    exact (hg k x ⟨ζ, hζ⟩).1

/-- Uniform convergence on the ball, together with vanishing outside, gives convergence along
converging sequences of points. -/
theorem tendsto_apply_of_uniform {ρ : ℝ} {F : ℕ → E3 → ℝ} {f : E3 → ℝ} (hf : Continuous f)
    (hF : ∀ k, ∀ x, ρ ≤ ‖x‖ → F k x = 0) (hf0 : ∀ x, ρ ≤ ‖x‖ → f x = 0)
    (hlim : TendstoUniformlyOn F f l (closedBall 0 ρ)) {g : ℕ → E3} {x : E3}
    (hg : Tendsto g l (𝓝 x)) : Tendsto (fun k => F k (g k)) l (𝓝 (f x)) := by
  have hu : TendstoUniformly F f l := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim ε hε] with k hk y
    rcases le_total ‖y‖ ρ with hy | hy
    · exact hk y (mem_closedBall_zero_iff.2 hy)
    · rw [hF k y hy, hf0 y hy, dist_self]
      exact hε
  exact hu.tendsto_comp hf.continuousAt hg

/-- If the nearest-point map `g` matches the limit points `S` with the points of `Z`, then a sum
over `Z` of a function supported in the ball of radius `ρ` is a sum over `S`. -/
theorem sum_eq_sum_nearest {S Z : Finset E3} {ρ : ℝ} {g : E3 → E3} {G : E3 → ℝ} {e : ℝ}
    (hG : ∀ x, ρ ≤ ‖x‖ → G x = 0) (he : e ≤ δ / 2) (he1 : e ≤ 1)
    (hSsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) (hSn : ∀ x ∈ S, ‖x‖ ≤ ρ + 1)
    (hZsep : ∀ x ∈ Z, ∀ y ∈ Z, ‖x‖ ≤ ρ + 2 → ‖y‖ ≤ ρ + 2 → x ≠ y → δ ≤ dist x y)
    (hgZ : ∀ x ∈ S, g x ∈ Z) (hgd : ∀ x ∈ S, dist (g x) x < e)
    (hZS : ∀ η ∈ Z, ‖η‖ < ρ → ∃ x ∈ S, dist η x < e) :
    ∑ η ∈ Z, G η = ∑ x ∈ S, G (g x) := by
  classical
  have hinj : Set.InjOn g S := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := hSsep x hx y hy hne
    have h2 := dist_triangle_left x y (g x)
    have h3 := hgd x hx
    have h4 := hgd y hy
    rw [← hxy] at h4
    linarith
  rw [← Finset.sum_image (f := G) hinj]
  symm
  refine Finset.sum_subset (Finset.image_subset_iff.2 hgZ) fun η hη hnot => ?_
  refine hG η (not_lt.1 fun hlt => hnot ?_)
  obtain ⟨x, hx, hd⟩ := hZS η hη hlt
  refine Finset.mem_image.2 ⟨x, hx, ?_⟩
  by_contra hne
  have hn : ‖g x‖ ≤ ρ + 2 := by
    have := norm_le_norm_add_norm_sub' (g x) x
    rw [← dist_eq_norm] at this
    linarith [hgd x hx, hSn x hx]
  have h1 := hZsep (g x) (hgZ x hx) η hη hn (by linarith) hne
  have h2 := dist_triangle_right (g x) η x
  linarith [hgd x hx]

/-- Sums over `Y k` of functions supported in a fixed ball converge to the sum over the limit. -/
theorem tendsto_sum_limSet (hδ : 0 < δ)
    (hs : ∀ ρ > 0, ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ Y k, ∀ y ∈ Y k, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → x ≠ y →
      δ ≤ dist x y) {ρ : ℝ} {F : ℕ → E3 → ℝ} {f : E3 → ℝ} (hf : Continuous f)
    (hF : ∀ k, ∀ x, ρ ≤ ‖x‖ → F k x = 0) (hf0 : ∀ x, ρ ≤ ‖x‖ → f x = 0)
    (hlim : TendstoUniformlyOn F f l (closedBall 0 ρ)) :
    Tendsto (fun k => ∑ η ∈ Y k, F k η) l (𝓝 (∑ᶠ x ∈ limSet l Y, f x)) := by
  have hsep := limSet_separated l hs
  have hfin := finite_inter_closedBall_of_separated hδ hsep (ρ + 1)
  obtain ⟨g, hg⟩ := exists_nearest l Y
  have hmem : ∀ x, x ∈ hfin.toFinset ↔ x ∈ limSet l Y ∧ ‖x‖ ≤ ρ + 1 := fun x => by
    rw [Set.Finite.mem_toFinset, mem_inter_iff, mem_closedBall_zero_iff]
  have hsum : ∑ᶠ x ∈ limSet l Y, f x = ∑ x ∈ hfin.toFinset, f x := by
    refine finsum_mem_eq_sum_of_inter_support_eq f ?_
    ext x
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hmem]
    refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    by_contra hcon
    exact h.2 (hf0 x (by linarith [not_le.1 hcon]))
  rw [hsum]
  have hT : Tendsto (fun k => ∑ x ∈ hfin.toFinset, F k (g k x)) l
      (𝓝 (∑ x ∈ hfin.toFinset, f x)) :=
    tendsto_finsetSum _ fun x hx =>
      tendsto_apply_of_uniform l hf hF hf0 hlim (hg x ((hmem x).1 hx).1).1
  refine hT.congr' ?_
  obtain ⟨e, he0, he1, he2⟩ : ∃ e > 0, e ≤ δ / 2 ∧ e ≤ 1 :=
    ⟨min (δ / 2) 1, by positivity, min_le_left _ _, min_le_right _ _⟩
  have hgood : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ hfin.toFinset, g k x ∈ Y k ∧ dist (g k x) x < e :=
    (Filter.eventually_all_finset _).2 fun x hx =>
      (hg x ((hmem x).1 hx).1).2.and
        ((hg x ((hmem x).1 hx).1).1.eventually (ball_mem_nhds x he0))
  filter_upwards [hgood, hs (|ρ| + 2) (by positivity), limSet_close l hδ hs ρ e he0]
    with k h1 h2 h3
  have hρ := le_abs_self ρ
  refine (sum_eq_sum_nearest (δ := δ) (hF k) he1 he2
    (fun x hx y hy => hsep x ((hmem x).1 hx).1 y ((hmem y).1 hy).1)
    (fun x hx => ((hmem x).1 hx).2)
    (fun x hx y hy hxn hyn => h2 x hx y hy (by linarith) (by linarith))
    (fun x hx => (h1 x hx).1) (fun x hx => (h1 x hx).2) fun η hη hηρ => ?_).symm
  obtain ⟨x, hx, hd⟩ := h3.2 η hη hηρ.le
  refine ⟨x, (hmem x).2 ⟨hx, ?_⟩, hd⟩
  have := norm_le_norm_add_norm_sub' x η
  rw [← dist_eq_norm, dist_comm] at this
  linarith
end

end Jellium
