import Jellium.Estimates
import Jellium.LimitPot
import Jellium.LimitAux2
import Jellium.LimitAux3

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

section
variable {l : Ultrafilter ℕ} {n : ℕ → ℝ} {X : ℕ → Finset E4} {a : ℕ → E4}
  {T : ℕ → E3 →ₗᵢ[ℝ] E4}

/-- Charges on the sphere near `chart p` give a limit point near `p`. -/
theorem exists_limSet_near (hn : Tendsto n l atTop) (hX : ∀ k, IsGround (n k) (X k))
    (ha : ∀ k, ‖a k‖ = n k) (hT : ∀ k, IsFrame (a k) (T k)) (p : E3) (R : ℝ)
    (h : ∀ᶠ k in (l : Filter ℕ), ∃ y ∈ X k, dist y (chart (n k) (a k) (T k) p) ≤ R) :
    ∃ x ∈ limSet l (pts n a T X), dist x p ≤ 3 / 2 * R := by
  refine exists_mem_limSet l (isCompact_closedBall p (3 / 2 * R)) ?_
  filter_upwards [h, exists_chart_near hn ha hT p R, eventually_mem_pts (X := X) hn ha hT]
    with k h1 h2 h3
  obtain ⟨y, hy, hd⟩ := h1
  obtain ⟨ξ, rfl, hξ⟩ := h2 y ((hX k).1 y hy) hd
  exact ⟨ξ, (h3 ξ).2 hy, mem_closedBall.2 (hξ.trans (by linarith))⟩

/-- A set that meets every ball of radius `R` is infinite. -/
theorem infinite_of_covering {S : Set E3} {R : ℝ} (h : ∀ p : E3, ∃ x ∈ S, dist x p ≤ R) :
    S.Infinite := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.isBounded.exists_norm_le
  obtain ⟨p, hp⟩ := NormedSpace.exists_lt_norm ℝ E3 (M + R)
  obtain ⟨x, hx, hd⟩ := h p
  have h1 := norm_le_norm_add_norm_sub' p x
  rw [← dist_eq_norm, dist_comm] at h1
  linarith [hM x hx]

/-- Stability of the limit configuration. -/
theorem limit_stable (hn : Tendsto n l atTop) (hX : ∀ k, IsGround (n k) (X k))
    (ha : ∀ k, ‖a k‖ = n k) (hT : ∀ k, IsFrame (a k) (T k)) {Φ : E3 → ℝ}
    (h1 : ∀ ξ ∉ limSet l (pts n a T X),
      Tendsto (fun k => potS (n k) (X k) (chart (n k) (a k) (T k) ξ)) l (𝓝 (Φ ξ)))
    (h2 : ∀ x ∈ limSet l (pts n a T X), ∀ η : ℕ → E3,
      (∀ᶠ k in (l : Filter ℕ), η k ∈ pts n a T X k) → Tendsto η l (𝓝 x) →
      Tendsto (fun k => potS (n k) (X k) (chart (n k) (a k) (T k) (η k))) l (𝓝 (Φ x)))
    {D : Set E3} {P Q : Finset E3} (hP : (P : Set E3) = limSet l (pts n a T X) ∩ D)
    (hQ : (Q : Set E3) ⊆ D) :
    energy (outerPotential (limSet l (pts n a T X)) Φ D) 0 P
      ≤ energy (outerPotential (limSet l (pts n a T X)) Φ D) 0 Q := by
  classical
  obtain ⟨g, hg⟩ := exists_nearest l (pts n a T X)
  set S := limSet l (pts n a T X) with hS
  set h : ℕ → E3 → E3 := fun k x => if x ∈ S then g k x else x with hh
  have hin : ∀ x ∈ S, ∀ k, h k x = g k x := fun x hx k => ite_eq_left hx
  have hout : ∀ x ∉ S, ∀ k, h k x = x := fun x hx k => ite_eq_right hx
  have hlim : ∀ x, Tendsto (fun k => h k x) l (𝓝 x) := by
    intro x
    by_cases hx : x ∈ S
    · simp_rw [hin x hx]
      exact (hg x hx).1
    · simp_rw [hout x hx]
      exact tendsto_const_nhds
  have hmem := eventually_mem_pts (l := l) (X := X) hn ha hT
  refine stable_of_tendsto (l := l) (n := n) (X := X)
    (w := fun k x => chart (n k) (a k) (T k) (h k x))
    (hn.eventually_ge_atTop 1) hX ?_ hP hQ ?_ ?_ ?_ ?_
  · filter_upwards [hn.eventually_gt_atTop 0] with k hk x
    exact norm_chart hk (ha k) (hT k) _
  · intro x y
    exact tendsto_dist_chart hn ha hT (hlim x) (hlim y)
  · intro x
    by_cases hx : x ∈ S
    · refine h2 x hx (fun k => h k x) ?_ (hlim x)
      simp_rw [hin x hx]
      exact (hg x hx).2
    · simp_rw [hout x hx]
      exact h1 x hx
  · intro x hx
    simp_rw [hin x hx]
    filter_upwards [hmem, (hg x hx).2] with k k1 k2
    exact (k1 _).1 k2
  · intro x hx
    simp_rw [hout x hx]
    filter_upwards [hmem, eventually_notMem_pts hx] with k k1 k2
    exact fun k3 => k2 ((k1 _).2 k3)

/-- The limit set and the charges on the sphere are close on bounded sets. -/
theorem limit_close (hn : Tendsto n l atTop) (hX : ∀ k, IsGround (n k) (X k))
    (ha : ∀ k, ‖a k‖ = n k) (hT : ∀ k, IsFrame (a k) (T k)) {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ᶠ k in (l : Filter ℕ), ∀ x ∈ X k, ∀ y ∈ X k, x ≠ y → δ ≤ dist x y)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ k in (l : Filter ℕ),
      (∀ v ∈ limSet l (pts n a T X), ‖v‖ ≤ r → ∃ x ∈ X k, ‖x - a k - T k v‖ < ε) ∧
      (∀ x ∈ X k, ‖x - a k‖ ≤ r →
        ∃ v ∈ limSet l (pts n a T X), ‖x - a k - T k v‖ < ε) := by
  have hε' : 0 < min (ε / 2) 1 := by positivity
  have tri : ∀ k (x : E4) (η v : E3), ‖x - a k - T k η‖ < ε / 2 → dist η v < ε / 2 →
      ‖x - a k - T k v‖ < ε := by
    intro k x η v h1 h2
    have h3 : x - a k - T k v = (x - a k - T k η) + T k (η - v) := by
      rw [map_sub]
      abel
    have h4 := norm_add_le (x - a k - T k η) (T k (η - v))
    rw [← h3, (T k).norm_map, ← dist_eq_norm η v] at h4
    linarith
  filter_upwards [limSet_close l hδ (pts_separated hn ha hT hs) (3 / 2 * r) _ hε',
    eventually_mem_pts (X := X) hn ha hT, chart_linear_close hn ha hT (3 / 2 * r + 1)
      (half_pos hε), exists_chart_near hn ha hT 0 r, hn.eventually_gt_atTop 0]
    with k h1 h2 h3 h4 h5
  rw [chart_zero h5] at h4
  constructor
  · intro v hv hvr
    obtain ⟨η, hη, hd⟩ := h1.1 v hv (by linarith)
    have hd1 := hd.trans_le (min_le_left _ _)
    have hd2 := hd.trans_le (min_le_right _ _)
    refine ⟨_, (h2 η).1 hη, tri k _ η v (h3 η ?_) hd1⟩
    have := norm_le_norm_add_norm_sub' η v
    rw [← dist_eq_norm] at this
    linarith
  · intro x hx hxr
    rw [← dist_eq_norm] at hxr
    obtain ⟨ξ, rfl, hξ⟩ := h4 x ((hX k).1 x hx) hxr
    rw [dist_zero_right] at hξ
    have hξ' : ‖ξ‖ ≤ 3 / 2 * r := hξ.trans (by linarith)
    obtain ⟨v, hv, hd⟩ := h1.2 ξ ((h2 ξ).2 hx) hξ'
    exact ⟨v, hv, tri k _ ξ v (h3 ξ (by linarith)) (hd.trans_le (min_le_left _ _))⟩

/-- Upper bound for the limit potential away from the charges. -/
theorem limit_upper (hn : Tendsto n l atTop) (hX : ∀ k, IsGround (n k) (X k))
    (ha : ∀ k, ‖a k‖ = n k) (hT : ∀ k, IsFrame (a k) (T k)) {Φ : E3 → ℝ} {C : ℝ}
    (h1 : ∀ ξ ∉ limSet l (pts n a T X),
      Tendsto (fun k => potS (n k) (X k) (chart (n k) (a k) (T k) ξ)) l (𝓝 (Φ ξ)))
    (hC : ∀ᶠ k in (l : Filter ℕ), ∀ z : E4, ‖z‖ = n k → (∀ x ∈ X k, 1 / 2 ≤ dist x z) →
      potS (n k) (X k) z ≤ C) {x : E3} (hx : ∀ z ∈ limSet l (pts n a T X), 1 ≤ dist x z) :
    Φ x ≤ C := by
  have hxS : x ∉ limSet l (pts n a T X) := fun h => by
    have := hx x h
    rw [dist_self] at this
    linarith
  have hfar : ∀ᶠ k in (l : Filter ℕ), ∀ y ∈ X k,
      1 / 2 ≤ dist y (chart (n k) (a k) (T k) x) := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    obtain ⟨z, hz, hd⟩ := exists_limSet_near hn hX ha hT x (1 / 2) (by
      filter_upwards [hcon] with k hk
      push Not at hk
      obtain ⟨y, hy, hd⟩ := hk
      exact ⟨y, hy, hd.le⟩)
    have := hx z hz
    rw [dist_comm] at this
    linarith
  refine le_of_tendsto (h1 x hxS) ?_
  filter_upwards [hC, hfar, hn.eventually_gt_atTop 0] with k k1 k2 k3
  exact k1 _ (norm_chart k3 (ha k) (hT k) x) k2

/-- The limit potential is nonnegative away from the charges. -/
theorem limit_nonneg (hn : Tendsto n l atTop) (hX : ∀ k, IsGround (n k) (X k))
    (ha : ∀ k, ‖a k‖ = n k) (hT : ∀ k, IsFrame (a k) (T k)) {Φ : E3 → ℝ}
    (h1 : ∀ ξ ∉ limSet l (pts n a T X),
      Tendsto (fun k => potS (n k) (X k) (chart (n k) (a k) (T k) ξ)) l (𝓝 (Φ ξ)))
    {x : E3} (hx : x ∉ limSet l (pts n a T X)) : 0 ≤ Φ x := by
  refine ge_of_tendsto (h1 x hx) ?_
  filter_upwards [eventually_mem_pts (X := X) hn ha hT, eventually_notMem_pts hx,
    hn.eventually_ge_atTop 1] with k k1 k2 k3
  exact (hX k).potS_nonneg k3 (norm_chart (by linarith) (ha k) (hT k) x)
    fun h => k2 ((k1 x).2 h)

end

/-- Local limits of minimizers are equilibrium configurations, with uniform constants. -/
theorem exists_limit : ∃ δ R C : ℝ, 0 < δ ∧ 0 < R ∧ 0 < C ∧
    ∀ (n : ℕ → ℝ), Tendsto n atTop atTop → ∀ X : ℕ → Finset E4, (∀ k, IsGround (n k) (X k)) →
    ∀ a : ℕ → E4, (∀ k, a k ∈ X k) → ∀ T : ℕ → E3 →ₗᵢ[ℝ] E4, (∀ k, IsFrame (a k) (T k)) →
    ∃ (Y : Set E3) (Φ : E3 → ℝ), IsEquilibrium Y Φ 0 ∧ 0 ∈ Y ∧
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ dist x y) ∧
      (∀ p : E3, ∃ x ∈ Y, dist x p ≤ R) ∧
      (∀ x ∉ Y, 0 ≤ Φ x) ∧
      (∀ x, (∀ z ∈ Y, 1 ≤ dist x z) → Φ x ≤ C) ∧
      ∀ r ε : ℝ, 0 < r → 0 < ε → ∃ᶠ k in atTop,
        (∀ v ∈ Y, ‖v‖ ≤ r → ∃ x ∈ X k, ‖x - a k - T k v‖ < ε) ∧
        (∀ x ∈ X k, ‖x - a k‖ ≤ r → ∃ v ∈ Y, ‖x - a k - T k v‖ < ε) := by
  obtain ⟨δ, R, C, n₀, hδ, hR, hC, -, hE⟩ := ground_estimates
  refine ⟨δ, 3 / 2 * R, C, hδ, by positivity, hC, ?_⟩
  intro n hn X hX a haX T hT
  set l : Ultrafilter ℕ := hyperfilter ℕ with hl
  have hle : (l : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  have hnl : Tendsto n l atTop := hn.mono_left hle
  have ha : ∀ k, ‖a k‖ = n k := fun k => (hX k).1 _ (haX k)
  have hE' : ∀ᶠ k in (l : Filter ℕ), _ := (hnl.eventually_ge_atTop n₀).mono fun k hk =>
    hE (n k) hk (X k) (hX k)
  have hs := hE'.mono fun k hk => hk.1
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := exists_limit_phi hnl hX haX hT hδ hs
  have hsep := limSet_separated l (pts_separated hnl ha hT hs)
  have hcov : ∀ p : E3, ∃ x ∈ limSet l (pts n a T X), dist x p ≤ 3 / 2 * R := fun p => by
    refine exists_limSet_near hnl hX ha hT p R ?_
    filter_upwards [hE', hnl.eventually_gt_atTop 0] with k k1 k2
    exact k1.2.1 _ (norm_chart k2 (ha k) (hT k) p)
  refine ⟨limSet l (pts n a T X), Φ, ?_, ?_, hsep, hcov, ?_, ?_, ?_⟩
  · exact
      { infinite := infinite_of_covering hcov
        separated := ⟨δ, hδ, hsep⟩
        continuousOn := h3
        finitePart := h4
        locallyIntegrable := h5
        poisson := h6
        stable := fun D _ P Q hP hQ => limit_stable hnl hX ha hT h1 h2 hP hQ }
  · intro ε hε
    filter_upwards [eventually_mem_pts (X := X) hnl ha hT, hnl.eventually_gt_atTop 0]
      with k k1 k2
    refine ⟨0, (k1 0).2 ?_, by rwa [dist_self]⟩
    rw [chart_zero k2]
    exact haX k
  · intro x hx
    exact limit_nonneg hnl hX ha hT h1 hx
  · intro x hx
    exact limit_upper hnl hX ha hT h1 (hE'.mono fun k hk => hk.2.2) hx
  · intro r ε hr hε
    exact ((limit_close hnl hX ha hT hδ hs hr hε).frequently).filter_mono hle

end Jellium
