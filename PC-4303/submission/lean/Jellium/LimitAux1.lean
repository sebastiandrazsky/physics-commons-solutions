import Jellium.Chart
import Jellium.LimitSet

/-!
Geometry of the charts for large radius: points of the sphere near `chart x` come from points of
`ℝ³` near `x`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-- A point of the sphere at distance `d ≤ R` from `chart x` is `chart ξ` with
`dist ξ x ≤ 3/2 d`, once the radius is large. -/
theorem exists_chart_near_of_le {n R : ℝ} (hn : 0 < n) (hR : R ≤ n / 5) {a : E4}
    (ha : ‖a‖ = n) {T : E3 →ₗᵢ[ℝ] E4} (hT : IsFrame a T) {x : E3} (hx : mfac n x ≤ 10 / 9)
    {y : E4} (hy : ‖y‖ = n) (hd : dist y (chart n a T x) ≤ R) :
    ∃ ξ, chart n a T ξ = y ∧ dist ξ x ≤ 3 / 2 * dist y (chart n a T x) := by
  have hm := mfac_pos n x
  have hA : 9 / 5 * n ≤ dist (chart n a T x) (-a) := by
    rw [dist_chart_antipode hn ha hT, le_div_iff₀ hm]
    nlinarith
  have hB : 8 / 5 * n ≤ dist y (-a) := by
    have := dist_triangle_left (chart n a T x) (-a) y
    linarith
  have hne : y ≠ -a := by
    rintro rfl
    rw [dist_self] at hB
    linarith
  obtain ⟨ξ, rfl⟩ := exists_chart_eq hn ha hT hy hne
  refine ⟨ξ, rfl, ?_⟩
  have hk := mfac_pos n ξ
  rw [dist_chart_antipode hn ha hT, le_div_iff₀ hk] at hB
  have hk2 : mfac n ξ ≤ 5 / 4 := by nlinarith
  have hp : mfac n ξ * mfac n x ≤ 3 / 2 := by nlinarith
  have hpp : 0 < mfac n ξ * mfac n x := by positivity
  rw [dist_chart hn ha hT, ← mul_div_assoc, le_div_iff₀ hpp]
  nlinarith [dist_nonneg (x := ξ) (y := x)]

/-- Distances in the chart are at least the distances on the sphere. -/
theorem dist_chart_le {n : ℝ} (hn : 0 < n) {a : E4} (ha : ‖a‖ = n) {T : E3 →ₗᵢ[ℝ] E4}
    (hT : IsFrame a T) (ξ η : E3) : dist (chart n a T ξ) (chart n a T η) ≤ dist ξ η := by
  rw [dist_chart hn ha hT]
  exact div_le_self dist_nonneg
    (one_le_mul_of_one_le_of_one_le (one_le_mfac n ξ) (one_le_mfac n η))

section
variable {l : Filter ℕ} {n : ℕ → ℝ} {a : ℕ → E4} {T : ℕ → E3 →ₗᵢ[ℝ] E4}

theorem tendsto_mfac_comp (hn : Tendsto n l atTop) {h : ℕ → E3} {x : E3}
    (hh : Tendsto h l (𝓝 x)) : Tendsto (fun k => mfac (n k) (h k)) l (𝓝 1) := by
  have hb : ∀ᶠ k in l, h k ∈ closedBall (0 : E3) (‖x‖ + 1) := by
    filter_upwards [hh.norm.eventually_le_const (lt_add_one ‖x‖)] with k hk
    exact mem_closedBall_zero_iff.2 hk
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendsto_mfac hn (‖x‖ + 1)) ε hε, hb]
    with k h1 h2
  rw [dist_comm]
  exact h1 _ h2

theorem tendsto_curv_comp (hn : Tendsto n l atTop) {h : ℕ → E3} {x : E3}
    (hh : Tendsto h l (𝓝 x)) :
    Tendsto (fun k => muS (n k) * (mfac (n k) (h k) - 1)) l (𝓝 (2 * π / 3 * ‖x‖ ^ 2)) := by
  have hb : ∀ᶠ k in l, h k ∈ closedBall (0 : E3) (‖x‖ + 1) := by
    filter_upwards [hh.norm.eventually_le_const (lt_add_one ‖x‖)] with k hk
    exact mem_closedBall_zero_iff.2 hk
  have h2 : Tendsto (fun k => 2 * π / 3 * ‖h k‖ ^ 2) l (𝓝 (2 * π / 3 * ‖x‖ ^ 2)) :=
    (hh.norm.pow 2).const_mul _
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendsto_muS_mul_mfac_sub_one hn (‖x‖ + 1))
    (ε / 2) (half_pos hε), hb, Metric.tendsto_nhds.1 h2 (ε / 2) (half_pos hε)] with k h3 h4 h5
  have h6 := h3 _ h4
  rw [dist_comm] at h6
  linarith [dist_triangle (muS (n k) * (mfac (n k) (h k) - 1)) (2 * π / 3 * ‖h k‖ ^ 2)
    (2 * π / 3 * ‖x‖ ^ 2)]

theorem tendsto_dist_chart (hn : Tendsto n l atTop) (ha : ∀ k, ‖a k‖ = n k)
    (hT : ∀ k, IsFrame (a k) (T k)) {h g : ℕ → E3} {x y : E3}
    (hh : Tendsto h l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun k => dist (chart (n k) (a k) (T k) (h k)) (chart (n k) (a k) (T k) (g k))) l
      (𝓝 (dist x y)) := by
  have h1 := (hh.dist hg).div ((tendsto_mfac_comp hn hh).mul (tendsto_mfac_comp hn hg))
    (by norm_num)
  rw [mul_one, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with k hk
  exact (dist_chart hk (ha k) (hT k) _ _).symm

/-- `exists_chart_near_of_le` along a filter. -/
theorem exists_chart_near (hn : Tendsto n l atTop) (ha : ∀ k, ‖a k‖ = n k)
    (hT : ∀ k, IsFrame (a k) (T k)) (x : E3) (R : ℝ) :
    ∀ᶠ k in l, ∀ y : E4, ‖y‖ = n k → dist y (chart (n k) (a k) (T k) x) ≤ R →
      ∃ ξ, chart (n k) (a k) (T k) ξ = y ∧
        dist ξ x ≤ 3 / 2 * dist y (chart (n k) (a k) (T k) x) := by
  filter_upwards [hn.eventually_gt_atTop 0, hn.eventually_ge_atTop (5 * R),
    (tendsto_mfac_comp hn (tendsto_const_nhds (x := x))).eventually_le_const
      (show (1 : ℝ) < 10 / 9 by norm_num)] with k h1 h2 h3 y hy hd
  exact exists_chart_near_of_le h1 (by linarith) (ha k) (hT k) h3 hy hd

/-- The chart is close to its linear approximation on bounded sets. -/
theorem chart_linear_close (hn : Tendsto n l atTop) (ha : ∀ k, ‖a k‖ = n k)
    (hT : ∀ k, IsFrame (a k) (T k)) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ ξ : E3, ‖ξ‖ ≤ ρ → ‖chart (n k) (a k) (T k) ξ - a k - T k ξ‖ < ε := by
  filter_upwards [hn.eventually_gt_atTop 0, hn.eventually_gt_atTop (ρ ^ 2 / (2 * ε))]
    with k h1 h2 ξ hξ
  refine (norm_chart_sub_le h1 (ha k) (hT k) ξ).trans_lt ?_
  have h3 : ‖ξ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
  rw [div_lt_iff₀ (by positivity)] at h2 ⊢
  linarith

end

end Jellium
