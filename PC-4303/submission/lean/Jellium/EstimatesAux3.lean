import Jellium.EstimatesAux2

/-!
Upper bound for the potential of a minimizer at distance at least `1/2` from the charges.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff

namespace Jellium

theorem potS_add_muS_pos {n : ℝ} {X : Finset E4} (hne : X.Nonempty) {w : E4} (hw : w ∉ X) :
    0 < potS n X w + muS n := by
  rw [potS, Finset.erase_eq_of_notMem hw, sub_add_cancel]
  refine Finset.sum_pos (fun y hy => ?_) hne
  have : 0 < dist w y := dist_pos.2 fun h => hw (h ▸ hy)
  positivity

theorem one_lt_mfac {n : ℝ} (hn : 0 < n) {ξ : E3} (hξ : ξ ≠ 0) : 1 < mfac n ξ := by
  have h1 := mfac_sq hn ξ
  have h2 : 0 < ‖ξ‖ ^ 2 / (4 * n ^ 2) := by
    have := norm_pos_iff.2 hξ
    positivity
  nlinarith [mfac_pos n ξ]

theorem notMem_of_dist {X : Finset E4} {w : E4} (h : ∀ x ∈ X, 1 / 2 ≤ dist x w) : w ∉ X := by
  intro hw
  have := h w hw
  rw [dist_self] at this
  linarith

section
variable {n : ℝ} {X : Finset E4}

theorem ne_zero_of_norm (hn : 1 ≤ n) {z : E4} (hz : ‖z‖ = n) : z ≠ 0 := by
  rintro rfl; simp at hz; linarith

/-- Distance from the centre in the chart. -/
theorem dist_chart_center (hn : 0 < n) {z : E4} (hz : ‖z‖ = n) {T : E3 →ₗᵢ[ℝ] E4}
    (hT : IsFrame z T) (ξ : E3) : dist (chart n z T ξ) z = ‖ξ‖ / mfac n ξ := by
  have h := dist_chart hn hz hT ξ 0
  rwa [chart_zero hn, mfac_zero, mul_one, dist_zero_right] at h

theorem dist_chart_center_le (hn : 0 < n) {z : E4} (hz : ‖z‖ = n) {T : E3 →ₗᵢ[ℝ] E4}
    (hT : IsFrame z T) (ξ : E3) : dist (chart n z T ξ) z ≤ ‖ξ‖ := by
  rw [dist_chart_center hn hz hT]
  exact div_le_self (norm_nonneg _) (one_le_mfac n ξ)

/-- A maximum point of the potential on `U` touches a charge. -/
theorem no_free_max (hn : 1 ≤ n) (hX : IsGround n X) {z : E4} (hz : ‖z‖ = n)
    (hfree : ∀ x ∈ X, 1 / 2 < dist x z)
    (hmax : ∀ w, ‖w‖ = n → (∀ x ∈ X, 1 / 2 ≤ dist x w) → potS n X w ≤ potS n X z) : False := by
  have hn0 : 0 < n := by linarith
  have hne := hX.nonempty hn
  obtain ⟨T, hT⟩ := exists_isFrame z (ne_zero_of_norm hn hz)
  obtain ⟨x₀, hx₀, hmin⟩ := X.exists_min_image (fun x => dist x z) hne
  set r := min (dist x₀ z - 1 / 2) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (by linarith [hfree x₀ hx₀]) (by norm_num)
  have hU : ∀ ξ ∈ ball (0 : E3) r, ∀ x ∈ X, 1 / 2 ≤ dist x (chart n z T ξ) := by
    intro ξ hξ x hx
    have h1 : ‖ξ‖ < r := by simpa using hξ
    have h2 := dist_chart_center_le hn0 hz hT ξ
    have h3 := dist_triangle x (chart n z T ξ) z
    have h4 := hmin x hx
    have h5 := min_le_left (dist x₀ z - 1 / 2) (1 / 2)
    linarith
  have havg : ⨍ ξ in ball (0 : E3) r, chartPot n z T X ξ = chartPot n z T X 0 := by
    refine setAverage_chartPot_eq hn0 hz hT hX.1 0 hr0 fun η hη => ?_
    have h1 := hfree _ hη
    rw [dist_chart_center hn0 hz hT, lt_div_iff₀ (mfac_pos n η)] at h1
    have h2 := min_le_right (dist x₀ z - 1 / 2) (1 / 2)
    rw [dist_zero_left]
    linarith [one_le_mfac n η]
  have hae : (ball (0 : E3) r \ {0} : Set E3) =ᵐ[volume] ball (0 : E3) r :=
    sdiff_null_ae_eq_self (measure_singleton _)
  rw [← setAverage_congr hae] at havg
  obtain ⟨ξ, hξ, hle⟩ := exists_setAverage_le (μ := volume) (s := ball (0 : E3) r \ {0})
    (f := chartPot n z T X)
    (by rw [measure_congr hae]; exact vol_ball_ne_zero _ hr0)
    (by rw [measure_congr hae]; exact vol_ball_ne_top _ _)
    ((integrableOn_chartPot hn0 hz hT hX.1 0 r).mono_set sdiff_subset)
  rw [havg, chartPot_zero hn0] at hle
  have h1 := hmax _ (norm_chart hn0 hz hT ξ) (hU ξ hξ.1)
  have h2 := potS_add_muS_pos (n := n) hne (notMem_of_dist (hU ξ hξ.1))
  rw [potS_chart] at h1 h2
  have h3 := one_lt_mfac hn0 (ξ := ξ) (by simpa using hξ.2)
  have h4 : mfac n ξ * chartPot n z T X ξ + muS n * (mfac n ξ - 1) + muS n =
    mfac n ξ * (chartPot n z T X ξ + muS n) := by ring
  rw [h4] at h2
  have h5 : 0 < chartPot n z T X ξ + muS n := (mul_pos_iff_of_pos_left (mfac_pos n ξ)).1 h2
  nlinarith [mul_pos (sub_pos.2 h3) h5]

/-- The potential at distance exactly `1/2` from a charge and at least `1/2` from the others. -/
theorem potS_le_of_touch (hn : 1 ≤ n) (hX : IsGround n X) {z a : E4} (hz : ‖z‖ = n) (ha : a ∈ X)
    (haz : dist a z = 1 / 2) (hU : ∀ x ∈ X, 1 / 2 ≤ dist x z) : potS n X z ≤ 1200 := by
  have hn0 : 0 < n := by linarith
  have han := hX.1 a ha
  obtain ⟨T, hT⟩ := exists_isFrame a (ne_zero_of_norm hn han)
  have hza : z ≠ -a := by
    rintro rfl
    have h1 := dist_chart_antipode hn0 han hT 0
    rw [mfac_zero, chart_zero hn0] at h1
    linarith
  obtain ⟨ζ, rfl⟩ := exists_chart_eq hn0 han hT hz hza
  rw [dist_comm, dist_chart_center hn0 han hT, div_eq_iff (mfac_pos n ζ).ne'] at haz
  have hm1 := one_le_mfac n ζ
  have hm2 := mfac_sq_le hn ζ
  have hζ1 : ‖ζ‖ ≤ 1 := by nlinarith [norm_nonneg ζ]
  have hm3 : mfac n ζ ≤ 2 := by linarith
  set W := chartPot n a T X with hW
  have hWi : ∀ c ρ, IntegrableOn W (ball c ρ) := integrableOn_chartPot hn0 han hT hX.1
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have h1 : ⨍ ξ in ball ζ (1 / 2), W ξ = W ζ := by
    refine setAverage_chartPot_eq hn0 han hT hX.1 ζ (by norm_num) fun η hη => ?_
    have h2 := hU _ hη
    rw [dist_comm, dist_chart hn0 han hT,
      le_div_iff₀ (mul_pos (mfac_pos n ζ) (mfac_pos n η))] at h2
    nlinarith [one_le_mfac n η]
  have h2 : ⨍ ξ in ball ζ (1 / 2), W ξ ≤
      ⨍ ξ in ball ζ (1 / 2), (W ξ + 2 * π / 3 * ‖ξ‖ ^ 2) := by
    refine setAverage_mono' (by norm_num) (hWi _ _) ((hWi _ _).add (integrableOn_sq _ _ _))
      (Eventually.of_forall fun ξ _ => ?_)
    have : 0 ≤ 2 * π / 3 * ‖ξ‖ ^ 2 := by positivity
    linarith
  have h3 : ⨍ ξ in ball ζ (1 / 2), (W ξ + 2 * π / 3 * ‖ξ‖ ^ 2) ≤
      64 * ⨍ ξ in ball (0 : E3) 2, (W ξ + 2 * π / 3 * ‖ξ‖ ^ 2) := by
    refine setAverage_le_64 hζ1 ((hWi _ _).add (integrableOn_sq _ _ _)) ?_
    filter_upwards [ae_chartPot_lower hn han hT hX] with ξ hξ _
    linarith
  rw [setAverage_add' (hWi 0 2) (integrableOn_sq 0 2 _)] at h3
  have h4 : ⨍ ξ in ball (0 : E3) 2, W ξ ≤ 3 / (2 * 2) :=
    setAverage_chartPot_le hn hT hX ha (by norm_num)
  have h5 := setAverage_sq_le (k := 2 * π / 3) (ρ := 2) (by positivity) (by norm_num)
  have h6 : W ζ ≤ 590 := by linarith
  rw [potS_chart]
  have h7 := muS_mul_mfac_sub_one_le hn0 ζ
  have h8 : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
  have h9 : 2 * π / 3 * ‖ζ‖ ^ 2 ≤ 2 * π / 3 := by
    nlinarith [show 0 < 2 * π / 3 by positivity]
  have h10 : mfac n ζ * W ζ ≤ 2 * 590 := by
    nlinarith
  linarith

theorem continuousOn_potS (n : ℝ) (X : Finset E4) :
    ContinuousOn (potS n X) {w | ∀ x ∈ X, 1 / 2 ≤ dist x w} := by
  have h : ContinuousOn (fun w => ∑ y ∈ X, 1 / dist w y - muS n)
      {w | ∀ x ∈ X, 1 / 2 ≤ dist x w} := by
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun y hy => ?_) continuousOn_const
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun w hw => ?_
    have h1 : 1 / 2 ≤ dist y w := hw y hy
    rw [dist_comm] at h1
    linarith
  refine h.congr fun w hw => ?_
  rw [potS, Finset.erase_eq_of_notMem (notMem_of_dist hw)]

/-- Step (3): the upper bound. -/
theorem ground_upper (hn : 1 ≤ n) (hX : IsGround n X) {z : E4} (hz : ‖z‖ = n)
    (hU : ∀ x ∈ X, 1 / 2 ≤ dist x z) : potS n X z ≤ 1200 := by
  have hcl : IsClosed {w : E4 | ∀ x ∈ X, 1 / 2 ≤ dist x w} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun x _ => isClosed_le continuous_const (by fun_prop)
  have hcomp : IsCompact (sphere (0 : E4) n ∩ {w | ∀ x ∈ X, 1 / 2 ≤ dist x w}) :=
    (isCompact_sphere _ _).inter_right hcl
  obtain ⟨w, hw, hmax⟩ := hcomp.exists_isMaxOn ⟨z, by simpa using hz, hU⟩
    ((continuousOn_potS n X).mono inter_subset_right)
  have hwn : ‖w‖ = n := by simpa using hw.1
  have hmax' : ∀ v, ‖v‖ = n → (∀ x ∈ X, 1 / 2 ≤ dist x v) → potS n X v ≤ potS n X w :=
    fun v hv hv' => hmax ⟨by simpa using hv, hv'⟩
  refine (hmax' z hz hU).trans ?_
  by_cases hfree : ∀ x ∈ X, 1 / 2 < dist x w
  · exact (no_free_max hn hX hwn hfree hmax').elim
  · push Not at hfree
    obtain ⟨a, ha, haw⟩ := hfree
    exact potS_le_of_touch hn hX hwn ha (le_antisymm haw (hw.2 a ha)) hw.2

end

end Jellium
