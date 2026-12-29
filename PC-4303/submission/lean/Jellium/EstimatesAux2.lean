import Jellium.Minimizer
import Jellium.Chart
import Jellium.EstimatesAux1

/-!
The chart potential of a minimizer: lower bound, average around a charge, separation.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff

namespace Jellium

theorem mfac_zero (n : ℝ) : mfac n 0 = 1 := by simp [mfac]


theorem muS_pos {n : ℝ} (hn : 0 < n) : 0 < muS n := by
  unfold muS; positivity

theorem mfac_sq_le {n : ℝ} (hn : 1 ≤ n) (ξ : E3) : mfac n ξ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 / 4 := by
  rw [mfac_sq (by linarith)]
  have : (4 : ℝ) ≤ 4 * n ^ 2 := by nlinarith
  gcongr

section
variable {n : ℝ} {a : E4} {T : E3 →ₗᵢ[ℝ] E4} {X : Finset E4}

theorem chartPot_eq_npot (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T)
    (hX : ∀ x ∈ X, ‖x‖ = n) : ∃ k, chartPot n a T X = npot (pull n a T X) (mfac n) k := by
  classical
  refine ⟨(if -a ∈ X then 1 / (2 * n) else 0) - muS n, ?_⟩
  funext ξ
  rw [chartPot_eq hn ha hT hX, npot, Finset.sum_erase _ (by simp), add_sub_assoc]
  congr 1
  exact Finset.sum_congr rfl fun η _ => by rw [mul_one_div]

theorem chartPot_zero (hn : 0 < n) : chartPot n a T X 0 = potS n X a := by
  rw [chartPot, chart_zero hn, mfac_zero]; ring

theorem ae_chart_notMem (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) (X : Finset E4) :
    ∀ᵐ ξ : E3, chart n a T ξ ∉ X := by
  filter_upwards [ae_notMem_finset (pull n a T X)] with ξ hξ
  rwa [mem_pull hn ha hT] at hξ

theorem integrableOn_chartPot (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T)
    (hX : ∀ x ∈ X, ‖x‖ = n) (c : E3) (ρ : ℝ) : IntegrableOn (chartPot n a T X) (ball c ρ) := by
  obtain ⟨k, hk⟩ := chartPot_eq_npot hn ha hT hX
  rw [hk]
  exact integrableOn_npot _ _ _ _ _

/-- Mean value property of the chart potential away from the charges. -/
theorem setAverage_chartPot_eq (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T)
    (hX : ∀ x ∈ X, ‖x‖ = n) (c : E3) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ η, chart n a T η ∈ X → ρ ≤ dist c η) :
    ⨍ ξ in ball c ρ, chartPot n a T X ξ = chartPot n a T X c := by
  obtain ⟨k, hk⟩ := chartPot_eq_npot hn ha hT hX
  rw [hk]
  exact setAverage_npot_eq _ _ _ _ hρ fun η hη => h η ((mem_pull hn ha hT).1 hη)

/-- Step (0): lower bound off the charges. -/
theorem chartPot_lower (hn : 1 ≤ n) (ha : ‖a‖ = n) (hT : IsFrame a T) (hX : IsGround n X)
    {ξ : E3} (hξ : chart n a T ξ ∉ X) : -(2 * π / 3 * ‖ξ‖ ^ 2) ≤ chartPot n a T X ξ := by
  have hn0 : 0 < n := by linarith
  have h1 := hX.potS_nonneg hn (norm_chart hn0 ha hT ξ) hξ
  rw [potS_chart] at h1
  have h2 := muS_mul_mfac_sub_one_le hn0 ξ
  have h3 := one_le_mfac n ξ
  have h4 : 0 ≤ 2 * π / 3 * ‖ξ‖ ^ 2 := by positivity
  by_contra hlt
  push Not at hlt
  nlinarith

theorem ae_chartPot_lower (hn : 1 ≤ n) (ha : ‖a‖ = n) (hT : IsFrame a T) (hX : IsGround n X) :
    ∀ᵐ ξ : E3, -(2 * π / 3 * ‖ξ‖ ^ 2) ≤ chartPot n a T X ξ := by
  filter_upwards [ae_chart_notMem (by linarith) ha hT X] with ξ hξ
  exact chartPot_lower hn ha hT hX hξ

/-- Step (1): upper bound on the average around a charge. -/
theorem setAverage_chartPot_le (hn : 1 ≤ n) (hT : IsFrame a T) (hX : IsGround n X) (haX : a ∈ X)
    {ρ : ℝ} (hρ : 0 < ρ) : ⨍ ξ in ball (0 : E3) ρ, chartPot n a T X ξ ≤ 3 / (2 * ρ) := by
  have hn0 : 0 < n := by linarith
  have h0 : chartPot n a T X 0 ≤ 0 := by
    rw [chartPot_zero hn0]; exact hX.potS_nonpos hn haX
  obtain ⟨k, hk⟩ := chartPot_eq_npot hn0 (hX.1 a haX) hT hX.1
  rw [hk] at h0 ⊢
  have := setAverage_npot_le (pull n a T X) (mfac n) (fun η => (mfac_pos n η).le) k 0 hρ
  rw [mfac_zero, one_mul] at this
  linarith

theorem integrableOn_sq (c : E3) (ρ k : ℝ) : IntegrableOn (fun ξ : E3 => k * ‖ξ‖ ^ 2) (ball c ρ) :=
  integrableOn_of_continuous (by fun_prop) c ρ

/-- Step (2): separation in the chart. -/
theorem norm_ge_of_charge (hn : 1 ≤ n) (hT : IsFrame a T) (hX : IsGround n X) (haX : a ∈ X)
    {ζ : E3} (hζ : chart n a T ζ ∈ X) (hζ0 : ζ ≠ 0) : 1 / 6 ≤ ‖ζ‖ := by
  have hn0 : 0 < n := by linarith
  have ha := hX.1 a haX
  have h0 : chartPot n a T X 0 ≤ 0 := by
    rw [chartPot_zero hn0]; exact hX.potS_nonpos hn haX
  have hlow : -(2 * π / 3) ≤ ⨍ ξ in ball (0 : E3) 1, chartPot n a T X ξ := by
    rw [← setAverage_const' (0 : E3) one_pos (-(2 * π / 3))]
    refine setAverage_mono' one_pos (integrableOn_const (vol_ball_ne_top _ _))
      (integrableOn_chartPot hn0 ha hT hX.1 _ _) ?_
    filter_upwards [ae_chartPot_lower hn ha hT hX] with ξ hξ hb
    have h1 : ‖ξ‖ < 1 := by simpa using hb
    have h2 : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ]
    have h3 : 0 < 2 * π / 3 := by positivity
    nlinarith
  obtain ⟨k, hk⟩ := chartPot_eq_npot hn0 ha hT hX.1
  rw [hk] at h0 hlow
  have := setAverage_npot_le_sep (pull n a T X) (mfac n) (one_le_mfac n) k 0 one_pos
    ((mem_pull hn0 ha hT).2 hζ) hζ0
  rw [mfac_zero, dist_zero_left] at this
  have hπ := Real.pi_lt_d2
  have h6 : 1 / ‖ζ‖ ≤ 6 := by linarith
  have hp : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  rw [div_le_iff₀ hp] at h6
  linarith

theorem ground_separated (hn : 1 ≤ n) (hX : IsGround n X) {x y : E4} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) : 1 / 7 ≤ dist x y := by
  have hn0 : 0 < n := by linarith
  have hxn := hX.1 x hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxn; linarith
  obtain ⟨T, hT⟩ := exists_isFrame x hx0
  by_cases hya : y = -x
  · rw [hya, ← chart_zero (a := x) (T := T) hn0]
    have := dist_chart_antipode hn0 hxn hT 0
    rw [mfac_zero] at this
    rw [chart_zero hn0] at this ⊢
    rw [this]; linarith
  · obtain ⟨ζ, hζ⟩ := exists_chart_eq hn0 hxn hT (hX.1 y hy) hya
    have hζ0 : ζ ≠ 0 := by
      rintro rfl; rw [chart_zero hn0] at hζ; exact hxy hζ
    have h1 := norm_ge_of_charge hn hT hX hx (hζ ▸ hy) hζ0
    have h2 := dist_chart hn0 hxn hT 0 ζ
    rw [chart_zero hn0, hζ, mfac_zero, one_mul, dist_zero_left] at h2
    rw [h2, le_div_iff₀ (mfac_pos n ζ)]
    have h3 := mfac_sq_le hn ζ
    have h4 : mfac n ζ ≤ 7 * ‖ζ‖ := by
      refine (sq_le_sq₀ (mfac_pos n ζ).le (by positivity)).1 ?_
      nlinarith
    linarith

end

end Jellium
