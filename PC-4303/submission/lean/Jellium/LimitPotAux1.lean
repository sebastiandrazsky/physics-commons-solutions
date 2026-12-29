import Jellium.LimitSet
import Jellium.Newton
import Jellium.Fundamental

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-! Auxiliary facts for `exists_limit_potential`, part 1: real analysis. -/

/-- A continuous cut-off. -/
theorem lp_exists_cutoff {R : ℝ} (hR : 0 < R) : ∃ χ : E3 → ℝ, Continuous χ ∧ (∀ x, 0 ≤ χ x) ∧
    (∀ x, χ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ 2 * R → χ x = 1) ∧ (∀ x, 3 * R ≤ ‖x‖ → χ x = 0) := by
  refine ⟨fun x => max 0 (min 1 (3 - ‖x‖ / R)), by fun_prop, fun x => le_max_left _ _,
    fun x => max_le zero_le_one (min_le_left _ _), fun x hx => ?_, fun x hx => ?_⟩
  · have : ‖x‖ / R ≤ 2 := by rw [div_le_iff₀ hR]; exact hx
    change max 0 (min 1 (3 - ‖x‖ / R)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have : 3 ≤ ‖x‖ / R := by rw [le_div_iff₀ hR]; exact hx
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem lp_vol_ball (c : E3) {r : ℝ} (hr : 0 < r) :
    volume.real (ball c r) = r ^ 3 * volume.real (ball (0 : E3) 1) := by
  have := Measure.addHaar_ball_mul_of_pos (volume : Measure E3) c hr 1
  simp only [mul_one, finrank_euclideanSpace, Fintype.card_fin] at this
  rw [measureReal_def, measureReal_def, this, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem lp_vol_pos : 0 < volume.real (ball (0 : E3) 1) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne

/-- mean value property in terms of integrals -/
theorem lp_mean_int {f : E3 → ℝ} {c : E3} {r : ℝ} (hr : 0 < r)
    (h : ⨍ ξ in ball c r, f ξ = f c) :
    ∫ ξ in ball c r, f ξ = r ^ 3 * volume.real (ball (0 : E3) 1) * f c := by
  have hv := lp_vol_pos
  rw [setAverage_eq, lp_vol_ball c hr, smul_eq_mul] at h
  rw [← h]
  field_simp

/-- A bounded function with the ball mean value property is Lipschitz. -/
theorem lp_lipschitz_aux {f : E3 → ℝ} {M R ρ : ℝ} (hρ : 0 < ρ)
    (hint : ∀ c r, ‖c‖ ≤ R → 0 < r → r ≤ ρ → IntegrableOn f (ball c r))
    (hmean : ∀ c r, ‖c‖ ≤ R → 0 < r → r ≤ ρ → ⨍ ξ in ball c r, f ξ = f c)
    (hb : ∀ x, ‖x‖ ≤ R + ρ → |f x| ≤ M) {c c' : E3} (hc : ‖c‖ ≤ R) (hc' : ‖c'‖ ≤ R) :
    f c' - f c ≤ 6 * M / ρ * dist c c' := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb c (by linarith))
  have h1 := abs_le.1 (hb c (by linarith))
  have h2 := abs_le.1 (hb c' (by linarith))
  set d := dist c c' with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hv := lp_vol_pos
  set v := volume.real (ball (0 : E3) 1) with hvdef
  rcases le_or_gt ρ d with h | h
  · have : 6 * M ≤ 6 * M / ρ * d := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      exact mul_le_mul_of_nonneg_left h (by linarith)
    linarith
  · have hsub : ball c' (ρ - d) ⊆ ball c ρ :=
      ball_subset_ball' (by rw [dist_comm c' c]; linarith)
    have hi : IntegrableOn (fun x => f x + M) (ball c ρ) :=
      (hint c ρ hc hρ le_rfl).add (integrableOn_const measure_ball_lt_top.ne)
    have key : ∫ x in ball c' (ρ - d), (f x + M) ≤ ∫ x in ball c ρ, (f x + M) := by
      apply setIntegral_mono_set hi
      · refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx => ?_)
        have hx' : ‖x‖ ≤ R + ρ := by
          have := norm_le_norm_add_norm_sub' x c
          rw [mem_ball, dist_eq_norm] at hx
          linarith
        have := abs_le.1 (hb x hx')
        simp only [Pi.zero_apply]
        linarith
      · exact hsub.eventuallyLE
    have hr' : 0 < ρ - d := by linarith
    have e1 : ∀ (a : E3) (r : ℝ), ‖a‖ ≤ R → 0 < r → r ≤ ρ →
        ∫ x in ball a r, (f x + M) = r ^ 3 * v * (f a + M) := by
      intro a r ha hr hrρ
      rw [integral_add (hint a r ha hr hrρ)
        (integrableOn_const measure_ball_lt_top.ne),
        lp_mean_int hr (hmean a r ha hr hrρ), setIntegral_const, lp_vol_ball a hr, smul_eq_mul]
      ring
    rw [e1 c' _ hc' hr' (by linarith), e1 c ρ hc hρ le_rfl] at key
    have key2 : (ρ - d) ^ 3 * (f c' + M) ≤ ρ ^ 3 * (f c + M) := by
      have : v * ((ρ - d) ^ 3 * (f c' + M)) ≤ v * (ρ ^ 3 * (f c + M)) := by nlinarith
      exact le_of_mul_le_mul_left this hv
    have h3 : ρ ^ 3 - (ρ - d) ^ 3 ≤ 3 * ρ ^ 2 * d := by
      nlinarith [mul_nonneg hd0 hd0, mul_nonneg (mul_nonneg hd0 hd0) (by linarith : 0 ≤ 3 * ρ - d)]
    have h4 : ρ ^ 3 * (f c' - f c) ≤ 3 * ρ ^ 2 * d * (2 * M) := by
      have := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ f c' + M)
      have h5 : 3 * ρ ^ 2 * d * (f c' + M) ≤ 3 * ρ ^ 2 * d * (2 * M) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    have : ρ ^ 2 * ((f c' - f c) * ρ) ≤ ρ ^ 2 * (6 * M * d) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)

theorem lp_lipschitz {f : E3 → ℝ} {M R ρ : ℝ} (hρ : 0 < ρ)
    (hint : ∀ c r, ‖c‖ ≤ R → 0 < r → r ≤ ρ → IntegrableOn f (ball c r))
    (hmean : ∀ c r, ‖c‖ ≤ R → 0 < r → r ≤ ρ → ⨍ ξ in ball c r, f ξ = f c)
    (hb : ∀ x, ‖x‖ ≤ R + ρ → |f x| ≤ M) {c c' : E3} (hc : ‖c‖ ≤ R) (hc' : ‖c'‖ ≤ R) :
    |f c - f c'| ≤ 6 * M / ρ * dist c c' := by
  rw [abs_le]
  have h1 := lp_lipschitz_aux hρ hint hmean hb hc hc'
  have h2 := lp_lipschitz_aux hρ hint hmean hb hc' hc
  rw [dist_comm c' c] at h2
  constructor <;> linarith

/-- An `L¹` bound and the mean value property give a pointwise bound. -/
theorem lp_bound {f : E3 → ℝ} {K r : ℝ} {c : E3} {S : Set E3} (hr : 0 < r)
    (hS : ball c r ⊆ S) (hint : IntegrableOn f S)
    (hmean : ⨍ ξ in ball c r, f ξ = f c) (hK : ∫ ξ in S, |f ξ| ≤ K) :
    |f c| ≤ K / (r ^ 3 * volume.real (ball (0 : E3) 1)) := by
  have hv := lp_vol_pos
  have h0 : 0 < r ^ 3 * volume.real (ball (0 : E3) 1) := by positivity
  rw [le_div_iff₀ h0]
  calc |f c| * (r ^ 3 * volume.real (ball (0 : E3) 1))
      = |∫ ξ in ball c r, f ξ| := by
        rw [lp_mean_int hr hmean, abs_mul, abs_of_pos h0, mul_comm]
    _ ≤ ∫ ξ in ball c r, |f ξ| := abs_integral_le_integral_abs
    _ ≤ ∫ ξ in S, |f ξ| := setIntegral_mono_set hint.abs
        (ae_of_all _ fun x => abs_nonneg _) hS.eventuallyLE
    _ ≤ K := hK

/-- Pointwise limits of equi-Lipschitz functions along an ultrafilter are uniform on balls. -/
theorem lp_uniform (l : Ultrafilter ℕ) {f : ℕ → E3 → ℝ} {g : E3 → ℝ} {R L : ℝ}
    (hL : ∀ᶠ k in (l : Filter ℕ), ∀ c c', ‖c‖ ≤ R → ‖c'‖ ≤ R → |f k c - f k c'| ≤ L * dist c c')
    (hg : ∀ c c', ‖c‖ ≤ R → ‖c'‖ ≤ R → |g c - g c'| ≤ L * dist c c')
    (hlim : ∀ c, ‖c‖ ≤ R → Tendsto (fun k => f k c) l (𝓝 (g c))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in (l : Filter ℕ), ∀ c, ‖c‖ ≤ R → |f k c - g c| ≤ ε := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have hcon' : ∀ᶠ k in (l : Filter ℕ), ∃ c, ‖c‖ ≤ R ∧ ε < |f k c - g c| := by
    filter_upwards [hcon] with k hk
    push Not at hk
    exact hk
  obtain ⟨x, hx⟩ := hcon'.choice
  have hmem : ∀ᶠ k in (l : Filter ℕ), x k ∈ closedBall (0 : E3) R := by
    filter_upwards [hx] with k hk
    simpa using hk.1
  obtain ⟨x0, hx0, hle⟩ := (isCompact_closedBall (0 : E3) R).ultrafilter_le_nhds'
    (l.map x) hmem
  have ht : Tendsto x l (𝓝 x0) := hle
  have hx0' : ‖x0‖ ≤ R := by simpa using hx0
  have hd : Tendsto (fun k => L * dist (x k) x0 + |f k x0 - g x0| + L * dist x0 (x k)) l
      (𝓝 (L * 0 + |g x0 - g x0| + L * 0)) := by
    have h1 : Tendsto (fun k => dist (x k) x0) l (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 ht
    have h2 : Tendsto (fun k => dist x0 (x k)) l (𝓝 0) := by simpa only [dist_comm] using h1
    exact ((h1.const_mul L).add ((hlim x0 hx0').sub_const _).abs).add (h2.const_mul L)
  simp only [mul_zero, sub_self, abs_zero, add_zero] at hd
  obtain ⟨k, hk1, hk2, hk3⟩ := ((hd.eventually_lt_const hε).and (hx.and hL)).exists
  have a1 := hk3 (x k) x0 hk2.1 hx0'
  have a2 := hg x0 (x k) hx0' hk2.1
  have a3 : |f k (x k) - g (x k)| ≤ |f k (x k) - f k x0| + |f k x0 - g x0| + |g x0 - g (x k)| := by
    have e : f k (x k) - g (x k) = (f k (x k) - f k x0) + (f k x0 - g x0) + (g x0 - g (x k)) := by
      ring
    rw [e]
    exact abs_add_three _ _ _
  linarith [hk2.2]

theorem lp_laplacian_continuous {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (Δ φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have h : Continuous (iteratedFDeriv ℝ 2 φ) := hφ.continuous_iteratedFDeriv (by norm_cast)
  fun_prop

theorem lp_laplacian_zero {φ : E3 → ℝ} {x : E3} (hx : x ∉ tsupport φ) : Δ φ x = 0 := by
  have h : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hx
  have := InnerProductSpace.laplacian_congr_nhds h
  rw [this.eq_of_nhds]
  simp

theorem lp_laplacian_hasCompactSupport {φ : E3 → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (Δ φ) :=
  HasCompactSupport.intro hc fun _ hx => lp_laplacian_zero hx

theorem lp_integral_laplacian {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, Δ φ x = 0 := by
  have key : ∀ v : E3, Integrable (fun x => iteratedFDeriv ℝ 2 φ x ![v, v]) ∧
      ∫ x, iteratedFDeriv ℝ 2 φ x ![v, v] = 0 := by
    intro v
    set g : E3 → ℝ := fun x => fderiv ℝ φ x v with hg
    have hg1 : ContDiff ℝ 1 g := (hφ.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiff_const
    have hgc : HasCompactSupport g := (hc.fderiv_apply (𝕜 := ℝ) v)
    have e : (fun x => iteratedFDeriv ℝ 2 φ x ![v, v]) = fun x => fderiv ℝ g x v := by
      ext x
      rw [iteratedFDeriv_two_apply]
      have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
        ((hφ.fderiv_right (m := 1) (by norm_cast)).differentiable one_ne_zero) x
      simp only [hg, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have hi : Integrable (fun x => fderiv ℝ g x v) :=
      ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hgc.fderiv_apply (𝕜 := ℝ) v)
    rw [e]
    refine ⟨hi, ?_⟩
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
      (f := fun _ => (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using hi)
      (by simpa using hg1.continuous.integrable_of_hasCompactSupport hgc)
      (fun x _ => differentiableAt_const _) (fun x _ => (hg1.differentiable one_ne_zero) x)
    simpa using this
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  rw [integral_finsetSum _ fun i _ => (key _).1]
  exact Finset.sum_eq_zero fun i _ => (key _).2

end Jellium
