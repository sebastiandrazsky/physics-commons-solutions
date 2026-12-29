import Jellium.FundamentalAux

/-! The regularized Newton kernel `c / √(1 + c² |x-y|²)`: Laplacian, mass, limits. -/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium
namespace Fund

/-- `q c w = (1 + c² w)^(-1/2)`. -/
noncomputable def q (c w : ℝ) : ℝ := (√(1 + c ^ 2 * w))⁻¹

lemma q_pos {c w : ℝ} (hw : 0 ≤ w) : 0 < q c w := by unfold q; positivity

lemma q_sq {c w : ℝ} (hw : 0 ≤ w) : (1 + c ^ 2 * w) * q c w ^ 2 = 1 := by
  have h : 0 < 1 + c ^ 2 * w := by positivity
  rw [q, inv_pow, Real.sq_sqrt h.le, mul_inv_cancel₀ h.ne']

lemma q_deriv {c w : ℝ} (hw : 0 ≤ w) : HasDerivAt (q c) (-(c ^ 2 / 2) * q c w ^ 3) w := by
  have h : 0 < 1 + c ^ 2 * w := by positivity
  have h1 : HasDerivAt (fun w : ℝ => 1 + c ^ 2 * w) (c ^ 2) w := by
    simpa using ((hasDerivAt_id w).const_mul (c ^ 2)).const_add 1
  have h2 := (h1.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne'
  refine h2.congr_deriv ?_
  have h3 : √(1 + c ^ 2 * w) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  unfold q
  field_simp

lemma q_continuous (c : ℝ) (y : E3) : Continuous fun x : E3 => q c (‖x - y‖ ^ 2) := by
  unfold q
  refine Continuous.inv₀ (by fun_prop) fun x => ?_
  positivity

lemma line_comp {f : E3 → ℝ} {g : ℝ → ℝ} {f' g' : ℝ} {x v : E3}
    (hf : HasLineDerivAt ℝ f f' x v) (hg : HasDerivAt g g' (f x)) :
    HasLineDerivAt ℝ (fun z => g (f z)) (g' * f') x v := by
  have hg' : HasDerivAt g g' (f (x + (0 : ℝ) • v)) := by simpa using hg
  exact HasDerivAt.comp (0 : ℝ) hg' hf

lemma line_q (c : ℝ) (i : Fin 3) (x y : E3) :
    HasLineDerivAt ℝ (fun z : E3 => q c (‖z - y‖ ^ 2))
      (-c ^ 2 * (x - y) i * q c (‖x - y‖ ^ 2) ^ 3) x (ee i) := by
  convert line_comp (line_normSq i x y) (q_deriv (c := c) (sq_nonneg ‖x - y‖)) using 1
  ring

/-- First derivatives of the regularized kernel. -/
noncomputable def k1 (c : ℝ) (y : E3) (i : Fin 3) (x : E3) : ℝ :=
  -c ^ 3 * ((x - y) i * q c (‖x - y‖ ^ 2) ^ 3)

/-- Second derivatives of the regularized kernel. -/
noncomputable def k2 (c : ℝ) (y : E3) (i : Fin 3) (x : E3) : ℝ :=
  -c ^ 3 * (q c (‖x - y‖ ^ 2) ^ 3 - 3 * c ^ 2 * (x - y) i ^ 2 * q c (‖x - y‖ ^ 2) ^ 5)

lemma line_k0 (c : ℝ) (i : Fin 3) (x y : E3) :
    HasLineDerivAt ℝ (fun z : E3 => c * q c (‖z - y‖ ^ 2)) (k1 c y i x) x (ee i) := by
  refine (HasDerivAt.const_mul c (line_q c i x y)).congr_deriv ?_
  unfold k1; ring

lemma line_k1 (c : ℝ) (i : Fin 3) (x y : E3) :
    HasLineDerivAt ℝ (k1 c y i) (k2 c y i x) x (ee i) := by
  have h1 := line_coord i x y
  have h2 := HasDerivAt.pow (line_q c i x y) 3
  refine (HasDerivAt.const_mul (-c ^ 3) (HasDerivAt.mul h1 h2)).congr_deriv ?_
  unfold k2
  simp only [Pi.pow_apply, zero_smul, add_zero, Nat.cast_ofNat]
  ring

lemma sum_k2 (c : ℝ) (x y : E3) :
    ∑ i, k2 c y i x = -3 * (c ^ 3 * q c (‖x - y‖ ^ 2) ^ 5) := by
  have h := q_sq (c := c) (sq_nonneg ‖x - y‖)
  have hn : ‖x - y‖ ^ 2 = (x - y) 0 ^ 2 + (x - y) 1 ^ 2 + (x - y) 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  have e : ∑ i, k2 c y i x = -3 * c ^ 3 * q c (‖x - y‖ ^ 2) ^ 3
      + 3 * c ^ 5 * ‖x - y‖ ^ 2 * q c (‖x - y‖ ^ 2) ^ 5 := by
    rw [Fin.sum_univ_three]
    unfold k2
    generalize q c (‖x - y‖ ^ 2) = Q
    rw [hn]; ring
  rw [e]
  generalize q c (‖x - y‖ ^ 2) = Q at h ⊢
  linear_combination (3 * c ^ 3 * Q ^ 3) * h

/-- The regularized identity. -/
lemma reg_identity (c : ℝ) (y : E3) {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∫ x, c * q c (‖x - y‖ ^ 2) * Δ φ x = -3 * ∫ x, c ^ 3 * q c (‖x - y‖ ^ 2) ^ 5 * φ x := by
  have hq := q_continuous c y
  have hz : ∀ i : Fin 3, Continuous fun x : E3 => (x - y) i := fun i => by fun_prop
  rw [green (u := fun x => c * q c (‖x - y‖ ^ 2)) (u' := k1 c y) (u'' := k2 c y) (continuous_const.mul hq)
    (fun i => continuous_const.mul ((hz i).mul (hq.pow 3)))
    (fun i => continuous_const.mul ((hq.pow 3).sub
      ((continuous_const.mul ((hz i).pow 2)).mul (hq.pow 5))))
    (fun i x => line_k0 c i x y) (fun i x => line_k1 c i x y) hφ hc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [sum_k2]
  ring

/-! ### Limits and mass -/

lemma q_scale (c r : ℝ) : q c (r ^ 2) = q 1 ((c * r) ^ 2) := by
  unfold q; congr 3; ring

lemma mul_q_le {c r : ℝ} (hr : 0 < r) : c * q c (r ^ 2) ≤ 1 / r := by
  have h : c * r ≤ √(1 + c ^ 2 * r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h0 : 0 < √(1 + c ^ 2 * r ^ 2) := by positivity
  rw [q, ← div_eq_mul_inv, div_le_div_iff₀ h0 hr]
  linarith

lemma tendsto_mul_q : Tendsto (fun r : ℝ => r * q 1 (r ^ 2)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => √(1 - (1 + r ^ 2)⁻¹)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp h2)
    rw [sub_zero] at h3
    have h4 := (Real.continuous_sqrt.tendsto 1).comp h3
    rw [Real.sqrt_one] at h4
    exact h4
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with r hr
  have h : 0 < 1 + r ^ 2 := by positivity
  have e : 1 - (1 + r ^ 2)⁻¹ = r ^ 2 / (1 + r ^ 2) := by field_simp; ring
  rw [e, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr, q, div_eq_mul_inv]
  simp

lemma tendsto_kernel {r : ℝ} (hr : 0 < r) :
    Tendsto (fun c : ℝ => c * q c (r ^ 2)) atTop (𝓝 (1 / r)) := by
  have h := (tendsto_mul_q.comp (tendsto_id.atTop_mul_const hr)).const_mul (1 / r)
  rw [mul_one] at h
  refine h.congr fun c => ?_
  simp only [Function.comp, id]
  rw [q_scale c r]
  field_simp

lemma radial_mass : ∫ r in Ioi (0 : ℝ), r ^ 2 * q 1 (r ^ 2) ^ 5 = 1 / 3 := by
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => (r * q 1 (r ^ 2)) ^ 3 / 3)
      (r ^ 2 * q 1 (r ^ 2) ^ 5) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => q 1 (r ^ 2)) (-(1 ^ 2 / 2) * q 1 (r ^ 2) ^ 3 * (2 * r)) r :=
      HasDerivAt.comp (h₂ := q 1) r (q_deriv (c := 1) (sq_nonneg r)) (by simpa using hasDerivAt_pow 2 r)
    refine ((((hasDerivAt_id r).mul h1).pow 3).div_const 3).congr_deriv ?_
    have h := q_sq (c := 1) (sq_nonneg r)
    simp only [Pi.mul_apply, id]
    generalize q 1 (r ^ 2) = Q at h ⊢
    norm_num
    linear_combination (-r ^ 2 * Q ^ 3) * h
  have ht : Tendsto (fun r : ℝ => (r * q 1 (r ^ 2)) ^ 3 / 3) atTop (𝓝 (1 / 3)) := by
    simpa using (tendsto_mul_q.pow 3).div_const 3
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun r _ => ?_) ht]
  · simp
  · have := q_pos (c := 1) (sq_nonneg r)
    positivity

lemma volume_real_ball : (volume : Measure E3).real (ball 0 1) = π * 4 / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp [ENNReal.toReal_ofReal (show 0 ≤ π * 4 / 3 by positivity)]

lemma mass : ∫ x : E3, q 1 (‖x‖ ^ 2) ^ 5 = 4 * π / 3 := by
  rw [integral_fun_norm_addHaar volume (fun r => q 1 (r ^ 2) ^ 5), volume_real_ball]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  have := radial_mass
  norm_num at this ⊢
  rw [this]; ring

lemma decay : Tendsto (fun x : E3 => ‖x‖ ^ 3 * q 1 (‖x‖ ^ 2) ^ 5) (Bornology.cobounded E3)
    (𝓝 0) := by
  have h2 : Tendsto (fun r : ℝ => (1 + r ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero))
  have h3 : Tendsto (fun r : ℝ => (r * q 1 (r ^ 2)) ^ 3 * (1 + r ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_mul_q.pow 3).mul h2
  refine (h3.comp tendsto_norm_cobounded_atTop).congr fun x => ?_
  have h := q_sq (c := 1) (sq_nonneg ‖x‖)
  have e : (1 + ‖x‖ ^ 2)⁻¹ = q 1 (‖x‖ ^ 2) ^ 2 := by
    rw [one_pow, one_mul] at h
    exact inv_eq_of_mul_eq_one_right h
  simp only [Function.comp]
  rw [e]; ring

/-- The right-hand side is an approximate identity. -/
lemma tendsto_rhs (y : E3) {φ : E3 → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun c : ℝ => ∫ x, c ^ 3 * q c (‖x - y‖ ^ 2) ^ 5 * φ x) atTop
      (𝓝 (4 * π / 3 * φ y)) := by
  have hpi : 0 < 4 * π / 3 := by positivity
  have h := tendsto_integral_comp_smul_smul_of_integrable' (μ := (volume : Measure E3))
    (φ := fun x : E3 => (4 * π / 3)⁻¹ * q 1 (‖x‖ ^ 2) ^ 5) (g := φ) (x₀ := y)
    (fun x => by have := q_pos (c := 1) (sq_nonneg ‖x‖); positivity)
    (by rw [integral_const_mul, mass, inv_mul_cancel₀ hpi.ne'])
    (by
      have := decay.const_mul (4 * π / 3)⁻¹
      rw [mul_zero] at this
      refine this.congr fun x => ?_
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      ring)
    (hφ.integrable_of_hasCompactSupport hc) hφ.continuousAt
  refine (h.const_mul (4 * π / 3)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with c hc0
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e : q 1 (‖c • (y - x)‖ ^ 2) = q c (‖x - y‖ ^ 2) := by
    rw [q_scale c, norm_smul, Real.norm_of_nonneg hc0, norm_sub_rev]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, e]
  field_simp

/-! ### The left-hand side -/

lemma inv_norm_locInt : LocallyIntegrable (fun x : E3 => 1 / ‖x‖) := by
  have hb : ∀ r : ℝ, IntegrableOn (fun x : E3 => 1 / ‖x‖) (ball 0 r) := by
    intro r
    rw [integrableOn_fun_norm_addHaar volume (f := fun t : ℝ => 1 / t)]
    have h : IntegrableOn (fun t : ℝ => t) (Ioo 0 r) :=
      (continuous_id.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioo
    have := ht.1.ne'
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    norm_num
    field_simp
  intro x
  exact ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (by simp), hb _⟩

lemma inv_dist_integrable (y : E3) {g : E3 → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable fun x => 1 / dist x y * g x := by
  have h1 : Integrable fun x : E3 => 1 / ‖x‖ * g (x + y) := by
    have hc' : HasCompactSupport fun x => g (x + y) :=
      hc.comp_homeomorph (Homeomorph.addRight y)
    have hg' : Continuous fun x => g (x + y) := by fun_prop
    exact inv_norm_locInt.integrable_smul_right_of_hasCompactSupport hg' hc'
  have h2 := h1.comp_sub_right y
  simpa only [sub_add_cancel, dist_eq_norm] using h2

lemma tendsto_lhs (y : E3) {g : E3 → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun c : ℝ => ∫ x, c * q c (‖x - y‖ ^ 2) * g x) atTop
      (𝓝 (∫ x, 1 / dist x y * g x)) := by
  have hae : ∀ᵐ x : E3, x ≠ y := Measure.ae_ne volume y
  refine tendsto_integral_filter_of_dominated_convergence (fun x : E3 => ‖1 / dist x y * g x‖)
    (.of_forall fun c => ((continuous_const.mul (q_continuous c y)).mul hg).aestronglyMeasurable)
    ?_ (inv_dist_integrable y hg hc).norm ?_
  · filter_upwards [eventually_ge_atTop 0] with c hc0
    filter_upwards [hae] with x hx
    have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    have hq := q_pos (c := c) (sq_nonneg ‖x - y‖)
    have h1 : ‖c * q c (‖x - y‖ ^ 2)‖ ≤ ‖1 / dist x y‖ := by
      rw [dist_eq_norm, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact mul_q_le hr
    rw [norm_mul _ (g x), norm_mul _ (g x)]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg (g x))
  · filter_upwards [hae] with x hx
    have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    rw [dist_eq_norm]
    exact (tendsto_kernel hr).mul_const _

end Fund
end Jellium
