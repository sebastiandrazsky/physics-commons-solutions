import Jellium.BoundedAux1
import Jellium.Newton
import Jellium.Fundamental
import Jellium.LimitPotAux1

/-!
# Test functions for local bounds, part 2

`J` is an approximate multiple of the delta function at `y`; `K` and the test function are bounded
uniformly in `c`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium
namespace Bdd

open Fund

/-- The mass of `c³ q⁵` in a fixed ball around the centre. -/
lemma tendsto_mass (y : E3) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun c : ℝ => ∫ x in ball y r, c ^ 3 * q c (‖x - y‖ ^ 2) ^ 5) atTop
      (𝓝 (4 * π / 3)) := by
  have hint : Integrable fun x : E3 => q 1 (‖x‖ ^ 2) ^ 5 := by
    by_contra h
    have h1 := mass
    rw [integral_undef h] at h1
    have : 0 < 4 * π / 3 := by positivity
    linarith
  have h1 := (aecover_ball (μ := (volume : Measure E3)) (x := 0)
    (tendsto_id.atTop_mul_const hr)).integral_tendsto_of_countably_generated hint
  rw [mass] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with c hc
  have h2 : ∫ x in ball y r, c ^ 3 * q c (‖x - y‖ ^ 2) ^ 5
      = ∫ x in ball (0 : E3) r, c ^ 3 * q c (‖x‖ ^ 2) ^ 5 := by
    rw [← (measurePreserving_sub_right volume y).setIntegral_preimage_emb
      (measurableEmbedding_subRight y) (fun x : E3 => c ^ 3 * q c (‖x‖ ^ 2) ^ 5)]
    congr 2
    ext x; simp [dist_eq_norm]
  have h3 := Measure.setIntegral_comp_smul_of_pos (volume : Measure E3)
    (fun x : E3 => q 1 (‖x‖ ^ 2) ^ 5) (ball 0 r) hc
  rw [smul_ball hc.ne', smul_zero, Real.norm_of_nonneg hc.le] at h3
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h3
  rw [h2, integral_const_mul]
  have e : ∀ x : E3, q c (‖x‖ ^ 2) = q 1 (‖c • x‖ ^ 2) := fun x => by
    rw [q_scale c, norm_smul, Real.norm_of_nonneg hc.le]
  simp only [e]
  rw [h3]
  simp only [id]
  field_simp

variable {a b : ℝ} (P : Profile a b)

lemma J_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {y x : E3} (h : ε ≤ dist x y) :
    J P c y x ≤ 3 * P.A / ε ^ 5 * (c ^ 2)⁻¹ := by
  have hd : 0 < dist x y := hε.trans_le h
  have h1 : u c y x ≤ 1 / ε := (u_le (dist_pos.1 hd)).trans (by gcongr)
  have h0 := u_nonneg hc.le y x
  have hA := P.A_pos
  have h2 : J P c y x = 3 * P.h (u c y x) * u c y x ^ 5 * (c ^ 2)⁻¹ := by
    rw [J, show c ^ 3 * q c (‖x - y‖ ^ 2) ^ 5 = u c y x ^ 5 * (c ^ 2)⁻¹ by
      rw [u]; field_simp]
    ring
  rw [h2]
  calc 3 * P.h (u c y x) * u c y x ^ 5 * (c ^ 2)⁻¹
      ≤ 3 * P.A * (1 / ε) ^ 5 * (c ^ 2)⁻¹ := by
        have := P.h_le (u c y x)
        have := P.h_nonneg (u c y x)
        gcongr
    _ = _ := by ring

/-- `J` acts in the limit like `4πA` times the delta function at `y`. -/
theorem tendsto_J (ha : 0 < a) (hb : 0 < b) {g : E3 → ℝ} (hg : LocallyIntegrable g) (y : E3)
    {L : ℝ} (hlim : Tendsto g (𝓝[≠] y) (𝓝 L)) :
    Tendsto (fun c => ∫ x, g x * J P c y x) atTop (𝓝 (4 * π * P.A * L)) := by
  have hA := P.A_pos
  set κ : ℝ := 4 * π * P.A with hκ
  have hκ0 : 0 < κ := by positivity
  set s : Set E3 := ball y (2 / a) \ {y} with hs
  set r : ℝ := 1 / (2 * (b + a / 2)) with hr
  have hr0 : 0 < r := by positivity
  set t : Set E3 := ball y r \ {y} with ht
  have hrs : r ≤ 2 / a := by
    rw [hr, div_le_div_iff₀ (by positivity) ha]
    nlinarith
  have hsm : MeasurableSet s := measurableSet_ball.diff (measurableSet_singleton y)
  have htm : MeasurableSet t := measurableSet_ball.diff (measurableSet_singleton y)
  have hts : t ⊆ s := sdiff_subset_sdiff_left (ball_subset_ball hrs)
  have hns : ∀ {ρ : ℝ}, 0 < ρ → 𝓝[ball y ρ \ {y}] y = 𝓝[≠] y := fun {ρ} hρ => by
    have : ball y ρ \ {y} = ball y ρ ∩ {y}ᶜ := rfl
    rw [this]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hρ))
  have hres : ∀ {ρ : ℝ}, (volume : Measure E3).restrict (ball y ρ \ {y}) =
      volume.restrict (ball y ρ) := fun {ρ} =>
    Measure.restrict_congr_set (sdiff_null_ae_eq_self (by simp))
  have key := tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto (μ := (volume : Measure E3))
    (l := (atTop : Filter ℝ)) (φ := fun c x => κ⁻¹ * J P c y x) (g := g) (a := L) (x₀ := y)
    hsm htm hts ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine (key.const_mul κ).congr fun c => ?_
    rw [← integral_const_mul, hres, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := ball y (2 / a)) (f := fun x => g x * J P c y x)]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      field_simp
    · intro x hx
      rw [mem_ball, not_lt] at hx
      rw [J_zero P ha hx, mul_zero]
  · rw [hns (by positivity), ← hns hr0]
    exact self_mem_nhdsWithin
  · exact ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  · filter_upwards [eventually_ge_atTop 0] with c hc x _
    have := J_nonneg P hc y x
    positivity
  · intro v hv hyv
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv y hyv
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have h1 : Tendsto (fun c : ℝ => κ⁻¹ * (3 * P.A / ε ^ 5 * (c ^ 2)⁻¹)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun c : ℝ => (c ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
      simpa using (h2.const_mul (3 * P.A / ε ^ 5)).const_mul κ⁻¹
    filter_upwards [h1.eventually (gt_mem_nhds hη), eventually_gt_atTop 0] with c hc hc0 x hx
    have h3 : ε ≤ dist x y := by
      by_contra h
      exact hx.2 (hεv (mem_ball.2 (not_le.1 h)))
    have h4 := J_nonneg P hc0.le y x
    rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (by positivity)]
    refine lt_of_le_of_lt ?_ hc
    gcongr
    exact J_le P hc0 hε h3
  · have h1 := (tendsto_mass y hr0).const_mul (κ⁻¹ * (3 * P.A))
    have e : κ⁻¹ * (3 * P.A) * (4 * π / 3) = 1 := by
      rw [hκ]; field_simp
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * (b + a / 2))] with c hc
    have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
    rw [← integral_const_mul, ht, hres]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have h2 : b + a / 2 ≤ u c y x := by
      refine le_u hc0 (by positivity) ?_
      have h3 : 1 / c ^ 2 ≤ 1 / (2 * (b + a / 2)) ^ 2 := by gcongr
      have h4 : dist x y ^ 2 ≤ r ^ 2 := by
        have := (mem_ball.1 hx).le
        gcongr
      rw [hr, div_pow, one_pow] at h4
      have h5 : 1 / (2 * (b + a / 2)) ^ 2 + 1 / (2 * (b + a / 2)) ^ 2
          = 1 / 2 * (1 / (b + a / 2) ^ 2) := by field_simp; ring
      have h6 : 0 < 1 / (b + a / 2) ^ 2 := by positivity
      linarith
    simp only [J, P.h_right _ h2]
    ring
  · exact .of_forall fun c => (continuous_const.mul (J_continuous P c y)).aestronglyMeasurable
  · exact ((hg.integrableOn_isCompact (isCompact_closedBall y (2 / a))).mono_set
      ball_subset_closedBall).mono_set sdiff_subset
  · rw [hns (by positivity)]
    exact hlim

/-! ### Bounds uniform in `c` -/

/-- An upper bound for `∫_{B_ρ(y)} 1/|x-y|` that does not depend on `y`. -/
noncomputable def invBd (ρ : ℝ) : ℝ := ρ ^ 3 * volume.real (ball (0 : E3) 1) * (3 / (2 * ρ))

lemma invBd_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ invBd ρ := by unfold invBd; positivity

lemma integral_inv_le (y : E3) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x in ball y ρ, 1 / dist x y ≤ invBd ρ := by
  have h := average_inv_dist_le' y y hρ
  have hv := lp_vol_pos
  have hv' : 0 < ρ ^ 3 * volume.real (ball (0 : E3) 1) := by positivity
  rw [setAverage_eq, lp_vol_ball y hρ, smul_eq_mul, inv_mul_le_iff₀ hv'] at h
  exact h

lemma locInt_inv (y : E3) : LocallyIntegrable fun x : E3 => 1 / dist x y := fun x =>
  ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_inv_dist x y 1⟩

lemma integral_inv_mul_K_le (ha : 0 < a) (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c) (y : E3) :
    ∫ x, 1 / dist x y * K P c y x ≤ (b + a / 2) ^ 4 * invBd (2 / a) := by
  have hρ : 0 < 2 / a := by positivity
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball y (2 / a))]
  · calc ∫ x in ball y (2 / a), 1 / dist x y * K P c y x
        ≤ ∫ x in ball y (2 / a), (b + a / 2) ^ 4 * (1 / dist x y) := by
          refine setIntegral_mono_on ?_ ((integrableOn_inv_dist _ _ _).const_mul _)
            measurableSet_ball fun x _ => ?_
          · exact (inv_dist_integrable y (K_continuous P c y) (K_support P ha c y)).integrableOn
          · rw [mul_comm]
            have := K_le P ha hb hc y x
            gcongr
      _ = (b + a / 2) ^ 4 * ∫ x in ball y (2 / a), 1 / dist x y := integral_const_mul _ _
      _ ≤ _ := by
          have := integral_inv_le y hρ
          gcongr
  · intro x hx
    rw [mem_ball, not_lt] at hx
    rw [K_zero P ha hx, mul_zero]

lemma tf_nonneg (c : ℝ) (y x : E3) : 0 ≤ tf P c y x := P.G_nonneg _

lemma integral_tf_le (ha : 0 < a) {c : ℝ} (hc : 0 ≤ c) (y : E3) :
    ∫ x, tf P c y x ≤ P.A * invBd (2 / a) := by
  have hρ : 0 < 2 / a := by positivity
  have hA := P.A_pos
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball y (2 / a))]
  · calc ∫ x in ball y (2 / a), tf P c y x
        ≤ ∫ x in ball y (2 / a), P.A * (1 / dist x y) := by
          refine setIntegral_mono_ae ?_ ((integrableOn_inv_dist _ _ _).const_mul _) ?_
          · exact ((tf_contDiff P c y).continuous.integrable_of_hasCompactSupport
              (tf_support P ha c y)).integrableOn
          · filter_upwards [Measure.ae_ne volume y] with x hx
            refine (P.G_le _ (u_nonneg hc y x)).trans ?_
            have := u_le (c := c) hx
            gcongr
      _ = P.A * ∫ x in ball y (2 / a), 1 / dist x y := integral_const_mul _ _
      _ ≤ _ := by
          have := integral_inv_le y hρ
          gcongr
  · intro x hx
    rw [mem_ball, not_lt] at hx
    exact tf_zero P ha hx

/-- The fundamental solution, tested against the test function. -/
lemma inv_identity (ha : 0 < a) (c : ℝ) (y : E3) :
    (∫ x, 1 / dist x y * K P c y x) - ∫ x, 1 / dist x y * J P c y x = -(4 * π) * tf P c y y := by
  rw [← integral_inv_dist_mul_laplacian _ (tf_contDiff P c y) (tf_support P ha c y) y,
    ← integral_sub (inv_dist_integrable y (K_continuous P c y) (K_support P ha c y))
      (inv_dist_integrable y (J_continuous P c y) (J_support P ha c y))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [lap_tf]
  ring

end Bdd
end Jellium
