import Jellium.Defs

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-! ### The conformal factor -/

theorem one_le_mfac (n : ℝ) (ξ : E3) : 1 ≤ mfac n ξ := by
  unfold mfac
  rw [Real.one_le_sqrt]
  have : 0 ≤ ‖ξ‖ ^ 2 / (4 * n ^ 2) := by positivity
  linarith

theorem mfac_pos (n : ℝ) (ξ : E3) : 0 < mfac n ξ := lt_of_lt_of_le one_pos (one_le_mfac n ξ)

theorem mfac_sq {n : ℝ} (hn : 0 < n) (ξ : E3) :
    mfac n ξ ^ 2 = 1 + ‖ξ‖ ^ 2 / (4 * n ^ 2) := by
  unfold mfac
  exact Real.sq_sqrt (by positivity)

theorem continuous_mfac (n : ℝ) : Continuous (mfac n) := by
  unfold mfac
  fun_prop

/-- `4 n² m² = 4 n² + |ξ|²`. -/
theorem four_mul_mfac_sq {n : ℝ} (hn : 0 < n) (ξ : E3) :
    4 * n ^ 2 * mfac n ξ ^ 2 = 4 * n ^ 2 + ‖ξ‖ ^ 2 := by
  rw [mfac_sq hn]
  field_simp

theorem mfac_sub_one_le {n : ℝ} (hn : 0 < n) (ξ : E3) :
    mfac n ξ - 1 ≤ ‖ξ‖ ^ 2 / (8 * n ^ 2) := by
  have h1 := one_le_mfac n ξ
  have h2 := four_mul_mfac_sq hn ξ
  rw [le_div_iff₀ (by positivity)]
  have hn2 : 0 < n ^ 2 := by positivity
  nlinarith [mul_nonneg hn2.le (sq_nonneg (mfac n ξ - 1))]

/-- The curvature term in closed form. -/
theorem muS_mul_mfac_sub_one {n : ℝ} (hn : 0 < n) (ξ : E3) :
    2 * π / 3 * ‖ξ‖ ^ 2 - muS n * (mfac n ξ - 1)
      = 8 * π * n ^ 2 / 3 * (mfac n ξ - 1) ^ 2 := by
  have h2 := four_mul_mfac_sq hn ξ
  have h3 : ‖ξ‖ ^ 2 = 4 * n ^ 2 * mfac n ξ ^ 2 - 4 * n ^ 2 := by linarith
  rw [h3]
  unfold muS
  ring

theorem muS_mul_mfac_sub_one_le {n : ℝ} (hn : 0 < n) (ξ : E3) :
    muS n * (mfac n ξ - 1) ≤ 2 * π / 3 * ‖ξ‖ ^ 2 := by
  have h := muS_mul_mfac_sub_one hn ξ
  have : 0 ≤ 8 * π * n ^ 2 / 3 * (mfac n ξ - 1) ^ 2 := by positivity
  linarith

/-- Quantitative form of the convergence of the curvature term. -/
theorem abs_muS_mul_mfac_sub_one_sub_le {n : ℝ} (hn : 0 < n) (ξ : E3) :
    |2 * π / 3 * ‖ξ‖ ^ 2 - muS n * (mfac n ξ - 1)| ≤ π / 24 * ‖ξ‖ ^ 4 * (n ^ 2)⁻¹ := by
  rw [muS_mul_mfac_sub_one hn, abs_of_nonneg (by positivity)]
  have h0 : 0 ≤ mfac n ξ - 1 := by linarith [one_le_mfac n ξ]
  have h1 : (mfac n ξ - 1) ^ 2 ≤ (‖ξ‖ ^ 2 / (8 * n ^ 2)) ^ 2 :=
    pow_le_pow_left₀ h0 (mfac_sub_one_le hn ξ) 2
  calc 8 * π * n ^ 2 / 3 * (mfac n ξ - 1) ^ 2
      ≤ 8 * π * n ^ 2 / 3 * (‖ξ‖ ^ 2 / (8 * n ^ 2)) ^ 2 := by gcongr
    _ = π / 24 * ‖ξ‖ ^ 4 * (n ^ 2)⁻¹ := by field_simp; ring

/-- A sequence of functions with error at most `C / n²` on a set converges uniformly there. -/
theorem tendstoUniformlyOn_of_le_inv_sq {ι : Type*} {l : Filter ι} {n : ι → ℝ}
    (hn : Tendsto n l atTop) {F : ι → E3 → ℝ} {f : E3 → ℝ} {s : Set E3} {C : ℝ}
    (h : ∀ k, 0 < n k → ∀ ξ ∈ s, |f ξ - F k ξ| ≤ C * ((n k) ^ 2)⁻¹) :
    TendstoUniformlyOn F f l s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1 : Tendsto (fun k => C * ((n k) ^ 2)⁻¹) l (𝓝 (C * 0)) :=
    ((tendsto_pow_atTop two_ne_zero).comp hn).inv_tendsto_atTop.const_mul C
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const hε, hn.eventually_gt_atTop 0] with k hk hk0 ξ hξ
  rw [Real.dist_eq]
  exact (h k hk0 ξ hξ).trans_lt hk

/-- The curvature term becomes the potential of the uniform background. -/
theorem tendsto_muS_mul_mfac_sub_one {ι : Type*} {l : Filter ι} {n : ι → ℝ}
    (hn : Tendsto n l atTop) (ρ : ℝ) :
    TendstoUniformlyOn (fun k ξ => muS (n k) * (mfac (n k) ξ - 1))
      (fun ξ => 2 * π / 3 * ‖ξ‖ ^ 2) l (closedBall 0 ρ) := by
  refine tendstoUniformlyOn_of_le_inv_sq hn (C := π / 24 * ρ ^ 4) fun k hk ξ hξ => ?_
  have hξ' : ‖ξ‖ ≤ ρ := by simpa using hξ
  refine (abs_muS_mul_mfac_sub_one_sub_le hk ξ).trans ?_
  gcongr

theorem tendsto_mfac {ι : Type*} {l : Filter ι} {n : ι → ℝ} (hn : Tendsto n l atTop) (ρ : ℝ) :
    TendstoUniformlyOn (fun k ξ => mfac (n k) ξ) (fun _ => 1) l (closedBall 0 ρ) := by
  refine tendstoUniformlyOn_of_le_inv_sq hn (C := ρ ^ 2 / 8) fun k hk ξ hξ => ?_
  have hξ' : ‖ξ‖ ≤ ρ := by simpa using hξ
  rw [abs_sub_comm, abs_of_nonneg (by linarith [one_le_mfac (n k) ξ])]
  refine (mfac_sub_one_le hk ξ).trans ?_
  calc ‖ξ‖ ^ 2 / (8 * n k ^ 2) = ‖ξ‖ ^ 2 / 8 * ((n k) ^ 2)⁻¹ := by field_simp
    _ ≤ ρ ^ 2 / 8 * ((n k) ^ 2)⁻¹ := by gcongr

/-! ### Frames -/

theorem finrank_orthogonal_line (a : E4) (ha : a ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {a})ᗮ = 3 := by
  have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {a})
  rw [finrank_span_singleton ha, finrank_euclideanSpace_fin] at h1
  omega

theorem exists_isFrame (a : E4) (ha : a ≠ 0) : ∃ T : E3 →ₗᵢ[ℝ] E4, IsFrame a T := by
  let e : E3 ≃ₗᵢ[ℝ] (Submodule.span ℝ {a})ᗮ :=
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ {a})ᗮ).reindex
      (finCongr (finrank_orthogonal_line a ha))).repr.symm
  refine ⟨(Submodule.span ℝ {a})ᗮ.subtypeₗᵢ.comp e.toLinearIsometry, fun v => ?_⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (e v).2

/-- A frame reaches every vector orthogonal to `a`. -/
theorem IsFrame.exists_eq {a : E4} {T : E3 →ₗᵢ[ℝ] E4} (hT : IsFrame a T) (ha : a ≠ 0) {w : E4}
    (hw : inner ℝ a w = (0 : ℝ)) : ∃ v, T v = w := by
  have hle : LinearMap.range T.toLinearMap ≤ (Submodule.span ℝ {a})ᗮ := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hT v)
  have hrank : Module.finrank ℝ (LinearMap.range T.toLinearMap)
      = Module.finrank ℝ (Submodule.span ℝ {a})ᗮ := by
    rw [LinearMap.finrank_range_of_inj T.injective, finrank_orthogonal_line a ha,
      finrank_euclideanSpace_fin]
  have heq := Submodule.eq_of_le_of_finrank_eq hle hrank
  have hmem : w ∈ LinearMap.range T.toLinearMap := by
    rw [heq]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, hv⟩

section
variable {n : ℝ} {a : E4} {T : E3 →ₗᵢ[ℝ] E4}

/-- Pythagoras for a combination of `a` and a tangent vector. -/
theorem IsFrame.norm_sq (hT : IsFrame a T) (s : ℝ) (v : E3) :
    ‖s • a + T v‖ ^ 2 = s ^ 2 * ‖a‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, hT v, norm_smul, T.norm_map, mul_pow, Real.norm_eq_abs,
    sq_abs]
  simp

/-- The chart written with the conformal factor. -/
theorem chart_eq (hn : 0 < n) (a : E4) (T : E3 →ₗᵢ[ℝ] E4) (ξ : E3) :
    chart n a T ξ = (2 / mfac n ξ ^ 2 - 1) • a + T ((1 / mfac n ξ ^ 2) • ξ) := by
  have h2 := four_mul_mfac_sq hn ξ
  have hm := mfac_pos n ξ
  have h3 : ‖ξ‖ ^ 2 = 4 * n ^ 2 * mfac n ξ ^ 2 - 4 * n ^ 2 := by linarith
  unfold chart
  rw [← h2, h3, map_smul]
  congr 2
  · field_simp
    ring
  · field_simp

theorem chart_zero (hn : 0 < n) : chart n a T 0 = a := by
  have : (4 * n ^ 2 : ℝ) ≠ 0 := by positivity
  simp [chart, this]

theorem norm_chart (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) (ξ : E3) :
    ‖chart n a T ξ‖ = n := by
  have h2 := four_mul_mfac_sq hn ξ
  have hm := mfac_pos n ξ
  have h3 : ‖ξ‖ ^ 2 = 4 * n ^ 2 * mfac n ξ ^ 2 - 4 * n ^ 2 := by linarith
  have h : ‖chart n a T ξ‖ ^ 2 = n ^ 2 := by
    rw [chart_eq hn, hT.norm_sq, norm_smul, mul_pow, h3, ha, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  exact (pow_left_inj₀ (norm_nonneg _) hn.le two_ne_zero).1 h

theorem dist_chart (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) (ξ η : E3) :
    dist (chart n a T ξ) (chart n a T η) = dist ξ η / (mfac n ξ * mfac n η) := by
  have hm := mfac_pos n ξ
  have hk := mfac_pos n η
  have h3 : ‖ξ‖ ^ 2 = 4 * n ^ 2 * mfac n ξ ^ 2 - 4 * n ^ 2 := by
    linarith [four_mul_mfac_sq hn ξ]
  have h4 : ‖η‖ ^ 2 = 4 * n ^ 2 * mfac n η ^ 2 - 4 * n ^ 2 := by
    linarith [four_mul_mfac_sq hn η]
  have hsub : chart n a T ξ - chart n a T η
      = (2 / mfac n ξ ^ 2 - 2 / mfac n η ^ 2) • a
        + T ((1 / mfac n ξ ^ 2) • ξ - (1 / mfac n η ^ 2) • η) := by
    rw [chart_eq hn, chart_eq hn, map_sub]
    module
  have h : dist (chart n a T ξ) (chart n a T η) ^ 2
      = (dist ξ η / (mfac n ξ * mfac n η)) ^ 2 := by
    rw [dist_eq_norm, hsub, hT.norm_sq, dist_eq_norm, div_pow, norm_sub_sq_real, norm_sub_sq_real,
      norm_smul, norm_smul, mul_pow, mul_pow, inner_smul_left, inner_smul_right, h3, h4, ha,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [conj_trivial]
    field_simp
    ring
  exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 h

theorem dist_chart_antipode (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) (ξ : E3) :
    dist (chart n a T ξ) (-a) = 2 * n / mfac n ξ := by
  have hm := mfac_pos n ξ
  have h3 : ‖ξ‖ ^ 2 = 4 * n ^ 2 * mfac n ξ ^ 2 - 4 * n ^ 2 := by
    linarith [four_mul_mfac_sq hn ξ]
  have hsub : chart n a T ξ - -a
      = (2 / mfac n ξ ^ 2) • a + T ((1 / mfac n ξ ^ 2) • ξ) := by
    rw [chart_eq hn]
    module
  have h : dist (chart n a T ξ) (-a) ^ 2 = (2 * n / mfac n ξ) ^ 2 := by
    rw [dist_eq_norm, hsub, hT.norm_sq, norm_smul, mul_pow, h3, ha, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  exact (pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero).1 h

theorem chart_ne_antipode (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) (ξ : E3) :
    chart n a T ξ ≠ -a := by
  intro h
  have h1 := dist_chart_antipode hn ha hT ξ
  have hm := mfac_pos n ξ
  have h2 : 0 < 2 * n / mfac n ξ := by positivity
  rw [h, dist_self] at h1
  linarith

theorem chart_injective (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) :
    Function.Injective (chart n a T) := by
  intro ξ η h
  have h1 := dist_chart hn ha hT ξ η
  have hm := mfac_pos n ξ
  have hk := mfac_pos n η
  rw [h, dist_self, eq_comm, div_eq_zero_iff] at h1
  rcases h1 with h1 | h1
  · exact dist_eq_zero.1 h1
  · exact absurd h1 (by positivity)

/-- Decomposition of a point of the sphere along `a` and the tangent space. -/
theorem exists_decomp (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) {x : E4} (hx : ‖x‖ = n)
    (hxa : x ≠ -a) :
    ∃ (c : ℝ) (v : E3), x = c • a + T v ∧ ‖v‖ ^ 2 = n ^ 2 * (1 - c ^ 2) ∧ 0 < 1 + c := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
    linarith
  have hn2 : (n ^ 2 : ℝ) ≠ 0 := by positivity
  obtain ⟨v, hv⟩ := hT.exists_eq ha0 (w := x - (inner ℝ a x / n ^ 2) • a) (by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ha]
    field_simp
    ring)
  have hxe : x = (inner ℝ a x / n ^ 2) • a + T v := by rw [hv]; module
  set c : ℝ := inner ℝ a x / n ^ 2
  have hnorm : ‖v‖ ^ 2 = n ^ 2 * (1 - c ^ 2) := by
    have h := hT.norm_sq c v
    rw [← hxe, hx, ha] at h
    linarith
  refine ⟨c, v, hxe, hnorm, ?_⟩
  have hc2 : 0 ≤ 1 - c ^ 2 := by
    have : 0 ≤ n ^ 2 * (1 - c ^ 2) := hnorm ▸ sq_nonneg ‖v‖
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hc : -1 ≤ c := by nlinarith
  rcases hc.lt_or_eq with h | h
  · linarith
  · exfalso
    apply hxa
    have hv0 : v = 0 := by
      rw [← h] at hnorm
      have : ‖v‖ ^ 2 = 0 := by rw [hnorm]; ring
      simpa using this
    rw [hxe, hv0, ← h]
    simp

theorem exists_chart_eq (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) {x : E4} (hx : ‖x‖ = n)
    (hxa : x ≠ -a) : ∃ ξ, chart n a T ξ = x := by
  obtain ⟨c, v, hxe, hv, hc⟩ := exists_decomp hn ha hT hx hxa
  refine ⟨(2 / (1 + c)) • v, ?_⟩
  have hs : ‖(2 / (1 + c)) • v‖ ^ 2 = 4 * n ^ 2 * (1 - c) / (1 + c) := by
    rw [norm_smul, mul_pow, hv, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have hd : 4 * n ^ 2 + 4 * n ^ 2 * (1 - c) / (1 + c) = 8 * n ^ 2 / (1 + c) := by
    field_simp
    ring
  unfold chart
  rw [hs, hd, map_smul, smul_smul, hxe]
  congr 1
  · congr 1
    field_simp
    ring
  · have : 4 * n ^ 2 / (8 * n ^ 2 / (1 + c)) * (2 / (1 + c)) = 1 := by
      field_simp
      norm_num
    rw [this, one_smul]

theorem norm_chart_sub_le (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) (ξ : E3) :
    ‖chart n a T ξ - a - T ξ‖ ≤ ‖ξ‖ ^ 2 / (2 * n) := by
  have hm := mfac_pos n ξ
  have hm1 := one_le_mfac n ξ
  have h3 : ‖ξ‖ ^ 2 = 4 * n ^ 2 * mfac n ξ ^ 2 - 4 * n ^ 2 := by
    linarith [four_mul_mfac_sq hn ξ]
  have hsub : chart n a T ξ - a - T ξ
      = (2 / mfac n ξ ^ 2 - 2) • a + T ((1 / mfac n ξ ^ 2 - 1) • ξ) := by
    rw [chart_eq hn, sub_smul _ _ ξ, map_sub, one_smul]
    module
  have h : ‖chart n a T ξ - a - T ξ‖ ^ 2 = (‖ξ‖ ^ 2 / (2 * n) / mfac n ξ) ^ 2 := by
    rw [hsub, hT.norm_sq, norm_smul, mul_pow, h3, ha, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [(pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h]
  exact div_le_self (by positivity) hm1

theorem mem_pull (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) {X : Finset E4} {ξ : E3} :
    ξ ∈ pull n a T X ↔ chart n a T ξ ∈ X := by
  have hfin : (chart n a T ⁻¹' (X : Set E4)).Finite :=
    X.finite_toSet.preimage (chart_injective hn ha hT).injOn
  unfold pull
  rw [dite_eq_left hfin]
  simp

open Classical in
/-- The charges other than the one at `chart ξ`: those in the chart, and maybe the antipode. -/
theorem erase_chart_eq (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) {X : Finset E4}
    (hX : ∀ x ∈ X, ‖x‖ = n) (ξ : E3) :
    X.erase (chart n a T ξ) = ((pull n a T X).erase ξ).image (chart n a T)
      ∪ (if -a ∈ X then {-a} else ∅) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image, mem_pull hn ha hT]
  constructor
  · rintro ⟨hne, hx⟩
    by_cases hxa : x = -a
    · right
      subst hxa
      simp [hx]
    · left
      obtain ⟨η, rfl⟩ := exists_chart_eq hn ha hT (hX x hx) hxa
      exact ⟨η, ⟨fun h => hne (by rw [h]), hx⟩, rfl⟩
  · rintro (⟨η, ⟨hne, hη⟩, rfl⟩ | h)
    · exact ⟨fun h => hne (chart_injective hn ha hT h), hη⟩
    · split_ifs at h with haX
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨(chart_ne_antipode hn ha hT ξ).symm, haX⟩
      · simp at h

open Classical in
theorem sum_erase_chart (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) {X : Finset E4}
    (hX : ∀ x ∈ X, ‖x‖ = n) (ξ : E3) (f : E4 → ℝ) :
    ∑ y ∈ X.erase (chart n a T ξ), f y
      = ∑ η ∈ (pull n a T X).erase ξ, f (chart n a T η) + (if -a ∈ X then f (-a) else 0) := by
  rw [erase_chart_eq hn ha hT hX, Finset.sum_union, Finset.sum_image]
  · split_ifs <;> simp
  · exact (chart_injective hn ha hT).injOn
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨η, -, rfl⟩ := Finset.mem_image.1 hx
    split_ifs at hx'
    · exact chart_ne_antipode hn ha hT η (Finset.mem_singleton.1 hx')
    · simp at hx'

open Classical in
/-- In the chart the potential is a Newtonian potential of positive charges plus a constant. -/
theorem chartPot_eq (hn : 0 < n) (ha : ‖a‖ = n) (hT : IsFrame a T) {X : Finset E4}
    (hX : ∀ x ∈ X, ‖x‖ = n) (ξ : E3) :
    chartPot n a T X ξ = ∑ η ∈ (pull n a T X).erase ξ, mfac n η / dist ξ η
      + (if -a ∈ X then 1 / (2 * n) else 0) - muS n := by
  have hm := mfac_pos n ξ
  have h1 : potS n X (chart n a T ξ) + muS n
      = ∑ y ∈ X.erase (chart n a T ξ), 1 / dist (chart n a T ξ) y := by
    unfold potS
    rw [sub_add_cancel]
  unfold chartPot
  rw [h1, sum_erase_chart hn ha hT hX ξ fun y => 1 / dist (chart n a T ξ) y, add_div,
    Finset.sum_div]
  congr 2
  · refine Finset.sum_congr rfl fun η _ => ?_
    rw [dist_chart hn ha hT, one_div_div]
    field_simp
  · split_ifs
    · rw [dist_chart_antipode hn ha hT]
      field_simp
    · simp

/-- The potential on the sphere in terms of `chartPot`. -/
theorem potS_chart (X : Finset E4) (ξ : E3) :
    potS n X (chart n a T ξ) = mfac n ξ * chartPot n a T X ξ + muS n * (mfac n ξ - 1) := by
  have hm := mfac_pos n ξ
  unfold chartPot
  field_simp
  ring
end

end Jellium
