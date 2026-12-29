import Jellium.FundamentalAux2

/-!
# Test functions for local bounds, part 1

With the regularized kernel `u = c / √(1 + c²|x-y|²)` and a convex function `G` that vanishes near
`0` and is affine near infinity, `φ = G ∘ u` is a test function whose Laplacian is
`K - J` with `K, J ≥ 0`: `J` is concentrated at `y` as `c → ∞`, and `K` lives on a fixed shell.
This replaces Weyl's lemma in the hand proof of the local `L¹` bound.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium
namespace Bdd

open Fund

/-- A smooth convex function `G` with `G = 0` on `(-∞, a/2]`, `G'' = 1` on `[a, b]` and
`G' = A` on `[b + a/2, ∞)`. Here `h = G'` and `β = G''`. -/
structure Profile (a b : ℝ) where
  G : ℝ → ℝ
  h : ℝ → ℝ
  β : ℝ → ℝ
  A : ℝ
  A_pos : 0 < A
  smooth : ContDiff ℝ ∞ G
  hG : ∀ t, HasDerivAt G (h t) t
  hh : ∀ t, HasDerivAt h (β t) t
  β_cont : Continuous β
  β_nonneg : ∀ t, 0 ≤ β t
  β_le_one : ∀ t, β t ≤ 1
  β_one : ∀ t, a ≤ t → t ≤ b → β t = 1
  β_left : ∀ t, t ≤ a / 2 → β t = 0
  β_right : ∀ t, b + a / 2 ≤ t → β t = 0
  h_left : ∀ t, t ≤ a / 2 → h t = 0
  h_right : ∀ t, b + a / 2 ≤ t → h t = A
  h_nonneg : ∀ t, 0 ≤ h t
  h_le : ∀ t, h t ≤ A
  G_left : ∀ t, t ≤ a / 2 → G t = 0
  G_nonneg : ∀ t, 0 ≤ G t
  G_le : ∀ t, 0 ≤ t → G t ≤ A * t

lemma integral_left_zero {f : ℝ → ℝ} {s t : ℝ} (hf : ∀ x, x ≤ s → f x = 0) (ht : t ≤ s) :
    ∫ x in s..t, f x = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro x hx
  rw [uIcc_of_ge ht] at hx
  exact hf x hx.2

theorem exists_profile {a b : ℝ} (ha : 0 < a) (hab : a < b) : Nonempty (Profile a b) := by
  let f : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, b / 2, by linarith, by linarith⟩
  have hfc : Continuous f := f.continuous
  have hf0 : ∀ t, 0 ≤ f t := fun t => f.nonneg
  have hfl : ∀ t, t ≤ a / 2 → f t = 0 := fun t ht => f.zero_of_le_dist (by
    change b / 2 ≤ dist t _
    rw [Real.dist_eq, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _))
  have hfr : ∀ t, b + a / 2 ≤ t → f t = 0 := fun t ht => f.zero_of_le_dist (by
    change b / 2 ≤ dist t _
    rw [Real.dist_eq]
    exact le_trans (by linarith) (le_abs_self _))
  set h : ℝ → ℝ := fun t => ∫ s in (a / 2)..t, f s with hdef
  have hh : ∀ t, HasDerivAt h (f t) t := fun t =>
    (hfc.integral_hasStrictDerivAt (a / 2) t).hasDerivAt
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t => (hh t).continuousAt
  have hmono : Monotone h := monotone_of_hasDerivAt_nonneg hh fun t => hf0 t
  have hl : ∀ t, t ≤ a / 2 → h t = 0 := fun t ht => integral_left_zero hfl ht
  have h0 : ∀ t, 0 ≤ h t := fun t => by
    rcases le_total t (a / 2) with ht | ht
    · exact (hl t ht).ge
    · exact (hl _ le_rfl).ge.trans (hmono ht)
  have hr : ∀ t, b + a / 2 ≤ t → h t = h (b + a / 2) := fun t ht => by
    have e : h t - h (b + a / 2) = ∫ s in (b + a / 2)..t, f s :=
      intervalIntegral.integral_interval_sub_left (hfc.intervalIntegrable _ _)
        (hfc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero] at e
    · linarith
    · intro x hx
      rw [uIcc_of_le ht] at hx
      exact hfr x hx.1
  have hle : ∀ t, h t ≤ h (b + a / 2) := fun t => by
    rcases le_total t (b + a / 2) with ht | ht
    · exact hmono ht
    · exact (hr t ht).le
  have hA : 0 < h (b + a / 2) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hfc.intervalIntegrable _ _) ?_
      (by linarith)
    intro x hx
    refine f.pos_of_mem_ball ?_
    change dist x _ < b / 2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  set G : ℝ → ℝ := fun t => ∫ s in (a / 2)..t, h s with Gdef
  have hG : ∀ t, HasDerivAt G (h t) t := fun t =>
    (hhc.integral_hasStrictDerivAt (a / 2) t).hasDerivAt
  have hGl : ∀ t, t ≤ a / 2 → G t = 0 := fun t ht => integral_left_zero hl ht
  have hGm : Monotone G := monotone_of_hasDerivAt_nonneg hG fun t => h0 t
  have hhs : ContDiff ℝ ∞ h := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hh t).differentiableAt, ?_⟩
    rw [funext fun t => (hh t).deriv]
    exact f.contDiff
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hG t).differentiableAt, ?_⟩
    rw [funext fun t => (hG t).deriv]
    exact hhs
  refine ⟨⟨G, h, f, h (b + a / 2), hA, hGs, hG, hh, hfc, hf0, fun t => f.le_one, ?_, hfl, hfr, hl,
    hr, h0, hle, hGl, ?_, ?_⟩⟩
  · intro t h1 h2
    refine f.one_of_mem_closedBall ?_
    change dist t _ ≤ (b - a) / 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · intro t
    rcases le_total t (a / 2) with ht | ht
    · exact (hGl t ht).ge
    · exact (hGl _ le_rfl).ge.trans (hGm ht)
  · intro t ht
    have hm : Monotone fun t => h (b + a / 2) * t - G t := by
      refine monotone_of_hasDerivAt_nonneg (f' := fun t => h (b + a / 2) * 1 - h t)
        (fun t => ((hasDerivAt_id t).const_mul _).sub (hG t)) fun t => ?_
      have := hle t
      change 0 ≤ h (b + a / 2) * 1 - h t
      linarith
    have := hm ht
    simp only [mul_zero] at this
    rw [hGl 0 (by linarith)] at this
    linarith

/-! ### The test function -/

/-- The regularized kernel. -/
noncomputable def u (c : ℝ) (y x : E3) : ℝ := c * q c (‖x - y‖ ^ 2)

lemma u_contDiff (c : ℝ) (y : E3) : ContDiff ℝ ∞ (u c y) := by
  unfold u q
  refine contDiff_const.mul (ContDiff.inv (ContDiff.sqrt ?_ fun x => ?_) fun x => ?_)
  · exact contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  · positivity
  · positivity

lemma u_continuous (c : ℝ) (y : E3) : Continuous (u c y) := (u_contDiff c y).continuous

lemma u_nonneg {c : ℝ} (hc : 0 ≤ c) (y x : E3) : 0 ≤ u c y x :=
  mul_nonneg hc (q_pos (sq_nonneg _)).le

lemma u_le {c : ℝ} {y x : E3} (h : x ≠ y) : u c y x ≤ 1 / dist x y := by
  rw [dist_eq_norm]
  exact mul_q_le (norm_pos_iff.2 (sub_ne_zero.2 h))

lemma u_self (c : ℝ) (y : E3) : u c y y = c := by simp [u, q]

/-- Lower bound for the regularized kernel. -/
lemma le_u {c t : ℝ} (hc : 0 < c) (ht : 0 < t) {y x : E3} (h : 1 / c ^ 2 + dist x y ^ 2 ≤ 1 / t ^ 2) :
    t ≤ u c y x := by
  have h1 : 0 < 1 + c ^ 2 * ‖x - y‖ ^ 2 := by positivity
  rw [u, q, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 h1), ← dist_eq_norm]
  have h2 : 1 + c ^ 2 * dist x y ^ 2 ≤ (c / t) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h (sq_nonneg c)
    calc 1 + c ^ 2 * dist x y ^ 2 = c ^ 2 * (1 / c ^ 2 + dist x y ^ 2) := by field_simp
      _ ≤ c ^ 2 * (1 / t ^ 2) := this
      _ = (c / t) ^ 2 := by ring
  have h3 : √(1 + c ^ 2 * dist x y ^ 2) ≤ c / t := Real.sqrt_le_iff.2 ⟨by positivity, h2⟩
  calc t * √(1 + c ^ 2 * dist x y ^ 2) ≤ t * (c / t) := by gcongr
    _ = c := by field_simp

variable {a b : ℝ} (P : Profile a b)

/-- The test function. -/
noncomputable def tf (c : ℝ) (y x : E3) : ℝ := P.G (u c y x)

/-- The positive part of its Laplacian, supported in a shell around `y`. -/
noncomputable def K (c : ℝ) (y x : E3) : ℝ :=
  P.β (u c y x) * (c ^ 6 * ‖x - y‖ ^ 2 * q c (‖x - y‖ ^ 2) ^ 6)

/-- The negative part of its Laplacian, concentrated at `y`. -/
noncomputable def J (c : ℝ) (y x : E3) : ℝ :=
  3 * (c ^ 3 * q c (‖x - y‖ ^ 2) ^ 5) * P.h (u c y x)

lemma tf_contDiff (c : ℝ) (y : E3) : ContDiff ℝ ∞ (tf P c y) := P.smooth.comp (u_contDiff c y)

lemma u_le_half (ha : 0 < a) {c : ℝ} {y x : E3} (h : 2 / a ≤ dist x y) : u c y x ≤ a / 2 := by
  have h0 : 0 < dist x y := lt_of_lt_of_le (by positivity) h
  refine (u_le (dist_pos.1 h0)).trans ?_
  rw [div_le_iff₀ h0]
  rw [div_le_iff₀ ha] at h
  linarith

lemma tf_support (ha : 0 < a) (c : ℝ) (y : E3) : HasCompactSupport (tf P c y) := by
  refine HasCompactSupport.intro (isCompact_closedBall y (2 / a)) fun x hx => ?_
  rw [mem_closedBall, not_le] at hx
  exact P.G_left _ (u_le_half ha hx.le)

lemma pd_eq {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) {i : Fin 3} {x : E3} {f' : ℝ}
    (h : HasLineDerivAt ℝ φ f' x (ee i)) : pd φ i x = f' :=
  HasDerivAt.unique (pd_hasLineDerivAt hφ i x) h

lemma sum_k1_sq (c : ℝ) (x y : E3) :
    ∑ i, k1 c y i x ^ 2 = c ^ 6 * ‖x - y‖ ^ 2 * q c (‖x - y‖ ^ 2) ^ 6 := by
  have hn : ‖x - y‖ ^ 2 = (x - y) 0 ^ 2 + (x - y) 1 ^ 2 + (x - y) 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  rw [Fin.sum_univ_three]
  unfold k1
  generalize q c (‖x - y‖ ^ 2) = Q
  rw [hn]; ring

/-- The Laplacian of the test function. -/
lemma lap_tf (c : ℝ) (y x : E3) : Δ (tf P c y) x = K P c y x - J P c y x := by
  have hs := tf_contDiff P c y
  have h1 : ∀ i, pd (tf P c y) i = fun x => P.h (u c y x) * k1 c y i x := fun i => by
    ext x
    exact pd_eq hs (line_comp (line_k0 c i x y) (P.hG _))
  have h2 : ∀ i x, pd (pd (tf P c y) i) i x
      = P.β (u c y x) * k1 c y i x ^ 2 + P.h (u c y x) * k2 c y i x := fun i x => by
    refine pd_eq (pd_contDiff hs i) ?_
    rw [h1 i]
    have h3 := line_comp (line_k0 c i x y) (P.hh (c * q c (‖x - y‖ ^ 2)))
    refine (HasDerivAt.mul h3 (line_k1 c i x y)).congr_deriv ?_
    simp only [zero_smul, add_zero, u]
    ring
  rw [lap_apply hs]
  simp only [h2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_k1_sq, sum_k2, K, J]
  ring

lemma K_continuous (c : ℝ) (y : E3) : Continuous (K P c y) := by
  unfold K
  exact (P.β_cont.comp (u_continuous c y)).mul
    ((continuous_const.mul (by fun_prop)).mul ((q_continuous c y).pow 6))

lemma h_continuous : Continuous P.h := continuous_iff_continuousAt.2 fun t => (P.hh t).continuousAt

lemma J_continuous (c : ℝ) (y : E3) : Continuous (J P c y) := by
  unfold J
  exact (continuous_const.mul (continuous_const.mul ((q_continuous c y).pow 5))).mul
    ((h_continuous P).comp (u_continuous c y))

lemma K_nonneg (c : ℝ) (y x : E3) : 0 ≤ K P c y x := by
  have := P.β_nonneg (u c y x)
  have := q_pos (c := c) (sq_nonneg ‖x - y‖)
  have e : c ^ 6 = (c ^ 3) ^ 2 := by ring
  unfold K
  rw [e]
  positivity

lemma J_nonneg {c : ℝ} (hc : 0 ≤ c) (y x : E3) : 0 ≤ J P c y x := by
  have := P.h_nonneg (u c y x)
  have := q_pos (c := c) (sq_nonneg ‖x - y‖)
  unfold J
  positivity

lemma K_zero (ha : 0 < a) {c : ℝ} {y x : E3} (h : 2 / a ≤ dist x y) : K P c y x = 0 := by
  rw [K, P.β_left _ (u_le_half ha h), zero_mul]

lemma J_zero (ha : 0 < a) {c : ℝ} {y x : E3} (h : 2 / a ≤ dist x y) : J P c y x = 0 := by
  rw [J, P.h_left _ (u_le_half ha h), mul_zero]

lemma tf_zero (ha : 0 < a) {c : ℝ} {y x : E3} (h : 2 / a ≤ dist x y) : tf P c y x = 0 :=
  P.G_left _ (u_le_half ha h)

lemma K_support (ha : 0 < a) (c : ℝ) (y : E3) : HasCompactSupport (K P c y) :=
  HasCompactSupport.intro (isCompact_closedBall y (2 / a)) fun _ hx =>
    K_zero P ha (not_le.1 (mt mem_closedBall.2 hx)).le

lemma J_support (ha : 0 < a) (c : ℝ) (y : E3) : HasCompactSupport (J P c y) :=
  HasCompactSupport.intro (isCompact_closedBall y (2 / a)) fun _ hx =>
    J_zero P ha (not_le.1 (mt mem_closedBall.2 hx)).le

/-- `|∇u|² = |x-y|² u⁶`. -/
lemma grad_eq (c : ℝ) (y x : E3) :
    c ^ 6 * ‖x - y‖ ^ 2 * q c (‖x - y‖ ^ 2) ^ 6 = dist x y ^ 2 * u c y x ^ 6 := by
  rw [u, dist_eq_norm]; ring

/-- Upper bound for `K`, uniform in `c`. -/
lemma K_le (ha : 0 < a) (hb : 0 < b) {c : ℝ} (hc : 0 ≤ c) (y x : E3) :
    K P c y x ≤ (b + a / 2) ^ 4 := by
  rcases le_total (b + a / 2) (u c y x) with h | h
  · rw [K, P.β_right _ h, zero_mul]; positivity
  · have h0 := u_nonneg hc y x
    have h1 : dist x y * u c y x ≤ 1 := by
      rcases eq_or_ne x y with rfl | hne
      · simp
      · have := u_le (c := c) hne
        rwa [le_div_iff₀ (dist_pos.2 hne), mul_comm] at this
    have h2 : 0 ≤ dist x y * u c y x := by positivity
    rw [K, grad_eq]
    calc P.β (u c y x) * (dist x y ^ 2 * u c y x ^ 6)
        ≤ 1 * (dist x y ^ 2 * u c y x ^ 6) := by
          gcongr; exact P.β_le_one _
      _ = (dist x y * u c y x) ^ 2 * u c y x ^ 4 := by ring
      _ ≤ 1 ^ 2 * (b + a / 2) ^ 4 := by gcongr
      _ = _ := by ring

/-- Lower bound for `K` on a shell, uniform in `c`. -/
lemma le_K (ha : 0 < a) {c : ℝ} (y x : E3) (h1 : 1 ≤ dist x y) (h2 : a ≤ u c y x)
    (h3 : u c y x ≤ b) : a ^ 6 ≤ K P c y x := by
  rw [K, grad_eq, P.β_one _ h2 h3, one_mul]
  calc a ^ 6 = 1 ^ 2 * a ^ 6 := by ring
    _ ≤ _ := by gcongr

end Bdd
end Jellium
