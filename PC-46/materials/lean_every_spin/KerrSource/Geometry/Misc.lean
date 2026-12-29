import KerrSource.Statement

/-! Three analytic tools: smooth dependence of `∫₀¹` on parameters, the boundary argument for `Θ = 0`,
gluing two `C¹` maps along `{s = 0}`; and Einstein from Ricci. -/

open scoped BigOperators Matrix ContDiff
open MeasureTheory intervalIntegral

namespace KerrPerfectFluid

section Param

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem hasFDerivAt_param {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ℝ × E → F} (hg : ContDiff ℝ 1 g) (x : E) :
    HasFDerivAt (fun x => ∫ t in (0:ℝ)..1, g (t, x))
      (∫ t in (0:ℝ)..1, (fderiv ℝ g (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x := by
  have hc : Continuous fun p : ℝ × E => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hg.continuous_fderiv (by norm_num)).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_closedBall x 1)).exists_bound_of_continuousOn hc.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (s := Metric.ball x 1)
    (F := fun x t => g (t, x)) (F' := fun x t => (fderiv ℝ g (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))
    (bound := fun _ => C) (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun y =>
      (hg.continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, y))).aestronglyMeasurable
  · exact (hg.continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, x))).intervalIntegrable _ _
  · exact (hc.comp (by fun_prop : Continuous fun t : ℝ => (t, x))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht y hy => hC (t, y) ⟨?_, Metric.ball_subset_closedBall hy⟩
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact ⟨ht.1.le, ht.2⟩
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall fun t _ y _ => ?_
    have h1 : HasFDerivAt g (fderiv ℝ g (t, y)) (t, y) := (hg.differentiable (by norm_num) _).hasFDerivAt
    exact h1.comp y (hasFDerivAt_prodMk_right t y)

theorem contDiff_param_nat (n : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : ℝ × E → F}, ContDiff ℝ ∞ g → ContDiff ℝ n (fun x => ∫ t in (0:ℝ)..1, g (t, x)) := by
  induction n with
  | zero =>
    intro F _ _ _ g hg
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hasFDerivAt_param (hg.of_le (by exact_mod_cast le_top)) x).continuousAt
  | succ n ih =>
    intro F _ _ _ g hg
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_param hg1 x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x => ∫ t in (0:ℝ)..1, g (t, x)) = fun x => ∫ t in (0:ℝ)..1,
      (fderiv ℝ g (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) from
        funext fun x => (hasFDerivAt_param hg1 x).fderiv]
    exact ih (g := fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ E))
      ((hg.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const)

/-- `x ↦ ∫₀¹ g(t, x) dt` is smooth if `g` is. -/
theorem contDiff_param {g : ℝ × E → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0:ℝ)..1, g (t, x)) :=
  contDiff_infty.mpr fun n => contDiff_param_nat n hg

end Param

/-- The boundary argument: `q` holomorphic in the disc, continuous on its closure, `q 0 = 0`, and on the circle
`|Im q| ≤ c |Re q|` with `c < 1`. Then `q = 0`. -/
theorem disc_zero {q : ℂ → ℂ} (hq : DiffContOnCl ℂ q (Metric.ball 0 1)) (h0 : q 0 = 0) {c : ℝ} (hc : c < 1)
    (hc0 : 0 ≤ c) (hb : ∀ z : ℂ, ‖z‖ = 1 → |(q z).im| ≤ c * |(q z).re|) : ∀ z : ℂ, ‖z‖ ≤ 1 → q z = 0 := by
  have hcirc : ∀ θ : ℝ, ‖circleMap 0 1 θ‖ = 1 := fun θ => by simp
  have hcl : ContinuousOn q (Metric.closedBall 0 1) := by
    have := hq.continuousOn; rwa [closure_ball _ one_ne_zero] at this
  have hqc : Continuous fun θ : ℝ => q (circleMap 0 1 θ) :=
    hcl.comp_continuous (continuous_circleMap 0 1) fun θ => by simp
  have h := (hq.smul hq).circleIntegral_sub_inv_smul (w := 0) (Metric.mem_ball_self one_pos)
  have hint : ∫ θ in (0:ℝ)..2 * Real.pi, (q (circleMap 0 1 θ)) ^ 2 = 0 := by
    have e : (∮ z in C(0, 1), (z - 0)⁻¹ • q z • q z) = ∫ θ in (0:ℝ)..2 * Real.pi, Complex.I * (q (circleMap 0 1 θ)) ^ 2 := by
      rw [circleIntegral]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hne : circleMap 0 1 θ ≠ 0 := by intro h; have := hcirc θ; rw [h, norm_zero] at this; norm_num at this
      simp only [deriv_circleMap, smul_eq_mul, sub_zero]
      field_simp
    rw [e, intervalIntegral.integral_const_mul] at h
    simpa [h0] using h
  have hre : ∫ θ in (0:ℝ)..2 * Real.pi, ((q (circleMap 0 1 θ)).re ^ 2 - (q (circleMap 0 1 θ)).im ^ 2) = 0 := by
    have := congrArg Complex.reCLM hint
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (Continuous.intervalIntegrable (by exact hqc.pow 2) _ _)] at this
    simpa [pow_two, Complex.mul_re] using this
  have hlow : ∀ θ : ℝ, (1 - c ^ 2) * (q (circleMap 0 1 θ)).re ^ 2
      ≤ (q (circleMap 0 1 θ)).re ^ 2 - (q (circleMap 0 1 θ)).im ^ 2 := by
    intro θ
    have h1 := hb _ (hcirc θ)
    have h2 : (q (circleMap 0 1 θ)).im ^ 2 ≤ c ^ 2 * (q (circleMap 0 1 θ)).re ^ 2 := by
      rw [← sq_abs (q (circleMap 0 1 θ)).im, ← sq_abs (q (circleMap 0 1 θ)).re, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hc1 : 0 < 1 - c ^ 2 := by nlinarith
  have hcont : Continuous fun θ : ℝ => (q (circleMap 0 1 θ)).re ^ 2 - (q (circleMap 0 1 θ)).im ^ 2 :=
    ((Complex.continuous_re.comp hqc).pow 2).sub ((Complex.continuous_im.comp hqc).pow 2)
  have hzero : ∀ θ ∈ Set.Icc (0:ℝ) (2 * Real.pi), (q (circleMap 0 1 θ)).re = 0 := by
    intro θ hθ
    by_contra hne
    have hpos : 0 < ∫ θ in (0:ℝ)..2 * Real.pi, ((q (circleMap 0 1 θ)).re ^ 2 - (q (circleMap 0 1 θ)).im ^ 2) := by
      refine intervalIntegral.integral_pos (by positivity) hcont.continuousOn (fun t _ => ?_) ⟨θ, hθ, ?_⟩
      · exact le_trans (by positivity) (hlow t)
      · exact lt_of_lt_of_le (by positivity) (hlow θ)
    exact hpos.ne' hre
  have hfr : Set.EqOn q (fun _ => 0) (frontier (Metric.ball (0:ℂ) 1)) := by
    intro z hz
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Set.Icc (0:ℝ) (2 * Real.pi), circleMap 0 1 θ = z := by
      have : z ∈ circleMap 0 1 '' Set.Ioc 0 (2 * Real.pi) := by
        rw [image_circleMap_Ioc]; simpa using hz
      obtain ⟨θ, h1, h2⟩ := this
      exact ⟨θ, ⟨h1.1.le, h1.2⟩, h2⟩
    have hr := hzero θ hθ
    have hi := hb _ hz
    rw [hr, abs_zero, mul_zero] at hi
    exact Complex.ext hr (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))
  have := Complex.eqOn_closure_of_eqOn_frontier Metric.isBounded_ball hq diffContOnCl_const hfr
  intro z hz
  exact this (by rw [closure_ball _ one_ne_zero]; simpa using hz)

/-- Gluing along `{s = 0}`. -/
theorem glue_C1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : E → ℝ} (hs : Continuous s) {A B : E → F} (hA : ∀ x, s x ≤ 0 → ContDiffAt ℝ 1 A x)
    (hB : ∀ x, 0 ≤ s x → ContDiffAt ℝ 1 B x) (h0 : ∀ x, s x = 0 → A x = B x)
    (h1 : ∀ x, s x = 0 → fderiv ℝ A x = fderiv ℝ B x) :
    ContDiff ℝ 1 (fun x => if s x ≤ 0 then A x else B x) := by
  have hd : ∀ x, HasFDerivAt (fun x => if s x ≤ 0 then A x else B x)
      (if s x ≤ 0 then fderiv ℝ A x else fderiv ℝ B x) x := by
    intro x
    rcases lt_trichotomy (s x) 0 with h | h | h
    · rw [if_pos h.le]
      refine ((hA x h.le).differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [hs.continuousAt.eventually_lt continuousAt_const h] with y hy
      rw [if_pos hy.le]
    · have a : HasFDerivWithinAt (fun x => if s x ≤ 0 then A x else B x) (fderiv ℝ A x) {y | s y ≤ 0} x :=
        ((hA x h.le).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt.congr
          (fun y hy => if_pos hy) (if_pos h.le)
      have b : HasFDerivWithinAt (fun x => if s x ≤ 0 then A x else B x) (fderiv ℝ A x) {y | 0 ≤ s y} x := by
        rw [h1 x h]
        refine ((hB x h.ge).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt.congr
          (fun y hy => ?_) (by rw [if_pos h.le, h0 x h])
        by_cases hy' : s y ≤ 0
        · rw [if_pos hy', h0 y (le_antisymm hy' hy)]
        · rw [if_neg hy']
      have u := a.union b
      rw [show {y | s y ≤ 0} ∪ {y | 0 ≤ s y} = Set.univ from Set.eq_univ_of_forall fun y => le_total (s y) 0,
        hasFDerivWithinAt_univ] at u
      rwa [if_pos h.le]
    · rw [if_neg h.not_ge]
      refine ((hB x h.le).differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt hs.continuousAt h] with y hy
      rw [if_neg hy.not_ge]
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun x => if s x ≤ 0 then A x else B x) = fun x => if s x ≤ 0 then fderiv ℝ A x else fderiv ℝ B x
    from funext fun x => (hd x).fderiv]
  exact continuous_if_le hs continuous_const
    (fun x hx => ((hA x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt)
    (fun x hx => ((hB x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt) h1

/-- Einstein from Ricci, for the law `p = ε - ε_s`. -/
theorem einstein_of_ricci {g : Space → Components} {x : Space} {w u : Vector} {n p es : ℝ}
    (hs : (g x)ᵀ = g x) (hdet : (g x).det ≠ 0) (hn : 0 < n) (hu : g x *ᵥ u = n⁻¹ • w)
    (hnorm : metricPair (g x) u u = -1) (hp : 2 * p = n ^ 2 - es)
    (hR : ∀ i j, ricci g x i j = 8 * Real.pi * (w i * w j) + 4 * Real.pi * es * g x i j) :
    einsteinTensor g x = (8 * Real.pi) • stressEnergy (g x) u (p + es) p := by
  have hU := isUnit_iff_ne_zero.mpr hdet
  have hw : w = n • (g x *ᵥ u) := by rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hinv : (g x)⁻¹ *ᵥ w = n • u := by
    rw [hw, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
  have t1 : ∑ i, ∑ j, (g x)⁻¹ i j * (w i * w j) = - n ^ 2 := by
    have : ∑ i, ∑ j, (g x)⁻¹ i j * (w i * w j) = dotProduct w ((g x)⁻¹ *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, hinv, hw, dotProduct_smul, smul_dotProduct, dotProduct_comm]
    simp only [metricPair] at hnorm
    rw [hnorm]; simp; ring
  have t2 : ∑ i, ∑ j, (g x)⁻¹ i j * g x i j = 4 := by
    have h := congrArg Matrix.trace (Matrix.nonsing_inv_mul (g x) hU)
    rw [Matrix.trace_one, Matrix.trace] at h
    simp only [Matrix.diag_apply, Matrix.mul_apply] at h
    rw [show (4:ℝ) = ((Fintype.card (Fin 4) : ℕ) : ℝ) by simp, ← h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show g x i j = g x j i from (congrFun (congrFun hs i) j).symm]
  have hsc : ∑ i, ∑ j, (g x)⁻¹ i j * ricci g x i j = -8 * Real.pi * n ^ 2 + 16 * Real.pi * es := by
    simp only [hR, mul_add, Finset.sum_add_distrib]
    have a : ∑ i, ∑ j, (g x)⁻¹ i j * (8 * Real.pi * (w i * w j)) = 8 * Real.pi * ∑ i, ∑ j, (g x)⁻¹ i j * (w i * w j) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have b : ∑ i, ∑ j, (g x)⁻¹ i j * (4 * Real.pi * es * g x i j) = 4 * Real.pi * es * ∑ i, ∑ j, (g x)⁻¹ i j * g x i j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [a, b, t1, t2]; ring
  ext i j
  have e : einsteinTensor g x i j = ricci g x i j
      - (∑ i, ∑ j, (g x)⁻¹ i j * ricci g x i j) * g x i j / 2 := rfl
  show _ = 8 * Real.pi * ((p + es + p) * (g x *ᵥ u) i * (g x *ᵥ u) j + p * g x i j)
  rw [e, hsc, hR, hu]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hn0 := hn.ne'
  rw [show p = (n ^ 2 - es) / 2 by linarith]
  field_simp
  ring

end KerrPerfectFluid
