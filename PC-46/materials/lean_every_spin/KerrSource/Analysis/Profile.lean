import KerrSource.Bridge.Scaled

/-! The profile `G`. -/

open scoped ContDiff

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace Analytic

/-! ### The series `Phi c` -/

/-- Coefficients of `Phi c`. -/
private def pr_co (c : ℝ) (k : ℕ) : ℝ := (-1) ^ k / (k.factorial * (ascPochhammer ℝ k).eval c)

private theorem pr_co_zero (c : ℝ) : pr_co c 0 = 1 := by simp [pr_co]

private theorem pr_co_step {c : ℝ} (hc : 0 < c) (i : ℕ) : ((i:ℝ) + 1) * (i + c) * pr_co c (i + 1) = - pr_co c i := by
  have h3 : 0 < (ascPochhammer ℝ i).eval c := ascPochhammer_pos i c hc
  have h4 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h5 : c + (i:ℝ) ≠ 0 := by positivity
  have h2 : (i:ℝ) + 1 ≠ 0 := by positivity
  unfold pr_co
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, add_comm (i:ℝ) c]
  field_simp

private theorem pr_co_bound {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) (i : ℕ) :
    |pr_co c i| * R ^ i ≤ (R / c) ^ i / (i.factorial : ℝ) := by
  induction i with
  | zero => simp [pr_co_zero]
  | succ i ih =>
    have h1 := congrArg abs (pr_co_step hc i)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1),
      abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + c)] at h1
    have h2 : ((i:ℝ) + 1) * c * |pr_co c (i + 1)| ≤ |pr_co c i| := by
      rw [← h1]
      have : c ≤ (i:ℝ) + c := by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      gcongr
    have h3 : 0 < ((i:ℝ) + 1) * c := by positivity
    refine le_of_mul_le_mul_left ?_ h3
    calc _ = (((i:ℝ) + 1) * c * |pr_co c (i + 1)|) * R ^ i * R := by rw [pow_succ]; ring
      _ ≤ |pr_co c i| * R ^ i * R := by gcongr
      _ ≤ (R / c) ^ i / (i.factorial : ℝ) * R := by gcongr
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp

private theorem pr_co_summable {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) : Summable fun i => |pr_co c i| * R ^ i :=
  Summable.of_nonneg_of_le (fun i => by positivity) (pr_co_bound hc hR) (Real.summable_pow_div_factorial (R / c))

private theorem pr_hasSum {c : ℝ} (hc : 0 < c) (s : ℝ) : HasSum (fun i => pr_co c i * s ^ i) (Phi c s) := by
  have h : Summable fun i => pr_co c i * s ^ i := by
    refine Summable.of_norm_bounded (pr_co_summable hc (abs_nonneg s)) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have h1 : ∑' i, pr_co c i * s ^ i = Phi c s := by
    unfold Phi
    refine tsum_congr fun i => ?_
    rw [pr_co, neg_pow s i]; ring
  rw [← h1]; exact h.hasSum

theorem Profile_Phi_zero {c : ℝ} (hc : 0 < c) : Phi c 0 = 1 := by
  have h := hasSum_single (f := fun i => pr_co c i * (0:ℝ) ^ i) 0 fun i hi => by simp [hi]
  rw [pr_co_zero, pow_zero, mul_one] at h
  exact (pr_hasSum hc 0).unique h

private theorem pr_co_shift {c : ℝ} (hc : 0 < c) (i : ℕ) : ((i:ℝ) + c) * pr_co (c + 1) i = c * pr_co c i := by
  induction i with
  | zero => simp [pr_co_zero]
  | succ i ih =>
    have h1 := pr_co_step hc i
    have h2 := pr_co_step (by positivity : 0 < c + 1) i
    have h3 : ((i:ℝ) + 1) * (i + c) ≠ 0 := by positivity
    refine mul_left_cancel₀ h3 ?_
    push_cast
    linear_combination (i + c) * h2 - ih - c * h1

private theorem pr_co_deriv {c : ℝ} (hc : 0 < c) (i : ℕ) : ((i:ℝ) + 1) * pr_co c (i + 1) = - (1 / c) * pr_co (c + 1) i := by
  have h1 := pr_co_step hc i
  have h2 := pr_co_shift hc i
  have h3 : (i:ℝ) + c ≠ 0 := by positivity
  refine mul_left_cancel₀ h3 ?_
  calc _ = - pr_co c i := by linear_combination h1
    _ = - (1 / c) * (c * pr_co c i) := by field_simp
    _ = _ := by rw [← h2]; ring

/-- Contiguity. -/
theorem Profile_Phi_contig {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Phi c s - Phi (c + 1) s = - (s / (c * (c + 1))) * Phi (c + 1 + 1) s := by
  have hc1 : 0 < c + 1 := by positivity
  have h1 := (pr_hasSum hc s).sub (pr_hasSum hc1 s)
  have h2 := (pr_hasSum (by positivity : 0 < c + 1 + 1) s).mul_left (- (s / (c * (c + 1))))
  have h3 := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.sum_range_one, pr_co_zero, pow_zero, sub_self, sub_zero] at h3
  refine h3.unique (h2.congr_fun ?_)
  intro i
  have h4 := pr_co_shift hc (i + 1)
  have h5 := pr_co_deriv hc1 i
  push_cast at h4
  have h6 : pr_co c (i + 1) - pr_co (c + 1) (i + 1) = - (1 / (c * (c + 1))) * pr_co (c + 1 + 1) i := by
    refine mul_left_cancel₀ hc.ne' ?_
    calc _ = ((i:ℝ) + 1) * pr_co (c + 1) (i + 1) := by linear_combination -h4
      _ = _ := by rw [h5]; field_simp
  calc _ = (pr_co c (i + 1) - pr_co (c + 1) (i + 1)) * s ^ (i + 1) := by ring
    _ = _ := by rw [h6, pow_succ]; ring

theorem Profile_Phi_hasDerivAt {c : ℝ} (hc : 0 < c) (s : ℝ) : HasDerivAt (Phi c) (- (1 / c) * Phi (c + 1) s) s := by
  have hc1 : 0 < c + 1 := by positivity
  set R := |s| + 1 with hR
  have hR0 : 0 < R := by positivity
  have hfun : Phi c = fun y => ∑' i, pr_co c i * y ^ i := funext fun y => (pr_hasSum hc y).tsum_eq.symm
  have hu : Summable fun i : ℕ => |pr_co c i| * (i * R ^ (i - 1)) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine ((pr_co_summable hc1 hR0.le).mul_left (1 / c)).congr fun i => ?_
    have h := congrArg abs (pr_co_deriv hc i)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1),
      abs_of_pos (by positivity : 0 < 1 / c)] at h
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination -(R ^ i) * h
  have hs : HasSum (fun i : ℕ => pr_co c i * (i * s ^ (i - 1))) (- (1 / c) * Phi (c + 1) s) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    refine ((pr_hasSum hc1 s).mul_left (- (1 / c))).congr_fun fun i => ?_
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination (s ^ i) * pr_co_deriv hc i
  have hmem : s ∈ Set.Ioo (-R) R := by
    constructor
    · linarith [neg_abs_le s]
    · linarith [le_abs_self s]
  rw [hfun, ← hs.tsum_eq]
  refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => (hasDerivAt_pow i y).const_mul (pr_co c i)) (fun i y hy => ?_) hmem (pr_hasSum hc s).summable hmem
  have hy' : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  gcongr

theorem Profile_Phi_continuous {c : ℝ} (hc : 0 < c) : Continuous (Phi c) :=
  continuous_iff_continuousAt.mpr fun s => (Profile_Phi_hasDerivAt hc s).continuousAt

theorem Profile_Phi_contDiff {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (Phi c) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing c with
  | zero => exact contDiff_zero.mpr (Profile_Phi_continuous hc)
  | succ n ih =>
    have h : deriv (Phi c) = fun s => - (1 / c) * Phi (c + 1) s := funext fun s => (Profile_Phi_hasDerivAt hc s).deriv
    push_cast
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun s => (Profile_Phi_hasDerivAt hc s).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [h]
    exact contDiff_const.mul (ih (by positivity))

/-- `(s ^ c Φ_{c+1})' = c s ^ (c-1) Φ_c`: positivity moves up. -/
theorem Profile_Phi_pos_up {c t : ℝ} (hc : 0 < c) (h : ∀ s ∈ Set.Ioo 0 t, 0 < Phi c s) :
    ∀ s ∈ Set.Ioc 0 t, 0 < Phi (c + 1) s := by
  have hc1 : 0 < c + 1 := by positivity
  have hd : ∀ s, 0 < s → HasDerivAt (fun s => s ^ c * Phi (c + 1) s) (c * s ^ (c - 1) * Phi c s) s := by
    intro s hs
    refine ((Real.hasDerivAt_rpow_const (p := c) (Or.inl hs.ne')).mul (Profile_Phi_hasDerivAt hc1 s)).congr_deriv ?_
    have h1 := Profile_Phi_contig hc s
    have h2 : s ^ c = s ^ (c - 1) * s := by rw [Real.rpow_sub_one hs.ne']; field_simp
    rw [h2]
    have h3 : Phi c s = Phi (c + 1) s - s / (c * (c + 1)) * Phi (c + 1 + 1) s := by linarith
    rw [h3]
    field_simp
    ring
  have hcont : Continuous fun s => s ^ c * Phi (c + 1) s :=
    (Real.continuous_rpow_const hc.le).mul (Profile_Phi_continuous hc1)
  have hm : StrictMonoOn (fun s => s ^ c * Phi (c + 1) s) (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s hs.1).deriv]
    have := h s hs
    have := Real.rpow_pos_of_pos hs.1 (c - 1)
    positivity
  intro s hs
  have h1 := hm (Set.left_mem_Icc.mpr (hs.1.le.trans hs.2)) (Set.Ioc_subset_Icc_self hs) hs.1
  simp only [Real.zero_rpow hc.ne', zero_mul] at h1
  exact pos_of_mul_pos_right h1 (Real.rpow_nonneg hs.1.le c)

/-! ### Numerical bounds from the alternating series -/

private def pr_f (c s : ℝ) (i : ℕ) : ℝ := s ^ (i + 1) / ((i + 1).factorial * (ascPochhammer ℝ (i + 1)).eval c)

private theorem pr_f_anti {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (h : s ≤ 2 * (c + 1)) : Antitone (pr_f c s) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have h3 : 0 < (ascPochhammer ℝ (i + 1)).eval c := ascPochhammer_pos _ c hc
  have h4 : (0:ℝ) < ((i + 1).factorial : ℝ) := by positivity
  have h5 : 0 < c + ((i + 1 : ℕ) : ℝ) := by positivity
  have h6 : (0:ℝ) < ((i + 1 + 1 : ℕ) : ℝ) := by positivity
  have h7 : s ≤ ((i + 1 + 1 : ℕ) : ℝ) * (c + ((i + 1 : ℕ) : ℝ)) := by
    push_cast
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith [mul_nonneg this hc.le, mul_nonneg this this]
  unfold pr_f
  rw [ascPochhammer_succ_eval (i + 1), Nat.factorial_succ (i + 1), Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity),
    pow_succ s (i + 1)]
  calc _ = (s ^ (i + 1) * ((i + 1).factorial * (ascPochhammer ℝ (i + 1)).eval c)) * s := by ring
    _ ≤ (s ^ (i + 1) * ((i + 1).factorial * (ascPochhammer ℝ (i + 1)).eval c)) *
        (((i + 1 + 1 : ℕ) : ℝ) * (c + ((i + 1 : ℕ) : ℝ))) := by gcongr
    _ = _ := by ring

private theorem pr_tend {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, (-1) ^ i * pr_f c s i) Filter.atTop (nhds (1 - Phi c s)) := by
  have h1 := (hasSum_nat_add_iff' 1).mpr (pr_hasSum hc s)
  simp only [Finset.sum_range_one, pr_co_zero, pow_zero, mul_one] at h1
  have h2 := h1.neg.tendsto_sum_nat
  rw [neg_sub] at h2
  refine h2.congr fun n => Finset.sum_congr rfl fun i _ => ?_
  unfold pr_co pr_f
  rw [pow_succ (-1 : ℝ) i]; ring

private theorem pr_lower {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (h : s ≤ 2 * (c + 1)) (k : ℕ) :
    1 - ∑ i ∈ Finset.range (2 * k + 1), (-1) ^ i * pr_f c s i ≤ Phi c s := by
  have := (pr_f_anti hc hs h).tendsto_le_alternating_series (pr_tend hc s) k
  linarith

private theorem pr_upper {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (h : s ≤ 2 * (c + 1)) (k : ℕ) :
    Phi c s ≤ 1 - ∑ i ∈ Finset.range (2 * k), (-1) ^ i * pr_f c s i := by
  have := (pr_f_anti hc hs h).alternating_series_le_tendsto (pr_tend hc s) k
  linarith

private theorem pr_pos_six {s : ℝ} (h0 : 0 ≤ s) (h6 : s ≤ 6) : 0 < Phi (7 / 2) s := by
  refine lt_of_lt_of_le ?_ (pr_lower (by norm_num) h0 (by linarith) 1)
  simp only [pr_f, Finset.sum_range_succ, Finset.sum_range_zero, ascPochhammer_succ_eval, ascPochhammer_zero,
    Polynomial.eval_one, Nat.factorial]
  norm_num
  nlinarith [mul_nonneg (sub_nonneg.2 h6) (sq_nonneg (s - 5)), mul_nonneg (sub_nonneg.2 h6) (sq_nonneg (s - 4)), 
    mul_nonneg h0 (sub_nonneg.2 h6), sq_nonneg (s - 6)]

private theorem pr_52_six : Phi (5 / 2) 6 ≤ 0 := by
  refine (pr_upper (by norm_num) (by norm_num) (by norm_num) 2).trans ?_
  simp only [pr_f, Finset.sum_range_succ, Finset.sum_range_zero, ascPochhammer_succ_eval, ascPochhammer_zero,
    Polynomial.eval_one, Nat.factorial, show 2 * 2 = 4 from rfl]
  norm_num

private theorem pr_72_nine : Phi (7 / 2) 9 ≤ 0 := by
  refine (pr_upper (by norm_num) (by norm_num) (by norm_num) 3).trans ?_
  simp only [pr_f, Finset.sum_range_succ, Finset.sum_range_zero, ascPochhammer_succ_eval, ascPochhammer_zero,
    Polynomial.eval_one, Nat.factorial, show 2 * 3 = 6 from rfl]
  norm_num

/-! ### The first zero -/

private theorem pr_c1 : (5 / 2 + 1 : ℝ) = 7 / 2 := by norm_num
private theorem pr_c2 : (7 / 2 + 1 : ℝ) = 9 / 2 := by norm_num

theorem Profile_Phi52_hasDerivAt (s : ℝ) : HasDerivAt (Phi (5 / 2)) (- (2 / 5) * Phi (7 / 2) s) s := by
  have h := Profile_Phi_hasDerivAt (by norm_num : (0:ℝ) < 5 / 2) s
  rw [pr_c1] at h
  exact h.congr_deriv (by ring)

theorem Profile_Phi72_hasDerivAt (s : ℝ) : HasDerivAt (Phi (7 / 2)) (- (2 / 7) * Phi (9 / 2) s) s := by
  have h := Profile_Phi_hasDerivAt (by norm_num : (0:ℝ) < 7 / 2) s
  rw [pr_c2] at h
  exact h.congr_deriv (by ring)

theorem Profile_Phi52_contig (s : ℝ) : Phi (5 / 2) s - Phi (7 / 2) s = - (4 * s / 35) * Phi (9 / 2) s := by
  have h := Profile_Phi_contig (by norm_num : (0:ℝ) < 5 / 2) s
  rw [pr_c1, pr_c2] at h
  rw [h]; ring

theorem Profile_six_lt {t : ℝ} (ht : IsT1 t) : 6 < t := by
  by_contra h
  have := pr_pos_six ht.1.le (not_lt.1 h)
  rw [ht.2.1] at this
  exact lt_irrefl _ this

theorem Profile_Phi52_anti {t : ℝ} (ht : IsT1 t) : StrictAntiOn (Phi (5 / 2)) (Set.Icc 0 t) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 t) (Profile_Phi_continuous (by norm_num)).continuousOn fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(Profile_Phi52_hasDerivAt s).deriv]
  linarith [ht.2.2 s hs.1.le hs.2]

theorem Profile_phi_neg {t : ℝ} (ht : IsT1 t) : Phi (5 / 2) t < 0 :=
  (Profile_Phi52_anti ht ⟨by norm_num, (Profile_six_lt ht).le⟩ ⟨ht.1.le, le_rfl⟩ (Profile_six_lt ht)).trans_le pr_52_six

theorem t1_facts' : (∃ t, IsT1 t) ∧ ∀ t, IsT1 t → 175 / 36 < t ∧ Phi (5 / 2) t < 0 := by
  refine ⟨?_, fun t ht => ⟨by linarith [(Profile_six_lt ht)], (Profile_phi_neg ht)⟩⟩
  have hc : Continuous (Phi (7 / 2)) := Profile_Phi_continuous (by norm_num)
  have hS : IsCompact (Set.Icc (0:ℝ) 9 ∩ {s | Phi (7 / 2) s ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨t, ⟨⟨h0, h9⟩, hle⟩, hmin⟩ := hS.exists_isLeast ⟨9, ⟨by norm_num, le_rfl⟩, pr_72_nine⟩
  have hle' : Phi (7 / 2) t ≤ 0 := hle
  have h1 : Phi (7 / 2) 0 = 1 := Profile_Phi_zero (by norm_num)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' h0 hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hle', by rw [h1]; norm_num⟩)
  have hxt : x = t := le_antisymm hx.2 (hmin ⟨⟨hx.1, hx.2.trans h9⟩, hx0.le⟩)
  rw [hxt] at hx0
  refine ⟨t, lt_of_le_of_ne h0 ?_, hx0, fun s hs hst => ?_⟩
  · rintro rfl
    rw [h1] at hx0; norm_num at hx0
  · by_contra h
    exact absurd (hmin ⟨⟨hs, hst.le.trans h9⟩, not_lt.1 h⟩) (not_le.2 hst)

/-! ### The profile -/

/-- `Φ_c' = -Φ_{c+1}/c`, applied to `G`. -/
theorem G_deriv {t : ℝ} (ht : IsT1 t) (ρ : ℝ) :
    HasDerivAt (G t) (2 * t / 5 * Phi (7 / 2) (t * ρ) / Phi (5 / 2) t) ρ := by
  have h1 : HasDerivAt (fun ρ => t * ρ) t ρ := by simpa using (hasDerivAt_id ρ).const_mul t
  have h2 := (((Profile_Phi52_hasDerivAt (t * ρ)).comp ρ h1).div_const (Phi (5 / 2) t)).const_sub 1
  exact h2.congr_deriv (by ring)

theorem Profile_G_deriv_fun {t : ℝ} (ht : IsT1 t) : deriv (G t) = fun ρ => 2 * t / 5 * Phi (7 / 2) (t * ρ) / Phi (5 / 2) t :=
  funext fun ρ => (G_deriv ht ρ).deriv

theorem Profile_G_deriv2 {t : ℝ} (ht : IsT1 t) (ρ : ℝ) :
    HasDerivAt (deriv (G t)) (-(4 * t ^ 2 / 35) * Phi (9 / 2) (t * ρ) / Phi (5 / 2) t) ρ := by
  have h1 : HasDerivAt (fun ρ => t * ρ) t ρ := by simpa using (hasDerivAt_id ρ).const_mul t
  have h2 := (((Profile_Phi72_hasDerivAt (t * ρ)).comp ρ h1).const_mul (2 * t / 5)).div_const (Phi (5 / 2) t)
  rw [Profile_G_deriv_fun ht]
  exact h2.congr_deriv (by ring)

theorem Profile_lam_sq {t : ℝ} (ht : IsT1 t) : lam t ^ 2 = 4 * t := by
  unfold lam
  rw [mul_pow, Real.sq_sqrt ht.1.le]; norm_num

theorem Profile_G_contDiff (t : ℝ) : ContDiff ℝ ∞ (G t) :=
  contDiff_const.sub (((Profile_Phi_contDiff (by norm_num)).comp (contDiff_const.mul contDiff_id)).div_const _)

theorem Profile_G_one {t : ℝ} (ht : IsT1 t) : G t 1 = 0 := by
  unfold G
  rw [mul_one, div_self (Profile_phi_neg ht).ne, sub_self]

theorem Profile_G_deriv_one {t : ℝ} (ht : IsT1 t) : deriv (G t) 1 = 0 := by
  rw [Profile_G_deriv_fun ht]; simp [ht.2.1]

theorem Profile_G_anti {t : ℝ} (ht : IsT1 t) : StrictAntiOn (G t) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (Profile_G_contDiff t).continuous.continuousOn fun ρ hρ => ?_
  rw [interior_Icc] at hρ
  rw [(G_deriv ht ρ).deriv]
  have h1 := ht.2.2 (t * ρ) (mul_nonneg ht.1.le hρ.1.le) (by nlinarith [ht.1, hρ.2])
  have h2 := ht.1
  exact div_neg_of_pos_of_neg (by positivity) (Profile_phi_neg ht)

theorem Profile_G_pos {t : ℝ} (ht : IsT1 t) : ∀ ρ ∈ Set.Ico (0:ℝ) 1, 0 < G t ρ := fun ρ hρ => by
  have := Profile_G_anti ht ⟨hρ.1, hρ.2.le⟩ ⟨zero_le_one, le_rfl⟩ hρ.2
  rwa [Profile_G_one ht] at this

theorem Profile_Phi92_pos {t : ℝ} (ht : IsT1 t) : ∀ s ∈ Set.Ioc 0 t, 0 < Phi (9 / 2) s := by
  have := Profile_Phi_pos_up (c := 7 / 2) (t := t) (by norm_num) fun s hs => ht.2.2 s hs.1.le hs.2
  rwa [pr_c2] at this

/-- `M' = ρ H`. -/
private def pr_H (t ρ : ℝ) : ℝ := 2 * G t ρ + ρ * deriv (G t) ρ
/-- `H' = t K(tρ) / Φ_{5/2}(t)`. -/
private def pr_K (s : ℝ) : ℝ := Phi (7 / 2) s / 5 + Phi (5 / 2) s

theorem Profile_M_hasDerivAt {t : ℝ} (ht : IsT1 t) (ρ : ℝ) : HasDerivAt (M t) (ρ * (2 * G t ρ + ρ * deriv (G t) ρ)) ρ := by
  have h := (hasDerivAt_pow 2 ρ).mul (G_deriv ht ρ)
  rw [← congrFun (Profile_G_deriv_fun ht) ρ] at h
  exact h.congr_deriv (by push_cast; ring)

private theorem pr_H_deriv {t : ℝ} (ht : IsT1 t) (ρ : ℝ) : HasDerivAt (pr_H t) (t * pr_K (t * ρ) / Phi (5 / 2) t) ρ := by
  have h := ((G_deriv ht ρ).const_mul 2).add ((hasDerivAt_id ρ).mul (Profile_G_deriv2 ht ρ))
  refine h.congr_deriv ?_
  rw [Profile_G_deriv_fun ht]
  have h1 := Profile_Phi52_contig (t * ρ)
  have h0 := (Profile_phi_neg ht).ne
  simp only [id, pr_K]
  field_simp
  linear_combination (-175 * t) * h1

private theorem pr_K_anti {t : ℝ} (ht : IsT1 t) : StrictAntiOn pr_K (Set.Icc 0 t) := by
  have hd : ∀ s, HasDerivAt pr_K (- (2 / 7) * Phi (9 / 2) s / 5 + - (2 / 5) * Phi (7 / 2) s) s := fun s =>
    ((Profile_Phi72_hasDerivAt s).div_const 5).add (Profile_Phi52_hasDerivAt s)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 t) (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  rw [(hd s).deriv]
  linarith [ht.2.2 s hs.1.le hs.2, Profile_Phi92_pos ht s ⟨hs.1, hs.2.le⟩]

theorem profile_facts' {t : ℝ} (ht : IsT1 t) : ContDiff ℝ ∞ (G t) ∧ G t 1 = 0 ∧ deriv (G t) 1 = 0 ∧
    (∀ ρ ∈ Set.Ico (0:ℝ) 1, 0 < G t ρ) ∧ StrictAntiOn (G t) (Set.Icc 0 1) ∧
    ∃ ρs ∈ Set.Ioo (0:ℝ) 1, (∀ ρ ∈ Set.Ioo (0:ℝ) 1, deriv (M t) ρ = 0 ↔ ρ = ρs) ∧
      (∀ ρ ∈ Set.Icc (0:ℝ) 1, M t ρ ≤ M t ρs) ∧ deriv (deriv (M t)) ρs < 0 := by
  refine ⟨Profile_G_contDiff t, Profile_G_one ht, Profile_G_deriv_one ht, Profile_G_pos ht, Profile_G_anti ht, ?_⟩
  have t0 := ht.1
  have hP := (Profile_phi_neg ht)
  have hKc : Continuous pr_K := ((Profile_Phi_continuous (by norm_num)).div_const 5).add (Profile_Phi_continuous (by norm_num))
  have hHc : Continuous (pr_H t) := continuous_iff_continuousAt.mpr fun s => (pr_H_deriv ht s).continuousAt
  have hK0 : pr_K 0 = 6 / 5 := by
    unfold pr_K; rw [Profile_Phi_zero (by norm_num), Profile_Phi_zero (by norm_num)]; norm_num
  have hKt : pr_K t = Phi (5 / 2) t := by unfold pr_K; rw [ht.2.1]; ring
  -- the zero of `K`
  obtain ⟨s0, ⟨h1, h2⟩, h3⟩ := intermediate_value_Ioo' t0.le hKc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨by rw [hKt]; exact hP, by rw [hK0]; norm_num⟩)
  set r0 := s0 / t with hr0
  have r0p : 0 < r0 := by positivity
  have r01 : r0 < 1 := (div_lt_one t0).2 h2
  have hts : t * r0 = s0 := by rw [hr0]; field_simp
  have hH1 : ∀ ρ ∈ Set.Ico (0:ℝ) r0, t * pr_K (t * ρ) / Phi (5 / 2) t < 0 := fun ρ hρ => by
    have hlt : t * ρ < s0 := by rw [← hts]; exact mul_lt_mul_of_pos_left hρ.2 t0
    have h := pr_K_anti ht ⟨mul_nonneg t0.le hρ.1, (hlt.trans h2).le⟩ ⟨h1.le, h2.le⟩ hlt
    rw [h3] at h
    exact div_neg_of_pos_of_neg (mul_pos t0 h) hP
  have hH2 : ∀ ρ ∈ Set.Ioo r0 (1:ℝ), 0 < t * pr_K (t * ρ) / Phi (5 / 2) t := fun ρ hρ => by
    have hlt : s0 < t * ρ := by rw [← hts]; exact mul_lt_mul_of_pos_left hρ.1 t0
    have h := pr_K_anti ht ⟨h1.le, h2.le⟩ ⟨(h1.trans hlt).le, by nlinarith [hρ.2]⟩ hlt
    rw [h3] at h
    exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg t0 h) hP
  have hA : StrictAntiOn (pr_H t) (Set.Icc 0 r0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 r0) hHc.continuousOn fun ρ hρ => ?_
    rw [interior_Icc] at hρ
    rw [(pr_H_deriv ht ρ).deriv]; exact hH1 ρ ⟨hρ.1.le, hρ.2⟩
  have hB : StrictMonoOn (pr_H t) (Set.Icc r0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc r0 1) hHc.continuousOn fun ρ hρ => ?_
    rw [interior_Icc] at hρ
    rw [(pr_H_deriv ht ρ).deriv]; exact hH2 ρ hρ
  have e1 : pr_H t 1 = 0 := by unfold pr_H; rw [Profile_G_one ht, Profile_G_deriv_one ht]; ring
  have e0 : 0 < pr_H t 0 := by
    have := Profile_G_pos ht 0 ⟨le_rfl, zero_lt_one⟩
    unfold pr_H; linarith
  have er : ∀ ρ ∈ Set.Ico r0 1, pr_H t ρ < 0 := fun ρ hρ => by
    have := hB ⟨hρ.1, hρ.2.le⟩ ⟨r01.le, le_rfl⟩ hρ.2
    rwa [e1] at this
  obtain ⟨ρs, ⟨g1, g2⟩, g3⟩ := intermediate_value_Ioo' r0p.le hHc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨er r0 ⟨le_rfl, r01⟩, e0⟩)
  have sP : ∀ ρ ∈ Set.Ico (0:ℝ) ρs, 0 < pr_H t ρ := fun ρ hρ => by
    have := hA ⟨hρ.1, (hρ.2.trans g2).le⟩ ⟨g1.le, g2.le⟩ hρ.2
    rwa [g3] at this
  have sN : ∀ ρ ∈ Set.Ioo ρs (1:ℝ), pr_H t ρ < 0 := fun ρ hρ => by
    rcases lt_or_ge ρ r0 with h | h
    · have := hA ⟨g1.le, g2.le⟩ ⟨(g1.trans hρ.1).le, h.le⟩ hρ.1
      rwa [g3] at this
    · exact er ρ ⟨h, hρ.2⟩
  have hM : ∀ ρ, HasDerivAt (M t) (ρ * pr_H t ρ) ρ := Profile_M_hasDerivAt ht
  have hMc : Continuous (M t) := continuous_iff_continuousAt.mpr fun s => (hM s).continuousAt
  have hs1 : ρs < 1 := g2.trans r01
  refine ⟨ρs, ⟨g1, hs1⟩, fun ρ hρ => ?_, fun ρ hρ => ?_, ?_⟩
  · rw [(hM ρ).deriv]
    constructor
    · intro h
      have hz : pr_H t ρ = 0 := (mul_eq_zero.1 h).resolve_left hρ.1.ne'
      rcases lt_trichotomy ρ ρs with h' | h' | h'
      · exact absurd hz (sP ρ ⟨hρ.1.le, h'⟩).ne'
      · exact h'
      · exact absurd hz (sN ρ ⟨h', hρ.2⟩).ne
    · rintro rfl; rw [g3, mul_zero]
  · rcases le_total ρ ρs with h | h
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ρs) hMc.continuousOn (fun x _ => (hM x).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) ⟨hρ.1, h⟩ ⟨g1.le, le_rfl⟩ h
      rw [interior_Icc] at hx
      rw [(hM x).deriv]; exact (mul_pos hx.1 (sP x ⟨hx.1.le, hx.2⟩)).le
    · refine antitoneOn_of_deriv_nonpos (convex_Icc ρs 1) hMc.continuousOn (fun x _ => (hM x).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_) ⟨le_rfl, hs1.le⟩ ⟨h, hρ.2⟩ h
      rw [interior_Icc] at hx
      rw [(hM x).deriv]; exact (mul_neg_of_pos_of_neg (g1.trans hx.1) (sN x hx)).le
  · have hf : deriv (M t) = fun ρ => ρ * pr_H t ρ := funext fun ρ => (hM ρ).deriv
    have h5 : HasDerivAt (fun ρ => ρ * pr_H t ρ) (1 * pr_H t ρs + ρs * (t * pr_K (t * ρs) / Phi (5 / 2) t)) ρs :=
      (hasDerivAt_id' ρs).mul (pr_H_deriv ht ρs)
    rw [hf, h5.deriv, g3, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg g1 (hH1 ρs ⟨g1.le, g2⟩)

end Analytic

end

end KerrPerfectFluid
