import KerrSource.Analysis.CoreStatement

/-! # The ordinary differential equations along a path, mode by mode, with constants uniform in the mode -/

open Set MeasureTheory intervalIntegral

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace ExB

/-! ### Tools -/

private theorem tr_ext {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1)) :
    ∃ w : ℝ → ℝ, Continuous w ∧ ∀ x ∈ Icc (0:ℝ) 1, w x = v x := by
  refine ⟨IccExtend (zero_le_one' ℝ) (domRestrict (Icc 0 1) v),
    (continuousOn_iff_continuous_domRestrict.1 hv).Icc_extend', ?_⟩
  intro x hx
  rw [IccExtend_of_mem _ _ hx, domRestrict_apply]

private theorem tr_zero {φ : ℝ → ℝ} {C : ℝ} (hφ : ContinuousOn φ (Icc 0 1)) (h : ∀ x ∈ Ioc (0:ℝ) 1, φ x ≤ C) :
    ∀ x ∈ Icc (0:ℝ) 1, φ x ≤ C := by
  intro x hx
  have hcl : x ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hx
  exact ContinuousWithinAt.closure_le hcl ((hφ x hx).mono Ioo_subset_Icc_self) continuousWithinAt_const
    (fun y hy => h y ⟨hy.1, hy.2.le⟩)

private theorem tr_ftc {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (h : ∀ x ∈ Ioo a b, HasDerivAt F (F' x) x) (hF' : ContinuousOn F' (Icc a b)) :
    ∫ x in a..b, F' x = F b - F a :=
  integral_eq_sub_of_hasDerivAt_of_le hab hF h (hF'.intervalIntegrable_of_Icc hab)

private theorem tr_mono {q q' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hq : ContinuousOn q (Icc a b))
    (h : ∀ x ∈ Ioo a b, HasDerivAt q (q' x) x) (h0 : ∀ x ∈ Ioo a b, 0 ≤ q' x) : q a ≤ q b :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hq
    (by rw [interior_Icc]; exact fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro x hx; rw [(h x hx).deriv]; exact h0 x hx) (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab) hab

private theorem tr_pow (k : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun x : ℝ => x ^ k) (k * x ^ k / x) x := by
  convert hasDerivAt_pow k x using 1
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; field_simp

/-- The majorant of `|f|`. -/
private theorem tr_maj {j : ℕ} {f v : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hv : Continuous v)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((v x + 2 * j * f x) / x) x) :
    ∃ H : ℝ → ℝ, H 1 = |f 1| ∧ (∀ x ∈ Ioc (0:ℝ) 1, |f x| ≤ H x) ∧ ContinuousOn H (Ioc 0 1) ∧
      ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt H ((2 * j * H x - |v x|) / x) x := by
  have hg : ∀ u : ℝ → ℝ, Continuous u → ContinuousOn (fun s => u s / (s * s ^ (2 * j))) (Ioi 0) := by
    intro u hu
    refine hu.continuousOn.div (by fun_prop) ?_
    intro s hs
    have : (0:ℝ) < s := hs
    positivity
  have hsub : ∀ x ∈ Ioc (0:ℝ) 1, Icc x 1 ⊆ Ioi 0 := fun x hx s hs => lt_of_lt_of_le hx.1 hs.1
  have hD : ∀ x ∈ Ioc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x ^ (2 * j) * (|f 1| + ∫ s in x..1, |v s| / (s * s ^ (2 * j))))
      ((2 * j * (x ^ (2 * j) * (|f 1| + ∫ s in x..1, |v s| / (s * s ^ (2 * j)))) - |v x|) / x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 := integral_hasDerivAt_left (((hg _ hv.abs).mono (hsub x hx)).intervalIntegrable_of_Icc hx.2)
      ((hg _ hv.abs).stronglyMeasurableAtFilter isOpen_Ioi x hx.1) ((hg _ hv.abs).continuousAt (Ioi_mem_nhds hx.1))
    have h2 := (tr_pow (2 * j) hx0).mul (h1.const_add (|f 1|))
    convert h2 using 1
    have : x ^ (2 * j) ≠ 0 := pow_ne_zero _ hx0
    push_cast
    field_simp
    ring
  refine ⟨fun x => x ^ (2 * j) * (|f 1| + ∫ s in x..1, |v s| / (s * s ^ (2 * j))), by simp, ?_,
    fun x hx => (hD x hx).continuousAt.continuousWithinAt, fun x hx => hD x ⟨hx.1, hx.2.le⟩⟩
  intro x hx
  have hp : 0 < x ^ (2 * j) := pow_pos hx.1 _
  have hc : ContinuousOn (fun s => f s / s ^ (2 * j)) (Icc x 1) := by
    refine (hf.mono (Icc_subset_Icc hx.1.le le_rfl)).div (by fun_prop) ?_
    intro s hs
    exact pow_ne_zero _ (hsub x hx hs).ne'
  have h3 := tr_ftc (F' := fun s => v s / (s * s ^ (2 * j))) hx.2 hc (fun s hs => by
    have hs0 : 0 < s := hx.1.trans hs.1
    have hs1 := (h s ⟨hs0, hs.2⟩).div (tr_pow (2 * j) hs0.ne') (pow_ne_zero _ hs0.ne')
    convert hs1 using 1
    have : s ^ (2 * j) ≠ 0 := pow_ne_zero _ hs0.ne'
    push_cast
    field_simp
    ring) ((hg v hv).mono (hsub x hx))
  have h4 : f x = x ^ (2 * j) * (f 1 - ∫ s in x..1, v s / (s * s ^ (2 * j))) := by
    rw [h3]; field_simp; simp
  have h5 : |∫ s in x..1, v s / (s * s ^ (2 * j))| ≤ ∫ s in x..1, |v s| / (s * s ^ (2 * j)) := by
    refine (abs_integral_le_integral_abs hx.2).trans (le_of_eq (integral_congr fun s hs => ?_))
    rw [uIcc_of_le hx.2] at hs
    have hs0 : 0 < s := hsub x hx hs
    show |v s / (s * s ^ (2 * j))| = _
    rw [abs_div, abs_of_pos (by positivity : 0 < s * s ^ (2 * j))]
  rw [h4, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by gcongr)) hp.le

/-- `x f' - 2 j f = v`: from `V_F` and the boundary value to `F`. The mode number is gained once. -/
theorem transport_sup {j : ℕ} {f v : ℝ → ℝ} {S : ℝ} (hf : ContinuousOn f (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((v x + 2 * j * f x) / x) x) (hS : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ S) :
    ∀ x ∈ Ioc (0:ℝ) 1, 2 * j * |f x| ≤ 2 * j * |f 1| + S ∧ |f x| ≤ |f 1| + Real.log (1 / x) * S := by
  obtain ⟨w, hw, hwv⟩ := tr_ext hv
  obtain ⟨H, H1, Hf, Hc, Hd⟩ := tr_maj (j := j) hf hw (fun x hx => by rw [hwv x ⟨hx.1.le, hx.2.le⟩]; exact h x hx)
  intro x hx
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 1 (by simp))
  have hsub : Icc x 1 ⊆ Ioc 0 1 := fun s hs => ⟨hx.1.trans_le hs.1, hs.2⟩
  have hc := Hc.mono hsub
  have hj : (0:ℝ) ≤ 2 * j := by positivity
  have hp : 0 < x ^ (2 * j) := pow_pos hx.1 _
  have hp1 : x ^ (2 * j) ≤ 1 := pow_le_one₀ hx.1.le hx.2
  constructor
  · have h1 := tr_mono (q := fun s => (2 * j * H s - S) / s ^ (2 * j))
      (q' := fun s => 2 * j * (S - |w s|) / (s * s ^ (2 * j))) hx.2
      (((continuousOn_const.mul hc).sub continuousOn_const).div (by fun_prop)
        (fun s hs => pow_ne_zero _ (hsub hs).1.ne')) (fun s hs => by
        have hs0 : 0 < s := hx.1.trans hs.1
        have hs1 := (((Hd s ⟨hs0, hs.2⟩).const_mul (2 * j : ℝ)).sub_const S).div (tr_pow (2 * j) hs0.ne')
          (pow_ne_zero _ hs0.ne')
        convert hs1 using 1
        have : s ^ (2 * j) ≠ 0 := pow_ne_zero _ hs0.ne'
        push_cast
        field_simp
        ring) (fun s hs => by
        have hs0 : 0 < s := hx.1.trans hs.1
        have := hS s ⟨hs0.le, hs.2.le⟩
        rw [← hwv s ⟨hs0.le, hs.2.le⟩] at this
        have : 0 ≤ S - |w s| := by linarith
        positivity)
    simp only [one_pow, div_one, H1] at h1
    rw [div_le_iff₀ hp] at h1
    have h2 := mul_le_mul_of_nonneg_left (Hf x hx) hj
    have h3 : 0 ≤ 2 * (j:ℝ) * |f 1| := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hp1 h3, mul_nonneg hS0 hp.le]
  · have h1 := tr_mono (q := fun s => H s + S * Real.log s) (q' := fun s => (2 * j * H s - |w s| + S) / s) hx.2
      (hc.add (continuousOn_const.mul (Real.continuousOn_log.mono fun s hs => (hsub hs).1.ne'))) (fun s hs => by
        have hs0 : 0 < s := hx.1.trans hs.1
        have hs1 := (Hd s ⟨hs0, hs.2⟩).add ((Real.hasDerivAt_log hs0.ne').const_mul S)
        convert hs1 using 1
        field_simp) (fun s hs => by
        have hs0 : 0 < s := hx.1.trans hs.1
        have := hS s ⟨hs0.le, hs.2.le⟩
        rw [← hwv s ⟨hs0.le, hs.2.le⟩] at this
        have h4 : 0 ≤ H s := (abs_nonneg _).trans (Hf s ⟨hs0, hs.2.le⟩)
        have : 0 ≤ 2 * j * H s - |w s| + S := by nlinarith [mul_nonneg hj h4]
        positivity)
    simp only [Real.log_one, H1] at h1
    rw [one_div, Real.log_inv]
    linarith [Hf x hx]

theorem transport_int {j : ℕ} {f v : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((v x + 2 * j * f x) / x) x) :
    (2 * j + 1) * ∫ x in (0:ℝ)..1, |f x| ≤ |f 1| + ∫ x in (0:ℝ)..1, |v x| := by
  obtain ⟨w, hw, hwv⟩ := tr_ext hv
  obtain ⟨g, hg, hgf⟩ := tr_ext hf
  obtain ⟨H, H1, Hf, Hc, Hd⟩ := tr_maj (j := j) hf hw (fun x hx => by rw [hwv x ⟨hx.1.le, hx.2.le⟩]; exact h x hx)
  have e1 : ∫ x in (0:ℝ)..1, |f x| = ∫ x in (0:ℝ)..1, |g x| := integral_congr fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx; simp only [hgf x hx]
  have e2 : ∫ x in (0:ℝ)..1, |v x| = ∫ x in (0:ℝ)..1, |w x| := integral_congr fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx; simp only [hwv x hx]
  rw [e1, e2]
  have hcont : Continuous fun x => ∫ s in x..1, |g s| := by
    have : (fun x => ∫ s in x..1, |g s|) = fun x => - ∫ s in (1:ℝ)..x, |g s| := by
      funext x; rw [integral_symm]
    rw [this]
    exact (continuous_primitive (fun a b => hg.abs.intervalIntegrable a b) 1).neg
  refine tr_zero (φ := fun x => (2 * j + 1) * ∫ s in x..1, |g s|) (by fun_prop) ?_ 0 (by simp)
  intro x hx
  have hsub : Icc x 1 ⊆ Ioc 0 1 := fun s hs => ⟨hx.1.trans_le hs.1, hs.2⟩
  have hc := Hc.mono hsub
  have h1 := tr_ftc (F := fun s => s * H s) (F' := fun s => (2 * j + 1) * H s - |w s|) hx.2 (continuousOn_id.mul hc)
    (fun s hs => by
      have hs0 : 0 < s := hx.1.trans hs.1
      have hs1 := (hasDerivAt_id s).mul (Hd s ⟨hs0, hs.2⟩)
      refine hs1.congr_deriv ?_
      show 1 * H s + s * ((2 * j * H s - |w s|) / s) = _
      field_simp
      ring) ((continuousOn_const.mul hc).sub hw.abs.continuousOn)
  have hHi : IntervalIntegrable H volume x 1 := hc.intervalIntegrable_of_Icc hx.2
  rw [integral_sub (hHi.const_mul _) (hw.abs.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h1
  have h2 : ∫ s in x..1, |g s| ≤ ∫ s in x..1, H s :=
    integral_mono_on hx.2 (hg.abs.intervalIntegrable _ _) hHi fun s hs => by
      rw [hgf s ⟨(hsub hs).1.le, hs.2⟩]; exact Hf s (hsub hs)
  have h3 : ∫ s in x..1, |w s| ≤ ∫ s in (0:ℝ)..1, |w s| :=
    integral_mono_interval hx.1.le hx.2 le_rfl (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hw.abs.intervalIntegrable _ _)
  have h4 : 0 ≤ x * H x := mul_nonneg hx.1.le ((abs_nonneg _).trans (Hf x hx))
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 2 * j + 1)
  simp only [H1] at h1
  show (2 * j + 1) * ∫ s in x..1, |g s| ≤ _
  linarith

/-- One side of `flux_sup`. -/
private theorem tr_flux {ν B : ℝ} (hν : 0 ≤ ν) {v S Φ : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1)) (hS : Continuous S)
    (hΦ : ContinuousOn Φ (Icc 0 1)) (h0 : ν = 0 → v 0 = 0)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => v x - Φ x) (S x - ν / x * v x) x) (hB : ∀ x ∈ Icc (0:ℝ) 1, |Φ x| ≤ B) :
    ∀ x ∈ Ioc (0:ℝ) 1, v x ≤ (∫ s in (0:ℝ)..1, |S s|) + 2 * B := by
  intro x hx
  have hK : ∀ y, HasDerivAt (fun y => ∫ s in (0:ℝ)..y, |S s|) |S y| y := fun y =>
    integral_hasDerivAt_right (hS.abs.intervalIntegrable _ _) (hS.abs.stronglyMeasurableAtFilter _ _) hS.abs.continuousAt
  have hKc : Continuous fun y => ∫ s in (0:ℝ)..y, |S s| := continuous_iff_continuousAt.2 fun y => (hK y).continuousAt
  have hK0 : ∀ y, 0 ≤ y → 0 ≤ ∫ s in (0:ℝ)..y, |S s| := fun y hy => integral_nonneg hy fun _ _ => abs_nonneg _
  have hsub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  have h1 := tr_mono (q := fun y => y ^ ν * ((∫ s in (0:ℝ)..y, |S s|) + B - (v y - Φ y)))
    (q' := fun y => y ^ ν * (|S y| - S y + ν / y * ((∫ s in (0:ℝ)..y, |S s|) + (B + Φ y)))) hx.1.le
    ((Real.continuous_rpow_const hν).continuousOn.mul ((hKc.continuousOn.add continuousOn_const).sub
      ((hv.mono hsub).sub (hΦ.mono hsub)))) (fun y hy => by
      have hs1 := (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hy.1.ne')).mul
        (((hK y).add_const B).sub (h y ⟨hy.1, hy.2.trans_le hx.2⟩))
      convert hs1 using 1
      simp only [Pi.sub_apply]
      rw [Real.rpow_sub_one hy.1.ne']
      field_simp
      ring) (fun y hy => by
      have hy0 : 0 < y := hy.1
      have a1 := le_abs_self (S y)
      have a2 := (abs_le.1 (hB y ⟨hy.1.le, (hy.2.trans_le hx.2).le⟩)).1
      have a3 := hK0 y hy.1.le
      have : 0 ≤ (∫ s in (0:ℝ)..y, |S s|) + (B + Φ y) := by linarith
      have : 0 ≤ ν / y * ((∫ s in (0:ℝ)..y, |S s|) + (B + Φ y)) := by positivity
      have : 0 ≤ |S y| - S y + ν / y * ((∫ s in (0:ℝ)..y, |S s|) + (B + Φ y)) := by linarith
      positivity)
  have h2 : (0:ℝ) ≤ 0 ^ ν * ((∫ s in (0:ℝ)..0, |S s|) + B - (v 0 - Φ 0)) := by
    rcases hν.eq_or_lt with h | h
    · rw [← h, Real.rpow_zero, integral_same, h0 h.symm]
      linarith [(abs_le.1 (hB 0 (by simp))).1]
    · rw [Real.zero_rpow h.ne', zero_mul]
  have h3 := h2.trans h1
  have h4 := nonneg_of_mul_nonneg_right h3 (Real.rpow_pos_of_pos hx.1 ν)
  have h5 : ∫ s in (0:ℝ)..x, |S s| ≤ ∫ s in (0:ℝ)..1, |S s| :=
    integral_mono_interval le_rfl hx.1.le hx.2 (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hS.abs.intervalIntegrable _ _)
  linarith [(abs_le.1 (hB x ⟨hx.1.le, hx.2⟩)).2]

private theorem tr_flux_abs {ν B : ℝ} (hν : 0 ≤ ν) {v S Φ : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1))
    (hS : ContinuousOn S (Icc 0 1)) (hΦ : ContinuousOn Φ (Icc 0 1)) (h0 : ν = 0 → v 0 = 0)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => v x - Φ x) (S x - ν / x * v x) x) (hB : ∀ x ∈ Icc (0:ℝ) 1, |Φ x| ≤ B) :
    ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ (∫ s in (0:ℝ)..1, |S s|) + 2 * B := by
  obtain ⟨w, hw, hwS⟩ := tr_ext hS
  have e2 : ∫ x in (0:ℝ)..1, |S x| = ∫ x in (0:ℝ)..1, |w x| := integral_congr fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx; simp only [hwS x hx]
  rw [e2]
  refine tr_zero hv.abs fun x hx => abs_le'.2 ⟨?_, ?_⟩
  · exact tr_flux hν hv hw hΦ h0 (fun y hy => by rw [hwS y ⟨hy.1.le, hy.2.le⟩]; exact h y hy) hB x hx
  · have := tr_flux (v := fun y => - v y) (S := fun y => - w y) (Φ := fun y => - Φ y) hν hv.neg hw.neg hΦ.neg
      (fun h => by simp [h0 h]) (fun y hy => by
        have h1 := (h y hy).neg
        rw [← hwS y ⟨hy.1.le, hy.2.le⟩] at h1
        convert h1 using 1
        · funext z; simp; ring
        · ring) (fun y hy => by rw [abs_neg]; exact hB y hy) x hx
    simpa only [abs_neg] using this

/-- `v' + (ν/x) v = S₀ + Φ'`: from the source to `V_F`. A source that is an `x`-derivative costs no derivative. -/
theorem flux_sup {ν B : ℝ} (hν : 0 ≤ ν) {v S Φ : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 1)) (hS : ContinuousOn S (Icc 0 1))
    (hΦ : ContinuousOn Φ (Icc 0 1)) (h0 : v 0 = 0)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x => v x - Φ x) (S x - ν / x * v x) x) (hB : ∀ x ∈ Icc (0:ℝ) 1, |Φ x| ≤ B) :
    ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ (∫ s in (0:ℝ)..1, |S s|) + 2 * B :=
  tr_flux_abs hν hv hS hΦ (fun _ => h0) h hB

/-- One side of the backward bound in `pair_sup`. -/
private theorem tr_pair {Λ : ℝ} (hΛ : 0 ≤ Λ) {j : ℕ} {f v w S : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hw : Continuous w) (hS : Continuous S) (f1 : f 1 = 0)
    (h1 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((w x + 2 * j * f x) / x) x)
    (h2 : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v ((S x - Λ * f x - 6 / x * v x) / 4) x) :
    ∀ x ∈ Ioc (0:ℝ) 1, x ^ (3 / 2 : ℝ) * v x ≤ v 1 + 1 / 4 * (∫ s in (0:ℝ)..1, |S s|)
      + Λ / 10 * ∫ u in x..1, u ^ (3 / 2 : ℝ) * |w u| := by
  obtain ⟨H, H1, Hf, Hc, Hd⟩ := tr_maj (j := j) hf hw h1
  intro x hx
  have hsub : Icc x 1 ⊆ Ioc 0 1 := fun s hs => ⟨hx.1.trans_le hs.1, hs.2⟩
  have hc := Hc.mono hsub
  have r3 : Continuous fun u : ℝ => u ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have r5 : Continuous fun u : ℝ => u ^ (5 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have hL : ∀ g : ℝ → ℝ, Continuous g → ∀ y, HasDerivAt (fun y => ∫ s in y..1, g s) (- g y) y := fun g hg y =>
    integral_hasDerivAt_left (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hLc : ∀ g : ℝ → ℝ, Continuous g → Continuous fun y => ∫ s in y..1, g s := fun g hg =>
    continuous_iff_continuousAt.2 fun y => (hL g hg y).continuousAt
  have gT : Continuous fun u : ℝ => u ^ (3 / 2 : ℝ) * |w u| := r3.mul hw.abs
  have hq := tr_mono (q := fun s => s ^ (3 / 2 : ℝ) * v s - 1 / 4 * (∫ u in s..1, |S u|)
      - Λ / 10 * ((∫ u in s..1, u ^ (3 / 2 : ℝ) * |w u|) - s ^ (5 / 2 : ℝ) * H s))
    (q' := fun s => s ^ (3 / 2 : ℝ) * (S s - Λ * f s) / 4 + 1 / 4 * |S s|
      + Λ / 10 * ((5 / 2 + 2 * j) * (s ^ (3 / 2 : ℝ) * H s))) hx.2
    (((r3.continuousOn.mul (hv.mono fun s hs => ⟨(hsub hs).1.le, hs.2⟩)).sub
      (continuousOn_const.mul (hLc _ hS.abs).continuousOn)).sub (continuousOn_const.mul
        ((hLc _ gT).continuousOn.sub (r5.continuousOn.mul hc)))) (fun s hs => by
      have hs0 : 0 < s := hx.1.trans hs.1
      have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨hs0, hs.2⟩
      have a1 := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hs0.ne')).mul (h2 s hs')
      have a2 := (Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ)) (Or.inl hs0.ne')).mul (Hd s hs')
      have a3 := (a1.sub ((hL _ hS.abs s).const_mul (1 / 4))).sub (((hL _ gT s).sub a2).const_mul (Λ / 10))
      convert a3 using 1
      have e1 : s ^ (5 / 2 : ℝ) = s ^ (3 / 2 : ℝ) * s := by
        rw [← Real.rpow_add_one hs0.ne']; norm_num
      rw [Real.rpow_sub_one hs0.ne', Real.rpow_sub_one hs0.ne', e1]
      field_simp
      ring) (fun s hs => by
      have hs0 : 0 < s := hx.1.trans hs.1
      have b1 : 0 < s ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hs0 _
      have b2 : s ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hs0.le hs.2.le (by norm_num)
      have b3 := (abs_le.1 (Hf s ⟨hs0, hs.2.le⟩)).2
      have b4 : 0 ≤ H s := (abs_nonneg _).trans (Hf s ⟨hs0, hs.2.le⟩)
      have b5 : 0 ≤ |S s| + s ^ (3 / 2 : ℝ) * S s := by
        nlinarith [neg_abs_le (S s), abs_nonneg (S s), mul_nonneg b1.le (by linarith [neg_abs_le (S s)] : 0 ≤ |S s| + S s),
          mul_nonneg (abs_nonneg (S s)) (sub_nonneg.2 b2)]
      have b6 : 0 ≤ Λ * (s ^ (3 / 2 : ℝ) * (H s - f s)) := mul_nonneg hΛ (mul_nonneg b1.le (sub_nonneg.2 b3))
      have b7 : 0 ≤ Λ * (j * (s ^ (3 / 2 : ℝ) * H s)) := by positivity
      nlinarith)
  simp only [integral_same, Real.one_rpow, H1, f1, abs_zero] at hq
  have h5 : ∫ s in x..1, |S s| ≤ ∫ s in (0:ℝ)..1, |S s| :=
    integral_mono_interval hx.1.le hx.2 le_rfl (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hS.abs.intervalIntegrable _ _)
  have h6 : 0 ≤ Λ / 10 * (x ^ (5 / 2 : ℝ) * H x) := by
    have := (abs_nonneg _).trans (Hf x hx)
    have := Real.rpow_pos_of_pos hx.1 (5 / 2)
    positivity
  linarith

theorem pair_sup (Λ : ℝ) (hΛ : 0 ≤ Λ) : ∃ C > 0, ∀ (j : ℕ) (f v e S : ℝ → ℝ) (Be : ℝ),
    ContinuousOn f (Icc 0 1) → ContinuousOn v (Icc 0 1) → ContinuousOn e (Icc 0 1) → ContinuousOn S (Icc 0 1) → f 1 = 0 →
    (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((v x + e x + 2 * j * f x) / x) x) →
    (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v ((S x - Λ * f x - 6 / x * v x) / 4) x) → (∀ x ∈ Icc (0:ℝ) 1, |e x| ≤ Be) →
    ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ C * (|v 1| + (∫ s in (0:ℝ)..1, |S s|) + Be) := by
  obtain ⟨x1, hx1⟩ : ∃ x1 : ℝ, x1 = 1 / (1 + Λ) := ⟨_, rfl⟩
  have x1p : 0 < x1 := by rw [hx1]; positivity
  have x1l : x1 ≤ 1 := by rw [hx1, div_le_one (by positivity)]; linarith
  have x1Λ : Λ * x1 ≤ 1 := by rw [hx1, mul_one_div, div_le_one (by positivity)]; linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.exp (Λ / 10) / x1 ^ (3 / 2 : ℝ) := ⟨_, rfl⟩
  have x1r : 0 < x1 ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos x1p _
  have Lp : 0 < L := by rw [hL]; positivity
  refine ⟨1 + Λ * (L + 1), by positivity, ?_⟩
  intro j f v e S Be hf hv he hS f1 h1 h2 hBe
  obtain ⟨v', cv', ev'⟩ := tr_ext hv
  obtain ⟨e', ce', ee'⟩ := tr_ext he
  obtain ⟨S', cS', eS'⟩ := tr_ext hS
  have intc : ∀ g g' : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, g' x = g x) → ∫ x in (0:ℝ)..1, |g x| = ∫ x in (0:ℝ)..1, |g' x| :=
    fun g g' h => integral_congr fun x hx => by rw [uIcc_of_le zero_le_one] at hx; simp only [h x hx]
  have oo : ∀ x ∈ Ioo (0:ℝ) 1, x ∈ Icc (0:ℝ) 1 := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have Be0 : 0 ≤ Be := (abs_nonneg _).trans (hBe 0 (by simp))
  have r3 : Continuous fun u : ℝ => u ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have gT : Continuous fun u : ℝ => u ^ (3 / 2 : ℝ) * |v' u + e' u| := r3.mul (cv'.add ce').abs
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ s in (0:ℝ)..1, |S' s| := ⟨_, rfl⟩
  have I0 : 0 ≤ I := by rw [hI]; exact integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  rw [intc S S' eS', ← hI]
  -- backward bound
  have hN : ∀ x ∈ Ioc (0:ℝ) 1, x ^ (3 / 2 : ℝ) * |v x| ≤ |v 1| + 1 / 4 * I
      + Λ / 10 * ∫ u in x..1, u ^ (3 / 2 : ℝ) * |v' u + e' u| := by
    intro x hx
    have a1 := tr_pair hΛ (j := j) (w := fun u => v' u + e' u) hf hv (cv'.add ce') cS' f1
      (fun y hy => by simp only [ev' y (oo y hy), ee' y (oo y hy)]; exact h1 y hy)
      (fun y hy => by rw [eS' y (oo y hy)]; exact h2 y hy) x hx
    have a2 := tr_pair hΛ (j := j) (f := fun u => - f u) (v := fun u => - v u) (w := fun u => - (v' u + e' u))
      (S := fun u => - S' u) hf.neg hv.neg (cv'.add ce').neg cS'.neg (by simp [f1])
      (fun y hy => by
        simp only [ev' y (oo y hy), ee' y (oo y hy)]
        convert (h1 y hy).neg using 1; ring)
      (fun y hy => by
        rw [eS' y (oo y hy)]
        convert (h2 y hy).neg using 1; ring) x hx
    simp only [abs_neg, ← hI] at a1 a2
    have a3 := le_abs_self (v 1)
    have a4 := neg_abs_le (v 1)
    rcases abs_cases (v x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  -- Gronwall
  have hG : ∀ x ∈ Ioc (0:ℝ) 1, x ^ (3 / 2 : ℝ) * |v x| ≤ Real.exp (Λ / 10) * (|v 1| + I + Be) := by
    intro x hx
    have hsub : Icc x 1 ⊆ Ioc 0 1 := fun s hs => ⟨hx.1.trans_le hs.1, hs.2⟩
    have hd : ∀ y, HasDerivAt (fun y => ∫ s in y..1, s ^ (3 / 2 : ℝ) * |v' s + e' s|)
        (- (y ^ (3 / 2 : ℝ) * |v' y + e' y|)) y := fun y =>
      integral_hasDerivAt_left (gT.intervalIntegrable _ _) (gT.stronglyMeasurableAtFilter _ _) gT.continuousAt
    have hE : ∀ y : ℝ, HasDerivAt (fun y => Real.exp (Λ / 10 * y)) (Real.exp (Λ / 10 * y) * (Λ / 10)) y := fun y => by
      simpa using ((hasDerivAt_id y).const_mul (Λ / 10)).exp
    have hq := tr_mono (q := fun y => (Λ / 10 * (∫ s in y..1, s ^ (3 / 2 : ℝ) * |v' s + e' s|) + (|v 1| + I + Be))
        * Real.exp (Λ / 10 * y))
      (q' := fun y => Λ / 10 * Real.exp (Λ / 10 * y) * (Λ / 10 * (∫ s in y..1, s ^ (3 / 2 : ℝ) * |v' s + e' s|)
        + (|v 1| + I + Be) - y ^ (3 / 2 : ℝ) * |v' y + e' y|)) hx.2
      (fun y _ => ((((hd y).const_mul (Λ / 10)).add_const (|v 1| + I + Be)).mul
        (hE y)).continuousAt.continuousWithinAt) (fun y _ => by
        convert (((hd y).const_mul (Λ / 10)).add_const (|v 1| + I + Be)).mul (hE y) using 1
        ring) (fun y hy => by
        have hy' := hsub ⟨hy.1.le, hy.2.le⟩
        have hy2 : y ∈ Icc (0:ℝ) 1 := ⟨hy'.1.le, hy'.2⟩
        have b1 : 0 < y ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hy'.1 _
        have b2 : y ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hy'.1.le hy'.2 (by norm_num)
        have b3 : y ^ (3 / 2 : ℝ) * |v' y + e' y| ≤ y ^ (3 / 2 : ℝ) * |v y| + Be := by
          rw [ev' y hy2, ee' y hy2]
          have c1 := abs_add_le (v y) (e y)
          have c2 := hBe y hy2
          nlinarith [mul_le_mul_of_nonneg_left c1 b1.le, mul_le_mul_of_nonneg_left c2 b1.le,
            mul_le_mul_of_nonneg_right b2 Be0]
        have b4 := hN y hy'
        refine mul_nonneg (by positivity) ?_
        linarith)
    simp only [integral_same, mul_zero, zero_add, mul_one] at hq
    have b5 : 1 ≤ Real.exp (Λ / 10 * x) := Real.one_le_exp (by have := hx.1; positivity)
    have b6 : 0 ≤ ∫ s in x..1, s ^ (3 / 2 : ℝ) * |v' s + e' s| := integral_nonneg hx.2 fun s hs =>
      mul_nonneg (Real.rpow_nonneg (hsub hs).1.le _) (abs_nonneg _)
    have b7 : 0 ≤ Λ / 10 * (∫ s in x..1, s ^ (3 / 2 : ℝ) * |v' s + e' s|) + (|v 1| + I + Be) := by positivity
    have b8 := le_mul_of_one_le_right b7 b5
    linarith [hN x hx]
  -- forward bound
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |v 1| + I + Be := ⟨_, rfl⟩
  rw [← hA] at hG ⊢
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have IA : I ≤ A := by rw [hA]; linarith [abs_nonneg (v 1)]
  have BA : Be ≤ A := by rw [hA]; linarith [abs_nonneg (v 1)]
  obtain ⟨xs, hxs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ)) hv.abs
  have hY : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ |v xs| := fun x hx => hmax hx
  obtain ⟨Y, hYd⟩ : ∃ Y : ℝ, Y = |v xs| := ⟨_, rfl⟩
  rw [← hYd] at hY
  have Y0 : 0 ≤ Y := by rw [hYd]; positivity
  have ci : ∀ g : ℝ → ℝ, Continuous g → ∀ a b, IntervalIntegrable g volume a b := fun g hg a b => hg.intervalIntegrable a b
  have k1 : ∫ x in (0:ℝ)..1, |v' x| ≤ x1 * Y + L * A := by
    rw [← integral_add_adjacent_intervals (ci _ cv'.abs 0 x1) (ci _ cv'.abs x1 1)]
    have m1 : ∫ x in (0:ℝ)..x1, |v' x| ≤ ∫ _ in (0:ℝ)..x1, Y := integral_mono_on x1p.le (ci _ cv'.abs _ _)
      (ci _ continuous_const _ _) fun x hx => by
        have : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans x1l⟩
        rw [ev' x this]; exact hY x this
    have m2 : ∫ x in x1..1, |v' x| ≤ ∫ _ in x1..1, L * A := integral_mono_on x1l (ci _ cv'.abs _ _)
      (ci _ continuous_const _ _) fun x hx => by
        have hx0 : 0 < x := x1p.trans_le hx.1
        rw [ev' x ⟨hx0.le, hx.2⟩, hL, div_mul_eq_mul_div, le_div_iff₀ x1r]
        have n1 : x1 ^ (3 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow x1p.le hx.1 (by norm_num)
        nlinarith [hG x ⟨hx0, hx.2⟩, mul_le_mul_of_nonneg_right n1 (abs_nonneg (v x))]
    rw [intervalIntegral.integral_const, smul_eq_mul] at m1 m2
    have : 0 ≤ L * A := by positivity
    nlinarith
  have k2 := transport_int (j := j) (v := fun x => v x + e x) hf (hv.add he) h1
  rw [f1, abs_zero, zero_add, intc (fun x => v x + e x) (fun x => v' x + e' x)
    (fun x hx => by simp only [ev' x hx, ee' x hx])] at k2
  have k3 : ∫ x in (0:ℝ)..1, |v' x + e' x| ≤ (∫ x in (0:ℝ)..1, |v' x|) + Be := by
    have m1 : ∫ x in (0:ℝ)..1, |v' x + e' x| ≤ ∫ x in (0:ℝ)..1, (|v' x| + Be) := integral_mono_on zero_le_one
      (ci _ (cv'.add ce').abs _ _) (ci _ (cv'.abs.add continuous_const) _ _) fun x hx => by
        have := hBe x hx
        rw [← ee' x hx] at this
        linarith [abs_add_le (v' x) (e' x)]
    rw [intervalIntegral.integral_add (ci _ cv'.abs _ _) (ci _ continuous_const _ _), intervalIntegral.integral_const] at m1
    simpa using m1
  obtain ⟨f', cf', ef'⟩ := tr_ext hf
  rw [intc f f' ef'] at k2
  have k4 : 0 ≤ ∫ x in (0:ℝ)..1, |f' x| := integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have k5 : ∫ x in (0:ℝ)..1, |f' x| ≤ x1 * Y + L * A + Be := by
    have : (0:ℝ) ≤ 2 * j := by positivity
    nlinarith
  have k6 := tr_flux_abs (ν := 3 / 2) (B := 0) (S := fun x => (S x - Λ * f x) / 4) (Φ := fun _ => 0) (by norm_num) hv
    ((hS.sub (continuousOn_const.mul hf)).div_const 4) continuousOn_const (by norm_num) (fun x hx => by
      simp only [sub_zero]
      convert h2 x hx using 1
      ring) (by simp)
  rw [intc (fun x => (S x - Λ * f x) / 4) (fun x => (S' x - Λ * f' x) / 4)
    (fun x hx => by simp only [eS' x hx, ef' x hx])] at k6
  have k7 : ∫ x in (0:ℝ)..1, |(S' x - Λ * f' x) / 4| ≤ 1 / 4 * I + Λ / 4 * ∫ x in (0:ℝ)..1, |f' x| := by
    rw [hI, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ci _ (by fun_prop) _ _) (ci _ (by fun_prop) _ _)]
    refine integral_mono_on zero_le_one (ci _ (by fun_prop) _ _) (ci _ (by fun_prop) _ _) fun x _ => ?_
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := abs_sub (S' x) (Λ * f' x)
    rw [abs_mul, abs_of_nonneg hΛ] at this
    linarith
  have k8 : Y ≤ (1 + Λ * (L + 1)) * A := by
    have m1 := k6 xs hxs
    rw [← hYd] at m1
    have m2 := mul_le_mul_of_nonneg_left k5 hΛ
    have m3 := mul_le_mul_of_nonneg_right x1Λ Y0
    have m4 := mul_le_mul_of_nonneg_left BA hΛ
    have m5 : 0 ≤ Λ * (L * A) := by positivity
    have m6 : 0 ≤ Λ * A := by positivity
    nlinarith
  exact fun x hx => (hY x hx).trans k8

/-! ### The functions `Φ_c` -/

private theorem mb_poch (k : ℕ) (c : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval c = c * (ascPochhammer ℝ k).eval (c + 1) := by
  simp [ascPochhammer_succ_left]

private theorem mb_poch_ge {c : ℝ} (hc : 1 ≤ c) (k : ℕ) : 1 ≤ (ascPochhammer ℝ k).eval c := by
  induction k generalizing c with
  | zero => simp
  | succ k ih => rw [mb_poch]; nlinarith [ih (c := c + 1) (by linarith)]

private theorem mb_poch_pos {c : ℝ} (hc : 1 ≤ c) (k : ℕ) : 0 < (ascPochhammer ℝ k).eval c :=
  one_pos.trans_le (mb_poch_ge hc k)

private theorem mb_term_le {c : ℝ} (hc : 1 ≤ c) (s : ℝ) (k : ℕ) :
    ‖(-s) ^ k / (k.factorial * (ascPochhammer ℝ k).eval c)‖ ≤ |s| ^ k / k.factorial := by
  have h1 := mb_poch_ge hc k
  have h1' := mb_poch_pos hc k
  have h2 : (0:ℝ) < k.factorial := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
    abs_of_pos (by positivity : 0 < (k.factorial : ℝ) * (ascPochhammer ℝ k).eval c)]
  gcongr
  nlinarith

private theorem mb_exp (s : ℝ) : HasSum (fun k : ℕ => s ^ k / k.factorial) (Real.exp s) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp s

private theorem mb_summable {c : ℝ} (hc : 1 ≤ c) (s : ℝ) :
    Summable fun k : ℕ => (-s) ^ k / (k.factorial * (ascPochhammer ℝ k).eval c) :=
  Summable.of_norm_bounded (mb_exp |s|).summable (mb_term_le hc s)

private theorem mb_abs {c : ℝ} (hc : 1 ≤ c) (s : ℝ) : |Analytic.Phi c s| ≤ Real.exp |s| :=
  tsum_of_norm_bounded (mb_exp |s|) (mb_term_le hc s)

private theorem mb_sub_one {c : ℝ} (hc : 1 ≤ c) (s : ℝ) : |Analytic.Phi c s - 1| ≤ (Real.exp |s| - 1) / c := by
  have h1 : Analytic.Phi c s - 1 = ∑' k : ℕ, (-s) ^ (k + 1) / ((k + 1).factorial * (ascPochhammer ℝ (k + 1)).eval c) := by
    unfold Analytic.Phi
    rw [(mb_summable hc s).tsum_eq_zero_add]
    simp
  have h2 : HasSum (fun k : ℕ => |s| ^ (k + 1) / (k + 1).factorial) (Real.exp |s| - 1) := by
    have := (hasSum_nat_add_iff' (f := fun k : ℕ => |s| ^ k / (k.factorial : ℝ)) 1).2 (mb_exp |s|)
    simpa using this
  rw [h1, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (h2.div_const c) fun k => ?_
  have h3 := mb_poch_ge (c := c + 1) (by linarith) k
  have h3' := mb_poch_pos (c := c + 1) (by linarith) k
  have h4 : (0:ℝ) < (k + 1).factorial := by positivity
  have hc0 : 0 < c := by linarith
  rw [mb_poch, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
    abs_of_pos (by positivity : 0 < ((k + 1).factorial : ℝ) * (c * (ascPochhammer ℝ k).eval (c + 1))), div_div]
  gcongr
  nlinarith

private theorem mb_zero {c : ℝ} (hc : 1 ≤ c) : Analytic.Phi c 0 = 1 := by
  have := mb_sub_one hc 0
  simp only [abs_zero, Real.exp_zero, sub_self, zero_div] at this
  linarith [abs_nonpos_iff.1 this]

private theorem mb_deriv {c : ℝ} (hc : 1 ≤ c) (s : ℝ) :
    HasDerivAt (Analytic.Phi c) (-Analytic.Phi (c + 1) s / c) s := by
  have hu : Summable fun k : ℕ => (k : ℝ) * (|s| + 1) ^ (k - 1) / k.factorial := by
    rw [← summable_nat_add_iff 1]
    refine (mb_exp (|s| + 1)).summable.congr fun k => ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    have : (0:ℝ) < k.factorial := by positivity
    field_simp
  have hs : s ∈ Metric.ball (0:ℝ) (|s| + 1) := by simp
  have h1 := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    (g := fun (k : ℕ) (y : ℝ) => (-y) ^ k / (k.factorial * (ascPochhammer ℝ k).eval c))
    (g' := fun (k : ℕ) (y : ℝ) => (k * (-y) ^ (k - 1) * (-1)) / (k.factorial * (ascPochhammer ℝ k).eval c))
    hu Metric.isOpen_ball (convex_ball (0:ℝ) (|s| + 1)).isPreconnected
    (fun k y _ => by
      have := ((hasDerivAt_pow k (-y)).comp y (hasDerivAt_neg y)).div_const (k.factorial * (ascPochhammer ℝ k).eval c)
      exact this)
    (fun k y hy => by
      have h1 := mb_poch_ge hc k
      have h1' := mb_poch_pos hc k
      have h2 : (0:ℝ) < k.factorial := by positivity
      have h3 : |y| ≤ |s| + 1 := by simpa using (mem_ball_zero_iff.1 hy).le
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_neg, abs_one, mul_one, Nat.abs_cast,
        abs_of_pos (by positivity : 0 < (k.factorial : ℝ) * (ascPochhammer ℝ k).eval c)]
      gcongr
      nlinarith) hs (mb_summable hc s) hs
  refine h1.congr_deriv ?_
  have h2 : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) * (-s) ^ (k + 1 - 1) * (-1)) / ((k + 1).factorial * (ascPochhammer ℝ (k + 1)).eval c)
      = (-1 / c) * ((-s) ^ k / (k.factorial * (ascPochhammer ℝ k).eval (c + 1))) := fun k => by
    have h3 := mb_poch_pos (c := c + 1) (by linarith) k
    have h4 : (0:ℝ) < k.factorial := by positivity
    rw [mb_poch, Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
  have h5 : Summable fun k : ℕ => (k * (-s) ^ (k - 1) * (-1)) / (k.factorial * (ascPochhammer ℝ k).eval c) := by
    rw [← summable_nat_add_iff 1]
    exact ((mb_summable (c := c + 1) (by linarith) s).mul_left (-1 / c)).congr fun k => (h2 k).symm
  rw [h5.tsum_eq_zero_add, tsum_congr h2, tsum_mul_left]
  simp only [Analytic.Phi]
  simp
  ring

private theorem mb_rel {c : ℝ} (hc : 1 ≤ c) (s : ℝ) :
    Analytic.Phi (c + 1) s - Analytic.Phi c s = s * Analytic.Phi (c + 2) s / (c * (c + 1)) := by
  have s0 := mb_summable hc s
  have s1 := mb_summable (c := c + 1) (by linarith) s
  have s2 := mb_summable (c := c + 2) (by linarith) s
  have h1 : Analytic.Phi (c + 1) s - Analytic.Phi c s
      = ∑' k : ℕ, ((-s) ^ k / (k.factorial * (ascPochhammer ℝ k).eval (c + 1))
        - (-s) ^ k / (k.factorial * (ascPochhammer ℝ k).eval c)) := (s1.tsum_sub s0).symm
  rw [h1, (s1.sub s0).tsum_eq_zero_add]
  have h2 : ∀ k : ℕ, ((-s) ^ (k + 1) / ((k + 1).factorial * (ascPochhammer ℝ (k + 1)).eval (c + 1))
        - (-s) ^ (k + 1) / ((k + 1).factorial * (ascPochhammer ℝ (k + 1)).eval c))
      = s / (c * (c + 1)) * ((-s) ^ k / (k.factorial * (ascPochhammer ℝ k).eval (c + 2))) := fun k => by
    have h3 := mb_poch_pos (c := c + 1) (by linarith) k
    have h3' := mb_poch_pos (c := c + 2) (by linarith) k
    have h4 : (0:ℝ) < k.factorial := by positivity
    have h5 : (ascPochhammer ℝ k).eval (c + 1) * (c + 1 + k) = (c + 1) * (ascPochhammer ℝ k).eval (c + 2) := by
      rw [← ascPochhammer_succ_eval, mb_poch]; ring_nf
    have h6 : (ascPochhammer ℝ k).eval (c + 1) = (c + 1) * (ascPochhammer ℝ k).eval (c + 2) / (c + 1 + k) := by
      rw [← h5]; field_simp
    rw [mb_poch k c, mb_poch k (c + 1), Nat.factorial_succ, h6, show c + 1 + 1 = c + 2 by ring]
    push_cast
    field_simp
    ring
  rw [tsum_congr h2, tsum_mul_left]
  simp only [Analytic.Phi]
  simp
  ring

private theorem mb_cont {c : ℝ} (hc : 1 ≤ c) : Continuous (Analytic.Phi c) :=
  continuous_iff_continuousAt.2 fun s => (mb_deriv hc s).continuousAt

/-- `(s^c Φ_{c+1})' = c s^{c-1} Φ_c`: positivity goes from `c` to `c + 1`. -/
private theorem mb_step {c t : ℝ} (hc : 1 ≤ c) (h : ∀ s ∈ Ico 0 t, 0 < Analytic.Phi c s) :
    ∀ s ∈ Icc 0 t, 0 < Analytic.Phi (c + 1) s := by
  intro s hs
  have hc1 : 1 ≤ c + 1 := by linarith
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0, mb_zero hc1]; exact one_pos
  have hd : ∀ u ∈ Ioo 0 s, HasDerivAt (fun u => u ^ c * Analytic.Phi (c + 1) u) (c * u ^ (c - 1) * Analytic.Phi c u) u := by
    intro u hu
    refine ((Real.hasDerivAt_rpow_const (p := c) (Or.inl hu.1.ne')).mul (mb_deriv hc1 u)).congr_deriv ?_
    have h2 := mb_rel hc u
    have h3 : Analytic.Phi c u = Analytic.Phi (c + 1) u - u * Analytic.Phi (c + 2) u / (c * (c + 1)) := by linarith
    have := hu.1
    rw [h3, Real.rpow_sub_one hu.1.ne', show c + 1 + 1 = c + 2 by ring]
    field_simp
    ring
  have h1 : StrictMonoOn (fun u => u ^ c * Analytic.Phi (c + 1) u) (Icc 0 s) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 s)
      ((Real.continuous_rpow_const (by linarith)).mul (mb_cont hc1)).continuousOn (by
        rw [interior_Icc]; intro u hu
        rw [(hd u hu).deriv]
        have := h u ⟨hu.1.le, hu.2.trans_le hs.2⟩
        have := Real.rpow_pos_of_pos hu.1 (c - 1)
        positivity)
  have h2 := h1 (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0
  simp only [Real.zero_rpow (by linarith : c ≠ 0), zero_mul] at h2
  exact (mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos h0 c)).1 h2

private theorem mb_pos {t : ℝ} (ht : Analytic.IsT1 t) (k : ℕ) : ∀ s ∈ Icc 0 t, 0 < Analytic.Phi (k + 9 / 2) s := by
  induction k with
  | zero =>
    have := mb_step (c := 7 / 2) (t := t) (by norm_num) (fun s hs => ht.2.2 s hs.1 hs.2)
    norm_num at this ⊢
    exact this
  | succ k ih =>
    have := mb_step (c := k + 9 / 2) (t := t) (by have : (0:ℝ) ≤ k := by positivity
                                                  linarith) (fun s hs => ih s ⟨hs.1, hs.2.le⟩)
    push_cast
    rw [show (k:ℝ) + 1 + 9 / 2 = k + 9 / 2 + 1 by ring]
    exact this

/-- `Φ_{5/2}(t) < 0` at the first zero of `Φ_{7/2}`. -/
private theorem mb_neg {t : ℝ} (ht : Analytic.IsT1 t) : StrictAntiOn (Analytic.Phi (5 / 2)) (Icc 0 t) ∧
    Analytic.Phi (5 / 2) t < 0 := by
  have h1 : StrictAntiOn (Analytic.Phi (5 / 2)) (Icc 0 t) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 t) (mb_cont (by norm_num)).continuousOn (by
      rw [interior_Icc]; intro u hu
      rw [(mb_deriv (by norm_num) u).deriv, show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num]
      have := ht.2.2 u hu.1.le hu.2
      apply div_neg_of_neg_of_pos <;> linarith)
  refine ⟨h1, ?_⟩
  by_contra h2
  push Not at h2
  have h3 := mb_step (c := 5 / 2) (t := t) (by norm_num) (fun s hs => h2.trans_lt
    (h1 ⟨hs.1, hs.2.le⟩ (right_mem_Icc.2 ht.1.le) hs.2)) t (right_mem_Icc.2 ht.1.le)
  rw [show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num, ht.2.1] at h3
  exact lt_irrefl _ h3

/-- A positive lower bound, uniform in `n ≥ 1`. -/
private theorem mb_lower {t : ℝ} (ht : Analytic.IsT1 t) : ∃ c0 > 0, ∀ k : ℕ, c0 ≤ Analytic.Phi (k + 9 / 2) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.exp |t|)
  have h1 : ∀ k : ℕ, N ≤ k → 1 / 2 ≤ Analytic.Phi (k + 9 / 2) t := by
    intro k hk
    have hk' : (N:ℝ) ≤ k := by exact_mod_cast hk
    have h2 := (abs_le.1 (mb_sub_one (c := k + 9 / 2) (by have : (0:ℝ) ≤ k := by positivity
                                                          linarith) t)).1
    have h3 : (Real.exp |t| - 1) / (k + 9 / 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have h2 : ∀ N : ℕ, ∃ c > 0, ∀ k < N, c ≤ Analytic.Phi (k + 9 / 2) t := by
    intro N
    induction N with
    | zero => exact ⟨1, one_pos, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ N ih =>
      obtain ⟨c, hc, h⟩ := ih
      refine ⟨min c (Analytic.Phi (N + 9 / 2) t), lt_min hc (mb_pos ht N t (right_mem_Icc.2 ht.1.le)), fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | h'
      · exact (min_le_left _ _).trans (h k h')
      · rw [h']; exact min_le_right _ _
  obtain ⟨c, hc, h⟩ := h2 N
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), fun k => ?_⟩
  rcases lt_or_ge k N with h' | h'
  · exact (min_le_left _ _).trans (h k h')
  · exact (min_le_right _ _).trans (h1 k h')

/-! ### The profile and the two moments -/

private theorem mb_dcomp {c : ℝ} (hc : 1 ≤ c) (t x : ℝ) :
    HasDerivAt (fun x => Analytic.Phi c (t * x)) (-(t / c) * Analytic.Phi (c + 1) (t * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => t * x) t x := by simpa using (hasDerivAt_id x).const_mul t
  refine ((mb_deriv hc (t * x)).comp x h1).congr_deriv ?_
  ring

private theorem mb_lin (a b : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x in (0:ℝ)..1, (a * f x + b * g x) = a * (∫ x in (0:ℝ)..1, f x) + b * ∫ x in (0:ℝ)..1, g x := by
  have h1 : Continuous fun x => a * f x := continuous_const.mul hf
  have h2 : Continuous fun x => b * g x := continuous_const.mul hg
  rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem mb_ab {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (h : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ g x) :
    |∫ x in (0:ℝ)..1, f x| ≤ ∫ x in (0:ℝ)..1, g x :=
  (abs_integral_le_integral_abs zero_le_one).trans
    (integral_mono_on zero_le_one (cf.abs.intervalIntegrable _ _) (cg.intervalIntegrable _ _) h)

/-- Chebyshev's inequality with a weight, by integrating twice in one variable. -/
private theorem mb_cheb {w φ G : ℝ → ℝ} (cw : Continuous w) (cφ : Continuous φ) (cG : Continuous G)
    (hw : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ w x)
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ (φ x - φ y) * (G x - G y)) :
    (∫ x in (0:ℝ)..1, w x * G x) * (∫ x in (0:ℝ)..1, w x * φ x)
      ≤ (∫ x in (0:ℝ)..1, w x * φ x * G x) * ∫ x in (0:ℝ)..1, w x := by
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, w x := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, w x * G x := ⟨_, rfl⟩
  obtain ⟨J1, hJ1⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, w x * φ x := ⟨_, rfl⟩
  obtain ⟨I1, hI1⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, w x * φ x * G x := ⟨_, rfl⟩
  have h1 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ φ x * G x * J - φ x * I - G x * J1 + I1 := by
    intro x hx
    have e : ∫ y in (0:ℝ)..1, w y * ((φ x - φ y) * (G x - G y)) = φ x * G x * J - φ x * I - G x * J1 + I1 := by
      have : (fun y => w y * ((φ x - φ y) * (G x - G y))) = fun y => (φ x * G x) * w y
          + 1 * ((-φ x) * (w y * G y) + 1 * ((-G x) * (w y * φ y) + 1 * (w y * φ y * G y))) := by funext y; ring
      rw [this, mb_lin _ _ cw (by fun_prop), mb_lin _ _ (by fun_prop) (by fun_prop),
        mb_lin _ _ (by fun_prop) (by fun_prop), ← hJ, ← hI, ← hJ1, ← hI1]
      ring
    rw [← e]
    exact integral_nonneg zero_le_one fun y hy => mul_nonneg (hw y hy) (h x hx y hy)
  have h2 : 0 ≤ ∫ x in (0:ℝ)..1, w x * (φ x * G x * J - φ x * I - G x * J1 + I1) :=
    integral_nonneg zero_le_one fun y hy => mul_nonneg (hw y hy) (h1 y hy)
  have e : ∫ x in (0:ℝ)..1, w x * (φ x * G x * J - φ x * I - G x * J1 + I1) = 2 * (I1 * J - I * J1) := by
    have : (fun x => w x * (φ x * G x * J - φ x * I - G x * J1 + I1)) = fun x => J * (w x * φ x * G x)
        + 1 * ((-I) * (w x * φ x) + 1 * ((-J1) * (w x * G x) + I1 * w x)) := by funext y; ring
    rw [this, mb_lin _ _ (by fun_prop) (by fun_prop), mb_lin _ _ (by fun_prop) (by fun_prop),
      mb_lin _ _ (by fun_prop) (by fun_prop), ← hJ, ← hI, ← hJ1, ← hI1]
    ring
  rw [← hI, ← hJ1, ← hI1, ← hJ]
  linarith

private theorem mb_G {t : ℝ} (ht : Analytic.IsT1 t) : Continuous (Analytic.G t) ∧
    AntitoneOn (Analytic.G t) (Icc 0 1) ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ Analytic.G t x) ∧
    ∀ x ∈ Ico (0:ℝ) 1, 0 < Analytic.G t x := by
  obtain ⟨h1, h2⟩ := mb_neg ht
  have hm : ∀ x ∈ Icc (0:ℝ) 1, t * x ∈ Icc 0 t := fun x hx =>
    ⟨mul_nonneg ht.1.le hx.1, by nlinarith [ht.1, hx.2]⟩
  have hd : ∀ x y, Analytic.G t x - Analytic.G t y
      = (Analytic.Phi (5 / 2) (t * x) - Analytic.Phi (5 / 2) (t * y)) / (-Analytic.Phi (5 / 2) t) := fun x y => by
    have := h2.ne
    unfold Analytic.G
    field_simp
    ring
  have h1' : Analytic.G t 1 = 0 := by
    unfold Analytic.G; rw [mul_one, div_self h2.ne, sub_self]
  have hanti : AntitoneOn (Analytic.G t) (Icc 0 1) := by
    intro x hx y hy hxy
    have := h1.antitoneOn (hm x hx) (hm y hy) (mul_le_mul_of_nonneg_left hxy ht.1.le)
    have := div_nonneg (sub_nonneg.2 this) (by linarith : 0 ≤ -Analytic.Phi (5 / 2) t)
    rw [← hd] at this
    linarith
  refine ⟨?_, hanti, fun x hx => ?_, fun x hx => ?_⟩
  · unfold Analytic.G
    exact continuous_const.sub (((mb_cont (by norm_num)).comp (continuous_const.mul continuous_id)).div_const _)
  · rw [← h1']; exact hanti hx (by simp) hx.2
  · have := h1 (hm x ⟨hx.1, hx.2.le⟩) (hm 1 (by simp)) (mul_lt_mul_of_pos_left hx.2 ht.1)
    have := div_pos (sub_pos.2 this) (by linarith : 0 < -Analytic.Phi (5 / 2) t)
    rw [← hd, h1', sub_zero] at this
    exact this

private theorem mb_M {t ρs : ℝ} (ht : Analytic.IsT1 t) (hs : ρs ∈ Ioo (0:ℝ) 1)
    (hmax : ∀ ρ ∈ Icc (0:ℝ) 1, Analytic.M t ρ ≤ Analytic.M t ρs) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ Icc (0:ℝ) ρs, Analytic.M t ρs - K * (ρs - x) ^ 2 ≤ Analytic.M t x := by
  obtain ⟨q, hq⟩ : ∃ q, q = Analytic.Phi (5 / 2) t := ⟨_, rfl⟩
  have q0 : q ≠ 0 := by rw [hq]; exact (mb_neg ht).2.ne
  have c7 := (mb_cont (c := 7 / 2) (by norm_num)).comp (continuous_const.mul continuous_id : Continuous fun x : ℝ => t * x)
  have c9 := (mb_cont (c := 9 / 2) (by norm_num)).comp (continuous_const.mul continuous_id : Continuous fun x : ℝ => t * x)
  have cG := (mb_G ht).1
  have dG : ∀ x, HasDerivAt (Analytic.G t) (2 * t / 5 * Analytic.Phi (7 / 2) (t * x) / q) x := fun x => by
    have := ((mb_dcomp (c := 5 / 2) (by norm_num) t x).div_const q).const_sub 1
    rw [show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num] at this
    rw [hq] at this ⊢
    refine this.congr_deriv ?_
    ring
  have dG1 : ∀ x, HasDerivAt (fun x => 2 * t / 5 * Analytic.Phi (7 / 2) (t * x) / q)
      (-(4 * t ^ 2 / 35) * Analytic.Phi (9 / 2) (t * x) / q) x := fun x => by
    have := ((mb_dcomp (c := 7 / 2) (by norm_num) t x).const_mul (2 * t / 5)).div_const q
    rw [show (7 / 2 + 1 : ℝ) = 9 / 2 by norm_num] at this
    refine this.congr_deriv ?_
    ring
  have dM : ∀ x, HasDerivAt (Analytic.M t)
      (2 * x * Analytic.G t x + x ^ 2 * (2 * t / 5 * Analytic.Phi (7 / 2) (t * x) / q)) x := fun x => by
    have := (hasDerivAt_pow 2 x).mul (dG x)
    refine this.congr_deriv ?_
    push_cast; ring
  have dM1 : ∀ x, HasDerivAt (fun x => 2 * x * Analytic.G t x + x ^ 2 * (2 * t / 5 * Analytic.Phi (7 / 2) (t * x) / q))
      (2 * Analytic.G t x + 4 * x * (2 * t / 5 * Analytic.Phi (7 / 2) (t * x) / q)
        + x ^ 2 * (-(4 * t ^ 2 / 35) * Analytic.Phi (9 / 2) (t * x) / q)) x := fun x => by
    have := (((hasDerivAt_id x).const_mul 2).mul (dG x)).add ((hasDerivAt_pow 2 x).mul (dG1 x))
    refine this.congr_deriv ?_
    simp only [id]
    push_cast; ring
  have hz : 2 * ρs * Analytic.G t ρs + ρs ^ 2 * (2 * t / 5 * Analytic.Phi (7 / 2) (t * ρs) / q) = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hmax) (dM ρs)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) (f := fun x =>
      2 * Analytic.G t x + 4 * x * (2 * t / 5 * Analytic.Phi (7 / 2) (t * x) / q)
        + x ^ 2 * (-(4 * t ^ 2 / 35) * Analytic.Phi (9 / 2) (t * x) / q)) (by
      refine Continuous.continuousOn (((continuous_const.mul cG).add ((continuous_const.mul continuous_id).mul
        ((continuous_const.mul c7).div_const q))).add ((continuous_id.pow 2).mul ((continuous_const.mul c9).div_const q))))
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  refine ⟨K, K0, fun x hx => ?_⟩
  have hsub : ∀ z ∈ Icc x ρs, z ∈ Icc (0:ℝ) 1 := fun z hz => ⟨hx.1.trans hz.1, hz.2.trans hs.2.le⟩
  have h1 : ∀ z ∈ Icc x ρs, ‖2 * z * Analytic.G t z + z ^ 2 * (2 * t / 5 * Analytic.Phi (7 / 2) (t * z) / q)‖
      ≤ K * (ρs - x) := by
    intro z hz'
    have := (convex_Icc x ρs).norm_image_sub_le_of_norm_hasDerivWithin_le (fun y _ => (dM1 y).hasDerivWithinAt)
      (fun y hy => hK y (hsub y hy)) (right_mem_Icc.2 hx.2) hz'
    simp only [hz, sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ K0)
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [hz'.2])]
    linarith [hz'.1]
  have h2 := (convex_Icc x ρs).norm_image_sub_le_of_norm_hasDerivWithin_le (fun y _ => (dM y).hasDerivWithinAt)
    h1 (left_mem_Icc.2 hx.2) (right_mem_Icc.2 hx.2)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2] : 0 ≤ ρs - x)] at h2
  have := (abs_le.1 h2).2
  nlinarith

private theorem mb_Mpos {t ρs : ℝ} (ht : Analytic.IsT1 t)
    (hmax : ∀ ρ ∈ Icc (0:ℝ) 1, Analytic.M t ρ ≤ Analytic.M t ρs) : 0 < Analytic.M t ρs := by
  refine lt_of_lt_of_le ?_ (hmax (1 / 2) (by norm_num))
  have := (mb_G ht).2.2.2 (1 / 2) (by norm_num)
  unfold Analytic.M
  positivity

/-- The part of the weight that depends on the mode. -/
private theorem mb_m {t ρs : ℝ} (ht : Analytic.IsT1 t)
    (hmax : ∀ ρ ∈ Icc (0:ℝ) 1, Analytic.M t ρ ≤ Analytic.M t ρs) (n : ℕ) :
    Continuous (fun x => (Analytic.M t x / Analytic.M t ρs) ^ n) ∧
      ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ (Analytic.M t x / Analytic.M t ρs) ^ n ∧ (Analytic.M t x / Analytic.M t ρs) ^ n ≤ 1 := by
  have h0 := mb_Mpos ht hmax
  obtain ⟨cG, _, hG, _⟩ := mb_G ht
  refine ⟨?_, fun x hx => ?_⟩
  · unfold Analytic.M
    exact (((continuous_id.pow 2).mul cG).div_const _).pow n
  · have h1 : 0 ≤ Analytic.M t x := by unfold Analytic.M; exact mul_nonneg (sq_nonneg _) (hG x hx)
    exact ⟨by positivity, pow_le_one₀ (by positivity) ((div_le_one h0).2 (hmax x hx))⟩

private theorem mb_I {t ρs : ℝ} (ht : Analytic.IsT1 t) (hs : ρs ∈ Ioo (0:ℝ) 1)
    (hmax : ∀ ρ ∈ Icc (0:ℝ) 1, Analytic.M t ρ ≤ Analytic.M t ρs) :
    ∃ c > 0, ∀ n : ℕ, c / Real.sqrt (n + 1)
      ≤ ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n * Analytic.G t x := by
  have M0 := mb_Mpos ht hmax
  obtain ⟨cG, aG, nG, pG⟩ := mb_G ht
  obtain ⟨K, K0, hK⟩ := mb_M ht hs hmax
  have r3 : Continuous fun u : ℝ => u ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  obtain ⟨K', hK'⟩ : ∃ K', K' = K / Analytic.M t ρs := ⟨_, rfl⟩
  have K'0 : 0 ≤ K' := by rw [hK']; positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (ρs / 2) (1 / (1 + 2 * K')) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact lt_min (by linarith [hs.1]) (by positivity)
  have η1 : η ≤ ρs / 2 := by rw [hη]; exact min_le_left _ _
  have η2 : K' * η ^ 2 ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (1 + 2 * K') := by rw [hη]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have : η ≤ 1 := by linarith [hs.2]
    nlinarith [mul_nonneg K'0 η0.le, mul_le_mul_of_nonneg_left this (mul_nonneg K'0 η0.le)]
  have hρ : 0 < (ρs / 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith [hs.1]) _
  have hGs := pG ρs ⟨hs.1.le, hs.2⟩
  refine ⟨η * ((ρs / 2) ^ (3 / 2 : ℝ) * (1 / 2) * Analytic.G t ρs), by positivity, fun n => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt ((n:ℝ) + 1) := ⟨_, rfl⟩
  have hn : (0:ℝ) ≤ n := by positivity
  have r1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; linarith
  have r2 : r ^ 2 = n + 1 := by rw [hr]; exact Real.sq_sqrt (by positivity)
  rw [← hr]
  have h0 : 0 < η / r := by positivity
  have h1 : η / r ≤ η := div_le_self η0.le r1
  obtain ⟨cm, bm⟩ := mb_m ht hmax n
  have ci : Continuous fun x => x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n * Analytic.G t x := (r3.mul cm).mul cG
  have h2 : ∫ x in (ρs - η / r)..ρs, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n * Analytic.G t x
      ≤ ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n * Analytic.G t x := by
    refine integral_mono_interval (by linarith) (by linarith) hs.2.le ?_ (ci.intervalIntegrable _ _)
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2⟩
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx'.1 _) (bm x hx').1) (nG x hx')
  have h3 : ∫ _ in (ρs - η / r)..ρs, (ρs / 2) ^ (3 / 2 : ℝ) * (1 / 2) * Analytic.G t ρs
      ≤ ∫ x in (ρs - η / r)..ρs, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n * Analytic.G t x := by
    refine integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _) (ci.intervalIntegrable _ _) fun x hx => ?_
    have x0 : ρs / 2 ≤ x := by linarith [hx.1]
    have x0' : 0 < x := by linarith [hs.1]
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨x0'.le, hx.2.trans hs.2.le⟩
    have a1 : (ρs / 2) ^ (3 / 2 : ℝ) ≤ x ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by linarith [hs.1]) x0 (by norm_num)
    have a2 : Analytic.G t ρs ≤ Analytic.G t x := aG hx' ⟨hs.1.le, hs.2.le⟩ hx.2
    have a3 : 1 / 2 ≤ (Analytic.M t x / Analytic.M t ρs) ^ n := by
      have b1 : 1 - K' * (η / r) ^ 2 ≤ Analytic.M t x / Analytic.M t ρs := by
        rw [le_div_iff₀ M0, hK']
        have c1 := hK x ⟨x0'.le, hx.2⟩
        have c2 : (ρs - x) ^ 2 ≤ (η / r) ^ 2 := pow_le_pow_left₀ (by linarith [hx.2]) (by linarith [hx.1]) 2
        have c3 := mul_le_mul_of_nonneg_left c2 K0
        have c4 : (1 - K / Analytic.M t ρs * (η / r) ^ 2) * Analytic.M t ρs = Analytic.M t ρs - K * (η / r) ^ 2 := by
          field_simp
        rw [c4]; linarith
      have b2 : (n + 1) * (K' * (η / r) ^ 2) = K' * η ^ 2 := by
        rw [← r2]; field_simp
      have b3 : 0 ≤ K' * (η / r) ^ 2 := by positivity
      have b4 : 0 ≤ n * (K' * (η / r) ^ 2) := by positivity
      have b5 := one_add_mul_le_pow (a := -(K' * (η / r) ^ 2)) (by linarith) n
      refine le_trans ?_ (pow_le_pow_left₀ (by linarith) b1 n)
      rw [show 1 - K' * (η / r) ^ 2 = 1 + -(K' * (η / r) ^ 2) by ring]
      linarith
    exact mul_le_mul (mul_le_mul a1 a3 (by norm_num) (Real.rpow_nonneg x0'.le _)) a2 hGs.le
      (mul_nonneg (Real.rpow_nonneg x0'.le _) (bm x hx').1)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h3
  refine le_trans (le_of_eq ?_) (h3.trans h2)
  ring

/-- The determinant of the two moment equations, uniformly in the mode (step (iv)). -/
private theorem mb_D {t ρs : ℝ} (ht : Analytic.IsT1 t) (hs : ρs ∈ Ioo (0:ℝ) 1)
    (hmax : ∀ ρ ∈ Icc (0:ℝ) 1, Analytic.M t ρ ≤ Analytic.M t ρs) :
    ∃ c > 0, ∀ n : ℕ, c * ((∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n * Analytic.G t x)
        * ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n)
      ≤ (n + 2) * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n
          * Analytic.Phi (2 * n + 5 / 2) (t * x) * Analytic.G t x)
          * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n)
        - (n + 1) * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n * Analytic.G t x)
          * ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n
            * Analytic.Phi (2 * n + 5 / 2) (t * x) := by
  obtain ⟨cG, aG, nG, pG⟩ := mb_G ht
  obtain ⟨cI, cI0, hI⟩ := mb_I ht hs hmax
  obtain ⟨c0, c00, hc0⟩ := mb_lower ht
  have r3 : Continuous fun u : ℝ => u ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have r5 : Continuous fun u : ℝ => u ^ (5 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have q0 := (mb_neg ht).2
  have hm : ∀ x ∈ Icc (0:ℝ) 1, t * x ∈ Icc 0 t := fun x hx =>
    ⟨mul_nonneg ht.1.le hx.1, by nlinarith [ht.1, hx.2]⟩
  have cφ : ∀ c : ℝ, 1 ≤ c → Continuous fun x => Analytic.Phi c (t * x) := fun c hc =>
    (mb_cont hc).comp (continuous_const.mul continuous_id)
  -- `n = 0`: the mean of `φ` vanishes
  have z1 : ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * Analytic.Phi (5 / 2) (t * x) = 0 := by
    rw [tr_ftc (F := fun x => 2 / 5 * (x ^ (5 / 2 : ℝ) * Analytic.Phi (7 / 2) (t * x)))
      (F' := fun x => x ^ (3 / 2 : ℝ) * Analytic.Phi (5 / 2) (t * x)) zero_le_one
      ((continuous_const.mul (r5.mul (cφ _ (by norm_num)))).continuousOn) (fun x hx => by
        have h1 := ((Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ)) (Or.inl hx.1.ne')).mul
          (mb_dcomp (c := 7 / 2) (by norm_num) t x)).const_mul (2 / 5)
        refine h1.congr_deriv ?_
        have h2 := mb_rel (c := 5 / 2) (by norm_num) (t * x)
        rw [show (5 / 2 + 1 : ℝ) = 7 / 2 by norm_num, show (5 / 2 + 2 : ℝ) = 9 / 2 by norm_num] at h2
        have e1 : x ^ (5 / 2 : ℝ) = x ^ (3 / 2 : ℝ) * x := by
          rw [← Real.rpow_add_one hx.1.ne']; norm_num
        have h3 : Analytic.Phi (5 / 2) (t * x) = Analytic.Phi (7 / 2) (t * x)
            - t * x * Analytic.Phi (9 / 2) (t * x) / (5 / 2 * (7 / 2)) := by linarith
        have hx0 := hx.1.ne'
        rw [Real.rpow_sub_one hx0, e1, show (7 / 2 + 1 : ℝ) = 9 / 2 by norm_num, h3]
        field_simp
        ring) ((r3.mul (cφ _ (by norm_num))).continuousOn)]
    simp [ht.2.1]
  have z2 : 0 < ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * Analytic.Phi (5 / 2) (t * x) * Analytic.G t x := by
    have h1 : 0 < ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * Analytic.Phi (5 / 2) (t * x) ^ 2 := by
      refine integral_pos one_pos ((r3.mul ((cφ _ (by norm_num)).pow 2)).continuousOn)
        (fun x hx => mul_nonneg (Real.rpow_nonneg hx.1.le _) (sq_nonneg _)) ⟨1, by simp, ?_⟩
      rw [Real.one_rpow, one_mul, mul_one]
      have := q0.ne
      positivity
    have h2 : (fun x => x ^ (3 / 2 : ℝ) * Analytic.Phi (5 / 2) (t * x) * Analytic.G t x)
        = fun x => 1 * (x ^ (3 / 2 : ℝ) * Analytic.Phi (5 / 2) (t * x))
          + (-1 / Analytic.Phi (5 / 2) t) * (x ^ (3 / 2 : ℝ) * Analytic.Phi (5 / 2) (t * x) ^ 2) := by
      funext x
      unfold Analytic.G
      ring
    have k1 : Continuous fun x => x ^ (3 / 2 : ℝ) * Analytic.Phi (5 / 2) (t * x) := r3.mul (cφ _ (by norm_num))
    have k2 : Continuous fun x => x ^ (3 / 2 : ℝ) * Analytic.Phi (5 / 2) (t * x) ^ 2 := r3.mul ((cφ _ (by norm_num)).pow 2)
    rw [h2, mb_lin _ _ k1 k2, z1, mul_zero, zero_add]
    exact mul_pos (div_pos_of_neg_of_neg (by norm_num) q0) h1
  have pI : ∀ n : ℕ, 0 < ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n * Analytic.G t x :=
    fun n => lt_of_lt_of_le (by positivity) (hI n)
  have nJ : ∀ n : ℕ, 0 ≤ ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n := fun n =>
    integral_nonneg zero_le_one fun x hx => mul_nonneg (Real.rpow_nonneg hx.1 _) ((mb_m ht hmax n).2 x hx).1
  have pI0 := pI 0
  simp only [pow_zero, mul_one] at pI0
  refine ⟨min c0 (2 * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * Analytic.Phi (5 / 2) (t * x) * Analytic.G t x)
    / ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * Analytic.G t x), lt_min c00 (by positivity), fun n => ?_⟩
  rcases n with _ | m
  · have h1 := nJ 0
    simp only [pow_zero, mul_one] at h1
    simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add, z1, sub_zero]
    have h2 := mul_le_mul_of_nonneg_right (min_le_right c0 (2 * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ)
      * Analytic.Phi (5 / 2) (t * x) * Analytic.G t x) / ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * Analytic.G t x))
      (mul_nonneg pI0.le h1)
    refine h2.trans (le_of_eq ?_)
    field_simp
  · obtain ⟨cm, bm⟩ := mb_m ht hmax (m + 1)
    have hb : (2 * ((m + 1 : ℕ) : ℝ) + 5 / 2) = ((2 * m : ℕ) : ℝ) + 9 / 2 := by push_cast; ring
    rw [hb]
    have hb1 : (1:ℝ) ≤ ((2 * m : ℕ) : ℝ) + 9 / 2 := by
      have : (0:ℝ) ≤ ((2 * m : ℕ) : ℝ) := by positivity
      linarith
    have aφ : AntitoneOn (fun x => Analytic.Phi (((2 * m : ℕ) : ℝ) + 9 / 2) (t * x)) (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (cφ _ hb1).continuousOn
        (fun x _ => (mb_dcomp hb1 t x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(mb_dcomp hb1 t x).deriv]
      have h1 := mb_pos ht (2 * m + 1) (t * x) (hm x ⟨hx.1.le, hx.2.le⟩)
      rw [show (((2 * m + 1 : ℕ) : ℝ) + 9 / 2) = ((2 * m : ℕ) : ℝ) + 9 / 2 + 1 by push_cast; ring] at h1
      have := ht.1
      have : 0 ≤ t / (((2 * m : ℕ) : ℝ) + 9 / 2) * Analytic.Phi (((2 * m : ℕ) : ℝ) + 9 / 2 + 1) (t * x) := by positivity
      linarith
    have lφ : ∀ x ∈ Icc (0:ℝ) 1, c0 ≤ Analytic.Phi (((2 * m : ℕ) : ℝ) + 9 / 2) (t * x) := fun x hx => by
      have := aφ hx (right_mem_Icc.2 zero_le_one) hx.2
      simp only [mul_one] at this
      exact (hc0 _).trans this
    have h1 := mb_cheb (w := fun x => x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ (m + 1)) (r3.mul cm)
      (cφ _ hb1) cG (fun x hx => mul_nonneg (Real.rpow_nonneg hx.1 _) (bm x hx).1) (fun x hx y hy => by
        rcases le_total x y with h | h
        · exact mul_nonneg (sub_nonneg.2 (aφ hx hy h)) (sub_nonneg.2 (aG hx hy h))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (aφ hy hx h)) (sub_nonpos.2 (aG hy hx h)))
    have h2 : c0 * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ (m + 1) * Analytic.G t x)
        ≤ ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ (m + 1)
          * Analytic.Phi (((2 * m : ℕ) : ℝ) + 9 / 2) (t * x) * Analytic.G t x := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_mono_on zero_le_one ((continuous_const.mul ((r3.mul cm).mul cG)).intervalIntegrable _ _)
        ((((r3.mul cm).mul (cφ _ hb1)).mul cG).intervalIntegrable _ _) fun x hx => ?_
      have := mul_le_mul_of_nonneg_left (lφ x hx) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1 (3 / 2)) (bm x hx).1) (nG x hx))
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (nJ (m + 1))
    have h4 := mul_le_mul_of_nonneg_right (min_le_left c0 (2 * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ)
      * Analytic.Phi (5 / 2) (t * x) * Analytic.G t x) / ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * Analytic.G t x))
      (mul_nonneg (pI (m + 1)).le (nJ (m + 1)))
    have h5 : (0:ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have h6 := mul_le_mul_of_nonneg_left h1 h5
    linarith

/-- Step (i): the equation of `V` against `x^{3/2} φ`. The terms with `χ` cancel by the equation of `φ`. -/
private theorem mb_id1 {n : ℕ} {t L : ℝ} (hL : L ^ 2 = 4 * t) {φ φ1 φ2 χ V e s : ℝ → ℝ}
    (h0 : ∀ x, HasDerivAt φ (φ1 x) x) (h1 : ∀ x, HasDerivAt φ1 (φ2 x) x)
    (ho : ∀ x, x * φ2 x + (2 * n + 5 / 2) * φ1 x + t * φ x = 0)
    (cχ : ContinuousOn χ (Icc 0 1)) (cV : ContinuousOn V (Icc 0 1)) (ce : Continuous e) (cs : Continuous s)
    (hχ : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt χ ((V x + e x + 2 * n * χ x) / x) x)
    (hV : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt V ((s x - L ^ 2 * χ x - 6 / x * V x) / 4) x) :
    ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (φ x * s x - 4 * φ1 x * e x) = 4 * φ 1 * V 1 - 4 * φ1 1 * χ 1 := by
  have r3 : Continuous fun u : ℝ => u ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have r5 : Continuous fun u : ℝ => u ^ (5 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have c0 : Continuous φ := continuous_iff_continuousAt.2 fun x => (h0 x).continuousAt
  have c1 : Continuous φ1 := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  rw [tr_ftc (F := fun x => 4 * (x ^ (3 / 2 : ℝ) * (φ x * V x)) - 4 * (x ^ (5 / 2 : ℝ) * (φ1 x * χ x)))
    (F' := fun x => x ^ (3 / 2 : ℝ) * (φ x * s x - 4 * φ1 x * e x)) zero_le_one
    ((continuousOn_const.mul (r3.continuousOn.mul (c0.continuousOn.mul cV))).sub
      (continuousOn_const.mul (r5.continuousOn.mul (c1.continuousOn.mul cχ)))) (fun x hx => by
      have a1 := ((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx.1.ne')).mul ((h0 x).mul (hV x hx))).const_mul 4
      have a2 := ((Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ)) (Or.inl hx.1.ne')).mul ((h1 x).mul (hχ x hx))).const_mul 4
      refine (a1.sub a2).congr_deriv ?_
      have hx0 := hx.1.ne'
      have e1 : x ^ (5 / 2 : ℝ) = x ^ (3 / 2 : ℝ) * x := by
        rw [← Real.rpow_add_one hx0]; norm_num
      have e2 : φ2 x = -((2 * n + 5 / 2) * φ1 x + t * φ x) / x := by
        rw [eq_div_iff hx0]; linarith [ho x]
      simp only [Pi.mul_apply]
      rw [Real.rpow_sub_one hx0, Real.rpow_sub_one hx0, e1, e2, hL]
      field_simp
      ring) ((r3.mul ((c0.mul cs).sub ((continuous_const.mul c1).mul ce))).continuousOn)]
  simp
  ring

/-- Step (ii): the equations of `V` and `W` against `x^{3/2}`. -/
private theorem mb_id2 {L : ℝ} {χ V W s s2 : ℝ → ℝ} (cV : ContinuousOn V (Icc 0 1)) (cW : ContinuousOn W (Icc 0 1))
    (cs : Continuous s) (cs2 : Continuous s2)
    (hV : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt V ((s x - L ^ 2 * χ x - 6 / x * V x) / 4) x)
    (hW : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt W ((12 * L * χ x + s2 x - 6 / x * W x) / 4) x) :
    ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (s x + L / 12 * s2 x) = 4 * V 1 + L / 3 * W 1 := by
  have r3 : Continuous fun u : ℝ => u ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  rw [tr_ftc (F := fun x => x ^ (3 / 2 : ℝ) * (4 * V x + L / 3 * W x))
    (F' := fun x => x ^ (3 / 2 : ℝ) * (s x + L / 12 * s2 x)) zero_le_one
    (r3.continuousOn.mul ((continuousOn_const.mul cV).add (continuousOn_const.mul cW))) (fun x hx => by
      have a1 := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx.1.ne')).mul
        (((hV x hx).const_mul 4).add ((hW x hx).const_mul (L / 3)))
      refine a1.congr_deriv ?_
      have hx0 := hx.1.ne'
      simp only [Pi.add_apply]
      rw [Real.rpow_sub_one hx0]
      field_simp
      ring) ((r3.mul (cs.add (continuous_const.mul cs2))).continuousOn)]
  simp

private theorem mb_mul {x y X Y : ℝ} (h : |x| ≤ X) (h' : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

/-- Step (iii) and the bounds of one mode, for abstract functions. `m` is the power of the weight, `a = n + 2`, `b = n + 1`. -/
private theorem mb_core {m φ φ1 G g1 g2 e : ℝ → ℝ} {a b β E L P T Be V1 X1 W1 : ℝ} (cm : Continuous m) (cφ : Continuous φ)
    (cφ1 : Continuous φ1) (cG : Continuous G) (cg1 : Continuous g1) (cg2 : Continuous g2) (ce : Continuous e)
    (hm : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ m x) (hG : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ G x) (L0 : 0 ≤ L) (b0 : 0 ≤ b)
    (hφ : ∀ x ∈ Icc (0:ℝ) 1, |φ x| ≤ P) (hφ1 : ∀ x ∈ Icc (0:ℝ) 1, |φ1 x| ≤ T)
    (hφ2 : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |φ x - φ y| ≤ T) (hBe : ∀ x ∈ Icc (0:ℝ) 1, |e x| ≤ Be)
    (H1 : ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (φ x * (β * m x - a * (5 / 2) * E * G x * m x + g1 x) - 4 * φ1 x * e x)
      = 4 * φ 1 * V1 - 4 * φ1 1 * X1)
    (H2 : ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (β * m x - b * (5 / 2) * E * G x * m x + g1 x + L / 12 * g2 x)
      = 4 * V1 + L / 3 * W1) :
    5 / 2 * |E| * (a * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x * φ x * G x) * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x)
        - b * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x * G x) * ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x * φ x)
      ≤ (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x) * (T * (4 * |V1| + 4 * |X1| + (∫ x in (0:ℝ)..1, |g1 x|) + 4 * Be)
        + P * (L / 3) * (|W1| + ∫ x in (0:ℝ)..1, |g2 x|)) ∧
    |β| * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x) ≤ 4 * |V1| + L / 3 * |W1|
      + b * (5 / 2) * |E| * (∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x * G x) + (∫ x in (0:ℝ)..1, |g1 x|)
      + L / 12 * ∫ x in (0:ℝ)..1, |g2 x| := by
  have r3 : Continuous fun u : ℝ => u ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have r0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ x ^ (3 / 2 : ℝ) := fun x hx => Real.rpow_nonneg hx.1 _
  have r1 : ∀ x ∈ Icc (0:ℝ) 1, |x ^ (3 / 2 : ℝ)| ≤ 1 := fun x hx => by
    rw [abs_of_nonneg (r0 x hx)]; exact Real.rpow_le_one hx.1 hx.2 (by norm_num)
  have one : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x * G x := ⟨_, rfl⟩
  obtain ⟨J1, hJ1⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x * φ x := ⟨_, rfl⟩
  obtain ⟨I1, hI1⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * m x * φ x * G x := ⟨_, rfl⟩
  obtain ⟨S1, hS1⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * g1 x := ⟨_, rfl⟩
  obtain ⟨S1φ, hS1φ⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * φ x * g1 x := ⟨_, rfl⟩
  obtain ⟨Se, hSe⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (φ1 x * e x) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * g2 x := ⟨_, rfl⟩
  obtain ⟨N1, hN1⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, |g1 x| := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ J : ℝ, J = ∫ x in (0:ℝ)..1, |g2 x| := ⟨_, rfl⟩
  have E1 : β * J1 - a * (5 / 2) * E * I1 + S1φ - 4 * Se = 4 * φ 1 * V1 - 4 * φ1 1 * X1 := by
    rw [← H1]
    have : (fun x => x ^ (3 / 2 : ℝ) * (φ x * (β * m x - a * (5 / 2) * E * G x * m x + g1 x) - 4 * φ1 x * e x))
        = fun x => β * (x ^ (3 / 2 : ℝ) * m x * φ x) + 1 * ((-(a * (5 / 2) * E)) * (x ^ (3 / 2 : ℝ) * m x * φ x * G x)
          + 1 * (1 * (x ^ (3 / 2 : ℝ) * φ x * g1 x) + (-4) * (x ^ (3 / 2 : ℝ) * (φ1 x * e x)))) := by funext x; ring
    rw [this, mb_lin _ _ (by fun_prop) (by fun_prop), mb_lin _ _ (by fun_prop) (by fun_prop),
      mb_lin _ _ (by fun_prop) (by fun_prop), ← hJ1, ← hI1, ← hS1φ, ← hSe]
    ring
  have E2 : β * J - b * (5 / 2) * E * I + S1 + L / 12 * S2 = 4 * V1 + L / 3 * W1 := by
    rw [← H2]
    have : (fun x => x ^ (3 / 2 : ℝ) * (β * m x - b * (5 / 2) * E * G x * m x + g1 x + L / 12 * g2 x))
        = fun x => β * (x ^ (3 / 2 : ℝ) * m x) + 1 * ((-(b * (5 / 2) * E)) * (x ^ (3 / 2 : ℝ) * m x * G x)
          + 1 * (1 * (x ^ (3 / 2 : ℝ) * g1 x) + (L / 12) * (x ^ (3 / 2 : ℝ) * g2 x))) := by funext x; ring
    rw [this, mb_lin _ _ (by fun_prop) (by fun_prop), mb_lin _ _ (by fun_prop) (by fun_prop),
      mb_lin _ _ (by fun_prop) (by fun_prop), ← hJ, ← hI, ← hS1, ← hS2]
    ring
  have J0 : 0 ≤ J := by
    rw [hJ]; exact integral_nonneg zero_le_one fun x hx => mul_nonneg (r0 x hx) (hm x hx)
  have I0 : 0 ≤ I := by
    rw [hI]; exact integral_nonneg zero_le_one fun x hx => mul_nonneg (mul_nonneg (r0 x hx) (hm x hx)) (hG x hx)
  have B5 : ∀ x ∈ Icc (0:ℝ) 1, |J * φ x - J1| ≤ J * T := by
    intro x hx
    have h1 : J * φ x - J1 = ∫ y in (0:ℝ)..1, y ^ (3 / 2 : ℝ) * m y * (φ x - φ y) := by
      have : (fun y => y ^ (3 / 2 : ℝ) * m y * (φ x - φ y)) = fun y => φ x * (y ^ (3 / 2 : ℝ) * m y)
          + (-1) * (y ^ (3 / 2 : ℝ) * m y * φ y) := by funext y; ring
      rw [this, mb_lin _ _ (by fun_prop) (by fun_prop), ← hJ, ← hJ1]; ring
    rw [h1, hJ, ← intervalIntegral.integral_mul_const]
    refine mb_ab (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (r0 y hy) (hm y hy))]
    exact mul_le_mul_of_nonneg_left (hφ2 x hx y hy) (mul_nonneg (r0 y hy) (hm y hy))
  have B4 : |J1| ≤ J * P := by
    rw [hJ1, hJ, ← intervalIntegral.integral_mul_const]
    refine mb_ab (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (r0 y hy) (hm y hy))]
    exact mul_le_mul_of_nonneg_left (hφ y hy) (mul_nonneg (r0 y hy) (hm y hy))
  have B1 : |J * S1φ - J1 * S1| ≤ J * T * N1 := by
    have h1 : J * S1φ - J1 * S1 = ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * ((J * φ x - J1) * g1 x) := by
      have : (fun x => x ^ (3 / 2 : ℝ) * ((J * φ x - J1) * g1 x)) = fun x => J * (x ^ (3 / 2 : ℝ) * φ x * g1 x)
          + (-J1) * (x ^ (3 / 2 : ℝ) * g1 x) := by funext y; ring
      rw [this, mb_lin _ _ (by fun_prop) (by fun_prop), ← hS1φ, ← hS1]; ring
    rw [h1, hN1, ← intervalIntegral.integral_const_mul]
    refine mb_ab (by fun_prop) (by fun_prop) fun y hy => ?_
    have := mb_mul (r1 y hy) (mb_mul (B5 y hy) (le_refl |g1 y|))
    linarith
  have B2 : |Se| ≤ T * Be := by
    have := mb_ab (f := fun x => x ^ (3 / 2 : ℝ) * (φ1 x * e x)) (g := fun _ => T * Be) (by fun_prop) (by fun_prop)
      fun y hy => by linarith [mb_mul (r1 y hy) (mb_mul (hφ1 y hy) (hBe y hy))]
    rw [← hSe] at this
    simpa using this
  have B3 : |S2| ≤ N2 := by
    rw [hS2, hN2]
    exact mb_ab (by fun_prop) (by fun_prop) fun y hy => by linarith [mb_mul (r1 y hy) (le_refl |g2 y|)]
  have B3' : |S1| ≤ N1 := by
    rw [hS1, hN1]
    exact mb_ab (by fun_prop) (by fun_prop) fun y hy => by linarith [mb_mul (r1 y hy) (le_refl |g1 y|)]
  have JJ : |J| ≤ J := (abs_of_nonneg J0).le
  have LL : |L| ≤ L := (abs_of_nonneg L0).le
  rw [← hJ, ← hI, ← hJ1, ← hI1, ← hN1, ← hN2]
  constructor
  · have t1 := abs_le.1 (mb_mul (le_refl |V1|) (B5 1 one))
    have t2 := abs_le.1 (mb_mul JJ (mb_mul (hφ1 1 one) (le_refl |X1|)))
    have t3 := abs_le.1 (mb_mul LL (mb_mul B4 (le_refl |W1|)))
    have t4 := abs_le.1 B1
    have t5 := abs_le.1 (mb_mul JJ B2)
    have t6 := abs_le.1 (mb_mul LL (mb_mul B4 B3))
    have t7 : 0 ≤ L * (J * P * N2) := (abs_nonneg _).trans (mb_mul LL (mb_mul B4 B3))
    have key : 5 / 2 * (E * (a * I1 * J - b * I * J1)) = -(4 * (V1 * (J * φ 1 - J1)) - 4 * (J * (φ1 1 * X1))
        - 1 / 3 * (L * (J1 * W1))) + (J * S1φ - J1 * S1) - 4 * (J * Se) - 1 / 12 * (L * (J1 * S2)) := by
      linear_combination (-J) * E1 + J1 * E2
    have h1 : |5 / 2 * (E * (a * I1 * J - b * I * J1))| ≤ J * (T * (4 * |V1| + 4 * |X1| + N1 + 4 * Be)
        + P * (L / 3) * (|W1| + N2)) := by
      rw [key, abs_le]
      constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7]
    refine le_trans ?_ h1
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5 / 2), mul_assoc]
    have := mul_le_mul_of_nonneg_left (le_abs_self (a * I1 * J - b * I * J1)) (abs_nonneg E)
    linarith
  · have key : β * J = 4 * V1 + L / 3 * W1 + b * (5 / 2) * (E * I) - S1 - 1 / 12 * (L * S2) := by linarith
    have t1 := mb_mul LL (le_refl |W1|)
    have t2 := mb_mul LL B3
    have t3 : |b * (E * I)| ≤ b * (|E| * I) := mb_mul (abs_of_nonneg b0).le (mb_mul le_rfl (abs_of_nonneg I0).le)
    rw [show |β| * J = |β * J| by rw [abs_mul, abs_of_nonneg J0], key, abs_le]
    have s1 := abs_le.1 t1
    have s2 := abs_le.1 t2
    have s3 := abs_le.1 t3
    have s4 := abs_le.1 B3'
    have s5 := neg_abs_le V1
    have s6 := le_abs_self V1
    constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2]

private theorem mb_alg {N r c1 c2 G0 T P L e b I J D X Y A B : ℝ} (r0 : 0 < r) (N1 : 1 ≤ N) (hc1 : 0 < c1)
    (hc2 : 0 < c2) (hG0 : 0 < G0) (T0 : 0 ≤ T) (P0 : 0 ≤ P) (L0 : 0 ≤ L) (e0 : 0 ≤ e) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (hI : c1 / r ≤ I) (hIJ : I ≤ G0 * J) (hD : c2 * (I * J) ≤ D) (hA : 5 / 2 * e * D ≤ J * (T / N * A + P * (L / 3) * Y))
    (hAX : A ≤ 4 * X) (hB : b * J ≤ B + N * (5 / 2) * e * I) (hBX : B ≤ 4 * X + L / 3 * Y) :
    N * e + b ≤ ((1 + 5 / 2 * G0) * ((4 * T + P * (L / 3)) / (5 / 2 * c1 * c2)) + G0 / c1 * (4 + L / 3))
      * (r * X + N * r * Y) := by
  have N0 : 0 < N := by linarith
  have I0 : 0 < I := lt_of_lt_of_le (by positivity) hI
  have J0 : 0 < J := (mul_pos_iff_of_pos_left hG0).1 (I0.trans_le hIJ)
  have hI' : c1 ≤ I * r := by rwa [div_le_iff₀ r0] at hI
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = r * X + N * r * Y := ⟨_, rfl⟩
  have hX : r * X ≤ Z := by rw [hZ]; have : 0 ≤ N * r * Y := by positivity
                            linarith
  have hY : N * r * Y ≤ Z := by rw [hZ]; have : 0 ≤ r * X := by positivity
                                linarith
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have a1 : 5 / 2 * e * (c2 * I) ≤ T / N * (4 * X) + P * (L / 3) * Y := by
    have h1 : J * (5 / 2 * e * (c2 * I)) ≤ J * (T / N * (4 * X) + P * (L / 3) * Y) := by
      have h2 : 5 / 2 * e * (c2 * (I * J)) ≤ 5 / 2 * e * D := mul_le_mul_of_nonneg_left hD (by positivity)
      have h3 : T / N * A ≤ T / N * (4 * X) := mul_le_mul_of_nonneg_left hAX (by positivity)
      have h4 := mul_le_mul_of_nonneg_left (add_le_add_right h3 (P * (L / 3) * Y)) J0.le
      linarith
    exact le_of_mul_le_mul_left h1 J0
  have a2 : (5 / 2 * c1 * c2) * (N * e) ≤ (4 * T + P * (L / 3)) * Z := by
    have h1 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ N * r)
    have h2 : (T / N * (4 * X) + P * (L / 3) * Y) * (N * r) = 4 * T * (r * X) + P * (L / 3) * (N * r * Y) := by
      field_simp
    have h3 : 5 / 2 * e * c2 * N * c1 ≤ 5 / 2 * e * c2 * N * (I * r) := mul_le_mul_of_nonneg_left hI' (by positivity)
    have h4 : 4 * T * (r * X) ≤ 4 * T * Z := mul_le_mul_of_nonneg_left hX (by positivity)
    have h5 : P * (L / 3) * (N * r * Y) ≤ P * (L / 3) * Z := mul_le_mul_of_nonneg_left hY (by positivity)
    linarith
  have a3 : N * e ≤ (4 * T + P * (L / 3)) / (5 / 2 * c1 * c2) * Z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have a4 : b ≤ G0 / c1 * (4 + L / 3) * Z + 5 / 2 * G0 * (N * e) := by
    have hJ : 1 ≤ G0 / c1 * r * J := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc1]
      nlinarith [mul_le_mul_of_nonneg_right hIJ r0.le]
    have h0 : 0 ≤ 4 * X + L / 3 * Y := by positivity
    have h1 := mul_le_mul_of_nonneg_left hJ h0
    have h2 : N * (5 / 2) * e * I ≤ N * (5 / 2) * e * (G0 * J) := mul_le_mul_of_nonneg_left hIJ (by positivity)
    have h3 : J * b ≤ J * (G0 / c1 * (r * (4 * X + L / 3 * Y)) + 5 / 2 * G0 * (N * e)) := by linarith
    have h4 := le_of_mul_le_mul_left h3 J0
    have h5 : r * Y ≤ N * r * Y := by nlinarith [mul_nonneg r0.le Y0]
    have h6 : r * (4 * X + L / 3 * Y) ≤ (4 + L / 3) * Z := by
      nlinarith [mul_le_mul_of_nonneg_left (h5.trans hY) (by positivity : 0 ≤ L / 3)]
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ G0 / c1)
    linarith
  rw [← hZ]
  have a5 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 1 + 5 / 2 * G0)
  linarith

/-- The bound for the constant `A = 5/(2λ)`, that is `j = 1`. -/
theorem mode_block_e0 {A t ρs : ℝ} (hA : Analytic.lam t * A = 5 / 2) (ht : Analytic.IsT1 t) (hs : ρs ∈ Ioo (0:ℝ) 1)
    (hmax : ∀ ρ ∈ Icc (0:ℝ) 1, Analytic.M t ρ ≤ Analytic.M t ρs) :
    ∃ C > 0, ∀ (n : ℕ) (E β : ℝ) (χ V W e g1 g2 : ℝ → ℝ) (Be : ℝ),
      ContinuousOn χ (Icc 0 1) → ContinuousOn V (Icc 0 1) → ContinuousOn W (Icc 0 1) → ContinuousOn e (Icc 0 1) →
      ContinuousOn g1 (Icc 0 1) → ContinuousOn g2 (Icc 0 1) → (∀ x ∈ Icc (0:ℝ) 1, |e x| ≤ Be) →
      (∀ ρ ∈ Ioo (0:ℝ) 1, HasDerivAt χ ((V ρ + e ρ + 2 * n * χ ρ) / ρ) ρ) →
      (∀ ρ ∈ Ioo (0:ℝ) 1, HasDerivAt V ((β * (Analytic.M t ρ / Analytic.M t ρs) ^ n
        - (n + 2) * Analytic.lam t * A * E * Analytic.G t ρ * (Analytic.M t ρ / Analytic.M t ρs) ^ n + g1 ρ
        - Analytic.lam t ^ 2 * χ ρ - 6 / ρ * V ρ) / 4) ρ) →
      (∀ ρ ∈ Ioo (0:ℝ) 1, HasDerivAt W ((12 * Analytic.lam t * χ ρ
        + 12 * A * E * Analytic.G t ρ * (Analytic.M t ρ / Analytic.M t ρs) ^ n + g2 ρ - 6 / ρ * W ρ) / 4) ρ) →
      (n + 1) * |E| + |β| ≤ C * (Real.sqrt (n + 1) * (|V 1| + |χ 1| + (∫ ρ in (0:ℝ)..1, |g1 ρ|) + Be)
        + (n + 1) * Real.sqrt (n + 1) * (|W 1| + ∫ ρ in (0:ℝ)..1, |g2 ρ|)) := by 
  obtain ⟨cG, aG, nG, pG⟩ := mb_G ht
  obtain ⟨c1, c10, hI⟩ := mb_I ht hs hmax
  obtain ⟨c2, c20, hD⟩ := mb_D ht hs hmax
  have t0 : 0 < t := ht.1
  have L0 : 0 < Analytic.lam t := by unfold Analytic.lam; have := Real.sqrt_pos.2 t0; positivity
  have hL : Analytic.lam t ^ 2 = 4 * t := by unfold Analytic.lam; rw [mul_pow, Real.sq_sqrt t0.le]; norm_num
  have G0 : 0 < Analytic.G t 0 := pG 0 (by simp)
  refine ⟨(1 + 5 / 2 * Analytic.G t 0) * ((4 * (t * Real.exp t) + Real.exp t * (Analytic.lam t / 3)) / (5 / 2 * c1 * c2))
    + Analytic.G t 0 / c1 * (4 + Analytic.lam t / 3), by positivity, ?_⟩
  intro n E β χ V W e g1 g2 Be cχ cV cW ce cg1 cg2 hBe hχ hV hW
  obtain ⟨e', ce', he'⟩ := tr_ext ce
  obtain ⟨g1', cg1', hg1'⟩ := tr_ext cg1
  obtain ⟨g2', cg2', hg2'⟩ := tr_ext cg2
  have intc : ∀ g g' : ℝ → ℝ, (∀ x ∈ Icc (0:ℝ) 1, g' x = g x) → ∫ x in (0:ℝ)..1, |g x| = ∫ x in (0:ℝ)..1, |g' x| :=
    fun g g' h => integral_congr fun x hx => by rw [uIcc_of_le zero_le_one] at hx; simp only [h x hx]
  have oo : ∀ x ∈ Ioo (0:ℝ) 1, x ∈ Icc (0:ℝ) 1 := fun x hx => ⟨hx.1.le, hx.2.le⟩
  rw [intc g1 g1' hg1', intc g2 g2' hg2']
  have n0 : (0:ℝ) ≤ n := by positivity
  obtain ⟨cm, bm⟩ := mb_m ht hmax n
  have hb : (1:ℝ) ≤ 2 * n + 5 / 2 := by linarith
  have hb1 : (1:ℝ) ≤ 2 * n + 5 / 2 + 1 := by linarith
  have cP : ∀ c : ℝ, 1 ≤ c → Continuous fun x => Analytic.Phi c (t * x) := fun c hc =>
    (mb_cont hc).comp (continuous_const.mul continuous_id)
  have bP : ∀ c : ℝ, 1 ≤ c → ∀ x ∈ Icc (0:ℝ) 1, |Analytic.Phi c (t * x)| ≤ Real.exp t := fun c hc x hx => by
    refine (mb_abs hc _).trans (Real.exp_le_exp.2 ?_)
    rw [abs_of_nonneg (mul_nonneg t0.le hx.1)]
    nlinarith [hx.2]
  have b1 : ∀ x ∈ Icc (0:ℝ) 1, |-(t / (2 * n + 5 / 2)) * Analytic.Phi (2 * n + 5 / 2 + 1) (t * x)|
      ≤ t * Real.exp t / (n + 1) := fun x hx => by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ t / (2 * n + 5 / 2))]
    refine (mul_le_mul_of_nonneg_left (bP _ hb1 x hx) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have b2 : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |Analytic.Phi (2 * n + 5 / 2) (t * x) - Analytic.Phi (2 * n + 5 / 2) (t * y)| ≤ t * Real.exp t / (n + 1) := by
    intro x hx y hy
    have h1 := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (mb_dcomp hb t z).hasDerivWithinAt) b1 hy hx
    refine h1.trans (mul_le_of_le_one_right (by positivity) ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have cs : Continuous fun x => β * (Analytic.M t x / Analytic.M t ρs) ^ n
      - (n + 2) * (5 / 2) * E * Analytic.G t x * (Analytic.M t x / Analytic.M t ρs) ^ n + g1' x :=
    ((continuous_const.mul cm).sub ((continuous_const.mul cG).mul cm)).add cg1'
  have cs2 : Continuous fun x => 12 * A * E * Analytic.G t x * (Analytic.M t x / Analytic.M t ρs) ^ n + g2' x :=
    ((continuous_const.mul cG).mul cm).add cg2'
  have hV' : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt V (((β * (Analytic.M t x / Analytic.M t ρs) ^ n
      - (n + 2) * (5 / 2) * E * Analytic.G t x * (Analytic.M t x / Analytic.M t ρs) ^ n + g1' x)
        - Analytic.lam t ^ 2 * χ x - 6 / x * V x) / 4) x := fun x hx => by
    refine (hV x hx).congr_deriv ?_
    rw [hg1' x (oo x hx), ← hA]; ring
  have H1 := mb_id1 (n := n) hL (φ := fun x => Analytic.Phi (2 * n + 5 / 2) (t * x))
    (fun x => mb_dcomp hb t x) (fun x => (mb_dcomp hb1 t x).const_mul _) (fun x => by
      have h1 := mb_rel hb (t * x)
      have h2 : Analytic.Phi (2 * n + 5 / 2) (t * x) = Analytic.Phi (2 * n + 5 / 2 + 1) (t * x)
        - t * x * Analytic.Phi (2 * n + 5 / 2 + 2) (t * x) / ((2 * n + 5 / 2) * (2 * n + 5 / 2 + 1)) := by linarith
      rw [h2, show (2 * (n:ℝ) + 5 / 2 + 1 + 1) = 2 * n + 5 / 2 + 2 by ring]
      have h3 : (2 * (n:ℝ) + 5 / 2) ≠ 0 := by positivity
      have h4 : (2 * (n:ℝ) + 5 / 2 + 1) ≠ 0 := by positivity
      field_simp
      ring) cχ cV ce' cs (fun x hx => by rw [he' x (oo x hx)]; exact hχ x hx) hV'
  have H2 := mb_id2 (L := Analytic.lam t) cV cW cs cs2 hV' (fun x hx => by
    refine (hW x hx).congr_deriv ?_
    rw [hg2' x (oo x hx)]; ring)
  have H2' : ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (β * (Analytic.M t x / Analytic.M t ρs) ^ n
      - (n + 1) * (5 / 2) * E * Analytic.G t x * (Analytic.M t x / Analytic.M t ρs) ^ n + g1' x + Analytic.lam t / 12 * g2' x)
      = 4 * V 1 + Analytic.lam t / 3 * W 1 := by
    rw [← H2]
    refine integral_congr fun x _ => ?_
    linear_combination (-(x ^ (3 / 2 : ℝ) * E * Analytic.G t x * (Analytic.M t x / Analytic.M t ρs) ^ n)) * hA
  obtain ⟨hAA, hBB⟩ := mb_core (m := fun x => (Analytic.M t x / Analytic.M t ρs) ^ n) cm (cP _ hb)
    (continuous_const.mul (cP _ hb1)) cG cg1' cg2' ce' (fun x hx => (bm x hx).1) nG L0.le (by positivity) (bP _ hb) b1 b2
    (fun x hx => by rw [he' x hx]; exact hBe x hx) H1 H2'
  have N10 : 0 ≤ ∫ x in (0:ℝ)..1, |g1' x| := integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have N20 : 0 ≤ ∫ x in (0:ℝ)..1, |g2' x| := integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have Be0 : 0 ≤ Be := (abs_nonneg _).trans (hBe 0 (by simp))
  have r3 : Continuous fun u : ℝ => u ^ (3 / 2 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have hIJ : ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n * Analytic.G t x
      ≤ Analytic.G t 0 * ∫ x in (0:ℝ)..1, x ^ (3 / 2 : ℝ) * (Analytic.M t x / Analytic.M t ρs) ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on zero_le_one (((r3.mul cm).mul cG).intervalIntegrable _ _)
      ((continuous_const.mul (r3.mul cm)).intervalIntegrable _ _) fun x hx => ?_
    rw [mul_comm (Analytic.G t 0)]
    exact mul_le_mul_of_nonneg_left (aG (by simp) hx hx.1) (mul_nonneg (Real.rpow_nonneg hx.1 _) (bm x hx).1)
  have v0 := abs_nonneg (V 1)
  have x0 := abs_nonneg (χ 1)
  have w0 := abs_nonneg (W 1)
  exact mb_alg (Real.sqrt_pos.2 (by positivity)) (by linarith) c10 c20 G0 (by positivity)
    (Real.exp_pos t).le L0.le (abs_nonneg E) (by positivity) (by positivity) (hI n) hIJ (hD n) hAA (by linarith)
    (B := 4 * |V 1| + Analytic.lam t / 3 * |W 1| + (∫ x in (0:ℝ)..1, |g1' x|)
      + Analytic.lam t / 12 * ∫ x in (0:ℝ)..1, |g2' x|) (by linarith) (by nlinarith [mul_nonneg L0.le N20])

theorem mode_block_e {t ρs : ℝ} (ht : Analytic.IsT1 t) (hs : ρs ∈ Ioo (0:ℝ) 1)
    (hmax : ∀ ρ ∈ Icc (0:ℝ) 1, Analytic.M t ρ ≤ Analytic.M t ρs) :
    ∃ C > 0, ∀ (n : ℕ) (E β : ℝ) (χ V W e g1 g2 : ℝ → ℝ) (Be : ℝ),
      ContinuousOn χ (Icc 0 1) → ContinuousOn V (Icc 0 1) → ContinuousOn W (Icc 0 1) → ContinuousOn e (Icc 0 1) →
      ContinuousOn g1 (Icc 0 1) → ContinuousOn g2 (Icc 0 1) → (∀ x ∈ Icc (0:ℝ) 1, |e x| ≤ Be) →
      (∀ ρ ∈ Ioo (0:ℝ) 1, HasDerivAt χ ((V ρ + e ρ + 2 * n * χ ρ) / ρ) ρ) →
      (∀ ρ ∈ Ioo (0:ℝ) 1, HasDerivAt V ((β * (Analytic.M t ρ / Analytic.M t ρs) ^ n
        - (n + 2) * Analytic.lam t * Analytic.Amp t * E * Analytic.G t ρ * (Analytic.M t ρ / Analytic.M t ρs) ^ n + g1 ρ
        - Analytic.lam t ^ 2 * χ ρ - 6 / ρ * V ρ) / 4) ρ) →
      (∀ ρ ∈ Ioo (0:ℝ) 1, HasDerivAt W ((12 * Analytic.lam t * χ ρ
        + 12 * Analytic.Amp t * E * Analytic.G t ρ * (Analytic.M t ρ / Analytic.M t ρs) ^ n + g2 ρ - 6 / ρ * W ρ) / 4) ρ) →
      (n + 1) * |E| + |β| ≤ C * (Real.sqrt (n + 1) * (|V 1| + |χ 1| + (∫ ρ in (0:ℝ)..1, |g1 ρ|) + Be)
        + (n + 1) * Real.sqrt (n + 1) * (|W 1| + ∫ ρ in (0:ℝ)..1, |g2 ρ|)) := by
  have jp : 0 < Spin.j := Spin.pos
  have L0 : 0 < Analytic.lam t := by unfold Analytic.lam; have := Real.sqrt_pos.2 ht.1; positivity
  obtain ⟨C, hC, H⟩ := mode_block_e0 (A := 5 / (2 * Analytic.lam t)) (by field_simp) ht hs hmax
  have m0 : 0 < min Spin.j 1 := lt_min jp one_pos
  refine ⟨C / min Spin.j 1, div_pos hC m0, ?_⟩
  intro n E β χ V W e g1 g2 Be h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h := H n (Spin.j * E) β χ V W e g1 g2 Be h1 h2 h3 h4 h5 h6 h7 h8
    (fun ρ hρ => (h9 ρ hρ).congr_deriv (by unfold Analytic.Amp; ring)) (fun ρ hρ => (h10 ρ hρ).congr_deriv (by unfold Analytic.Amp; ring))
  rw [abs_mul, abs_of_pos jp] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ m0]
  refine le_trans ?_ h
  have n1 : (0:ℝ) ≤ (n + 1) * |E| := by positivity
  linarith [mul_nonneg n1 (sub_nonneg.2 (min_le_left Spin.j 1)), mul_nonneg (abs_nonneg β) (sub_nonneg.2 (min_le_right Spin.j 1))]

end ExB

end

end KerrPerfectFluid
