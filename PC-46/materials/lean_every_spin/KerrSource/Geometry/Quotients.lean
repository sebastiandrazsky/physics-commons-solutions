import KerrSource.Geometry.SourceDefs

/-! Regular quotients, pressure, vanishing on `S`. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Data

variable {d : Data} {δ ε : ℝ}

private theorem deriv_sm {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp h).2

theorem JetsA_smF (h : d.IsSol δ) : ContDiff ℝ ∞ d.F := (contDiff_const.mul h.smU).exp
theorem JetsA_smm (h : d.IsSol δ) : ContDiff ℝ ∞ d.m :=
  ((contDiff_const.mul h.smk).sub (contDiff_const.mul h.smU)).exp
theorem JetsA_smR (h : d.IsSol δ) : ContDiff ℝ ∞ d.R := contDiff_const.add h.smβ
theorem JetsA_smψ (h : d.IsSol δ) : ContDiff ℝ ∞ d.ψ := contDiff_fst.mul h.smχ
theorem JetsA_smwt (h : d.IsSol δ) : ContDiff ℝ ∞ d.wt := (deriv_sm h.smWt).comp (JetsA_smψ h)
theorem JetsA_smwp (h : d.IsSol δ) : ContDiff ℝ ∞ d.wp := (deriv_sm h.smWp).comp (JetsA_smψ h)
theorem JetsA_smWt (h : d.IsSol δ) : ContDiff ℝ ∞ fun p => d.Wt (d.ψ p) := h.smWt.comp (JetsA_smψ h)
theorem JetsA_smWp (h : d.IsSol δ) : ContDiff ℝ ∞ fun p => d.Wp (d.ψ p) := h.smWp.comp (JetsA_smψ h)
theorem JetsA_smhWt (h : d.IsSol δ) : ContDiff ℝ ∞ d.hWt := divY_smooth (JetsA_smWt h)
theorem JetsA_smhWp (h : d.IsSol δ) : ContDiff ℝ ∞ d.hWp := divY_smooth (divY_smooth (JetsA_smWp h))
theorem JetsA_smhwp (h : d.IsSol δ) : ContDiff ℝ ∞ d.hwp := divY_smooth (JetsA_smwp h)

theorem JetsA_smfht (h : d.IsSol δ) : ContDiff ℝ ∞ d.fht := by
  have hF := JetsA_smF h; have hm := JetsA_smm h; have hR := JetsA_smR h
  have a := JetsA_smhWt h; have b := JetsA_smhWp h; have hα := h.smα
  have hF0 : ∀ p, d.F p ≠ 0 := fun p => (Real.exp_pos _).ne'
  have hR0 : ∀ p, d.R p ≠ 0 := fun p => (h.R_pos p).ne'
  unfold Data.fht
  have hR2 : ∀ p, d.R p ^ 2 ≠ 0 := fun p => pow_ne_zero 2 (hR0 p)
  exact ((contDiff_const.mul hm).div hR hR0).mul
    ((((contDiff_const.div hF hF0).add (((hF.mul contDiff_fst).mul (hα.pow 2)).div (hR.pow 2) hR2)).mul a).add
      ((((hF.mul hα).mul contDiff_fst).mul b).div (hR.pow 2) hR2))

theorem JetsA_smfhp (h : d.IsSol δ) : ContDiff ℝ ∞ d.fhp := by
  have hF := JetsA_smF h; have hm := JetsA_smm h; have hR := JetsA_smR h
  have a := JetsA_smhWt h; have b := JetsA_smhWp h; have hα := h.smα
  have hR0 : ∀ p, d.R p ≠ 0 := fun p => (h.R_pos p).ne'
  unfold Data.fhp
  exact (((contDiff_const.mul hm).mul hF).div (hR.pow 3) fun p => pow_ne_zero 3 (hR0 p)).mul ((hα.mul a).add b)

theorem JetsA_smtp (h : d.IsSol δ) : ContDiff ℝ ∞ d.tp := by
  have hF := JetsA_smF h; have hm := JetsA_smm h; have hR := JetsA_smR h
  have a := JetsA_smwt h; have b := JetsA_smhwp h; have hα := h.smα; have hχ := h.smχ
  have hy := dy_smooth hχ; have hz := dz_smooth hχ
  have hF0 : ∀ p, d.F p ≠ 0 := fun p => (Real.exp_pos _).ne'
  have hR2 : ∀ p, d.R p ^ 2 ≠ 0 := fun p => pow_ne_zero 2 (h.R_pos p).ne'
  have hm0 : ∀ p, d.m p * d.R p ^ 2 ≠ 0 := fun p => mul_ne_zero (Real.exp_pos _).ne' (hR2 p)
  unfold Data.tp
  exact ((((a.pow 2).div hF hF0).sub (((hF.mul contDiff_fst).mul ((b.add (hα.mul a)).pow 2)).div (hR.pow 2) hR2)).sub
    (((contDiff_const.mul ((hχ.add (contDiff_fst.mul hy)).pow 2)).add (contDiff_fst.mul (hz.pow 2))).div
      (hm.mul (hR.pow 2)) hm0)).sub contDiff_const

theorem smooth_all (h : d.IsSol δ) : ContDiff ℝ ∞ d.F ∧ ContDiff ℝ ∞ d.m ∧ ContDiff ℝ ∞ d.R ∧ ContDiff ℝ ∞ d.ψ ∧
    ContDiff ℝ ∞ d.wt ∧ ContDiff ℝ ∞ d.hWt ∧ ContDiff ℝ ∞ d.hWp ∧ ContDiff ℝ ∞ d.hwp ∧ ContDiff ℝ ∞ d.fht ∧
    ContDiff ℝ ∞ d.fhp ∧ ContDiff ℝ ∞ d.ct ∧ ContDiff ℝ ∞ d.cp ∧ ContDiff ℝ ∞ d.Dq ∧ ContDiff ℝ ∞ d.tp :=
  ⟨JetsA_smF h, JetsA_smm h, JetsA_smR h, JetsA_smψ h, JetsA_smwt h, JetsA_smhWt h, JetsA_smhWp h, JetsA_smhwp h,
    JetsA_smfht h, JetsA_smfhp h, vert_smooth (JetsA_smfht h), vert_smooth (JetsA_smfhp h),
    divY_smooth (((JetsA_smR h).pow 2).sub (contDiff_const.mul h.smk).exp), JetsA_smtp h⟩

theorem quot_eq (h : d.IsSol δ) (p : Pt) : d.Wt (d.ψ p) = p.1 * d.hWt p ∧ d.Wp (d.ψ p) = p.1 ^ 2 * d.hWp p ∧
    d.wp p = p.1 * d.hwp p := by
  have hψ0 : ∀ z : ℝ, d.ψ (0, z) = 0 := fun z => by simp [Data.ψ]
  refine ⟨?_, ?_, ?_⟩
  · have := divY_eq (JetsA_smWt h) p
    rw [hψ0, h.Wt0, zero_add] at this; exact this
  · have e1 := divY_eq (JetsA_smWp h) p
    rw [hψ0, h.Wp0, zero_add] at e1
    have e2 := divY_eq (divY_smooth (JetsA_smWp h)) p
    have e3 : divY (fun p => d.Wp (d.ψ p)) (0, p.2) = 0 := by
      rw [divY_zero]
      have h1 := line_y (p := ((0, p.2) : Pt)) ((JetsA_smWp h).differentiable (by simp) _)
      have hg : HasDerivAt (fun s : ℝ => d.ψ (s, p.2)) (dy d.ψ (0, p.2)) 0 :=
        line_y (p := ((0, p.2) : Pt)) ((JetsA_smψ h).differentiable (by simp) _)
      have hW : HasDerivAt d.Wp 0 (d.ψ (0, p.2)) := by
        rw [hψ0]
        have := (h.smWp.differentiable (by simp) 0).hasDerivAt
        rwa [h.wp0] at this
      have h2 := HasDerivAt.comp (0:ℝ) hW hg
      rw [zero_mul] at h2
      exact h1.unique h2
    rw [e3, zero_add] at e2
    rw [e1, e2]; show _ = p.1 ^ 2 * divY (divY _) p; ring
  · have := divY_eq (JetsA_smwp h) p
    have e : d.wp (0, p.2) = 0 := by rw [Data.wp, hψ0, h.wp0]
    rw [e, zero_add] at this; exact this

theorem tp_eq (h : d.IsSol δ) {p : Pt} (hp : 0 < p.1) : d.twoP p = d.tp p := by
  obtain ⟨-, -, e⟩ := quot_eq h p
  obtain ⟨c1, c2, -⟩ := jet_ymul h.smχ p
  change dy d.ψ p = _ at c1; change dz d.ψ p = _ at c2
  have hF : d.F p ≠ 0 := (Real.exp_pos _).ne'
  have hm : d.m p ≠ 0 := (Real.exp_pos _).ne'
  have hR : d.R p ≠ 0 := (h.R_pos p).ne'
  have hy := hp.ne'
  simp only [Data.twoP, Data.tp, Data.ww, Data.v, Data.Ysq, gdot, c1, c2, e, Data.om]
  field_simp
  ring

/-- A continuous function which vanishes on the open part of `S` vanishes on `S`. -/
theorem JetsA_S {f : Pt → ℝ} (hf : Continuous f) (h0 : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 = 1 → f p = 0) {p : Pt}
    (h1 : p.1 + p.2 ^ 2 = 1) (hp : 0 ≤ p.1) : f p = 0 := by
  rcases hp.lt_or_eq with hp | hp
  · exact h0 p hp h1
  · have hc : Continuous fun t : ℝ => f (1 - ((1 - t) * p.2) ^ 2, (1 - t) * p.2) := hf.comp (by fun_prop)
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have e : (fun t : ℝ => f (1 - ((1 - t) * p.2) ^ 2, (1 - t) * p.2)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
      refine h0 _ ?_ (by simp)
      have : p.2 ^ 2 = 1 := by linarith
      show 0 < 1 - ((1 - t) * p.2) ^ 2
      rw [mul_pow, this]; nlinarith [ht.1, ht.2]
    have := tendsto_nhds_unique (ht.congr' e) tendsto_const_nhds
    rw [← this]; congr 1
    exact Prod.ext (by simp; linarith) (by simp)

theorem tp_nonneg (h : d.IsSol δ) {p : Pt} (hp : 0 ≤ p.1) (h1 : p.1 + p.2 ^ 2 ≤ 1) : 0 ≤ d.tp p := by
  have hc : Continuous fun t : ℝ => d.tp ((1 - t) * p.1 + t / 2, (1 - t) * p.2) :=
    (JetsA_smtp h).continuous.comp (by fun_prop)
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have e : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 ≤ d.tp ((1 - t) * p.1 + t / 2, (1 - t) * p.2) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    have ht0 := ht.1; have ht1 := ht.2
    have h2 : 0 < (1 - t) * p.1 + t / 2 := by
      have : 0 ≤ (1 - t) * p.1 := mul_nonneg (by linarith) hp
      linarith
    rw [← tp_eq h (by exact h2)]
    refine h.p_nonneg _ h2 ?_
    show (1 - t) * p.1 + t / 2 + ((1 - t) * p.2) ^ 2 < 1
    have h3 : (1 - t) * (p.1 + p.2 ^ 2) ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : 0 ≤ t * (1 - t) * p.2 ^ 2 := by have : 0 ≤ 1 - t := by linarith
                                              positivity
    nlinarith
  have := ge_of_tendsto ht e
  simpa using this

theorem tp_S (h : d.IsSol δ) {p : Pt} (hp : 0 ≤ p.1) (h1 : p.1 + p.2 ^ 2 = 1) : d.tp p = 0 :=
  JetsA_S (JetsA_smtp h).continuous (fun p h2 h3 => by rw [← tp_eq h h2, h.bp p h2 h3]) h1 hp

theorem fh_S (h : d.IsSol δ) {p : Pt} (hp : 0 ≤ p.1) (h1 : p.1 + p.2 ^ 2 = 1) : d.fht p = 0 ∧ d.fhp p = 0 := by
  have hψ : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 = 1 → d.ψ p = 0 := fun p h2 h3 => by
    simp [Data.ψ, h.bχ p h2.le h3]
  have a : d.hWt p = 0 := JetsA_S (JetsA_smhWt h).continuous (fun p h2 h3 => by
    have := (quot_eq h p).1
    rw [hψ p h2 h3, h.Wt0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left h2.ne') h1 hp
  have b : d.hWp p = 0 := JetsA_S (JetsA_smhWp h).continuous (fun p h2 h3 => by
    have := (quot_eq h p).2.1
    rw [hψ p h2 h3, h.Wp0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 2 h2.ne')) h1 hp
  constructor
  · simp [Data.fht, a, b]
  · simp [Data.fhp, a, b]

end Data

end

end KerrPerfectFluid
