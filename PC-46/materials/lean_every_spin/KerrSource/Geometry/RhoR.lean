import KerrSource.Geometry.Rho

/-! # The derivative of `rhoF` at a root of the quartic, without a bound on `κ` (needed when only `r` is known to be regular) -/

namespace KerrPerfectFluid

noncomputable section

/-- `√disc = (r⁴ + κ P²) / r² > 0` at a root outside the horizon. -/
theorem rhoF_root_pos {κ P X r : ℝ} (h0 : 0 ≤ X) (hr : 0 < r) (hΔ : 0 < r ^ 2 + κ)
    (h : X * r ^ 2 = (r ^ 2 + κ) * (r ^ 2 - P ^ 2)) : 0 < 2 * r ^ 2 - (P ^ 2 + X - κ) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hP : P ^ 2 ≤ r ^ 2 := by
    have h2 : 0 ≤ (r ^ 2 + κ) * (r ^ 2 - P ^ 2) := by rw [← h]; positivity
    linarith [nonneg_of_mul_nonneg_right h2 hΔ]
  have hH : 0 < r ^ 2 * r ^ 2 + κ * P ^ 2 := by
    rcases le_total 0 κ with h0 | h0
    · positivity
    · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 hP), mul_pos hr2 hΔ]
  have e : r ^ 2 * (2 * r ^ 2 - (P ^ 2 + X - κ)) = r ^ 2 * r ^ 2 + κ * P ^ 2 := by linear_combination (-1) * h
  exact pos_of_mul_pos_right (by rw [e]; exact hH) hr2.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rhoF_hasFDerivAt_root {κ r : ℝ} {P X : E → ℝ} {P' X' : E →L[ℝ] ℝ} {e : E} (hP : HasFDerivAt P P' e)
    (hX : HasFDerivAt X X' e) (h0 : 0 ≤ X e) (hr : 0 < r) (hΔ : 0 < r ^ 2 + κ)
    (h : X e * r ^ 2 = (r ^ 2 + κ) * (r ^ 2 - P e ^ 2)) :
    HasFDerivAt (fun q => rhoF κ (P q) (X q))
      ((1 / (2 * r * (2 * r ^ 2 - (P e ^ 2 + X e - κ)))) • (r ^ 2 • X' + (2 * P e * (r ^ 2 + κ)) • P')) e := by
  have hs := rhoF_root_pos h0 hr hΔ h
  have ed : (P e ^ 2 + X e - κ) ^ 2 + 4 * κ * P e ^ 2 = (2 * r ^ 2 - (P e ^ 2 + X e - κ)) ^ 2 := by linear_combination 4 * h
  have hd0 : (P e ^ 2 + X e - κ) ^ 2 + 4 * κ * P e ^ 2 ≠ 0 := by rw [ed]; positivity
  have es : Real.sqrt ((P e ^ 2 + X e - κ) ^ 2 + 4 * κ * P e ^ 2) = 2 * r ^ 2 - (P e ^ 2 + X e - κ) := by
    rw [ed, Real.sqrt_sq hs.le]
  have ea : (P e ^ 2 + X e - κ + Real.sqrt ((P e ^ 2 + X e - κ) ^ 2 + 4 * κ * P e ^ 2)) * (1 / 2) = r ^ 2 := by rw [es]; ring
  have hB : HasFDerivAt (fun q => P q ^ 2 + X q - κ) ((2 * P e) • P' + X') e := by
    refine ((hP.pow 2).add hX |>.sub_const κ).congr_fderiv ?_
    ext v; simp
  have hd : HasFDerivAt (fun q => (P q ^ 2 + X q - κ) ^ 2 + 4 * κ * P q ^ 2)
      ((2 * (P e ^ 2 + X e - κ)) • ((2 * P e) • P' + X') + (4 * κ * (2 * P e)) • P') e := by
    refine ((hB.pow 2).add ((hP.pow 2).const_mul (4 * κ))).congr_fderiv ?_
    ext v; simp; ring
  have h := ((hB.add (hd.sqrt hd0)).mul_const (1 / 2)).sqrt (by simp only [Pi.add_apply]; rw [ea]; positivity)
  have hf : (fun q => rhoF κ (P q) (X q)) = fun q => Real.sqrt
      ((P q ^ 2 + X q - κ + Real.sqrt ((P q ^ 2 + X q - κ) ^ 2 + 4 * κ * P q ^ 2)) * (1 / 2)) := by
    funext q; rw [rhoF]; congr 1; ring
  rw [hf]
  refine h.congr_fderiv ?_
  simp only [Pi.add_apply]
  rw [ea, es, Real.sqrt_sq hr.le]
  obtain ⟨s, hsd⟩ : ∃ s, s = 2 * r ^ 2 - (P e ^ 2 + X e - κ) := ⟨_, rfl⟩
  rw [← hsd] at hs ⊢
  have eB : P e ^ 2 + X e - κ = 2 * r ^ 2 - s := by linarith
  rw [eB]
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp
  ring

end

end KerrPerfectFluid
