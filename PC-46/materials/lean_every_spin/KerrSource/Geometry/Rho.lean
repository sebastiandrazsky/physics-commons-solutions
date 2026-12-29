import Mathlib

/-! # `rho = r - M` for a general spin `a`: the positive root of a quartic

`κ = a² - M²`, `P` the Weyl height, `X = y Q²` the square of the Weyl radius. `t = rho²` is the larger root of
`t² - (P² + X - κ) t - κ P² = 0`, that is `X t = (t + κ) (t - P²)`. For `κ = 0`: `rho = √(P² + X)`. -/

open scoped ContDiff

namespace KerrPerfectFluid

noncomputable section

/-- `r - M` of Boyer-Lindquist as a function of `κ = a² - M²`, `P = z`, `X = ϖ²` (Weyl). -/
def rhoF (κ P X : ℝ) : ℝ :=
  Real.sqrt ((P ^ 2 + X - κ + Real.sqrt ((P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2)) / 2)

theorem rhoF_nonneg (κ P X : ℝ) : 0 ≤ rhoF κ P X := Real.sqrt_nonneg _

/-- `a = M`: the old `rho`. -/
theorem rhoF_zero {P X : ℝ} (hX : 0 ≤ X) : rhoF 0 P X = Real.sqrt (P ^ 2 + X) := by
  have h : 0 ≤ P ^ 2 + X := by positivity
  unfold rhoF
  rw [show (P ^ 2 + X - 0) ^ 2 + 4 * 0 * P ^ 2 = (P ^ 2 + X) ^ 2 by ring, Real.sqrt_sq h]
  congr 1; ring

theorem rhoF_disc_pos {κ P X : ℝ} (hX : 0 ≤ X) (hκ : |κ| < P ^ 2 + X) : 0 < (P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hκ
  rcases le_total 0 κ with h | h
  · have : 0 < (P ^ 2 + X - κ) ^ 2 := pow_pos (by linarith) 2
    have : 0 ≤ 4 * κ * P ^ 2 := by positivity
    linarith
  · have e : (P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2 = (P ^ 2 + X + κ) ^ 2 + 4 * (-κ) * X := by ring
    have : 0 < (P ^ 2 + X + κ) ^ 2 := pow_pos (by linarith) 2
    have : 0 ≤ 4 * (-κ) * X := mul_nonneg (by linarith) hX
    linarith

theorem rhoF_arg_pos {κ P X : ℝ} (hκ : |κ| < P ^ 2 + X) :
    0 < (P ^ 2 + X - κ + Real.sqrt ((P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2)) / 2 := by
  have := (abs_lt.1 hκ).2
  have := Real.sqrt_nonneg ((P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2)
  linarith

theorem rhoF_pos {κ P X : ℝ} (hκ : |κ| < P ^ 2 + X) : 0 < rhoF κ P X := Real.sqrt_pos.2 (rhoF_arg_pos hκ)

theorem rhoF_sq {κ P X : ℝ} (hκ : |κ| < P ^ 2 + X) :
    2 * rhoF κ P X ^ 2 = P ^ 2 + X - κ + Real.sqrt ((P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2) := by
  rw [rhoF, Real.sq_sqrt (rhoF_arg_pos hκ).le]; ring

/-- The quartic. -/
theorem rhoF_quartic {κ P X : ℝ} (hX : 0 ≤ X) (hκ : |κ| < P ^ 2 + X) :
    X * rhoF κ P X ^ 2 = (rhoF κ P X ^ 2 + κ) * (rhoF κ P X ^ 2 - P ^ 2) := by
  have h := rhoF_sq hκ
  have hs := Real.sq_sqrt (rhoF_disc_pos hX hκ).le
  generalize Real.sqrt ((P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2) = s at *
  have e : s = 2 * rhoF κ P X ^ 2 - (P ^ 2 + X - κ) := by linarith
  rw [e] at hs
  linear_combination (-1 / 4) * hs

/-- `r² ≥ P² + X - |κ|`. -/
theorem rhoF_lower {κ P X : ℝ} (hX : 0 ≤ X) (hκ : |κ| < P ^ 2 + X) : P ^ 2 + X - |κ| ≤ rhoF κ P X ^ 2 := by
  have h := rhoF_sq hκ
  obtain ⟨h1, h2⟩ := abs_lt.1 hκ
  rcases le_total 0 κ with h0 | h0
  · rw [abs_of_nonneg h0]
    have : P ^ 2 + X - κ ≤ Real.sqrt ((P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg h0 (sq_nonneg P)])
    linarith
  · rw [abs_of_nonpos h0]
    have : P ^ 2 + X + κ ≤ Real.sqrt ((P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (neg_nonneg.2 h0) hX])
    linarith

/-- `Δ = r² + κ > 0`: outside the horizon. -/
theorem rhoF_add_pos {κ P X : ℝ} (hκ : |κ| < P ^ 2 + X) : 0 < rhoF κ P X ^ 2 + κ := by
  have h := rhoF_sq hκ
  have := (abs_lt.1 hκ).1
  have := Real.sqrt_nonneg ((P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2)
  linarith

/-- `r⁴ + κ P² = r² √disc > 0`: the determinant of the implicit equation. -/
theorem rhoF_H_eq {κ P X : ℝ} (hX : 0 ≤ X) (hκ : |κ| < P ^ 2 + X) :
    rhoF κ P X ^ 4 + κ * P ^ 2 = rhoF κ P X ^ 2 * Real.sqrt ((P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2) := by
  linear_combination rhoF_quartic hX hκ + rhoF κ P X ^ 2 * rhoF_sq hκ

theorem rhoF_H_pos {κ P X : ℝ} (hX : 0 ≤ X) (hκ : |κ| < P ^ 2 + X) : 0 < rhoF κ P X ^ 4 + κ * P ^ 2 := by
  rw [rhoF_H_eq hX hκ]
  exact mul_pos (pow_pos (rhoF_pos hκ) 2) (Real.sqrt_pos.2 (rhoF_disc_pos hX hκ))

/-- Uniqueness of the root outside the horizon. -/
theorem rhoF_unique {κ P X r : ℝ} (hX : 0 ≤ X) (hr : 0 < r) (hΔ : 0 < r ^ 2 + κ)
    (h : X * r ^ 2 = (r ^ 2 + κ) * (r ^ 2 - P ^ 2)) : rhoF κ P X = r := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hP : P ^ 2 ≤ r ^ 2 := by
    have h2 : 0 ≤ (r ^ 2 + κ) * (r ^ 2 - P ^ 2) := by rw [← h]; positivity
    linarith [nonneg_of_mul_nonneg_right h2 hΔ]
  have hH : 0 ≤ r ^ 2 * r ^ 2 + κ * P ^ 2 := by
    rcases le_total 0 κ with h0 | h0
    · positivity
    · nlinarith [mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 hP), mul_pos hr2 hΔ]
  have hs : 0 ≤ 2 * r ^ 2 - (P ^ 2 + X - κ) := by
    have e : r ^ 2 * (2 * r ^ 2 - (P ^ 2 + X - κ)) = r ^ 2 * r ^ 2 + κ * P ^ 2 := by linear_combination (-1) * h
    exact nonneg_of_mul_nonneg_right (by rw [e]; exact hH) hr2
  have ed : (P ^ 2 + X - κ) ^ 2 + 4 * κ * P ^ 2 = (2 * r ^ 2 - (P ^ 2 + X - κ)) ^ 2 := by linear_combination 4 * h
  rw [rhoF, ed, Real.sqrt_sq hs, show (P ^ 2 + X - κ + (2 * r ^ 2 - (P ^ 2 + X - κ))) / 2 = r ^ 2 by ring,
    Real.sqrt_sq hr.le]

/-! ### Smoothness and derivatives -/

section jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem rhoF_contDiffAt {n : WithTop ℕ∞} {κ P X : E → ℝ} {e : E} (hκ : ContDiffAt ℝ n κ e) (hP : ContDiffAt ℝ n P e)
    (hX : ContDiffAt ℝ n X e) (h0 : 0 ≤ X e) (h1 : |κ e| < P e ^ 2 + X e) :
    ContDiffAt ℝ n (fun q => rhoF (κ q) (P q) (X q)) e := by
  have hB : ContDiffAt ℝ n (fun q => P q ^ 2 + X q - κ q) e := ((hP.pow 2).add hX).sub hκ
  have hd : ContDiffAt ℝ n (fun q => (P q ^ 2 + X q - κ q) ^ 2 + 4 * κ q * P q ^ 2) e :=
    (hB.pow 2).add ((contDiffAt_const.mul hκ).mul (hP.pow 2))
  exact ((hB.add (hd.sqrt (rhoF_disc_pos h0 h1).ne')).div_const 2).sqrt (rhoF_arg_pos h1).ne'

/-- `dr = r (r² dX + 2 P (r² + κ) dP) / (2 (r⁴ + κ P²))`. -/
theorem rhoF_hasFDerivAt {κ : ℝ} {P X : E → ℝ} {P' X' : E →L[ℝ] ℝ} {e : E} (hP : HasFDerivAt P P' e)
    (hX : HasFDerivAt X X' e) (h0 : 0 ≤ X e) (h1 : |κ| < P e ^ 2 + X e) :
    HasFDerivAt (fun q => rhoF κ (P q) (X q))
      ((rhoF κ (P e) (X e) / (2 * (rhoF κ (P e) (X e) ^ 4 + κ * P e ^ 2))) •
        (rhoF κ (P e) (X e) ^ 2 • X' + (2 * P e * (rhoF κ (P e) (X e) ^ 2 + κ)) • P')) e := by
  have hs0 : 0 < Real.sqrt ((P e ^ 2 + X e - κ) ^ 2 + 4 * κ * P e ^ 2) := Real.sqrt_pos.2 (rhoF_disc_pos h0 h1)
  have hB : HasFDerivAt (fun q => P q ^ 2 + X q - κ) ((2 * P e) • P' + X') e := by
    refine ((hP.pow 2).add hX |>.sub_const κ).congr_fderiv ?_
    ext v; simp
  have hd : HasFDerivAt (fun q => (P q ^ 2 + X q - κ) ^ 2 + 4 * κ * P q ^ 2)
      ((2 * (P e ^ 2 + X e - κ)) • ((2 * P e) • P' + X') + (4 * κ * (2 * P e)) • P') e := by
    refine ((hB.pow 2).add ((hP.pow 2).const_mul (4 * κ))).congr_fderiv ?_
    ext v; simp; ring
  have h := ((hB.add (hd.sqrt (rhoF_disc_pos h0 h1).ne')).mul_const (1 / 2)).sqrt
    (by have := (rhoF_arg_pos h1).ne'; rwa [div_eq_mul_one_div] at this)
  have hf : (fun q => rhoF κ (P q) (X q)) = fun q => Real.sqrt
      ((P q ^ 2 + X q - κ + Real.sqrt ((P q ^ 2 + X q - κ) ^ 2 + 4 * κ * P q ^ 2)) * (1 / 2)) := by
    funext q; rw [rhoF]; congr 1; ring
  rw [hf]
  refine h.congr_fderiv ?_
  have er : Real.sqrt ((P e ^ 2 + X e - κ + Real.sqrt ((P e ^ 2 + X e - κ) ^ 2 + 4 * κ * P e ^ 2)) * (1 / 2))
      = rhoF κ (P e) (X e) := by rw [rhoF]; congr 1; ring
  simp only [Pi.add_apply]
  rw [er, rhoF_H_eq h0 h1]
  have hr := rhoF_pos h1
  have h2 := rhoF_sq h1
  have hq := rhoF_quartic h0 h1
  generalize Real.sqrt ((P e ^ 2 + X e - κ) ^ 2 + 4 * κ * P e ^ 2) = s at *
  generalize rhoF κ (P e) (X e) = r at *
  have es : s = 2 * r ^ 2 - (P e ^ 2 + X e - κ) := by linarith
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp
  rw [es]; ring

end jets

end

end KerrPerfectFluid
