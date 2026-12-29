import KerrSource.Statement
import KerrSource.Geometry.KerrPullL

/-! Kerr for general `a`: the registered Kerr-Schild form, pulled back to Weyl coordinates `(t, φ, Y, Z)`, `Y = w s`, `Z = R c`,
`w² = R² + a² - M²`, `R = r - M`, with `C = cos Φ`, `D = sin Φ`, `Φ = φ + Θ(R)`, `Θ' = a / w²`; time shift `h' = 2 M (R + M) / w²`.
Split `g = η + f k kᵀ`; the parts are in `KerrPullL`. -/

open scoped BigOperators Matrix

namespace KerrPerfectFluid

theorem kerrRadius_eq {a r c : ℝ} {X : Space} (hr : 0 ≤ r) (h2 : X 2 = r * c)
    (h : X 0 ^ 2 + X 1 ^ 2 = (r ^ 2 + a ^ 2) * (1 - c ^ 2)) : kerrRadius a X = r := by
  have e : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - a ^ 2 = r ^ 2 - a ^ 2 * c ^ 2 := by rw [h, h2]; ring
  simp only [kerrRadius, e]
  rw [h2, show (r ^ 2 - a ^ 2 * c ^ 2) ^ 2 + 4 * a ^ 2 * (r * c) ^ 2 = (r ^ 2 + a ^ 2 * c ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity), show (r ^ 2 - a ^ 2 * c ^ 2 + (r ^ 2 + a ^ 2 * c ^ 2)) / 2 = r ^ 2 by ring,
    Real.sqrt_sq hr]

noncomputable section

/-- The image point. -/
def kX (M a R s c C D : ℝ) : Space := ![(R + M) * s * C - a * s * D, (R + M) * s * D + a * s * C, (R + M) * c]

/-- Jacobian of the Kerr map. -/
def kJ (M a R w s c C D : ℝ) : Components :=
  !![1, 0, 2 * M * R * s * (M + R) / ((R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) * w), 2 * M * c * (M + R) / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2);
    0, -s * (C * a + D * M + D * R),
      (C * M * c ^ 2 * w ^ 2 - C * R * a ^ 2 * s ^ 2 + C * R * c ^ 2 * w ^ 2 + C * R * s ^ 2 * w ^ 2 - D * M * R * a * s ^ 2
        - D * R ^ 2 * a * s ^ 2 - D * a * c ^ 2 * w ^ 2) / ((R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) * w),
      c * s * (-C * M * R - C * R ^ 2 - C * a ^ 2 + C * w ^ 2 - D * M * a) / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2);
    0, -s * (-C * M - C * R + D * a),
      (C * M * R * a * s ^ 2 + C * R ^ 2 * a * s ^ 2 + C * a * c ^ 2 * w ^ 2 + D * M * c ^ 2 * w ^ 2 - D * R * a ^ 2 * s ^ 2
        + D * R * c ^ 2 * w ^ 2 + D * R * s ^ 2 * w ^ 2) / ((R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) * w),
      c * s * (C * M * a - D * M * R - D * R ^ 2 - D * a ^ 2 + D * w ^ 2) / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2);
    0, 0, -M * c * s * w / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2),
      (M * R * s ^ 2 + R ^ 2 * s ^ 2 + c ^ 2 * w ^ 2) / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2)]

/-- Kerr in Weyl coordinates. -/
def gK (M a R s c : ℝ) : Components :=
  !![-(R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2) / ((R + M) ^ 2 + a ^ 2 * c ^ 2), -(2 * M * a * (R + M) * s ^ 2) / ((R + M) ^ 2 + a ^ 2 * c ^ 2), 0, 0;
    -(2 * M * a * (R + M) * s ^ 2) / ((R + M) ^ 2 + a ^ 2 * c ^ 2),
      s ^ 2 * (((R + M) ^ 2 + a ^ 2) * ((R + M) ^ 2 + a ^ 2 * c ^ 2) + 2 * M * (R + M) * a ^ 2 * s ^ 2) / ((R + M) ^ 2 + a ^ 2 * c ^ 2), 0, 0;
    0, 0, ((R + M) ^ 2 + a ^ 2 * c ^ 2) / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2), 0;
    0, 0, 0, ((R + M) ^ 2 + a ^ 2 * c ^ 2) / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2)]

end

/-- The Kerr-Schild form at the image point. -/
theorem kerrSchild_kX {M a R s c C D : ℝ} (hM : 0 < M) (hR : 0 < R) (h1 : c ^ 2 + s ^ 2 = 1) (h2 : C ^ 2 + D ^ 2 = 1) :
    kerrSchild M a (kX M a R s c C D) = Matrix.of fun i j => minkowski i j
      + (2 * M * (R + M) / ((R + M) ^ 2 + a ^ 2 * c ^ 2)) * (![1, C * s, D * s, c] : Vector) i * (![1, C * s, D * s, c] : Vector) j := by
  have hS : 0 < (R + M) ^ 2 + a ^ 2 * c ^ 2 := by positivity
  have hS2 : 0 < (R + M) ^ 2 + a ^ 2 := by positivity
  have hr : 0 < R + M := by positivity
  have hrad : kerrRadius a (kX M a R s c C D) = R + M := by
    refine kerrRadius_eq (c := c) hr.le (by simp [kX]) ?_
    simp only [kX, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (((R + M) * s) ^ 2 + (a * s) ^ 2) * h2 + ((R + M) ^ 2 + a ^ 2) * h1
  have e1 : ((R + M) * ((R + M) * s * C - a * s * D) + a * ((R + M) * s * D + a * s * C)) / ((R + M) ^ 2 + a ^ 2) = C * s := by
    rw [div_eq_iff hS2.ne']; ring
  have e2 : ((R + M) * ((R + M) * s * D + a * s * C) - a * ((R + M) * s * C - a * s * D)) / ((R + M) ^ 2 + a ^ 2) = D * s := by
    rw [div_eq_iff hS2.ne']; ring
  have e3 : (R + M) * c / (R + M) = c := by field_simp
  have e4 : 2 * M * (R + M) ^ 3 / ((R + M) ^ 4 + a ^ 2 * ((R + M) * c) ^ 2) = 2 * M * (R + M) / ((R + M) ^ 2 + a ^ 2 * c ^ 2) := by
    rw [div_eq_div_iff (by positivity) hS.ne']; ring
  ext i j; rw [Matrix.of_apply]
  simp only [kerrSchild, hrad]
  simp only [kX, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [e1, e2, e3, e4]

/-- `Jᵀ (η + f k kᵀ) J`, entry by entry. -/
theorem KP_split (J : Components) (f : ℝ) (k : Vector) (i j : Fin 4) :
    (Jᵀ * (Matrix.of fun i j => minkowski i j + f * k i * k j) * J) i j =
      (-(J 0 i * J 0 j) + J 1 i * J 1 j + J 2 i * J 2 j + J 3 i * J 3 j)
        + f * (J 0 i * k 0 + J 1 i * k 1 + J 2 i * k 2 + J 3 i * k 3) * (J 0 j * k 0 + J 1 j * k 1 + J 2 j * k 2 + J 3 j * k 3) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, Matrix.of_apply, minkowski, Matrix.diagonal_apply,
    Fin.isValue, Fin.reduceEq, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem KP_gK_symm (M a R s c : ℝ) (i j : Fin 4) : gK M a R s c i j = gK M a R s c j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem kerr_pull {M a R w s c C D : ℝ} (hM : 0 < M) (hR : 0 < R) (hw : 0 < w) (hH : 0 < R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2)
    (h3 : w ^ 2 = R ^ 2 + a ^ 2 - M ^ 2) (h1 : c ^ 2 + s ^ 2 = 1) (h2 : C ^ 2 + D ^ 2 = 1) :
    (kJ M a R w s c C D)ᵀ * kerrSchild M a (kX M a R s c C D) * kJ M a R w s c C D = gK M a R s c := by
  have hS : 0 < (R + M) ^ 2 + a ^ 2 * c ^ 2 := by positivity
  rw [kerrSchild_kX hM hR h1 h2]
  have hw0 := hw.ne'
  have hH0 := hH.ne'
  have hHe : R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2 = R ^ 2 + c ^ 2 * (-M ^ 2 + a ^ 2) := by ring
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination h1
  have k1 := KP.k_1 (H := R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) h1 h2 h3 hw0 hH0 hHe
  have k2 := KP.k_2 (H := R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) h1 h2 h3 hw0 hH0 hHe
  have k3 := KP.k_3 (H := R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) h1 h2 h3 hw0 hH0 hHe
  have e11 := KP.eta_11 (H := R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) h1 h2 h3 hw0 hH0 hHe
  have e12 := KP.eta_12 (H := R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) h1 h2 h3 hw0 hH0 hHe
  have e13 := KP.eta_13 (H := R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) h1 h2 h3 hw0 hH0 hHe
  have e22 := KP.eta_22 (H := R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) h1 h2 h3 hw0 hH0 hHe
  have e23 := KP.eta_23 (H := R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) h1 h2 h3 hw0 hH0 hHe
  have e33 := KP.eta_33 (H := R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) h1 h2 h3 hw0 hH0 hHe
  simp only [div_one] at k1 e11
  have hSe : M ^ 2 + 2 * M * R + R ^ 2 + a ^ 2 * c ^ 2 = (R + M) ^ 2 + a ^ 2 * c ^ 2 := by ring
  rw [hSe] at k2 k3 e22 e23 e33
  have hS0 := hS.ne'
  have hk : ∀ i : Fin 4, kJ M a R w s c C D 0 i * 1 + kJ M a R w s c C D 1 i * (C * s) + kJ M a R w s c C D 2 i * (D * s)
      + kJ M a R w s c C D 3 i * c = (![1, -a * s ^ 2, R * s * ((R + M) ^ 2 + a ^ 2 * c ^ 2) / ((R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) * w),
        c * ((R + M) ^ 2 + a ^ 2 * c ^ 2) / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2)] : Vector) i := by
    intro i
    generalize (R + M) ^ 2 + a ^ 2 * c ^ 2 = S at *
    generalize hHd : R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2 = H at *
    fin_cases i
    all_goals simp only [kJ, hHd, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · ring
    · linear_combination k1
    · linear_combination k2
    · linear_combination k3
  have key : ∀ i j : Fin 4, i ≤ j → ((kJ M a R w s c C D)ᵀ * (show Components from Matrix.of fun i j => minkowski i j
      + (2 * M * (R + M) / ((R + M) ^ 2 + a ^ 2 * c ^ 2)) * (![1, C * s, D * s, c] : Vector) i * (![1, C * s, D * s, c] : Vector) j)
        * kJ M a R w s c C D) i j = gK M a R s c i j := by
    intro i j hij
    rw [KP_split]
    have ei := hk i
    have ej := hk j
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [ei, ej]
    clear ei ej hk k1 k2 k3
    generalize hSd : (R + M) ^ 2 + a ^ 2 * c ^ 2 = S at *
    generalize hHd : R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2 = H at *
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    all_goals simp only [kJ, gK, hSd, hHd, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · field_simp; rw [← hSd]; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
    · refine (congrArg (· + _) ((by ring : _ = _).trans e11)).trans ?_
      field_simp; ring
    · refine (congrArg (· + _) ((by ring : _ = _).trans e12)).trans ?_
      field_simp; ring
    · refine (congrArg (· + _) ((by ring : _ = _).trans e13)).trans ?_
      field_simp; ring
    · refine (congrArg (· + _) ((by ring : _ = _).trans e22)).trans ?_
      field_simp; rw [← hHd]; ring
    · refine (congrArg (· + _) ((by ring : _ = _).trans e23)).trans ?_
      field_simp; ring
    · refine (congrArg (· + _) ((by ring : _ = _).trans e33)).trans ?_
      field_simp; rw [← hHd]; ring
  ext i j
  rcases le_total i j with h | h
  · exact key i j h
  · rw [KP_gK_symm, ← key j i h, KP_split, KP_split]; ring

/-- The `φφ` entry of `gK` is `Y²/F - F ω²`. -/
theorem gK_phiphi {M a R w s c : ℝ} (hM : 0 < M) (hR : 0 < R) (hd : 0 < R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2)
    (h3 : w ^ 2 = R ^ 2 + a ^ 2 - M ^ 2) (h1 : c ^ 2 + s ^ 2 = 1) :
    gK M a R s c 1 1 = (w * s) ^ 2 / (-gK M a R s c 0 0) - (gK M a R s c 0 1) ^ 2 / (-gK M a R s c 0 0) := by
  have hS : 0 < (R + M) ^ 2 + a ^ 2 * c ^ 2 := by positivity
  simp only [gK, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination h1
  have key : s ^ 2 * (((R + M) ^ 2 + a ^ 2) * ((R + M) ^ 2 + a ^ 2 * c ^ 2) + 2 * M * (R + M) * a ^ 2 * s ^ 2) * (R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2)
      = (w * s) ^ 2 * ((R + M) ^ 2 + a ^ 2 * c ^ 2) ^ 2 - (2 * M * a * (R + M) * s ^ 2) ^ 2 := by
    rw [mul_pow, h3, mul_pow _ (s ^ 2), hs2]; ring
  generalize hSd : (R + M) ^ 2 + a ^ 2 * c ^ 2 = S at *
  generalize hGd : R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2 = G at *
  have hS0 := hS.ne'
  have hG0 := hd.ne'
  have e : (w * s) ^ 2 / (-(-G / S)) - (-(2 * M * a * (R + M) * s ^ 2) / S) ^ 2 / (-(-G / S))
      = ((w * s) ^ 2 * S ^ 2 - (2 * M * a * (R + M) * s ^ 2) ^ 2) / (S * G) := by field_simp
  rw [e, ← key]; field_simp

end KerrPerfectFluid
