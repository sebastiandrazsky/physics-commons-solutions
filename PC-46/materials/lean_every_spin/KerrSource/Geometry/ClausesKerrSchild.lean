import KerrSource.Statement

/-! Clauses on the Kerr-Schild form: signature, sign of `g_00` and `g^00`. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Data

/-- `kerrRadius` solves the defining quartic. -/
theorem kerrRadius_quartic (a : ℝ) (x : Space) :
    kerrRadius a x ^ 4 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2) * kerrRadius a x ^ 2
      - a ^ 2 * x 2 ^ 2 = 0 := by
  set d := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2 with hd
  have hD : 0 ≤ d ^ 2 + 4 * a ^ 2 * x 2 ^ 2 := by positivity
  set q := Real.sqrt (d ^ 2 + 4 * a ^ 2 * x 2 ^ 2) with hq
  have hq2 : q ^ 2 = d ^ 2 + 4 * a ^ 2 * x 2 ^ 2 := Real.sq_sqrt hD
  have hqd : -d ≤ q := by
    have : |d| ≤ q := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * x 2)])
    linarith [neg_abs_le d]
  have hr : kerrRadius a x ^ 2 = (d + q) / 2 := by
    unfold kerrRadius; exact Real.sq_sqrt (by linarith)
  have h4 : kerrRadius a x ^ 4 = ((d + q) / 2) ^ 2 := by rw [← hr]; ring
  rw [h4, hr]; nlinarith [hq2]

/-- Exterior clauses: `g_00 < 0` and `g^00 < 0` for the registered Kerr-Schild matrix when `r > 2m > 0`. -/
theorem kerrSchild_clauses {m a : ℝ} {x : Space} (hm : 0 < m) (hr : 2 * m < kerrRadius a x) :
    kerrSchild m a x 0 0 < 0 ∧ ((kerrSchild m a x)⁻¹) 0 0 < 0 := by
  have hq := kerrRadius_quartic a x
  set r := kerrRadius a x with hrdef
  have r0 : 0 < r := by linarith
  set h := 2 * m * r ^ 3 / (r ^ 4 + a ^ 2 * x 2 ^ 2) with hh
  have den : 0 < r ^ 4 + a ^ 2 * x 2 ^ 2 := by positivity
  have h0 : 0 < h := by positivity
  have h1 : h < 1 := by
    rw [hh, div_lt_one den]
    nlinarith [mul_pos (sub_pos.mpr hr) (pow_pos r0 3), sq_nonneg (a * x 2)]
  set k1 := (r * x 0 + a * x 1) / (r ^ 2 + a ^ 2) with hk1
  set k2 := (r * x 1 - a * x 0) / (r ^ 2 + a ^ 2) with hk2
  set k3 := x 2 / r with hk3
  have s0 : 0 < r ^ 2 + a ^ 2 := by positivity
  have null : k1 ^ 2 + k2 ^ 2 + k3 ^ 2 = 1 := by
    rw [hk1, hk2, hk3]; field_simp
    linear_combination (-(r ^ 2 + a ^ 2)) * hq
  let W : Components := fun i j => minkowski i j - h * (![-1, k1, k2, k3] : Vector) i * (![-1, k1, k2, k3] : Vector) j
  have e : kerrSchild m a x =
      fun i j => minkowski i j + h * (![1, k1, k2, k3] : Vector) i * (![1, k1, k2, k3] : Vector) j := rfl
  have inv : kerrSchild m a x * W = 1 := by
    rw [e]; ext i j
    have mulap : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, ∀ i j, (A * B) i j =
        A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
      intro A B i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    refine (mulap _ _ i j).trans ?_
    clear_value h k1 k2 k3
    have n1 : k1 ^ 2 = 1 - k2 ^ 2 - k3 ^ 2 := by linarith
    fin_cases i <;> fin_cases j <;> simp [W, minkowski, Matrix.diagonal_apply] <;>
      ring_nf <;> (try rw [n1]) <;> (try rw [show k1 ^ 3 = k1 * k1 ^ 2 by ring, n1]) <;>
      (try rw [show k1 ^ 4 = k1 ^ 2 * k1 ^ 2 by ring, n1]) <;> (try ring)
  constructor
  · rw [e]; simp [minkowski]; linarith
  · rw [Matrix.inv_eq_right_inv inv]; simp [W, minkowski]; linarith

/-- The registered Kerr-Schild matrix is Lorentzian wherever `r > 0`: explicit frame `1 + (h/2) eta k k^T`. -/
theorem kerrSchild_lorentzian {m a : ℝ} {x : Space} (r0 : 0 < kerrRadius a x) :
    lorentzian (kerrSchild m a x) := by
  have hq := kerrRadius_quartic a x
  set r := kerrRadius a x with hrdef
  set h := 2 * m * r ^ 3 / (r ^ 4 + a ^ 2 * x 2 ^ 2) with hh
  set k1 := (r * x 0 + a * x 1) / (r ^ 2 + a ^ 2) with hk1
  set k2 := (r * x 1 - a * x 0) / (r ^ 2 + a ^ 2) with hk2
  set k3 := x 2 / r with hk3
  have s0 : 0 < r ^ 2 + a ^ 2 := by positivity
  have null : k1 ^ 2 + k2 ^ 2 + k3 ^ 2 = 1 := by
    rw [hk1, hk2, hk3]; field_simp
    linear_combination (-(r ^ 2 + a ^ 2)) * hq
  have e : kerrSchild m a x =
      fun i j => minkowski i j + h * (![1, k1, k2, k3] : Vector) i * (![1, k1, k2, k3] : Vector) j := rfl
  rw [e]
  clear_value h k1 k2 k3
  have n1 : k1 ^ 2 = 1 - k2 ^ 2 - k3 ^ 2 := by linarith
  have mulap : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, ∀ i j, (A * B) i j =
      A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := by
    intro A B i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  let E : Components := !![1 - h/2, -(h/2)*k1, -(h/2)*k2, -(h/2)*k3;
    (h/2)*k1, 1 + (h/2)*k1*k1, (h/2)*k1*k2, (h/2)*k1*k3;
    (h/2)*k2, (h/2)*k2*k1, 1 + (h/2)*k2*k2, (h/2)*k2*k3;
    (h/2)*k3, (h/2)*k3*k1, (h/2)*k3*k2, 1 + (h/2)*k3*k3]
  let E' : Components := !![1 + h/2, (h/2)*k1, (h/2)*k2, (h/2)*k3;
    -(h/2)*k1, 1 - (h/2)*k1*k1, -(h/2)*k1*k2, -(h/2)*k1*k3;
    -(h/2)*k2, -(h/2)*k2*k1, 1 - (h/2)*k2*k2, -(h/2)*k2*k3;
    -(h/2)*k3, -(h/2)*k3*k1, -(h/2)*k3*k2, 1 - (h/2)*k3*k3]
  have inv : E * E' = 1 := by
    ext i j
    refine (mulap _ _ i j).trans ?_
    fin_cases i <;> fin_cases j
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * (-1) * 1) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * (-1) * k1) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * (-1) * k2) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * (-1) * k3) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k1 * 1) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k1 * k1) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k1 * k2) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k1 * k3) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k2 * 1) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k2 * k1) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k2 * k2) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k2 * k3) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k3 * 1) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k3 * k1) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k3 * k2) * null
    · simp [E, E']; linear_combination (-(h ^ 2 / 4) * k3 * k3) * null
  refine ⟨E, Matrix.det_ne_zero_of_right_inverse inv, ?_⟩
  · ext i j
    refine Eq.trans ?_ (mulap _ _ i j).symm
    simp only [mulap]
    fin_cases i <;> fin_cases j
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * 1 * 1) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * 1 * k1) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * 1 * k2) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * 1 * k3) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k1 * 1) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k1 * k1) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k1 * k2) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k1 * k3) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k2 * 1) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k2 * k1) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k2 * k2) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k2 * k3) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k3 * 1) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k3 * k1) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k3 * k2) * null
    · simp [E, minkowski, Matrix.diagonal_apply]; linear_combination (-(h ^ 2 / 4) * k3 * k3) * null

theorem ks_clauses {m a : ℝ} {x : Space} (hm : 0 < m) (h : 2 * m < kerrRadius a x) :
    lorentzian (kerrSchild m a x) ∧ kerrSchild m a x 0 0 < 0 ∧ (kerrSchild m a x)⁻¹ 0 0 < 0 :=
  ⟨kerrSchild_lorentzian (by linarith), kerrSchild_clauses hm h⟩

end Data

end

end KerrPerfectFluid
