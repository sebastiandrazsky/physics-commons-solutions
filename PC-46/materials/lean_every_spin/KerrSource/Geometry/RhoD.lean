import KerrSource.Geometry.Data
import KerrSource.Geometry.Rho

/-! # `Data.rho` for a general spin: consequences of `KerrSource/Geometry/Rho.lean`

Everything holds at a point with `hp : 0 ≤ p.1` and `hκ : |d.ka| < P² + y Q²`; `Small` gives `hκ` on the collar (`Data.Small.ka_lt`). -/

open scoped ContDiff

namespace KerrPerfectFluid

noncomputable section

namespace Data

variable {d : Data} {δ ε : ℝ} {p : Pt}

private theorem X_nn (d : Data) (hp : 0 ≤ p.1) : 0 ≤ p.1 * d.Q p ^ 2 := mul_nonneg hp (sq_nonneg _)

theorem rho_pos (hκ : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2) : 0 < d.rho p := rhoF_pos hκ

theorem rho_quartic (hp : 0 ≤ p.1) (hκ : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2) :
    p.1 * d.Q p ^ 2 * d.rho p ^ 2 = (d.rho p ^ 2 + d.ka) * (d.rho p ^ 2 - d.P p ^ 2) := rhoF_quartic (X_nn d hp) hκ

theorem rho_add_pos (hκ : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2) : 0 < d.rho p ^ 2 + d.ka := rhoF_add_pos hκ

theorem rho_lower (hp : 0 ≤ p.1) (hκ : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2) :
    d.P p ^ 2 + p.1 * d.Q p ^ 2 - |d.ka| ≤ d.rho p ^ 2 := rhoF_lower (X_nn d hp) hκ

theorem rho_H_pos (hp : 0 ≤ p.1) (hκ : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2) : 0 < d.rho p ^ 4 + d.ka * d.P p ^ 2 :=
  rhoF_H_pos (X_nn d hp) hκ

/-- The root is unique outside the horizon. -/
theorem rho_unique {r : ℝ} (hp : 0 ≤ p.1) (hr : 0 < r) (hΔ : 0 < r ^ 2 + d.ka)
    (h : p.1 * d.Q p ^ 2 * r ^ 2 = (r ^ 2 + d.ka) * (r ^ 2 - d.P p ^ 2)) : d.rho p = r :=
  rhoF_unique (X_nn d hp) hr hΔ h

/-- On the axis `rho = |P|`. -/
theorem rho_axis (h0 : p.1 = 0) (hκ : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2) : d.rho p ^ 2 = d.P p ^ 2 := by
  have h := rho_quartic h0.ge hκ
  rw [h0, zero_mul, zero_mul] at h
  have := (mul_eq_zero.1 h.symm).resolve_left (rho_add_pos hκ).ne'
  linarith

/-- The numerator of `F_K` and `E_K`. -/
theorem NK_pos (hκ : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2) (hM : d.M ^ 2 < d.rho p ^ 2) :
    0 < d.rho p ^ 4 - d.M ^ 2 * d.rho p ^ 2 + d.a ^ 2 * d.P p ^ 2 := by
  have h1 := mul_pos (pow_pos (rho_pos hκ) 2) (sub_pos.2 hM)
  have h2 : 0 ≤ d.a ^ 2 * d.P p ^ 2 := by positivity
  linarith

/-- The denominator of `a_K` against the numerator of `F_K`. -/
theorem GK_eq (hp : 0 ≤ p.1) (hκ : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2) :
    ((d.rho p ^ 2 + d.ka) ^ 2 - d.a ^ 2 * p.1 * d.Q p ^ 2) * d.rho p ^ 2 =
      (d.rho p ^ 4 - d.M ^ 2 * d.rho p ^ 2 + d.a ^ 2 * d.P p ^ 2) * (d.rho p ^ 2 + d.ka) := by
  have h := rho_quartic hp hκ
  have e : d.ka = d.a ^ 2 - d.M ^ 2 := rfl
  rw [e] at h ⊢
  linear_combination (-d.a ^ 2) * h

theorem GK_pos (hp : 0 ≤ p.1) (hκ : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2) (hM : d.M ^ 2 < d.rho p ^ 2) :
    0 < (d.rho p ^ 2 + d.ka) ^ 2 - d.a ^ 2 * p.1 * d.Q p ^ 2 := by
  have h := mul_pos (NK_pos hκ hM) (rho_add_pos hκ)
  rw [← GK_eq hp hκ] at h
  exact pos_of_mul_pos_left h (sq_nonneg _)

theorem DK_pos (hκ : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2) (hM : 0 < d.M) :
    0 < d.rho p ^ 2 * (d.rho p + d.M) ^ 2 + d.a ^ 2 * d.P p ^ 2 := by
  have := rho_pos hκ
  positivity

/-! ### The condition from `Small` -/

theorem Small.M_sq_le (hs : d.Small δ ε) (hM : 0 < d.M) (hε : ε ≤ 1 / 100) : d.M ^ 2 ≤ 1 / 10000 := by
  have := hs.M_le
  nlinarith

theorem Small.a_sq_le (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) : d.a ^ 2 ≤ 1 / 10000 := by
  have h := abs_le.1 (hs.a_le.trans hε)
  nlinarith

theorem Small.ka_le (hs : d.Small δ ε) (hM : 0 < d.M) (hε : ε ≤ 1 / 100) : |d.ka| ≤ 1 / 10000 := by
  have h1 := hs.M_sq_le hM hε
  have h2 := hs.a_sq_le hε
  rw [ka, abs_le]
  constructor <;> nlinarith [sq_nonneg d.M, sq_nonneg d.a]

/-- `P² + y Q²` is about `y + z²` on the collar. -/
theorem Small.S_ge (hs : d.Small δ ε) (hδ : δ ≤ 1 / 2) (hε : ε ≤ 1 / 100) (hp : 0 ≤ p.1)
    (h1 : |p.1 + p.2 ^ 2 - 1| ≤ δ) : 98 / 100 * (p.1 + p.2 ^ 2) - 3 / 100 ≤ d.P p ^ 2 + p.1 * d.Q p ^ 2 := by
  obtain ⟨c1, c2, -⟩ := hs.collar p hp h1
  rw [abs_le] at c1 c2
  have hz : p.2 ^ 2 ≤ 3 / 2 := by linarith [(abs_le.1 h1).2]
  have hz' : |p.2| ≤ 5 / 4 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have hQ : 98 / 100 ≤ d.Q p ^ 2 := by nlinarith
  have hyQ : 98 / 100 * p.1 ≤ p.1 * d.Q p ^ 2 := by nlinarith
  have h2 : |p.2 * (d.P p - p.2)| ≤ 5 / 4 * (1 / 100) := by
    rw [abs_mul]
    exact mul_le_mul hz' (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
  have h3 := (abs_le.1 h2).1
  have e : d.P p ^ 2 = p.2 ^ 2 + 2 * (p.2 * (d.P p - p.2)) + (d.P p - p.2) ^ 2 := by ring
  linarith [sq_nonneg (d.P p - p.2), sq_nonneg p.2]

/-- The condition `hκ` and `M < rho` on the collar. -/
theorem Small.ka_lt (hs : d.Small δ ε) (hM : 0 < d.M) (hδ : δ ≤ 1 / 2) (hε : ε ≤ 1 / 100) (hp : 0 ≤ p.1)
    (h1 : |p.1 + p.2 ^ 2 - 1| ≤ δ) : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2 ∧ d.M ^ 2 < d.rho p ^ 2 := by
  have h2 := hs.S_ge hδ hε hp h1
  have h3 := hs.ka_le hM hε
  have h4 := (abs_le.1 h1).1
  have h5 : |d.ka| < d.P p ^ 2 + p.1 * d.Q p ^ 2 := by linarith
  exact ⟨h5, by linarith [rho_lower hp h5, hs.M_sq_le hM hε]⟩

end Data

end

end KerrPerfectFluid
