import Mathlib
/-! Positivity of the three coefficients in the decomposition of `X/(m-1)`: inequalities in `ℝ^{1,1}`. -/
set_option linter.unusedVariables false
namespace Ring5
/-- Reversed Cauchy-Schwarz inequality in `ℝ^{1,1}`. -/
theorem rcs {a0 a1 b0 b1 : ℝ} (ha : 0 ≤ a0) (hb : 0 ≤ b0) (h1 : a1 ^ 2 ≤ a0 ^ 2) (h2 : b1 ^ 2 ≤ b0 ^ 2) :
    0 ≤ a0 * b0 - a1 * b1 ∧ (a0 ^ 2 - a1 ^ 2) * (b0 ^ 2 - b1 ^ 2) ≤ (a0 * b0 - a1 * b1) ^ 2 := by
  constructor
  · have e1 : |a1| ≤ a0 := abs_le_of_sq_le_sq h1 ha
    have e2 : |b1| ≤ b0 := abs_le_of_sq_le_sq h2 hb
    have : a1 * b1 ≤ |a1| * |b1| := by rw [← abs_mul]; exact le_abs_self _
    have := mul_le_mul e1 e2 (abs_nonneg _) ha
    linarith
  · nlinarith [sq_nonneg (a0 * b1 - a1 * b0)]
/-- The data of the inequality. -/
structure Dt5 where
  (z k e M J n Y r C1 S1 C2 S2 β γ : ℝ)
  hz : 2 < z
  hk : k = z ^ 2 - 4
  he : e = 4 - M ^ 2 * z ^ 2
  he0 : 0 ≤ e
  hM : 0 < 1 + M
  hM1 : M ^ 2 < 1
  hM2 : M ^ 2 * z ^ 2 ≤ 4 * (1 + M) ^ 2
  hM3 : M * z ≤ 2
  hJ : 4 * J * (1 + M) = z * (4 * M * (1 + M) + e)
  hn : 0 < n
  hY : Y ^ 2 < n ^ 2
  hr : 0 < r
  hr2 : r ^ 2 = k * n ^ 2 + e * Y ^ 2
  hβ : 0 < β
  hγ : 0 < γ
  hC1 : 0 < C1
  h1 : C1 ^ 2 - S1 ^ 2 = β ^ 2
  hC2 : 0 < C2
  h2 : C2 ^ 2 - S2 ^ 2 = γ ^ 2
namespace Dt5
variable (D : Dt5)
def m0 : ℝ := D.z * D.r * D.C1
def m1 : ℝ := D.z * D.r * D.S1
theorem hk0 : 0 < D.k := by rw [D.hk]; nlinarith [D.hz]
theorem hz0 : 0 < D.z := by linarith [D.hz]
theorem hm0 : 0 < D.m0 := mul_pos (mul_pos D.hz0 D.hr) D.hC1
theorem hm : D.m0 ^ 2 - D.m1 ^ 2 = D.z ^ 2 * D.r ^ 2 * D.β ^ 2 := by
  rw [m0, m1]; linear_combination D.z ^ 2 * D.r ^ 2 * D.h1
/-- `⟨d, m̂ + σβ w g⟩` times `-4(1+M)/z` -/
def dd (σ : ℝ) : ℝ := D.M * (D.M * D.k * D.n * (D.m0 + σ * D.β * D.z ^ 2 * D.n) + D.e * D.Y * (D.m1 + σ * D.β * D.z ^ 2 * D.M * D.Y))
def a0 (σ : ℝ) : ℝ := D.m0 + σ * D.β * D.k * D.n
def a1 (σ : ℝ) : ℝ := -(D.M * D.m1) + σ * D.β * D.e * D.Y
theorem coef : D.M ^ 2 * D.z ^ 4 * (D.M ^ 2 * D.k * D.n ^ 2 + D.e * D.Y ^ 2) ≤ 16 * (1 + D.M) ^ 2 * D.r ^ 2 := by
  have h4 : D.M ^ 2 * D.z ^ 2 ≤ 4 * (1 + D.M) := by
    rcases le_or_gt 0 D.M with h | h
    · nlinarith [D.he, D.he0]
    · nlinarith [D.hM2, D.hM]
  have h0 : 0 ≤ D.M ^ 2 * D.z ^ 2 := by positivity
  have hA : 0 ≤ D.k * (16 * (1 + D.M) ^ 2 - (D.M ^ 2 * D.z ^ 2) ^ 2) := by
    refine mul_nonneg D.hk0.le ?_
    nlinarith [mul_self_nonneg (D.M ^ 2 * D.z ^ 2 + 4 * (1 + D.M)), mul_nonneg (sub_nonneg.2 h4) (add_nonneg h0 (by linarith [D.hM] : (0 : ℝ) ≤ 4 * (1 + D.M)))]
  have hB : 0 ≤ D.z ^ 2 * (1 - D.M ^ 2) * (16 * (1 + D.M) ^ 2 - 4 * (D.M ^ 2 * D.z ^ 2)) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [D.hM1])) (by linarith [D.hM2])
  have hY := D.hY
  have := add_nonneg (mul_nonneg hA (sub_nonneg.2 hY.le)) (mul_nonneg hB (sq_nonneg D.Y))
  rw [D.hr2]
  have e : 16 * (1 + D.M) ^ 2 * (D.k * D.n ^ 2 + D.e * D.Y ^ 2) - D.M ^ 2 * D.z ^ 4 * (D.M ^ 2 * D.k * D.n ^ 2 + D.e * D.Y ^ 2) =
      D.k * (16 * (1 + D.M) ^ 2 - (D.M ^ 2 * D.z ^ 2) ^ 2) * (D.n ^ 2 - D.Y ^ 2) + D.z ^ 2 * (1 - D.M ^ 2) * (16 * (1 + D.M) ^ 2 - 4 * (D.M ^ 2 * D.z ^ 2)) * D.Y ^ 2 := by
    rw [D.hk, D.he]; ring
  linarith
theorem W (σ : ℝ) (hσ : σ ^ 2 = 1) : D.z ^ 2 * D.dd σ ^ 2 ≤ 16 * (1 + D.M) ^ 2 * (D.r ^ 2 * (D.a0 σ ^ 2 - D.a1 σ ^ 2)) := by
  set x0 := D.m0 + σ * D.β * D.z ^ 2 * D.n with hx0
  set x1 := D.m1 + σ * D.β * D.z ^ 2 * D.M * D.Y with hx1
  have hw : 0 < D.z ^ 2 := by have := D.hz0; positivity
  have key : D.z ^ 2 * (D.a0 σ ^ 2 - D.a1 σ ^ 2) = D.k * x0 ^ 2 + D.e * x1 ^ 2 := by
    rw [hx0, hx1, a0, a1]
    have h := D.hm
    have hr2 := D.hr2
    rw [D.hk, D.he] at *
    linear_combination 4 * h + 4 * D.z ^ 2 * D.β ^ 2 * hr2
      + D.z ^ 2 * D.β ^ 2 * (D.z ^ 2 * (D.z ^ 2 - 4) * D.n ^ 2 * (-1) + (D.z ^ 2 - 4) ^ 2 * D.n ^ 2 - (4 - D.M ^ 2 * D.z ^ 2) ^ 2 * D.Y ^ 2 - (4 - D.M ^ 2 * D.z ^ 2) * D.z ^ 2 * D.M ^ 2 * D.Y ^ 2) * hσ
  have hq : 0 ≤ D.k * x0 ^ 2 + D.e * x1 ^ 2 := add_nonneg (mul_nonneg D.hk0.le (sq_nonneg _)) (mul_nonneg D.he0 (sq_nonneg _))
  have cs : (D.M * D.k * D.n * x0 + D.e * D.Y * x1) ^ 2 ≤ (D.M ^ 2 * D.k * D.n ^ 2 + D.e * D.Y ^ 2) * (D.k * x0 ^ 2 + D.e * x1 ^ 2) := by
    have := mul_nonneg (mul_nonneg D.hk0.le D.he0) (sq_nonneg (D.M * D.n * x1 - D.Y * x0))
    nlinarith
  have c := mul_le_mul_of_nonneg_right D.coef hq
  have : D.z ^ 2 * (D.z ^ 2 * D.dd σ ^ 2) ≤ D.z ^ 2 * (16 * (1 + D.M) ^ 2 * (D.r ^ 2 * (D.a0 σ ^ 2 - D.a1 σ ^ 2))) := by
    calc _ = D.M ^ 2 * D.z ^ 4 * (D.M * D.k * D.n * x0 + D.e * D.Y * x1) ^ 2 := by rw [dd]; ring
      _ ≤ D.M ^ 2 * D.z ^ 4 * ((D.M ^ 2 * D.k * D.n ^ 2 + D.e * D.Y ^ 2) * (D.k * x0 ^ 2 + D.e * x1 ^ 2)) := mul_le_mul_of_nonneg_left cs (by positivity)
      _ = D.M ^ 2 * D.z ^ 4 * (D.M ^ 2 * D.k * D.n ^ 2 + D.e * D.Y ^ 2) * (D.k * x0 ^ 2 + D.e * x1 ^ 2) := by ring
      _ ≤ 16 * (1 + D.M) ^ 2 * D.r ^ 2 * (D.k * x0 ^ 2 + D.e * x1 ^ 2) := c
      _ = _ := by rw [← key]; ring
  exact le_of_mul_le_mul_left this hw
theorem a0_pos (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : 0 < D.a0 σ := by
  have hk := D.hk0; have hn := D.hn; have hb := D.hβ; have hm := D.hm0; have hz := D.hz0; have hr := D.hr
  have p : 0 < D.β * D.k * D.n := by positivity
  rcases hσ with h | h <;> subst h
  · rw [a0]; linarith
  · have : (D.β * D.k * D.n) ^ 2 < D.m0 ^ 2 := by
      have h1 := D.hm
      have h2 : D.k * D.n ^ 2 ≤ D.r ^ 2 := by rw [D.hr2]; nlinarith [mul_nonneg D.he0 (sq_nonneg D.Y)]
      have h3 : D.k < D.z ^ 2 := by rw [D.hk]; linarith
      have h4 : D.k * (D.k * D.n ^ 2) < D.z ^ 2 * (D.k * D.n ^ 2) := mul_lt_mul_of_pos_right h3 (by positivity)
      have h5 : D.z ^ 2 * (D.k * D.n ^ 2) ≤ D.z ^ 2 * D.r ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h6 : D.β ^ 2 * (D.k * (D.k * D.n ^ 2)) < D.β ^ 2 * (D.z ^ 2 * D.r ^ 2) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      nlinarith [sq_nonneg D.m1]
    have := lt_of_pow_lt_pow_left₀ 2 hm.le this
    rw [a0]; linarith
/-- `⟨ê, a⟩ ≥ γ |⟨d, a'⟩|` -/
theorem ea (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : |D.γ * (D.z * D.dd σ)| ≤ 4 * (1 + D.M) * (D.r * (D.C2 * D.a0 σ - D.S2 * D.a1 σ)) := by
  have hs : σ ^ 2 = 1 := by rcases hσ with h | h <;> subst h <;> norm_num
  have w := D.W σ hs
  have h0 := D.a0_pos σ hσ
  have hM := D.hM; have hr := D.hr; have hg := D.hγ
  have hh : 0 ≤ D.r ^ 2 * (D.a0 σ ^ 2 - D.a1 σ ^ 2) := by
    have : 0 ≤ 16 * (1 + D.M) ^ 2 * (D.r ^ 2 * (D.a0 σ ^ 2 - D.a1 σ ^ 2)) := le_trans (by positivity) w
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have h1 : D.a1 σ ^ 2 ≤ D.a0 σ ^ 2 := by
    have := nonneg_of_mul_nonneg_right hh (by positivity)
    linarith
  have h2 : D.S2 ^ 2 ≤ D.C2 ^ 2 := by nlinarith [D.h2, sq_nonneg D.γ]
  obtain ⟨q1, q2⟩ := rcs D.hC2.le h0.le h2 h1
  rw [D.h2] at q2
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc (D.γ * (D.z * D.dd σ)) ^ 2 = D.γ ^ 2 * (D.z ^ 2 * D.dd σ ^ 2) := by ring
    _ ≤ D.γ ^ 2 * (16 * (1 + D.M) ^ 2 * (D.r ^ 2 * (D.a0 σ ^ 2 - D.a1 σ ^ 2))) := mul_le_mul_of_nonneg_left w (by positivity)
    _ = 16 * (1 + D.M) ^ 2 * D.r ^ 2 * (D.γ ^ 2 * (D.a0 σ ^ 2 - D.a1 σ ^ 2)) := by ring
    _ ≤ 16 * (1 + D.M) ^ 2 * D.r ^ 2 * (D.C2 * D.a0 σ - D.S2 * D.a1 σ) ^ 2 := mul_le_mul_of_nonneg_left q2 (by positivity)
    _ = _ := by ring
theorem S1C1 : D.m1 ^ 2 ≤ D.m0 ^ 2 := by have := D.hm; nlinarith [sq_nonneg (D.z * D.r * D.β)]
/-- general lower bound `n m0 - s Y m1 ≥ β r²` for `|s| ≤ |M|` -/
theorem hmh (s : ℝ) (hs : s ^ 2 ≤ D.M ^ 2) : D.β * D.r ^ 2 ≤ D.n * D.m0 - s * D.Y * D.m1 := by
  have hY := D.hY; have hM1 := D.hM1
  have b1 : (s * D.Y) ^ 2 ≤ D.M ^ 2 * D.Y ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have b2 : D.M ^ 2 * D.Y ^ 2 ≤ D.Y ^ 2 := by nlinarith [sq_nonneg D.Y]
  obtain ⟨q1, q2⟩ := rcs D.hn.le D.hm0.le (by linarith : (s * D.Y) ^ 2 ≤ D.n ^ 2) D.S1C1
  rw [D.hm] at q2
  have w : D.r ^ 2 ≤ D.z ^ 2 * (D.n ^ 2 - (s * D.Y) ^ 2) := by
    have : D.z ^ 2 * (D.n ^ 2 - D.M ^ 2 * D.Y ^ 2) = D.r ^ 2 + 4 * (D.n ^ 2 - D.Y ^ 2) := by rw [D.hr2, D.hk, D.he]; ring
    have := mul_le_mul_of_nonneg_left (sub_le_sub_left b1 (D.n ^ 2)) (sq_nonneg D.z)
    linarith
  refine le_of_sq_le_sq ?_ q1
  calc (D.β * D.r ^ 2) ^ 2 = D.r ^ 2 * D.β ^ 2 * D.r ^ 2 := by ring
    _ ≤ D.r ^ 2 * D.β ^ 2 * (D.z ^ 2 * (D.n ^ 2 - (s * D.Y) ^ 2)) := mul_le_mul_of_nonneg_left w (by positivity)
    _ = (D.n ^ 2 - (s * D.Y) ^ 2) * (D.z ^ 2 * D.r ^ 2 * D.β ^ 2) := by ring
    _ ≤ _ := q2
/-- `⟨ê, m̂⟩ ≥ γ β z r²` -/
theorem em : D.γ * D.β * D.z * D.r ^ 2 ≤ D.r * (D.C2 * D.m0 + D.S2 * D.M * D.m1) := by
  have hM1 := D.hM1; have hz := D.hz0; have hr := D.hr; have hb := D.hβ; have hg := D.hγ
  have b : (-(D.M * D.m1)) ^ 2 ≤ D.m1 ^ 2 := by rw [neg_sq, mul_pow]; nlinarith [sq_nonneg D.m1]
  have h2 : D.S2 ^ 2 ≤ D.C2 ^ 2 := by nlinarith [D.h2, sq_nonneg D.γ]
  obtain ⟨q1, q2⟩ := rcs D.hC2.le D.hm0.le h2 (b.trans D.S1C1)
  rw [D.h2] at q2
  have : D.γ * D.β * D.z * D.r ≤ D.C2 * D.m0 - D.S2 * -(D.M * D.m1) := by
    refine le_of_sq_le_sq ?_ q1
    calc (D.γ * D.β * D.z * D.r) ^ 2 = D.γ ^ 2 * (D.m0 ^ 2 - D.m1 ^ 2) := by rw [D.hm]; ring
      _ ≤ D.γ ^ 2 * (D.m0 ^ 2 - (-(D.M * D.m1)) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := q2
  calc _ = D.r * (D.γ * D.β * D.z * D.r) := by ring
    _ ≤ D.r * (D.C2 * D.m0 - D.S2 * -(D.M * D.m1)) := mul_le_mul_of_nonneg_left this hr.le
    _ = _ := by ring
/-! The three quadratic forms; `a = ρ(s₁-t)`, `τ = t₁-t`. -/
def q0 (a τ : ℝ) : ℝ := a * τ * ((D.r * D.C2 + D.z * D.n * D.γ) * (D.m0 - D.k * D.n * D.β) - (D.r * D.S2 - D.z * D.M * D.Y * D.γ) * (-(D.M * D.m1) - D.e * D.Y * D.β))
  - 2 * τ ^ 2 * D.γ * (D.n * (D.m0 - D.k * D.n * D.β) + D.Y * (-(D.M * D.m1) - D.e * D.Y * D.β))
  + D.β * D.γ * (4 * (τ ^ 2 + a ^ 2) * (D.n ^ 2 - D.Y ^ 2) - 4 * (a * τ) * D.z * (D.n ^ 2 - D.M * D.Y ^ 2))
def q2 (a τ : ℝ) : ℝ := a * τ * ((D.r * D.C2 - D.z * D.n * D.γ) * (D.m0 + D.k * D.n * D.β) - (D.r * D.S2 + D.z * D.M * D.Y * D.γ) * (-(D.M * D.m1) + D.e * D.Y * D.β))
  + 2 * a ^ 2 * D.γ * (D.n * (D.m0 + D.k * D.n * D.β) + D.Y * (-(D.M * D.m1) + D.e * D.Y * D.β))
  + D.β * D.γ * (4 * (τ ^ 2 + a ^ 2) * (D.n ^ 2 - D.Y ^ 2) - 4 * (a * τ) * D.z * (D.n ^ 2 - D.M * D.Y ^ 2))
def q1 (a τ : ℝ) : ℝ := (τ ^ 2 + a ^ 2) * (D.β * D.γ * D.z ^ 3 * (D.n ^ 2 - D.M ^ 3 * D.Y ^ 2) + D.r * (D.C2 * D.m0 + D.S2 * D.M * D.m1))
  + (a ^ 2 - τ ^ 2) * (D.γ * D.z * (D.n * D.m0 - D.M ^ 2 * D.Y * D.m1) + D.β * D.r * (D.C2 * D.k * D.n - D.S2 * D.e * D.Y))
  - 8 * (a * τ) * D.β * D.γ * ((D.z ^ 2 - 2) * D.n ^ 2 - 2 * D.Y ^ 2 + D.e * D.Y ^ 2)
variable {D} {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ)
include ha hτ
theorem q0_nonneg (h1 : 2 * τ ≤ D.J * a) (h2 : 0 ≤ τ ^ 2 - D.J * (a * τ) + a ^ 2) : 0 ≤ D.q0 a τ := by
  have hM := D.hM
  have E := (abs_le.1 (D.ea (-1) (Or.inr rfl))).1
  have H := D.hmh D.M le_rfl
  have e : 4 * (1 + D.M) * D.q0 a τ = a * τ * (4 * (1 + D.M) * (D.r * (D.C2 * D.a0 (-1) - D.S2 * D.a1 (-1))) + D.γ * (D.z * D.dd (-1)))
      + 4 * (1 + D.M) * (τ * D.γ * (D.J * a - 2 * τ) * (D.n * D.m0 - D.M * D.Y * D.m1 - D.β * D.r ^ 2))
      + 4 * (1 + D.M) * (4 * D.β * D.γ * (τ ^ 2 - D.J * (a * τ) + a ^ 2) * (D.n ^ 2 - D.Y ^ 2)) := by
    have hJ := D.hJ
    rw [q0, a0, a1, dd, D.hr2, D.hk, D.he]; rw [D.he] at hJ
    linear_combination (-(τ * D.γ * a * (D.n * D.m0 - D.M * D.Y * D.m1 - D.β * ((D.z ^ 2 - 4) * D.n ^ 2 + (4 - D.M ^ 2 * D.z ^ 2) * D.Y ^ 2)))
      + 4 * D.β * D.γ * (a * τ) * (D.n ^ 2 - D.Y ^ 2)) * hJ
  have hb := D.hβ; have hg := D.hγ; have hY := D.hY
  have : 0 ≤ 4 * (1 + D.M) * D.q0 a τ := by
    rw [e]
    refine add_nonneg (add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))))
      (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) h2) (by linarith)))
  exact nonneg_of_mul_nonneg_right this (by positivity)
theorem q2_nonneg (h1 : D.J * τ ≤ 2 * a) (h2 : 0 ≤ τ ^ 2 - D.J * (a * τ) + a ^ 2) : 0 ≤ D.q2 a τ := by
  have hM := D.hM
  have E := (abs_le.1 (D.ea 1 (Or.inl rfl))).2
  have H := D.hmh D.M le_rfl
  have hb := D.hβ; have hg := D.hγ; have hY := D.hY; have hr := D.hr
  have e : 4 * (1 + D.M) * D.q2 a τ = a * τ * (4 * (1 + D.M) * (D.r * (D.C2 * D.a0 1 - D.S2 * D.a1 1)) - D.γ * (D.z * D.dd 1))
      + 4 * (1 + D.M) * (a * D.γ * (2 * a - D.J * τ) * (D.n * D.m0 - D.M * D.Y * D.m1 + D.β * D.r ^ 2))
      + 4 * (1 + D.M) * (4 * D.β * D.γ * (τ ^ 2 - D.J * (a * τ) + a ^ 2) * (D.n ^ 2 - D.Y ^ 2)) := by
    have hJ := D.hJ
    rw [q2, a0, a1, dd, D.hr2, D.hk, D.he]; rw [D.he] at hJ
    linear_combination ((τ * D.γ * a * (D.n * D.m0 - D.M * D.Y * D.m1 + D.β * ((D.z ^ 2 - 4) * D.n ^ 2 + (4 - D.M ^ 2 * D.z ^ 2) * D.Y ^ 2)))
      + 4 * D.β * D.γ * (a * τ) * (D.n ^ 2 - D.Y ^ 2)) * hJ
  have hh : 0 ≤ D.β * D.r ^ 2 := by positivity
  have : 0 ≤ 4 * (1 + D.M) * D.q2 a τ := by
    rw [e]
    refine add_nonneg (add_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))))
      (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) h2) (by linarith)))
  exact nonneg_of_mul_nonneg_right this (by positivity)
set_option maxHeartbeats 1000000 in
theorem q1_pos (h1 : τ ≤ a) : 0 < D.q1 a τ := by
  have hM := D.hM; have hM1 := D.hM1
  have E := (abs_nonneg _).trans (D.ea 1 (Or.inl rfl))
  have E' : 0 ≤ D.r * (D.C2 * D.a0 1 - D.S2 * D.a1 1) := nonneg_of_mul_nonneg_right E (by positivity)
  have H := D.hmh (D.M ^ 2) (by nlinarith [sq_nonneg D.M])
  have F := D.em
  have hb := D.hβ; have hg := D.hγ; have hY := D.hY; have hr := D.hr; have hz := D.hz0; have hz2 := D.hz; have hn := D.hn
  have st : 0 ≤ a ^ 2 - τ ^ 2 := by nlinarith
  set Br := D.z ^ 3 * (D.n ^ 2 - D.M ^ 3 * D.Y ^ 2) + D.z * D.r ^ 2 with hBr
  have e : D.q1 a τ = 2 * τ ^ 2 * (D.r * (D.C2 * D.m0 + D.S2 * D.M * D.m1) - D.γ * D.β * D.z * D.r ^ 2)
      + (a ^ 2 - τ ^ 2) * (D.r * (D.C2 * D.a0 1 - D.S2 * D.a1 1) + D.γ * D.z * (D.n * D.m0 - D.M ^ 2 * D.Y * D.m1 - D.β * D.r ^ 2))
      + D.β * D.γ * ((a - τ) ^ 2 * Br + 2 * (a * τ) * (Br - 4 * ((D.z ^ 2 - 2) * D.n ^ 2 - 2 * D.Y ^ 2 + D.e * D.Y ^ 2))) := by
    rw [q1, a0, a1, hBr]; ring
  have hM3 : D.M ^ 3 ≤ 1 := by
    have : D.M ≤ 1 := by nlinarith
    nlinarith [sq_nonneg D.M]
  have hB0 : 0 < Br := by
    have : D.M ^ 3 * D.Y ^ 2 ≤ D.Y ^ 2 := by nlinarith [sq_nonneg D.Y]
    have : 0 < D.z ^ 3 * (D.n ^ 2 - D.M ^ 3 * D.Y ^ 2) := mul_pos (by positivity) (by linarith)
    have : 0 < D.z * D.r ^ 2 := by positivity
    rw [hBr]; linarith
  have hB1 : 0 < Br - 4 * ((D.z ^ 2 - 2) * D.n ^ 2 - 2 * D.Y ^ 2 + D.e * D.Y ^ 2) := by
    have : Br - 4 * ((D.z ^ 2 - 2) * D.n ^ 2 - 2 * D.Y ^ 2 + D.e * D.Y ^ 2) =
        2 * (D.z - 2) * (D.z ^ 2 - 2) * D.n ^ 2 + D.Y ^ 2 * (4 * (D.z - 2) - D.z ^ 2 * D.M ^ 2 * (D.z * (1 + D.M) - 4)) := by
      rw [hBr, D.hr2, D.hk, D.he]; ring
    rw [this]
    have p1 : 0 < 2 * (D.z - 2) * (D.z ^ 2 - 2) * D.n ^ 2 := by
      have : 0 < D.z - 2 := by linarith
      have : 0 < D.z ^ 2 - 2 := by nlinarith
      positivity
    have p2 : 0 ≤ 4 * (D.z - 2) - D.z ^ 2 * D.M ^ 2 * (D.z * (1 + D.M) - 4) := by
      have w0 : 0 ≤ D.z ^ 2 * D.M ^ 2 := by positivity
      have w4 : D.z ^ 2 * D.M ^ 2 ≤ 4 := by have := D.he; have := D.he0; linarith
      rcases le_or_gt (D.z * (1 + D.M)) 4 with h | h
      · have p := mul_nonneg w0 (sub_nonneg.2 h)
        linarith
      · have := D.hM3
        have p := mul_le_mul_of_nonneg_right w4 (by linarith : (0 : ℝ) ≤ D.z * (1 + D.M) - 4)
        linarith
    exact add_pos_of_pos_of_nonneg p1 (mul_nonneg (sq_nonneg _) p2)
  rw [e]
  have t1 : 0 ≤ 2 * τ ^ 2 * (D.r * (D.C2 * D.m0 + D.S2 * D.M * D.m1) - D.γ * D.β * D.z * D.r ^ 2) := mul_nonneg (by positivity) (by linarith)
  have t2 : 0 ≤ (a ^ 2 - τ ^ 2) * (D.r * (D.C2 * D.a0 1 - D.S2 * D.a1 1) + D.γ * D.z * (D.n * D.m0 - D.M ^ 2 * D.Y * D.m1 - D.β * D.r ^ 2)) :=
    mul_nonneg st (add_nonneg E' (mul_nonneg (by positivity) (by linarith)))
  have t3 : 0 < (a - τ) ^ 2 * Br + 2 * (a * τ) * (Br - 4 * ((D.z ^ 2 - 2) * D.n ^ 2 - 2 * D.Y ^ 2 + D.e * D.Y ^ 2)) := by
    rcases hτ.eq_or_lt with h | h
    · rw [← h]; simp only [sub_zero, mul_zero, zero_mul, add_zero]; positivity
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by positivity) hB1)
  have t4 := mul_pos (mul_pos hb hg) t3
  linarith
end Dt5
end Ring5
