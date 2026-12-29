import KerrSource.Bridge.Scaled

/-! # Composition with an unknown law without loss, and weights that pay one derivative of the state

`Comp`: `E(s) = Σ E_n σ^n m̂^n` along a path on which `m̂ = m + (x - x₀)² q`. Here `E n` stands for `E_n σ^n` in the
coefficient algebra `A`.
`ck`: weights on `μ^k σ^j`. In the norm with these weights `∂_μ F` controls `(1 + |j|) F`. -/

open Set

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace ExB

/-! ## Composition -/

theorem gauss_int {c' : ℝ} (hc : 0 < c') : ∃ C > 0, ∀ (n : ℕ) (x0 : ℝ),
    ∫ x in (0:ℝ)..1, Real.exp (-(c' * n * (x - x0) ^ 2)) ≤ C / Real.sqrt (n + 1) := by
  refine ⟨1 + Real.sqrt (2 * Real.pi / c'), by positivity, fun n x0 => ?_⟩
  have hs : 0 < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ hs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hb : 0 < c' * n := by positivity
    have h1 : ∫ x in (0:ℝ)..1, Real.exp (-(c' * n * (x - x0) ^ 2)) ≤ Real.sqrt (Real.pi / (c' * n)) := by
      have e1 := intervalIntegral.integral_comp_sub_right (a := 0) (b := 1)
        (fun x : ℝ => Real.exp (-(c' * n) * x ^ 2)) x0
      simp only [neg_mul] at e1
      rw [e1, intervalIntegral.integral_of_le (by linarith), ← integral_gaussian]
      simp only [neg_mul]
      refine MeasureTheory.setIntegral_le_integral ?_ (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
      simpa only [neg_mul] using integrable_exp_neg_mul_sq hb
    calc _ ≤ Real.sqrt (Real.pi / (c' * n)) * Real.sqrt ((n:ℝ) + 1) := mul_le_mul_of_nonneg_right h1 hs.le
      _ = Real.sqrt (Real.pi / (c' * n) * ((n:ℝ) + 1)) := (Real.sqrt_mul (by positivity) _).symm
      _ ≤ Real.sqrt (2 * Real.pi / c') := by
          refine Real.sqrt_le_sqrt ?_
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hb hc]
          nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hc.le) (sub_nonneg.2 hn')]
      _ ≤ _ := by linarith

end ExB

end

end KerrPerfectFluid
