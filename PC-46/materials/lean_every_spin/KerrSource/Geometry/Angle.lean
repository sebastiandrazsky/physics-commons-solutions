import KerrSource.Geometry.Misc

/-! The angle `∫ dx/(x²+σ)` of the Kerr-Schild chart for `a ≠ M`, smooth in `(x, σ)` across `σ = 0`. -/

open scoped ContDiff

namespace KerrPerfectFluid

noncomputable section

def angG (q : ℝ) : ℝ := Real.smoothTransition (4 * q - 1) / q
theorem angG_smooth : ContDiff ℝ ∞ angG := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases h : q = 0
  · have : angG =ᶠ[nhds q] fun _ => 0 := by
      filter_upwards [(isOpen_Iio (a := (1/4:ℝ))).mem_nhds (show q < 1/4 by rw [h]; norm_num)] with r hr
      have : (4:ℝ) * r - 1 ≤ 0 := by have : r < 1/4 := hr; linarith
      simp [angG, Real.smoothTransition.zero_of_nonpos this]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp q (by fun_prop)).div contDiffAt_id h
theorem angG_eq {q : ℝ} (h : 1 / 2 ≤ q) : angG q = 1 / q := by
  rw [angG, Real.smoothTransition.one_of_one_le (by linarith)]
/-- `∫_1^x ds/(s²+σ)` near `σ = 0`. -/
def ang (p : ℝ × ℝ) : ℝ := ∫ τ in (0:ℝ)..1, (p.1 - 1) * angG ((1 + τ * (p.1 - 1)) ^ 2 + p.2)
theorem ang_smooth : ContDiff ℝ ∞ ang :=
  contDiff_param (E := ℝ × ℝ) (g := fun q : ℝ × (ℝ × ℝ) => (q.2.1 - 1) * angG ((1 + q.1 * (q.2.1 - 1)) ^ 2 + q.2.2))
    (ContDiff.mul (by fun_prop) (angG_smooth.comp (by fun_prop)))
theorem ang_deriv {x σ : ℝ} (h : 1 / 2 ≤ x ^ 2 + σ) : HasDerivAt (fun x => ang (x, σ)) (1 / (x ^ 2 + σ)) x := by
  have e : (fun x => ang (x, σ)) = fun x => ∫ s in (1:ℝ)..x, angG (s ^ 2 + σ) := funext fun x => by
    have := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1) (f := fun s => angG (s ^ 2 + σ)) (c := x - 1) (d := 1)
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at this
    rw [← this, ang, ← intervalIntegral.integral_const_mul]
    simp only [mul_comm (x - 1)]
  have hc : Continuous fun s : ℝ => angG (s ^ 2 + σ) := angG_smooth.continuous.comp (by fun_prop)
  rw [e, ← angG_eq h]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

end

end KerrPerfectFluid
