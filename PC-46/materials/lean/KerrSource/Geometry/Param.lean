import KerrSource.Geometry.Data
import KerrSource.Geometry.Misc

/-! # Division by `y`, vertical potential, gradient on `S`. -/

open scoped ContDiff

namespace KerrPerfectFluid

noncomputable section

def divY (N : Pt → ℝ) (p : Pt) : ℝ := ∫ t in (0:ℝ)..1, dy N (t * p.1, p.2)
def vert (f : Pt → ℝ) (p : Pt) : ℝ :=
  -(1 / 2) * (1 - p.2 ^ 2 - p.1) * ∫ t in (0:ℝ)..1, f (p.1 + t * (1 - p.2 ^ 2 - p.1), p.2)

variable {f N : Pt → ℝ}

theorem dy_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dy f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
theorem dz_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dz f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dy_dz (h : ContDiff ℝ ∞ f) (p : Pt) : dy (dz f) p = dz (dy f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  have hs : IsSymmSndFDerivAt ℝ f p := h.contDiffAt.isSymmSndFDerivAt (by simp)
  have e : ∀ v w : Pt, fderiv ℝ (fun q => fderiv ℝ f q v) p w = fderiv ℝ (fderiv ℝ f) p w v := by
    intro v w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  show fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) = fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [e, e]; exact hs.eq _ _

theorem line_y (h : DifferentiableAt ℝ f p) : HasDerivAt (fun s => f (s, p.2)) (dy f p) p.1 := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, p.2) : Pt)) (1, 0) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact HasFDerivAt.comp_hasDerivAt p.1 (h.hasFDerivAt) h1

theorem divY_smooth (h : ContDiff ℝ ∞ N) : ContDiff ℝ ∞ (divY N) :=
  contDiff_param (E := Pt) (g := fun q : ℝ × Pt => dy N (q.1 * q.2.1, q.2.2)) ((dy_smooth h).comp (by fun_prop))

theorem divY_eq (h : ContDiff ℝ ∞ N) (p : Pt) : N p = N (0, p.2) + p.1 * divY N p := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => N (t * p.1, p.2)) (p.1 * dy N (t * p.1, p.2)) t := by
    intro t _
    have h1 := line_y (p := (t * p.1, p.2)) (h.differentiable (by simp) _)
    have h2 : HasDerivAt (fun t : ℝ => t * p.1) p.1 t := by simpa using (hasDerivAt_id t).mul_const p.1
    exact (h1.comp t h2).congr_deriv (mul_comm _ _)
  have hc : Continuous fun t : ℝ => p.1 * dy N (t * p.1, p.2) :=
    continuous_const.mul ((dy_smooth h).continuous.comp (by fun_prop))
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at this
  simp only [one_mul, zero_mul] at this
  unfold divY
  rw [this]; ring

theorem divY_zero (z : ℝ) : divY N (0, z) = dy N (0, z) := by simp [divY]

theorem inner_smooth (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : Pt => ∫ t in (0:ℝ)..1, f (p.1 + t * (1 - p.2 ^ 2 - p.1), p.2) :=
  contDiff_param (E := Pt) (g := fun q : ℝ × Pt => f (q.2.1 + q.1 * (1 - q.2.2 ^ 2 - q.2.1), q.2.2))
    (h.comp (by fun_prop))

theorem vert_smooth (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (vert f) :=
  ContDiff.mul (by fun_prop) (inner_smooth h)

theorem vert_eq (p : Pt) : vert f p = -(1 / 2) * ∫ s in p.1..(1 - p.2 ^ 2), f (s, p.2) := by
  have := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1) (f := fun s => f (s, p.2))
    (c := 1 - p.2 ^ 2 - p.1) (d := p.1)
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at this
  rw [← this, vert, mul_assoc]
  simp only [mul_comm (1 - p.2 ^ 2 - p.1)]

theorem vert_dy (h : ContDiff ℝ ∞ f) (p : Pt) : dy (vert f) p = f p / 2 := by
  have h1 := line_y (p := p) ((vert_smooth h).differentiable (by simp) p)
  have hc : Continuous fun s : ℝ => f (s, p.2) := h.continuous.comp (by fun_prop)
  have h2 : HasDerivAt (fun y => ∫ s in y..(1 - p.2 ^ 2), f (s, p.2)) (-f p) p.1 :=
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h3 : HasDerivAt (fun y => vert f (y, p.2)) (-(1 / 2) * -f p) p.1 := by
    simpa only [vert_eq] using h2.const_mul (-(1 / 2))
  rw [h1.unique h3]; ring

theorem vert_S (h : ContDiff ℝ ∞ f) {p : Pt} (hp : p.1 + p.2 ^ 2 = 1) (h0 : f p = 0) :
    vert f p = 0 ∧ fderiv ℝ (vert f) p = 0 := by
  have e : 1 - p.2 ^ 2 - p.1 = 0 := by linarith
  refine ⟨by simp [vert, e], ?_⟩
  have hI : (∫ t in (0:ℝ)..1, f (p.1 + t * (1 - p.2 ^ 2 - p.1), p.2)) = 0 := by simp [e, h0]
  have h1 : HasFDerivAt (fun p : Pt => -(1 / 2) * (1 - p.2 ^ 2 - p.1)) _ p :=
    (by fun_prop : Differentiable ℝ fun p : Pt => -(1 / 2) * (1 - p.2 ^ 2 - p.1)).differentiableAt.hasFDerivAt
  have h2 := ((inner_smooth h).differentiable (by simp) p).hasFDerivAt
  have h3 := (h1.mul h2).fderiv
  rw [hI, e, mul_zero, zero_smul, zero_smul, add_zero] at h3
  exact h3

theorem grad_of_rad (h : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → DifferentiableAt ℝ N p)
    (h0 : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → N p = 0 ∧ rad N p = 0) {p : Pt} (hp : 0 < p.1)
    (hS : p.1 + p.2 ^ 2 = 1) : dy N p = 0 ∧ dz N p = 0 := by
  have hγ : HasDerivAt (fun z : ℝ => ((1 - z ^ 2, z) : Pt)) (-(2 * p.2), 1) p.2 := by
    have := ((hasDerivAt_pow 2 p.2).const_sub 1).prodMk (hasDerivAt_id p.2)
    simpa using this
  have hpe : ((1 - p.2 ^ 2, p.2) : Pt) = p := Prod.ext (by simp; linarith) rfl
  have h1 : HasDerivAt (fun z : ℝ => N (1 - z ^ 2, z)) (fderiv ℝ N p (-(2 * p.2), 1)) p.2 := by
    refine HasFDerivAt.comp_hasDerivAt p.2 ?_ hγ
    rw [hpe]; exact (h p hp.le hS).hasFDerivAt
  have h2 : (fun z : ℝ => N (1 - z ^ 2, z)) =ᶠ[nhds p.2] fun _ => 0 := by
    have : ∀ᶠ z in nhds p.2, 0 < 1 - z ^ 2 :=
      (by fun_prop : Continuous fun z : ℝ => 1 - z ^ 2).continuousAt.eventually_const_lt (by linarith)
    filter_upwards [this] with z hz using (h0 (1 - z ^ 2, z) hz.le (by simp)).1
  have h3 : fderiv ℝ N p (-(2 * p.2), 1) = 0 := h1.unique ((hasDerivAt_const p.2 (0:ℝ)).congr_of_eventuallyEq h2)
  have h4 : fderiv ℝ N p (-(2 * p.2), 1) = -(2 * p.2) * dy N p + dz N p := by
    have : ((-(2 * p.2), 1) : Pt) = (-(2 * p.2)) • ((1, 0) : Pt) + ((0, 1) : Pt) := by ext <;> simp
    rw [this, map_add, map_smul]; rfl
  have h5 := (h0 p hp.le hS).2
  simp only [rad] at h5
  rw [h4] at h3
  have h6 : dy N p = 0 := by
    have : 2 * (p.1 + p.2 ^ 2) * dy N p = 0 := by linear_combination h5 - p.2 * h3
    rw [hS] at this; linarith
  exact ⟨h6, by rw [h6] at h3; linarith⟩

end

end KerrPerfectFluid
