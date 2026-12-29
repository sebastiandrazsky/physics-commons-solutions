import KerrSource.Core.Real.Evaluation
import KerrSource.Core.Formal.CompatibilityAlgebra

/-! # Vanishing rows are the conditions of `Data` on `S` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KerrPerfectFluid

namespace ExA

noncomputable section

/-- The entries of the rows on `S` at the point `p`, `ζ = p.2 + i √p.1`; `f = P + i ϖ Q`. -/
structure BVal (S : Scaled) (e μ : ℝ) (p : Pt) (x : BA ℂ) : Prop where
  c : x.e = e ∧ 0 < x.cs.re ∧ x.cs.im = 0 ∧ x.cs ^ 2 = 1 - 16 * e / 5
  T : x.Ti = zt p ^ 2 ∧ x.T = (starRingEnd ℂ) (zt p) ^ 2
  f : zt p * (1 + e ^ 2 * x.p1') = ((S.toData e).P p : ℂ) + Complex.I * Real.sqrt p.1 * (S.toData e).Q p ∧
    1 + e ^ 2 * x.q1' = (dz (S.toData e).P p : ℂ) + Complex.I * Real.sqrt p.1 * dz (S.toData e).Q p
  cj : x.p2' = (starRingEnd ℂ) x.p1' ∧ x.q2' = (starRingEnd ℂ) x.q1'
  re : x.rr.im = 0 ∧ x.bh.im = 0 ∧ x.u.im = 0 ∧ x.ka.im = 0 ∧ x.al.im = 0 ∧ x.Xx.im = 0
  /-- `Im f/ϖ` and its radial derivative: the harmonic extension `b_h` -/
  fQ : ((S.toData e).Q p : ℂ) = 1 + e ^ 2 * (1 / 2 + x.bh) ∧ rad (S.toData e).Q p = 2 * e ^ 2 * (1 / 4 + x.Vbh).re
  b : (S.bh p : ℂ) = 1 / 2 + x.bh ∧ rad S.bh p = 2 * (1 / 4 + x.Vbh).re
  u : (S.u2 p : ℂ) = e * x.u ∧ rad S.u2 p = 2 * e * x.Vu.re
  k : (S.kh p : ℂ) = 1 / 2 + x.ka
  a : (S.α p : ℂ) = x.al ∧ rad S.α p = 2 * x.Va.re
  ch : S.χ p = 0 ∧ gdot S.χ S.χ p = μ ^ 2 * x.Xx.re ^ 2
  th : x.th.im = 0
  sm : DifferentiableAt ℝ S.u2 p ∧ DifferentiableAt ℝ S.α p ∧ DifferentiableAt ℝ S.bh p ∧ DifferentiableAt ℝ S.P1 p ∧
    DifferentiableAt ℝ S.Q1 p ∧ DifferentiableAt ℝ S.χ p
  /-- the entries are small compared with `1/e` -/
  sml : ‖(e:ℂ) * x.p1'‖ ≤ 1 / 100 ∧ ‖(e:ℂ) * x.q1'‖ ≤ 1 / 100 ∧ ‖(e:ℂ) * x.rr‖ ≤ 1 / 100 ∧ ‖(e:ℂ) * x.bh‖ ≤ 1 / 100

namespace RowsB

open Formal1 Scaled

/-! ### `rad` is a derivation -/

section rad

variable {f g : Pt → ℝ} {p : Pt}

theorem rad_curve (h : DifferentiableAt ℝ f p) : HasDerivAt (fun t : ℝ => f (p + t • ((2 * p.1, p.2) : Pt))) (rad f p) 0 := by
  have h0 : ((2 * p.1, p.2) : Pt) = (2 * p.1) • ((1, 0) : Pt) + p.2 • ((0, 1) : Pt) := by ext <;> simp
  have h1 : HasDerivAt (fun t : ℝ => p + t • ((2 * p.1, p.2) : Pt)) (2 * p.1, p.2) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ((2 * p.1, p.2) : Pt)).const_add p
  have h2 : HasFDerivAt f (fderiv ℝ f p) (p + (0:ℝ) • ((2 * p.1, p.2) : Pt)) := by simpa using h.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0:ℝ) h1
  have h4 : rad f p = fderiv ℝ f p (2 * p.1, p.2) := by
    conv_rhs => rw [h0, map_add, map_smul, map_smul]
    rfl
  rw [h4]; exact h3
theorem rad_of {a : ℝ} (h : DifferentiableAt ℝ f p) (h' : HasDerivAt (fun t : ℝ => f (p + t • ((2 * p.1, p.2) : Pt))) a 0) : rad f p = a :=
  (rad_curve h).unique h'
theorem g0 : p + (0:ℝ) • ((2 * p.1, p.2) : Pt) = p := by simp
theorem rad_const (c : ℝ) : rad (fun _ => c) p = 0 := rad_of (differentiableAt_const _) (hasDerivAt_const _ _)
theorem rad_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) : rad (fun q => f q + g q) p = rad f p + rad g p :=
  rad_of (hf.add hg) ((rad_curve hf).add (rad_curve hg))
theorem rad_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) : rad (fun q => f q - g q) p = rad f p - rad g p :=
  rad_of (hf.sub hg) ((rad_curve hf).sub (rad_curve hg))
theorem rad_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    rad (fun q => f q * g q) p = rad f p * g p + f p * rad g p := by
  have := rad_of (hf.mul hg) ((rad_curve hf).mul (rad_curve hg))
  rwa [g0] at this
theorem d_div (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h0 : g p ≠ 0) : DifferentiableAt ℝ (fun q => f q / g q) p := by
  have : (fun q => f q / g q) = fun q => f q * (g q)⁻¹ := by funext q; rw [div_eq_mul_inv]
  rw [this]; exact hf.mul (hg.inv h0)
theorem rad_div (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h0 : g p ≠ 0) :
    rad (fun q => f q / g q) p = (rad f p * g p - f p * rad g p) / g p ^ 2 := by
  have := rad_of (d_div hf hg h0) ((rad_curve hf).div (rad_curve hg) (by rwa [g0]))
  rwa [g0] at this
theorem rad_pow (hf : DifferentiableAt ℝ f p) (n : ℕ) : rad (fun q => f q ^ n) p = n * f p ^ (n - 1) * rad f p := by
  have := rad_of (hf.pow n) ((rad_curve hf).pow n)
  rwa [g0] at this
theorem rad_exp (hf : DifferentiableAt ℝ f p) : rad (fun q => Real.exp (f q)) p = Real.exp (f p) * rad f p := by
  have := rad_of hf.exp (rad_curve hf).exp
  rwa [g0] at this
theorem rad_sqrt (hf : DifferentiableAt ℝ f p) (h0 : f p ≠ 0) : rad (fun q => Real.sqrt (f q)) p = rad f p / (2 * Real.sqrt (f p)) := by
  have := rad_of (hf.sqrt h0) ((rad_curve hf).sqrt (by rwa [g0]))
  rwa [g0] at this
theorem d_fst : DifferentiableAt ℝ (fun q : Pt => q.1) p := differentiableAt_fst
theorem d_snd : DifferentiableAt ℝ (fun q : Pt => q.2) p := differentiableAt_snd
theorem rad_fst : rad (fun q => q.1) p = 2 * p.1 := by
  refine rad_of d_fst ?_
  have : HasDerivAt (fun t : ℝ => p.1 + t * (2 * p.1)) (2 * p.1) 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const (2 * p.1)).const_add p.1
  exact this
theorem rad_snd : rad (fun q => q.2) p = p.2 := by
  refine rad_of d_snd ?_
  have : HasDerivAt (fun t : ℝ => p.2 + t * p.2) p.2 0 := by simpa using ((hasDerivAt_id (0:ℝ)).mul_const p.2).const_add p.2
  exact this

end rad

/-! ### The data at a point -/

section dat

variable {S : Scaled} {e : ℝ} {p : Pt}

theorem dP (h : DifferentiableAt ℝ S.P1 p) : DifferentiableAt ℝ (S.toData e).P p := d_snd.add (h.const_mul _)
theorem dQ (h : DifferentiableAt ℝ S.Q1 p) : DifferentiableAt ℝ (S.toData e).Q p := (h.const_mul _).const_add _
theorem j_P (h : DifferentiableAt ℝ S.P1 p) : dy (S.toData e).P p = e ^ 2 * dy S.P1 p ∧ dz (S.toData e).P p = 1 + e ^ 2 * dz S.P1 p := by
  have h1 : HasFDerivAt (S.toData e).P (ContinuousLinearMap.snd ℝ ℝ ℝ + e ^ 2 • fderiv ℝ S.P1 p) p :=
    hasFDerivAt_snd.add (h.hasFDerivAt.const_mul _)
  constructor
  · rw [dy, h1.fderiv]; simp [dy]
  · rw [dz, h1.fderiv]; simp [dz]
theorem j_Q (h : DifferentiableAt ℝ S.Q1 p) : dy (S.toData e).Q p = e ^ 2 * dy S.Q1 p ∧ dz (S.toData e).Q p = e ^ 2 * dz S.Q1 p := by
  have h1 : HasFDerivAt (S.toData e).Q (e ^ 2 • fderiv ℝ S.Q1 p) p := (h.hasFDerivAt.const_mul _).const_add _
  constructor
  · rw [dy, h1.fderiv]; simp [dy]
  · rw [dz, h1.fderiv]; simp [dz]

/-- `rad` of the conformal map, from the Cauchy-Riemann equations. -/
theorem rPQ (h : DifferentiableAt ℝ S.P1 p) (h' : DifferentiableAt ℝ S.Q1 p)
    (hcr : 2 * dy S.P1 p = -dz S.Q1 p ∧ S.Q1 p + 2 * p.1 * dy S.Q1 p = dz S.P1 p) :
    rad (S.toData e).P p = p.2 * dz (S.toData e).P p - p.1 * dz (S.toData e).Q p ∧
    rad (S.toData e).Q p = dz (S.toData e).P p - (S.toData e).Q p + p.2 * dz (S.toData e).Q p := by
  have h1 := j_P (e := e) h; have h2 := j_Q (e := e) h'
  have h3 : (S.toData e).Q p = 1 + e ^ 2 * S.Q1 p := rfl
  rw [rad, rad, h1.1, h1.2, h2.1, h2.2, h3]
  constructor
  · linear_combination p.1 * e ^ 2 * hcr.1
  · linear_combination e ^ 2 * hcr.2

end dat

/-! `rho`, `F_K`, `a_K` and their radial derivatives. -/

section geo

variable {d : Data} {p : Pt}

theorem rho_d (hP : DifferentiableAt ℝ d.P p) (hQ : DifferentiableAt ℝ d.Q p) (h : 0 < d.P p ^ 2 + p.1 * d.Q p ^ 2) :
    DifferentiableAt ℝ d.rho p ∧ d.rho p * rad d.rho p = d.P p * rad d.P p + p.1 * d.Q p * (rad d.Q p + d.Q p) := by
  have h1 : DifferentiableAt ℝ (fun q : Pt => d.P q ^ 2) p := hP.pow 2
  have h2 : DifferentiableAt ℝ (fun q : Pt => d.Q q ^ 2) p := hQ.pow 2
  have h3 : DifferentiableAt ℝ (fun q : Pt => q.1 * d.Q q ^ 2) p := d_fst.mul h2
  refine ⟨(h1.add h3).sqrt h.ne', ?_⟩
  have h4 : rad d.rho p = _ := rad_sqrt (f := fun q : Pt => d.P q ^ 2 + q.1 * d.Q q ^ 2) (h1.add h3) h.ne'
  rw [rad_add h1 h3, rad_mul d_fst h2, rad_pow hP, rad_pow hQ, rad_fst] at h4
  rw [h4]
  have h5 : Real.sqrt (d.P p ^ 2 + p.1 * d.Q p ^ 2) = d.rho p := rfl
  have h6 : 0 < d.rho p := Real.sqrt_pos.2 h
  rw [h5]; push_cast; field_simp; ring
def Nd (d : Data) (q : Pt) : ℝ := d.rho q ^ 4 - d.M ^ 2 * (q.1 * d.Q q ^ 2)
def Dd (d : Data) (q : Pt) : ℝ := d.rho q ^ 2 * (d.rho q + d.M) ^ 2 + d.M ^ 2 * d.P q ^ 2
theorem FK_eq : d.FK = fun q => Nd d q / Dd d q := by funext q; simp only [Data.FK, Nd, Dd, mul_assoc]
theorem aK_eq : d.aK = fun q => (-2 * d.M ^ 2) * ((d.rho q + d.M) * d.Q q ^ 2) / Nd d q := by funext q; simp only [Data.aK, Nd, mul_assoc]
theorem Nd_rad (hr : DifferentiableAt ℝ d.rho p) (hP : DifferentiableAt ℝ d.P p) (hQ : DifferentiableAt ℝ d.Q p) :
    DifferentiableAt ℝ (Nd d) p ∧ rad (Nd d) p = 4 * d.rho p ^ 3 * rad d.rho p - d.M ^ 2 * (2 * p.1 * d.Q p * (rad d.Q p + d.Q p)) := by
  have h2 : DifferentiableAt ℝ (fun q : Pt => d.Q q ^ 2) p := hQ.pow 2
  have h3 : DifferentiableAt ℝ (fun q : Pt => q.1 * d.Q q ^ 2) p := d_fst.mul h2
  have h4 : DifferentiableAt ℝ (fun q : Pt => d.rho q ^ 4) p := hr.pow 4
  have h5 : DifferentiableAt ℝ (fun q : Pt => d.M ^ 2 * (q.1 * d.Q q ^ 2)) p := h3.const_mul _
  refine ⟨h4.sub h5, ?_⟩
  have := rad_sub h4 h5
  rw [rad_pow hr, rad_mul (differentiableAt_const _) h3, rad_const, rad_mul d_fst h2, rad_pow hQ, rad_fst] at this
  refine Eq.trans this ?_
  push_cast; ring
theorem Dd_rad (hr : DifferentiableAt ℝ d.rho p) (hP : DifferentiableAt ℝ d.P p) :
    DifferentiableAt ℝ (Dd d) p ∧ rad (Dd d) p = 2 * d.rho p * rad d.rho p * (d.rho p + d.M) * (2 * d.rho p + d.M) + d.M ^ 2 * (2 * d.P p * rad d.P p) := by
  have h1 : DifferentiableAt ℝ (fun q : Pt => d.rho q + d.M) p := hr.add_const _
  have h2 : DifferentiableAt ℝ (fun q : Pt => d.rho q ^ 2) p := hr.pow 2
  have h3 : DifferentiableAt ℝ (fun q : Pt => (d.rho q + d.M) ^ 2) p := h1.pow 2
  have h4 : DifferentiableAt ℝ (fun q : Pt => d.P q ^ 2) p := hP.pow 2
  have h5 : DifferentiableAt ℝ (fun q : Pt => d.rho q ^ 2 * (d.rho q + d.M) ^ 2) p := h2.mul h3
  have h6 : DifferentiableAt ℝ (fun q : Pt => d.M ^ 2 * d.P q ^ 2) p := h4.const_mul _
  refine ⟨h5.add h6, ?_⟩
  have := rad_add h5 h6
  rw [rad_mul h2 h3, rad_pow hr, rad_pow h1, rad_add hr (differentiableAt_const _), rad_const, rad_mul (differentiableAt_const _) h4, rad_const,
    rad_pow hP] at this
  refine Eq.trans this ?_
  push_cast; ring

end geo

/-! ### Limits of the rows -/

section lim

theorem Ex_sum (K : ℕ) (a : ℂ) : Ex K a = ∑ j ∈ Finset.range (K + 3), a ^ j / (j.factorial : ℂ) := by
  induction K with
  | zero => simp [Ex, tE, Finset.sum_range_succ, Nat.factorial]; ring
  | succ K ih =>
    rw [Ex_succ, ih, show K + 1 + 3 = K + 3 + 1 by ring, Finset.sum_range_succ _ (K + 3), Complex.real_smul]
    push_cast; ring
theorem Ex_lim (a : ℂ) : Tendsto (fun K => Ex K a) atTop (𝓝 (Complex.exp a)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp a).tendsto_sum_nat
  rw [← Complex.exp_eq_exp_ℂ] at h
  exact ((tendsto_add_atTop_iff_nat 3).2 h).congr fun K => (Ex_sum K a).symm
theorem tI_lim {a : ℂ} (h : ‖a‖ < 1) : Tendsto (fun K => tI K a) atTop (𝓝 (1 + a)⁻¹) := by
  have := (hasSum_geometric_of_norm_lt_one (ξ := -a) (by rwa [norm_neg])).tendsto_sum_nat
  rwa [sub_neg_eq_add] at this

end lim

section bdy

variable {S : Scaled} {e μ : ℝ} {p : Pt} {x : BA ℂ}

theorem r0_val (hx : BVal S e μ p x) (hr : Tendsto (fun K => x.rows K (5 / 8) 0) atTop (𝓝 0)) :
    2 * x.rr + e ^ 2 * x.rr ^ 2 - (x.p1' + x.p2') - e ^ 2 * (x.p1' * x.p2') = 0 := by
  have h1 : Tendsto (fun _ : ℕ => x.rowr.eval x.e) atTop (𝓝 0) := hr
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [e_r0, hx.c.1] at h2; exact h2.symm

/-- The complex values of the conformal map, `a = ζ`, `b = conj ζ`. -/
structure Cx (S : Scaled) (e : ℝ) (p : Pt) (x : BA ℂ) (w : ℝ) (a b : ℂ) : Prop where
  w2 : w ^ 2 = p.1
  ab : a * b = 1
  T : x.Ti = a ^ 2 ∧ x.T = b ^ 2
  y : x.y = p.1
  p1 : 1 + (e:ℂ) ^ 2 * x.p1' = b * ((S.toData e).P p + Complex.I * w * (S.toData e).Q p)
  p2 : 1 + (e:ℂ) ^ 2 * x.p2' = a * ((S.toData e).P p - Complex.I * w * (S.toData e).Q p)
  q1 : 1 + (e:ℂ) ^ 2 * x.q1' = dz (S.toData e).P p + Complex.I * w * dz (S.toData e).Q p
  q2 : 1 + (e:ℂ) ^ 2 * x.q2' = dz (S.toData e).P p - Complex.I * w * dz (S.toData e).Q p
  hz : a = p.2 + Complex.I * w ∧ b = p.2 - Complex.I * w

theorem cx (hp : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) (hx : BVal S e μ p x) : ∃ w a b, Cx S e p x w a b := by
  have h1 : (Real.sqrt p.1) ^ 2 = p.1 := Real.sq_sqrt hp
  have hz : zt p = p.2 + Complex.I * (Real.sqrt p.1 : ℝ) := by
    apply Complex.ext <;> simp [zt]
  have hc : (starRingEnd ℂ) (zt p) = p.2 - Complex.I * (Real.sqrt p.1 : ℝ) := by
    apply Complex.ext <;> simp [zt]
  have hw : ((Real.sqrt p.1 : ℝ) : ℂ) ^ 2 = p.1 := by exact_mod_cast h1
  have hS' : (p.1 : ℂ) + (p.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hS
  have I2 := Complex.I_sq
  have ab : zt p * (starRingEnd ℂ) (zt p) = 1 := by
    rw [hc, hz]; linear_combination hS' + hw - ((Real.sqrt p.1 : ℝ) : ℂ) ^ 2 * I2
  obtain ⟨f1, f2⟩ := hx.f
  have a1 : 1 + (e:ℂ) ^ 2 * x.p1' = (starRingEnd ℂ) (zt p) * ((S.toData e).P p + Complex.I * (Real.sqrt p.1 : ℝ) * (S.toData e).Q p) := by
    linear_combination (starRingEnd ℂ) (zt p) * f1 - (1 + (e:ℂ) ^ 2 * x.p1') * ab
  refine ⟨Real.sqrt p.1, zt p, (starRingEnd ℂ) (zt p), h1, ab, hx.T, ?_, a1, ?_, f2, ?_, hz, hc⟩
  · rw [BA.y, hx.T.1, hx.T.2, hc, hz]
    simp only [Complex.coe_algebraMap]; push_cast
    linear_combination (1 / 2 : ℂ) * hw - (1 / 2 : ℂ) * hS' - (1 / 2 : ℂ) * ((Real.sqrt p.1 : ℝ) : ℂ) ^ 2 * I2
  · have := congrArg (starRingEnd ℂ) a1
    simp only [map_add, map_mul, map_one, map_pow, Complex.conj_ofReal, Complex.conj_I, ← hx.cj.1, Complex.conj_conj] at this
    rw [this]; ring
  · have := congrArg (starRingEnd ℂ) f2
    simp only [map_add, map_mul, map_one, map_pow, Complex.conj_ofReal, Complex.conj_I, ← hx.cj.2] at this
    rw [this]; ring

theorem of_im {z : ℂ} (h : z.im = 0) : ∃ r : ℝ, z = r := ⟨z.re, by apply Complex.ext <;> simp [h]⟩

/-- The conformal map on `S`: the part without derivatives of `rho`. -/
theorem conf0 (h0 : 0 < e) (h1 : e < 1 / 100) (hx : BVal S e μ p x) (hr : Tendsto (fun K => x.rows K (5 / 8) 0) atTop (𝓝 0))
    {w : ℝ} {a b : ℂ} (c : Cx S e p x w a b) :
    ((S.toData e).rho p : ℂ) = 1 + e ^ 2 * x.rr ∧ 1 / 2 < (S.toData e).rho p ∧ ((S.toData e).P p : ℂ) ^ 2 = x.Psq.eval (e:ℂ) ∧
      (p.1 * (S.toData e).Q p ^ 2 : ℂ) = x.yQ2.eval (e:ℂ) ∧
      (dz (S.toData e).P p : ℂ) ^ 2 + p.1 * dz (S.toData e).Q p ^ 2 = (1 + e ^ 2 * x.q1') * (1 + e ^ 2 * x.q2') ∧
      (S.toData e).rho p ^ 2 = (S.toData e).P p ^ 2 + p.1 * (S.toData e).Q p ^ 2 := by
  have hr0 := r0_val hx hr
  have hw' : (w:ℂ) ^ 2 = p.1 := by exact_mod_cast c.w2
  have I2 := Complex.I_sq
  have m1 : (1 + (e:ℂ) ^ 2 * x.p1') * (1 + (e:ℂ) ^ 2 * x.p2') = ((S.toData e).P p : ℂ) ^ 2 + p.1 * ((S.toData e).Q p : ℂ) ^ 2 := by
    rw [c.p1, c.p2]
    linear_combination (((S.toData e).P p : ℂ) + Complex.I * w * (S.toData e).Q p) * ((S.toData e).P p - Complex.I * w * (S.toData e).Q p) * c.ab
      - (w:ℂ) ^ 2 * ((S.toData e).Q p : ℂ) ^ 2 * I2 + ((S.toData e).Q p : ℂ) ^ 2 * hw'
  obtain ⟨q, hq⟩ := of_im hx.re.1
  have hs : (1 + e ^ 2 * q) ^ 2 = (S.toData e).P p ^ 2 + p.1 * (S.toData e).Q p ^ 2 := by
    have : ((1 + e ^ 2 * q : ℝ) : ℂ) ^ 2 = (((S.toData e).P p ^ 2 + p.1 * (S.toData e).Q p ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [← m1, ← hq]; linear_combination (e:ℂ) ^ 2 * hr0
    exact_mod_cast this
  have hpos : 1 / 2 < 1 + e ^ 2 * q := by
    have h2 := hx.sml.2.2.1
    rw [hq, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
    nlinarith [h2.1, h2.2]
  have hrho : (S.toData e).rho p = 1 + e ^ 2 * q := by
    show Real.sqrt ((S.toData e).P p ^ 2 + p.1 * (S.toData e).Q p ^ 2) = _
    rw [← hs, Real.sqrt_sq (by linarith)]
  refine ⟨by rw [hrho, hq]; push_cast; ring, by rw [hrho]; exact hpos, ?_, ?_, ?_, by rw [hrho, hs]⟩
  · simp only [BA.Psq, BA.p1, BA.p2, BA.hf, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, Complex.coe_algebraMap]
    rw [c.T.1, c.T.2, c.p1, c.p2]; push_cast
    generalize ((S.toData e).P p : ℂ) = P; generalize ((S.toData e).Q p : ℂ) = Q
    linear_combination (norm := skip) (-(1 / 4) * ((P + Complex.I * w * Q) ^ 2 + 2 * (P + Complex.I * w * Q) * (P - Complex.I * w * Q)
      + (P - Complex.I * w * Q) ^ 2) - (1 / 4) * (a * b) * ((P + Complex.I * w * Q) ^ 2 + (P - Complex.I * w * Q) ^ 2)) * c.ab
    ring_nf
  · simp only [BA.yQ2, BA.p1, BA.p2, BA.hf, eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat,
      Complex.coe_algebraMap]
    rw [c.T.1, c.T.2, c.p1, c.p2]; push_cast
    generalize ((S.toData e).P p : ℂ) = P; generalize ((S.toData e).Q p : ℂ) = Q
    linear_combination (norm := skip) ((1 / 4) * ((P + Complex.I * w * Q) ^ 2 - 2 * (P + Complex.I * w * Q) * (P - Complex.I * w * Q)
      + (P - Complex.I * w * Q) ^ 2) + (1 / 4) * (a * b) * ((P + Complex.I * w * Q) ^ 2 + (P - Complex.I * w * Q) ^ 2)) * c.ab
      - Q ^ 2 * hw' + (w:ℂ) ^ 2 * Q ^ 2 * I2
    ring_nf
  · rw [c.q1, c.q2]; linear_combination (w:ℂ) ^ 2 * (dz (S.toData e).Q p : ℂ) ^ 2 * I2 - (dz (S.toData e).Q p : ℂ) ^ 2 * hw'

/-- `ζ f' = V f`: the products that occur in the derivative rows. `A = rad P`, `G = rad Q + Q`. -/
theorem prods (h0 : 0 < e) (hS : p.1 + p.2 ^ 2 = 1) (hx : BVal S e μ p x)
    (hcr : 2 * dy S.P1 p = -dz S.Q1 p ∧ S.Q1 p + 2 * p.1 * dy S.Q1 p = dz S.P1 p) {w : ℝ} {a b : ℂ} (c : Cx S e p x w a b) :
    let d := S.toData e; let P := d.P p; let Q := d.Q p; let A := rad d.P p; let G := rad d.Q p + d.Q p
    (1 + (e:ℂ) ^ 2 * x.q1') * (1 + (e:ℂ) ^ 2 * x.p2') = ((P * A + p.1 * Q * G : ℝ) : ℂ) + ((w * (P * G - Q * A) : ℝ) : ℂ) * Complex.I ∧
    (x.Ti * (1 + (e:ℂ) ^ 2 * x.p1') - (1 + (e:ℂ) ^ 2 * x.p2')) * (1 + (e:ℂ) ^ 2 * x.q1') =
      ((-2 * p.1 * Q * G : ℝ) : ℂ) + ((2 * w * Q * A : ℝ) : ℂ) * Complex.I ∧
    (x.Ti * (1 + (e:ℂ) ^ 2 * x.p1') + (1 + (e:ℂ) ^ 2 * x.p2')) * (1 + (e:ℂ) ^ 2 * x.q1') =
      ((2 * P * A : ℝ) : ℂ) + ((2 * w * P * G : ℝ) : ℂ) * Complex.I := by
  intro d P Q A G
  obtain ⟨-, -, -, s4, s5, -⟩ := hx.sm
  obtain ⟨c1, c2⟩ := rPQ (e := e) s4 s5 hcr
  have hw' : (w:ℂ) ^ 2 = p.1 := by exact_mod_cast c.w2
  have I2 := Complex.I_sq
  have c2' : G = dz d.P p + p.2 * dz d.Q p := by show rad d.Q p + d.Q p = _; rw [c2]; ring
  have hA : a * (1 + (e:ℂ) ^ 2 * x.q1') = A + Complex.I * w * G := by
    rw [c.q1, c.hz.1, show A = p.2 * dz d.P p - p.1 * dz d.Q p from c1, c2']; push_cast
    linear_combination (w:ℂ) ^ 2 * (dz d.Q p : ℂ) * I2 - (dz d.Q p : ℂ) * hw'
  have m1 : x.Ti * (1 + (e:ℂ) ^ 2 * x.p1') = a * (P + Complex.I * w * Q) := by
    rw [c.T.1, c.p1]; linear_combination a * ((P:ℂ) + Complex.I * w * Q) * c.ab
  have m2 : 1 + (e:ℂ) ^ 2 * x.p2' = a * (P - Complex.I * w * Q) := c.p2
  rw [m1, m2]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((P:ℂ) - Complex.I * w * Q) * hA - (w:ℂ) ^ 2 * Q * G * I2 + (Q:ℂ) * G * hw'
  · linear_combination (2 * Complex.I * w * Q) * hA + 2 * (w:ℂ) ^ 2 * Q * G * I2 - 2 * (Q:ℂ) * G * hw'
  · linear_combination (2 * (P:ℂ)) * hA

theorem re_c (u v : ℝ) : ((u:ℂ) + (v:ℂ) * Complex.I).re = u := by simp

/-- Everything needed for the rows with a radial derivative. -/
theorem nd_val (h0 : 0 < e) (h1 : e < 1 / 100) (hp : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) (hx : BVal S e μ p x)
    (hr : Tendsto (fun K => x.rows K (5 / 8) 0) atTop (𝓝 0)) : let d := S.toData e
    (Nd d p : ℂ) = x.N.eval x.e ∧ (Dd d p : ℂ) = x.D.eval x.e ∧ 0 < Nd d p ∧ 0 < Dd d p ∧ (d.rho p : ℂ) = x.ro.eval x.e ∧
      1 / 2 < d.rho p ∧ (d.Q p : ℂ) = x.Q.eval x.e ∧ d.rho p ^ 2 = d.P p ^ 2 + p.1 * d.Q p ^ 2 := by
  intro d
  obtain ⟨w, a, b, c⟩ := cx hp hS hx
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := conf0 h0 h1 hx hr c
  have hM : d.M = e := rfl
  have ro : (d.rho p : ℂ) = x.ro.eval x.e := by rw [e_ro, hx.c.1, v1]
  have rp : 0 < d.rho p := by linarith
  refine ⟨?_, ?_, ?_, ?_, ro, v2, ?_, v6⟩
  · rw [Nd, hM, BA.N, eval_sub, eval_mul, eval_pow, eval_pow, eval_X, ← ro, hx.c.1, ← v4]; push_cast; ring
  · rw [Dd, hM, BA.D, eval_add, eval_mul, eval_mul, eval_pow, eval_pow, eval_pow, eval_add, eval_X, ← ro, hx.c.1, ← v3]; push_cast; ring
  · rw [Nd, hM]
    have h2 : p.1 * d.Q p ^ 2 ≤ d.rho p ^ 2 := by rw [v6]; nlinarith [sq_nonneg (d.P p)]
    have h3 : e ^ 2 < d.rho p ^ 2 := by nlinarith
    have h4 : 0 < d.rho p ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg e), mul_lt_mul_of_pos_right h3 h4]
  · rw [Dd, hM]; have : 0 < d.rho p + e := by linarith
    positivity
  · rw [e_Q, hx.c.1]; simp only [Complex.coe_algebraMap]; rw [hx.fQ.1]; push_cast; ring

theorem vnd_val (h0 : 0 < e) (h1 : e < 1 / 100) (hp : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) (hx : BVal S e μ p x)
    (hcr : 2 * dy S.P1 p = -dz S.Q1 p ∧ S.Q1 p + 2 * p.1 * dy S.Q1 p = dz S.P1 p)
    (hr : Tendsto (fun K => x.rows K (5 / 8) 0) atTop (𝓝 0)) : let d := S.toData e
    DifferentiableAt ℝ (Nd d) p ∧ DifferentiableAt ℝ (Dd d) p ∧ rad (Nd d) p = 2 * (x.VN.eval x.e).re ∧ rad (Dd d) p = 2 * (x.VD.eval x.e).re ∧
      DifferentiableAt ℝ d.rho p ∧ DifferentiableAt ℝ d.Q p ∧ d.rho p * rad d.rho p = (x.q1.eval x.e * x.p2.eval x.e).re := by
  intro d
  obtain ⟨w, a, b, c⟩ := cx hp hS hx
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := conf0 h0 h1 hx hr c
  have hM : d.M = e := rfl
  have rp : 0 < d.rho p := by linarith
  obtain ⟨-, -, -, s4, s5, -⟩ := hx.sm
  have dp := dP (e := e) s4; have dq := dQ (e := e) s5
  obtain ⟨r1, r2⟩ := rho_d (d := d) dp dq (by rw [← v6]; positivity)
  obtain ⟨n1, n2⟩ := Nd_rad r1 dp dq
  obtain ⟨m1, m2⟩ := Dd_rad r1 dp
  obtain ⟨g1, g2, g3⟩ := prods h0 hS hx hcr c
  have eq1 : x.q1.eval x.e = 1 + (e:ℂ) ^ 2 * x.q1' := by simp [BA.q1, hx.c.1]; ring
  have eq2 : x.p2.eval x.e = 1 + (e:ℂ) ^ 2 * x.p2' := by simp [BA.p2, hx.c.1]; ring
  refine ⟨n1, m1, ?_, ?_, r1, dq, ?_⟩
  · have : x.VN.eval x.e = ((2 * d.rho p ^ 2 : ℝ) : ℂ) * ((1 + (e:ℂ) ^ 2 * x.q1') * (1 + (e:ℂ) ^ 2 * x.p2')) + ((e ^ 2 / 2 : ℝ) : ℂ) *
        ((x.Ti * (1 + (e:ℂ) ^ 2 * x.p1') - (1 + (e:ℂ) ^ 2 * x.p2')) * (1 + (e:ℂ) ^ 2 * x.q1')) := by
      rw [e_VN, hx.c.1]; simp only [Complex.coe_algebraMap]; push_cast; rw [v1]; ring
    rw [this, g1, g2, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_c, re_c, n2, hM]
    linear_combination 4 * d.rho p ^ 2 * r2
  · have : x.VD.eval x.e = ((2 * d.rho p ^ 2 + 3 * e * d.rho p + e ^ 2 : ℝ) : ℂ) * ((1 + (e:ℂ) ^ 2 * x.q1') * (1 + (e:ℂ) ^ 2 * x.p2')) + ((e ^ 2 / 2 : ℝ) : ℂ) *
        ((x.Ti * (1 + (e:ℂ) ^ 2 * x.p1') + (1 + (e:ℂ) ^ 2 * x.p2')) * (1 + (e:ℂ) ^ 2 * x.q1')) := by
      rw [e_VD, hx.c.1]; simp only [Complex.coe_algebraMap]; push_cast; rw [v1]; ring
    rw [this, g1, g3, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, re_c, re_c, m2, hM]
    linear_combination 2 * (d.rho p + e) * (2 * d.rho p + e) * r2
  · rw [eq1, eq2, g1, re_c, r2]

/-! ### Limits of the individual rows -/

theorem lim_eq {f : ℕ → ℂ} {P : ℕ → ℂ[X]} {k : ℕ} {l : ℂ} (h0 : ∀ K, ∀ j < k, (P K).coeff j = 0)
    (h1 : Tendsto (fun K => dval k (P K) x.e) atTop (𝓝 0)) (h2 : Tendsto (fun K => (P K).eval x.e) atTop (𝓝 l)) : l = 0 := by
  have h3 := h1.const_mul (x.e ^ k)
  rw [mul_zero] at h3
  exact tendsto_nhds_unique h2 (h3.congr fun K => dval_mul k _ _ (h0 K))
theorem low3 {P : ℂ[X]} {d : ℂ} (h : c4 P 0 0 0 d) : ∀ j < 3, P.coeff j = 0 := fun j hj => by
  obtain ⟨a, b, c, -⟩ := h; interval_cases j <;> assumption
theorem low2 {P : ℂ[X]} {c d : ℂ} (h : c4 P 0 0 c d) : ∀ j < 2, P.coeff j = 0 := fun j hj => by
  obtain ⟨a, b, -, -⟩ := h; interval_cases j <;> assumption

theorem row_a (h0 : 0 < e) (h1 : e < 1 / 100) (hp : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) (hx : BVal S e μ p x)
    (hcr : 2 * dy S.P1 p = -dz S.Q1 p ∧ S.Q1 p + 2 * p.1 * dy S.Q1 p = dz S.P1 p)
    (hr : ∀ i : Fin 7, i.1 < 5 → Tendsto (fun K => x.rows K (5 / 8) i) atTop (𝓝 0)) : (S.toData e).α p = (S.toData e).aK p ∧
      rad (S.toData e).α p = rad (S.toData e).aK p := by
  have hr0 := hr 0 (by norm_num)
  obtain ⟨n1, -, n3, -, n5, n6, n7, -⟩ := nd_val h0 h1 hp hS hx hr0
  obtain ⟨m1, -, m3, -, m5, m6, m7⟩ := vnd_val h0 h1 hp hS hx hcr hr0
  have rp : 0 < (S.toData e).rho p := by linarith
  have E1 : x.rowα.eval x.e = 0 := (tendsto_nhds_unique (show Tendsto (fun _ : ℕ => x.rowα.eval x.e) atTop (𝓝 0) from hr 1 (by norm_num)) tendsto_const_nhds).symm
  have E2 : x.rowVα.eval x.e = 0 := (tendsto_nhds_unique (show Tendsto (fun _ : ℕ => x.rowVα.eval x.e) atTop (𝓝 0) from hr 2 (by norm_num)) tendsto_const_nhds).symm
  have F1 : S.α p * Nd (S.toData e) p + 2 * ((S.toData e).rho p + e) * (S.toData e).Q p ^ 2 = 0 := by
    rw [BA.rowα] at E1
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at E1
    rw [← n1, ← n5, ← n7, ← hx.a.1, hx.c.1] at E1
    apply Complex.ofReal_injective; push_cast; linear_combination E1
  have F2 : (S.toData e).rho p * (rad S.α p * Nd (S.toData e) p + S.α p * rad (Nd (S.toData e)) p) + 2 * ((S.toData e).rho p * rad (S.toData e).rho p) * (S.toData e).Q p ^ 2
      + 4 * (S.toData e).rho p * ((S.toData e).rho p + e) * (S.toData e).Q p * rad (S.toData e).Q p = 0 := by
    have E3 : x.rowVα.eval x.e = ((S.toData e).rho p : ℂ) * ((Nd (S.toData e) p : ℂ) * x.Va + (S.α p : ℂ) * x.VN.eval x.e)
        + (((S.toData e).Q p ^ 2 : ℝ) : ℂ) * (x.q1.eval x.e * x.p2.eval x.e)
        + ((4 * (S.toData e).rho p * ((S.toData e).rho p + e) * (S.toData e).Q p * e ^ 2 : ℝ) : ℂ) * (1 / 4 + x.Vbh) := by
      rw [BA.rowVα]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
      rw [e_VQ, ← n1, ← n5, ← n7, ← hx.a.1, hx.c.1]; simp only [Complex.coe_algebraMap]; push_cast; ring
    have E4 := congrArg Complex.re (E3.symm.trans E2)
    rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← m7, Complex.zero_re] at E4
    rw [hx.a.2, m3, hx.fQ.2]
    linear_combination 2 * E4
  have hM : (S.toData e).M = e := rfl
  have hal : (S.toData e).α = fun q => e ^ 2 * S.α q := rfl
  have d1 : DifferentiableAt ℝ (fun q => (S.toData e).rho q + (S.toData e).M) p := m5.add_const _
  have d2 : DifferentiableAt ℝ (fun q => (S.toData e).Q q ^ 2) p := m6.pow 2
  have d3 : DifferentiableAt ℝ (fun q => ((S.toData e).rho q + (S.toData e).M) * (S.toData e).Q q ^ 2) p := d1.mul d2
  have d4 : DifferentiableAt ℝ (fun q => (-2 * (S.toData e).M ^ 2) * (((S.toData e).rho q + (S.toData e).M) * (S.toData e).Q q ^ 2)) p := d3.const_mul _
  constructor
  · rw [aK_eq, hal]; beta_reduce
    rw [eq_div_iff n3.ne', hM]; linear_combination e ^ 2 * F1
  · rw [aK_eq, hal, rad_div d4 m1 n3.ne', rad_mul (differentiableAt_const _) hx.sm.2.1, rad_const, rad_mul (differentiableAt_const _) d3, rad_const,
      rad_mul d1 d2, rad_add m5 (differentiableAt_const _), rad_const, rad_pow m6, hM, eq_div_iff (pow_ne_zero 2 n3.ne')]
    push_cast
    have F3 : rad S.α p * Nd (S.toData e) p + S.α p * rad (Nd (S.toData e)) p + 2 * rad (S.toData e).rho p * (S.toData e).Q p ^ 2
        + 4 * ((S.toData e).rho p + e) * (S.toData e).Q p * rad (S.toData e).Q p = 0 := by
      have := rp.ne'
      apply mul_left_cancel₀ this; linear_combination F2
    linear_combination e ^ 2 * Nd (S.toData e) p * F3 - e ^ 2 * rad (Nd (S.toData e)) p * F1

theorem row_F (h0 : 0 < e) (h1 : e < 1 / 100) (hp : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) (hx : BVal S e μ p x)
    (hcr : 2 * dy S.P1 p = -dz S.Q1 p ∧ S.Q1 p + 2 * p.1 * dy S.Q1 p = dz S.P1 p)
    (hr : ∀ i : Fin 7, i.1 < 5 → Tendsto (fun K => x.rows K (5 / 8) i) atTop (𝓝 0)) : (S.toData e).F p = (S.toData e).FK p ∧
      rad (S.toData e).F p = rad (S.toData e).FK p := by
  have hr0 := hr 0 (by norm_num)
  obtain ⟨n1, n2, -, n4, -, -, -, -⟩ := nd_val h0 h1 hp hS hx hr0
  obtain ⟨m1, m2, m3, m4, -, -, -⟩ := vnd_val h0 h1 hp hS hx hcr hr0
  have d_sq : DifferentiableAt ℝ (fun q : Pt => q.2 ^ 2) p := d_snd.pow 2
  have dU0 : DifferentiableAt ℝ (fun q : Pt => q.1 + q.2 ^ 2) p := d_fst.add d_sq
  have eU : (fun q => 2 * (S.toData e).U q) = fun q : Pt => e * (q.1 + q.2 ^ 2) + (2 * e ^ 2 * S.u2 q - 3 * e) := by
    funext q; show 2 * (e * (q.1 + q.2 ^ 2 - 3) / 2 + e ^ 2 * S.u2 q) = _; ring
  have d5 : DifferentiableAt ℝ (fun q : Pt => 2 * e ^ 2 * S.u2 q) p := hx.sm.1.const_mul _
  have dU1 : DifferentiableAt ℝ (fun q : Pt => 2 * (S.toData e).U q) p := by
    rw [eU]; exact (dU0.const_mul e).add (d5.sub_const _)
  have hU : (S.toData e).U p = -e + e ^ 2 * S.u2 p := by
    show e * (p.1 + p.2 ^ 2 - 3) / 2 + e ^ 2 * S.u2 p = _; rw [hS]; ring
  have rU : rad (fun q => 2 * (S.toData e).U q) p = 2 * (e + e ^ 2 * rad S.u2 p) := by
    rw [eU, rad_add (dU0.const_mul e) (d5.sub_const _), rad_mul (differentiableAt_const _) dU0, rad_const, rad_add d_fst d_sq,
      rad_fst, rad_pow d_snd, rad_snd, rad_sub d5 (differentiableAt_const _), rad_const, rad_mul (differentiableAt_const _) hx.sm.1, rad_const]
    push_cast; linear_combination 2 * e * hS
  have hE : Complex.exp (-2 * x.e + 2 * x.e ^ 3 * x.u) = ((S.toData e).F p : ℂ) := by
    show _ = ((Real.exp (2 * (S.toData e).U p) : ℝ) : ℂ)
    rw [Complex.ofReal_exp, hU, hx.c.1]; congr 1; push_cast; rw [hx.u.1]; ring
  have lF : Tendsto (fun K => (x.Fs K).eval x.e) atTop (𝓝 ((S.toData e).F p : ℂ)) := by
    rw [← hE]; exact (Ex_lim _).congr fun K => (e_Fs K).symm
  have E1 : ((S.toData e).F p : ℂ) * x.D.eval x.e - x.N.eval x.e = 0 := by
    refine lim_eq (f := fun _ => 0) (P := fun K => x.rowF K) (k := 3) (fun K => low3 b_rowF) (hr 3 (by norm_num)) ?_
    simp only [BA.rowF, eval_sub, eval_mul]
    exact (lF.mul_const _).sub_const _
  have E2 : (x.e + 2 * x.e ^ 3 * x.Vu) * ((S.toData e).F p : ℂ) * x.D.eval x.e + ((S.toData e).F p : ℂ) * x.VD.eval x.e - x.VN.eval x.e = 0 := by
    refine lim_eq (f := fun _ => 0) (P := fun K => x.rowVF K) (k := 3) (fun K => low3 b_rowVF) (hr 4 (by norm_num)) ?_
    simp only [BA.rowVF, eval_sub, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]
    exact (((lF.const_mul _).mul_const _).add (lF.mul_const _)).sub_const _
  have F1 : (S.toData e).F p * Dd (S.toData e) p - Nd (S.toData e) p = 0 := by
    rw [← n1, ← n2] at E1; exact_mod_cast E1
  have F2 : (e + 2 * e ^ 3 * x.Vu.re) * (S.toData e).F p * Dd (S.toData e) p + (S.toData e).F p * (x.VD.eval x.e).re - (x.VN.eval x.e).re = 0 := by
    have E3 : ((e * (S.toData e).F p * Dd (S.toData e) p : ℝ) : ℂ) + ((2 * e ^ 3 * (S.toData e).F p * Dd (S.toData e) p : ℝ) : ℂ) * x.Vu
        + ((S.toData e).F p : ℂ) * x.VD.eval x.e - x.VN.eval x.e = 0 := by
      rw [← E2, ← n2, hx.c.1]; push_cast; ring
    have := congrArg Complex.re E3
    rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.zero_re] at this
    linear_combination this
  have rF : rad (S.toData e).F p = (S.toData e).F p * (2 * (e + e ^ 2 * rad S.u2 p)) := by
    rw [← rU]; exact rad_exp dU1
  constructor
  · rw [FK_eq]; beta_reduce; rw [eq_div_iff n4.ne']; linear_combination F1
  · rw [rF, FK_eq, rad_div m1 m2 n4.ne', eq_div_iff (pow_ne_zero 2 n4.ne'), m3, m4, hx.u.2]
    linear_combination 2 * Dd (S.toData e) p * F2 - 2 * (x.VD.eval x.e).re * F1

theorem row_Q (h0 : 0 < e) (hx : BVal S e μ p x) : (S.toData e).R p = (S.toData e).Q p ∧ rad (S.toData e).R p = rad (S.toData e).Q p := by
  constructor
  · have : ((1 + e ^ 2 * S.bh p : ℝ) : ℂ) = ((S.toData e).Q p : ℂ) := by rw [hx.fQ.1]; push_cast; rw [hx.b.1]
    exact_mod_cast this
  · have : (S.toData e).R = fun q => 1 + e ^ 2 * S.bh q := rfl
    rw [this, rad_add (differentiableAt_const _) (hx.sm.2.2.1.const_mul _), rad_const, rad_mul (differentiableAt_const _) hx.sm.2.2.1, rad_const,
      hx.b.2, hx.fQ.2]; ring

theorem row_E (h0 : 0 < e) (h1 : e < 1 / 100) (hp : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) (hx : BVal S e μ p x)
    (hr : Tendsto (fun K => x.rows K (5 / 8) 0) atTop (𝓝 0)) (hk : Tendsto (fun K => x.rows K (5 / 8) 5) atTop (𝓝 0)) :
    Real.exp (2 * (S.toData e).k p) = (S.toData e).EK p := by
  obtain ⟨w, a, b, c⟩ := cx hp hS hx
  obtain ⟨-, -, -, -, v5, -⟩ := conf0 h0 h1 hx hr c
  obtain ⟨n1, -, -, -, n5, n6, -, -⟩ := nd_val h0 h1 hp hS hx hr
  have rp : (S.toData e).rho p ≠ 0 := by linarith
  have hE : Complex.exp (2 * x.e ^ 2 * (algebraMap ℝ ℂ (1 / 2) + x.ka)) = ((Real.exp (2 * (S.toData e).k p) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp, hx.c.1]; congr 1
    show _ = ((2 * (e ^ 2 * S.kh p) : ℝ) : ℂ)
    push_cast; rw [hx.k]; ring
  have E1 : ((Real.exp (2 * (S.toData e).k p) : ℝ) : ℂ) * x.ro.eval x.e ^ 4 - x.N.eval x.e * x.q1.eval x.e * x.q2.eval x.e = 0 := by
    refine lim_eq (f := fun _ => 0) (P := fun K => x.rowκ K) (k := 2) (fun K => low2 b_rowκ) hk ?_
    rw [← hE]
    have : ∀ K, (x.rowκ K).eval x.e = Ex K (2 * x.e ^ 2 * (algebraMap ℝ ℂ (1 / 2) + x.ka)) * x.ro.eval x.e ^ 4 - x.N.eval x.e * x.q1.eval x.e * x.q2.eval x.e := fun K => by
      simp only [BA.rowκ, xp, Ex, BA.hf, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, eval_smul]
    simp only [this]
    exact ((Ex_lim _).mul_const _).sub_const _
  have eq1 : x.q1.eval x.e = 1 + (e:ℂ) ^ 2 * x.q1' := by simp [BA.q1, hx.c.1]; ring
  have eq2 : x.q2.eval x.e = 1 + (e:ℂ) ^ 2 * x.q2' := by simp [BA.q2, hx.c.1]; ring
  rw [mul_assoc, eq1, eq2, ← v5, ← n1, ← n5] at E1
  have F1 : Real.exp (2 * (S.toData e).k p) * (S.toData e).rho p ^ 4 - Nd (S.toData e) p * (dz (S.toData e).P p ^ 2 + p.1 * dz (S.toData e).Q p ^ 2) = 0 := by
    exact_mod_cast E1
  rw [Data.EK, one_sub_div (pow_ne_zero 4 rp), div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 4 rp)]
  rw [Nd] at F1; linear_combination F1

/-- The laws at `ψ = 0`. -/
theorem laws0 (h0 : 0 < e) (hx : BVal S e μ p x) (h2 : (∀ᶠ s in 𝓝 0, ContinuousAt S.L s) ∧ S.L 0 = 0 ∧ ∀ᶠ s in 𝓝 0, ContinuousAt S.B s) :
    (S.toData e).ψ p = 0 ∧ (S.toData e).wt p = -(Real.sqrt (epss e) * Real.sqrt (S.q2 e 0)) ∧ (S.toData e).wp p = 0 := by
  have c0p : 0 < c0 e := by unfold c0; positivity
  have ψ0 : (S.toData e).ψ p = 0 := by show p.1 * (c0 e * S.χ p) = 0; rw [hx.ch.1]; ring
  have key : ∀ (c : ℝ) (f : ℝ → ℝ), (∀ᶠ s in 𝓝 0, ContinuousAt f s) → deriv (fun x => c * ∫ s in (0:ℝ)..(x / c0 e), f s) 0 = c * (f 0 / c0 e) := fun c f hf => by
    obtain ⟨V, hV, oV, zV⟩ := eventually_nhds_iff.1 hf
    have g1 : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, f s) (f 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (by simp) (ContinuousAt.stronglyMeasurableAtFilter oV hV 0 zV) hf.self_of_nhds
    have g2 : HasDerivAt (fun x : ℝ => x / c0 e) (1 / c0 e) 0 := (hasDerivAt_id 0).div_const _
    have g3 := (HasDerivAt.comp (h₂ := fun u => ∫ s in (0:ℝ)..u, f s) (0:ℝ) (by simpa using g1) g2).const_mul c
    exact g3.deriv.trans (by ring)
  refine ⟨ψ0, ?_, ?_⟩
  · show deriv (S.toData e).Wt ((S.toData e).ψ p) = _
    rw [ψ0]
    refine (key _ _ ?_).trans (by field_simp)
    filter_upwards [h2.2.2] with s hs
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_const.mul hs))
  · show deriv (S.toData e).Wp ((S.toData e).ψ p) = _
    rw [ψ0]
    exact (key _ _ h2.1).trans (by rw [h2.2.1]; ring)

theorem gψ (hx : BVal S e μ p x) : gdot (S.toData e).ψ (S.toData e).ψ p = p.1 ^ 2 * (c0 e ^ 2 * (μ ^ 2 * x.Xx.re ^ 2)) := by
  have h : HasFDerivAt (S.toData e).ψ (p.1 • (c0 e • fderiv ℝ S.χ p) + (c0 e * S.χ p) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst.mul (hx.sm.2.2.2.2.2.hasFDerivAt.const_mul (c0 e))
  have hy : dy (S.toData e).ψ p = p.1 * (c0 e * dy S.χ p) := by rw [dy, h.fderiv]; simp [dy, hx.ch.1]
  have hz : dz (S.toData e).ψ p = p.1 * (c0 e * dz S.χ p) := by rw [dz, h.fderiv]; simp [dz, hx.ch.1]
  rw [gdot, hy, hz, ← hx.ch.2, gdot]; ring

theorem row_p {ep : ℝ} (h0 : 0 < e) (h1 : e < 1 / 100) (hp : 0 < p.1) (hS : p.1 + p.2 ^ 2 = 1) (hμ : 0 < μ) (he : e = μ ^ 2 * ep)
    (hx : BVal S e μ p x) (hq : S.q2 e 0 = (Real.exp (-e) * (1 + e ^ 3 * x.th.re)) ^ 2 ∧ (∀ᶠ s in 𝓝 0, ContinuousAt S.L s) ∧ S.L 0 = 0 ∧ ∀ᶠ s in 𝓝 0, ContinuousAt S.B s)
    (hr : Tendsto (fun K => x.rows K (ep:ℂ) 6) atTop (𝓝 0)) : (S.toData e).twoP p = 0 := by
  obtain ⟨w, a, b, c⟩ := cx hp.le hS hx
  obtain ⟨l1, l2, l3⟩ := laws0 h0 hx hq.2
  obtain ⟨th, hth⟩ := of_im hx.th
  obtain ⟨al, hal⟩ := of_im hx.re.2.2.2.2.1
  obtain ⟨Xx, hXx⟩ := of_im hx.re.2.2.2.2.2
  obtain ⟨bh, hbh⟩ := of_im hx.re.2.1
  have ep0 : 0 < ep := by
    by_contra h; push Not at h; nlinarith [mul_nonneg (sq_nonneg μ) (neg_nonneg.2 h)]
  have hbs : S.bh p = 1 / 2 + bh := by have := hx.b.1; rw [hbh] at this; apply Complex.ofReal_injective; push_cast; exact this
  have has : S.α p = al := by have := hx.a.1; rw [hal] at this; exact_mod_cast this
  have sb : |e ^ 2 * (1 / 2 + bh)| < 1 := by
    have h2 := hx.sml.2.2.2
    rw [hbh, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
    rw [abs_lt]; constructor <;> nlinarith [h2.1, h2.2]
  have Rp : 0 < 1 + e ^ 2 * (1 / 2 + bh) := by linarith [(abs_lt.1 sb).1]
  have hU : (S.toData e).U p = -e + e ^ 2 * S.u2 p := by
    show e * (p.1 + p.2 ^ 2 - 3) / 2 + e ^ 2 * S.u2 p = _; rw [hS]; ring
  -- limits
  have hE : Complex.exp (-2 * x.e + 2 * x.e ^ 3 * x.u) = ((S.toData e).F p : ℂ) := by
    show _ = ((Real.exp (2 * (S.toData e).U p) : ℝ) : ℂ)
    rw [Complex.ofReal_exp, hU, hx.c.1]; congr 1; push_cast; rw [hx.u.1]; ring
  have hE' : Complex.exp (2 * x.e - 2 * x.e ^ 3 * x.u) = (((S.toData e).F p)⁻¹ : ℝ) := by
    rw [Complex.ofReal_inv, ← hE, ← Complex.exp_neg]; congr 1; ring
  have lF : Tendsto (fun K => (x.Fs K).eval x.e) atTop (𝓝 ((S.toData e).F p : ℂ)) := by
    rw [← hE]; exact (Ex_lim _).congr fun K => (e_Fs K).symm
  have lFi : Tendsto (fun K => (x.Fsi K).eval x.e) atTop (𝓝 (((S.toData e).F p)⁻¹ : ℝ)) := by
    rw [← hE']; refine (Ex_lim _).congr fun K => ?_
    simp only [BA.Fsi, xp, Ex, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, eval_neg, eval_smul]
  have lI : Tendsto (fun K => tI K (x.e ^ 2 * (algebraMap ℝ ℂ (1 / 2) + x.bh))) atTop (𝓝 (((1 + e ^ 2 * (1 / 2 + bh))⁻¹ : ℝ) : ℂ)) := by
    have h2 : x.e ^ 2 * (algebraMap ℝ ℂ (1 / 2) + x.bh) = ((e ^ 2 * (1 / 2 + bh) : ℝ) : ℂ) := by
      rw [hx.c.1, hbh]; simp only [Complex.coe_algebraMap]; push_cast; ring
    rw [h2]
    have := tI_lim (a := ((e ^ 2 * (1 / 2 + bh) : ℝ) : ℂ)) (by rw [Complex.norm_real]; exact sb)
    convert this using 2; push_cast; ring
  have lq : Tendsto (fun K => Ex K (-x.e)) atTop (𝓝 ((Real.exp (-e) : ℝ) : ℂ)) := by
    have := Ex_lim (-x.e); rwa [hx.c.1, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_neg, ← hx.c.1] at this
  have lk : Tendsto (fun K => Ex K (-2 * x.e ^ 2 * (algebraMap ℝ ℂ (1 / 2) + x.ka))) atTop (𝓝 ((Real.exp (-(2 * (S.toData e).k p)) : ℝ) : ℂ)) := by
    have h2 : -2 * x.e ^ 2 * (algebraMap ℝ ℂ (1 / 2) + x.ka) = ((-(2 * (S.toData e).k p) : ℝ) : ℂ) := by
      show _ = ((-(2 * (e ^ 2 * S.kh p)) : ℝ) : ℂ)
      push_cast; rw [hx.k, hx.c.1]; ring
    rw [h2, Complex.ofReal_exp]; exact Ex_lim _
  obtain ⟨F, hF⟩ : ∃ F, F = (S.toData e).F p := ⟨_, rfl⟩
  obtain ⟨Ri, hRd⟩ : ∃ r, r = (1 + e ^ 2 * (1 / 2 + bh))⁻¹ := ⟨_, rfl⟩
  obtain ⟨κ', hκ⟩ : ∃ r, r = Real.exp (-(2 * (S.toData e).k p)) := ⟨_, rfl⟩
  rw [← hF] at lF lFi
  rw [← hRd] at lI
  rw [← hκ] at lk
  have L1 : Tendsto (fun K => (x.rowp K).eval x.e) atTop (𝓝 (((1 - 16 * e / 5) * ((Real.exp (-e) * (1 + e ^ 3 * th)) ^ 2 * (F⁻¹ - e ^ 4 * F * (p.1 * al ^ 2) *
      (1 - e ^ 2 * ((1 / 2 + bh) * Ri)) ^ 2) - 1) : ℝ) : ℂ)) := by
    have : ∀ K, (x.rowp K).eval x.e = ((1 - 16 * e / 5 : ℝ) : ℂ) * ((Ex K (-x.e) * ((1 + e ^ 3 * th : ℝ) : ℂ)) ^ 2 * ((x.Fsi K).eval x.e
        - ((e ^ 4 : ℝ) : ℂ) * (x.Fs K).eval x.e * ((p.1 * al ^ 2 : ℝ) : ℂ) * (1 - ((e ^ 2 * (1 / 2 + bh) : ℝ) : ℂ) * tI K (x.e ^ 2 * (algebraMap ℝ ℂ (1 / 2) + x.bh))) ^ 2) - 1) := fun K => by
      simp only [BA.rowp, IA.sg, xp, Ex, BA.hf, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, eval_neg, eval_smul]
      rw [c.y, hal, hth, hbh, hx.c.1]; simp only [Complex.coe_algebraMap]; push_cast; ring
    simp only [this]
    have := ((((lq.mul_const ((1 + e ^ 3 * th : ℝ) : ℂ)).pow 2).mul (lFi.sub (((lF.const_mul ((e ^ 4 : ℝ) : ℂ)).mul_const ((p.1 * al ^ 2 : ℝ) : ℂ)).mul
      (((lI.const_mul ((e ^ 2 * (1 / 2 + bh) : ℝ) : ℂ)).const_sub 1).pow 2)))).sub_const 1).const_mul ((1 - 16 * e / 5 : ℝ) : ℂ)
    convert this using 2; push_cast; ring
  have L2 : Tendsto (fun K => x.mRi K) atTop (𝓝 ((F * κ' * (1 - e ^ 2 * (1 / 2 + bh) * Ri) ^ 2 : ℝ) : ℂ)) := by
    have : ∀ K, x.mRi K = (x.Fs K).eval x.e * Ex K (-2 * x.e ^ 2 * (algebraMap ℝ ℂ (1 / 2) + x.ka)) * (1 - ((e ^ 2 * (1 / 2 + bh) : ℝ) : ℂ) * tI K (x.e ^ 2 * (algebraMap ℝ ℂ (1 / 2) + x.bh))) ^ 2 := fun K => by
      simp only [BA.mRi, xp, Ex, BA.hf, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, eval_neg, eval_smul]
      rw [hbh, hx.c.1]; simp only [Complex.coe_algebraMap]; push_cast; ring
    simp only [this]
    have := (lF.mul lk).mul (((lI.const_mul ((e ^ 2 * (1 / 2 + bh) : ℝ) : ℂ)).const_sub 1).pow 2)
    convert this using 2; push_cast; ring
  have E1 : ep * ((1 - 16 * e / 5) * ((Real.exp (-e) * (1 + e ^ 3 * th)) ^ 2 * (F⁻¹ - e ^ 4 * F * (p.1 * al ^ 2) * (1 - e ^ 2 * ((1 / 2 + bh) * Ri)) ^ 2) - 1))
      - e ^ 3 * (p.1 * Xx ^ 2) * (F * κ' * (1 - e ^ 2 * (1 / 2 + bh) * Ri) ^ 2) = 0 := by
    have g1 : Tendsto (fun K => x.e ^ 3 * x.rows K (ep:ℂ) 6) atTop (𝓝 (x.e ^ 3 * 0)) := hr.const_mul _
    have g2 : ∀ K, x.e ^ 3 * x.rows K (ep:ℂ) 6 = (ep:ℂ) * (x.rowp K).eval x.e - ((e ^ 3 * (p.1 * Xx ^ 2) : ℝ) : ℂ) * x.mRi K := fun K => by
      show x.e ^ 3 * ((ep:ℂ) * dval 3 (x.rowp K) x.e - x.y * x.Xx ^ 2 * x.mRi K) = _
      rw [← dval_mul 3 _ _ (low3 b_rowp), c.y, hXx, hx.c.1]; push_cast; ring
    simp only [g2, mul_zero] at g1
    have := tendsto_nhds_unique g1 ((L1.const_mul (ep:ℂ)).sub (L2.const_mul _))
    exact_mod_cast this.symm
  have Fp : 0 < F := by rw [hF]; exact Real.exp_pos _
  have Rip : 0 < Ri := by rw [hRd]; exact inv_pos.2 Rp
  have hRi : 1 - e ^ 2 * (1 / 2 + bh) * Ri = Ri := by
    have : Ri * (1 + e ^ 2 * (1 / 2 + bh)) = 1 := by rw [hRd]; exact inv_mul_cancel₀ Rp.ne'
    linear_combination -this
  have E2 : (1 - 16 * e / 5) * (S.q2 e 0 * (F⁻¹ - e ^ 4 * F * (p.1 * al ^ 2) * Ri ^ 2) - 1) - e ^ 2 * μ ^ 2 * (p.1 * Xx ^ 2) * (F * κ' * Ri ^ 2) = 0 := by
    rw [← mul_assoc (e ^ 2) (1 / 2 + bh) Ri, hRi] at E1
    rw [hq.1, hth, Complex.ofReal_re]
    apply mul_left_cancel₀ ep0.ne'
    rw [mul_zero]
    linear_combination E1 + e ^ 2 * (p.1 * Xx ^ 2 * (F * κ' * Ri ^ 2)) * he
  have hR : (S.toData e).R p = Ri⁻¹ := by
    rw [hRd, inv_inv, ← hbs]; rfl
  have hm : (S.toData e).m p = (F * κ')⁻¹ := by
    rw [hF, hκ]
    show Real.exp (2 * (S.toData e).k p - 2 * (S.toData e).U p) = (Real.exp (2 * (S.toData e).U p) * Real.exp (-(2 * (S.toData e).k p)))⁻¹
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have es0 : 0 ≤ epss e := by
    unfold epss; have : 0 ≤ 1 - 16 * e / 5 := by linarith
    positivity
  have q0 : 0 ≤ S.q2 e 0 := by rw [hq.1]; positivity
  have wt2 : (S.toData e).wt p ^ 2 = epss e * S.q2 e 0 := by rw [l2, neg_sq, mul_pow, Real.sq_sqrt es0, Real.sq_sqrt q0]
  have cc : c0 e ^ 2 = 3 * e / (4 * Real.pi) * e ^ 2 := by rw [c0, mul_pow, Real.sq_sqrt (by positivity)]
  have hv : (S.toData e).v p = p.1 * (e ^ 2 * al) * (S.toData e).wt p := by
    show (S.toData e).wp p + p.1 * (e ^ 2 * S.α p) * (S.toData e).wt p = _; rw [l3, has]; ring
  have hww : (S.toData e).ww p = -(epss e * S.q2 e 0) * (F⁻¹ - e ^ 4 * F * (p.1 * al ^ 2) * Ri ^ 2) := by
    rw [Data.ww, Data.Ysq, hv, hR, mul_pow, wt2, ← hF]
    have := hp.ne'
    field_simp; ring
  have hXr : x.Xx.re = Xx := by rw [hXx, Complex.ofReal_re]
  have hg : gdot (S.toData e).ψ (S.toData e).ψ p / ((S.toData e).m p * (S.toData e).Ysq p) = 3 * e / (4 * Real.pi) * (e ^ 2 * μ ^ 2 * (p.1 * Xx ^ 2) * (F * κ' * Ri ^ 2)) := by
    have κp : 0 < κ' := by rw [hκ]; exact Real.exp_pos _
    rw [gψ hx, hm, Data.Ysq, hR, cc, hXr]
    have := hp.ne'
    generalize 3 * e / (4 * Real.pi) = g
    field_simp
  rw [Data.twoP, hww, hg]
  show -(-(epss e * S.q2 e 0) * (F⁻¹ - e ^ 4 * F * (p.1 * al ^ 2) * Ri ^ 2)) - _ - epss e = 0
  rw [epss]
  linear_combination (3 * e / (4 * Real.pi)) * E2

end bdy

end RowsB

section bdy

variable {S : Scaled} {e μ : ℝ} {p : Pt} {x : BA ℂ}

/-- The conditions on `S`. -/
theorem row_F (h0 : 0 < e) (h1 : e < 1 / 100) (hp : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) (hx : BVal S e μ p x)
    (hcr : 2 * dy S.P1 p = -dz S.Q1 p ∧ S.Q1 p + 2 * p.1 * dy S.Q1 p = dz S.P1 p)
    (hr : ∀ i : Fin 7, i.1 < 5 → Tendsto (fun K => x.rows K (5 / 8) i) atTop (𝓝 0)) : (S.toData e).F p = (S.toData e).FK p ∧
      rad (S.toData e).F p = rad (S.toData e).FK p := RowsB.row_F h0 h1 hp hS hx hcr hr
theorem row_a (h0 : 0 < e) (h1 : e < 1 / 100) (hp : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) (hx : BVal S e μ p x)
    (hcr : 2 * dy S.P1 p = -dz S.Q1 p ∧ S.Q1 p + 2 * p.1 * dy S.Q1 p = dz S.P1 p)
    (hr : ∀ i : Fin 7, i.1 < 5 → Tendsto (fun K => x.rows K (5 / 8) i) atTop (𝓝 0)) : (S.toData e).α p = (S.toData e).aK p ∧
      rad (S.toData e).α p = rad (S.toData e).aK p := RowsB.row_a h0 h1 hp hS hx hcr hr
theorem row_Q (h0 : 0 < e) (hx : BVal S e μ p x) : (S.toData e).R p = (S.toData e).Q p ∧ rad (S.toData e).R p = rad (S.toData e).Q p := RowsB.row_Q h0 hx
theorem row_E (h0 : 0 < e) (h1 : e < 1 / 100) (hp : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) (hx : BVal S e μ p x)
    (hr : Tendsto (fun K => x.rows K (5 / 8) 0) atTop (𝓝 0)) (hk : Tendsto (fun K => x.rows K (5 / 8) 5) atTop (𝓝 0)) :
    Real.exp (2 * (S.toData e).k p) = (S.toData e).EK p := RowsB.row_E h0 h1 hp hS hx hr hk
/-- `ep = ε'(μ)`, `e = μ² ep`; `hq`: the value of `q²` at `s = 0`; `y > 0`. -/
theorem row_p {ep : ℝ} (h0 : 0 < e) (h1 : e < 1 / 100) (hp : 0 < p.1) (hS : p.1 + p.2 ^ 2 = 1) (hμ : 0 < μ) (he : e = μ ^ 2 * ep)
    (hx : BVal S e μ p x) (hq : S.q2 e 0 = (Real.exp (-e) * (1 + e ^ 3 * x.th.re)) ^ 2 ∧ (∀ᶠ s in 𝓝 0, ContinuousAt S.L s) ∧ S.L 0 = 0 ∧ ∀ᶠ s in 𝓝 0, ContinuousAt S.B s)
    (hr : Tendsto (fun K => x.rows K (ep:ℂ) 6) atTop (𝓝 0)) : (S.toData e).twoP p = 0 := RowsB.row_p h0 h1 hp hS hμ he hx hq hr

end bdy

end

end ExA

end KerrPerfectFluid
