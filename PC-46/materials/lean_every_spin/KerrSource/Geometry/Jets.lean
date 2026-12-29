import KerrSource.Geometry.Param
import KerrSource.Geometry.Eqs

/-! # The five equations of `Data.IsSol` give the jet equations of `KerrSource/Geometry/Eqs.lean`. -/

open scoped ContDiff

namespace KerrPerfectFluid

noncomputable section

variable {f g : Pt → ℝ}

theorem dy_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Pt) :
    dy (fun p => f p * g p) p = dy f p * g p + f p * dy g p := by
  have := ((hf.differentiable (by simp) p).hasFDerivAt.mul (hg.differentiable (by simp) p).hasFDerivAt).fderiv
  show fderiv ℝ (fun p => f p * g p) p _ = _
  rw [show (fun p => f p * g p) = f * g from rfl, this]; simp [dy]; ring
theorem dz_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Pt) :
    dz (fun p => f p * g p) p = dz f p * g p + f p * dz g p := by
  have := ((hf.differentiable (by simp) p).hasFDerivAt.mul (hg.differentiable (by simp) p).hasFDerivAt).fderiv
  show fderiv ℝ (fun p => f p * g p) p _ = _
  rw [show (fun p => f p * g p) = f * g from rfl, this]; simp [dz]; ring
theorem dy_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Pt) :
    dy (fun p => f p + g p) p = dy f p + dy g p := by
  have := ((hf.differentiable (by simp) p).hasFDerivAt.add (hg.differentiable (by simp) p).hasFDerivAt).fderiv
  show fderiv ℝ (fun p => f p + g p) p _ = _
  rw [show (fun p => f p + g p) = f + g from rfl, this]; rfl
theorem dz_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (p : Pt) :
    dz (fun p => f p + g p) p = dz f p + dz g p := by
  have := ((hf.differentiable (by simp) p).hasFDerivAt.add (hg.differentiable (by simp) p).hasFDerivAt).fderiv
  show fderiv ℝ (fun p => f p + g p) p _ = _
  rw [show (fun p => f p + g p) = f + g from rfl, this]; rfl
theorem dy_exp (hf : ContDiff ℝ ∞ f) (p : Pt) :
    dy (fun p => Real.exp (f p)) p = Real.exp (f p) * dy f p := by
  show fderiv ℝ (fun p => Real.exp (f p)) p _ = _
  rw [((hf.differentiable (by simp) p).hasFDerivAt.exp).fderiv]; rfl
theorem dz_exp (hf : ContDiff ℝ ∞ f) (p : Pt) :
    dz (fun p => Real.exp (f p)) p = Real.exp (f p) * dz f p := by
  show fderiv ℝ (fun p => Real.exp (f p)) p _ = _
  rw [((hf.differentiable (by simp) p).hasFDerivAt.exp).fderiv]; rfl
theorem dy_cst (c : ℝ) (p : Pt) : dy (fun _ => c) p = 0 := by simp [dy]
theorem dz_cst (c : ℝ) (p : Pt) : dz (fun _ => c) p = 0 := by simp [dz]
theorem dy_fst (p : Pt) : dy (fun p => p.1) p = 1 := by
  show fderiv ℝ Prod.fst p _ = _; rw [fderiv_fst]; rfl
theorem dz_fst (p : Pt) : dz (fun p => p.1) p = 0 := by
  show fderiv ℝ Prod.fst p _ = _; rw [fderiv_fst]; rfl

/-- First and second derivatives of `exp u`. -/
theorem jet_exp {u : Pt → ℝ} (hu : ContDiff ℝ ∞ u) (p : Pt) :
    let G := fun p => Real.exp (u p)
    dy G p = G p * dy u p ∧ dz G p = G p * dz u p ∧ dy (dy G) p = G p * (dy u p ^ 2 + dy (dy u) p) ∧
      dy (dz G) p = G p * (dy u p * dz u p + dy (dz u) p) ∧ dz (dz G) p = G p * (dz u p ^ 2 + dz (dz u) p) := by
  intro G
  have hG : ContDiff ℝ ∞ G := hu.exp
  have e1 : dy G = fun p => G p * dy u p := funext fun p => dy_exp hu p
  have e2 : dz G = fun p => G p * dz u p := funext fun p => dz_exp hu p
  refine ⟨dy_exp hu p, dz_exp hu p, ?_, ?_, ?_⟩
  · rw [e1, dy_mul hG (dy_smooth hu), e1]; ring
  · rw [e2, dy_mul hG (dz_smooth hu), e1]; ring
  · rw [e2, dz_mul hG (dz_smooth hu), e2]; ring

/-- First and second derivatives of `y u`. -/
theorem jet_ymul {u : Pt → ℝ} (hu : ContDiff ℝ ∞ u) (p : Pt) :
    let G := fun p : Pt => p.1 * u p
    dy G p = u p + p.1 * dy u p ∧ dz G p = p.1 * dz u p ∧ dy (dy G) p = 2 * dy u p + p.1 * dy (dy u) p ∧
      dy (dz G) p = dz u p + p.1 * dy (dz u) p ∧ dz (dz G) p = p.1 * dz (dz u) p := by
  intro G
  have h1 : ContDiff ℝ ∞ fun p : Pt => p.1 := contDiff_fst
  have e1 : dy G = fun p => u p + p.1 * dy u p := funext fun p => by rw [dy_mul h1 hu, dy_fst]; ring
  have e2 : dz G = fun p => p.1 * dz u p := funext fun p => by rw [dz_mul h1 hu, dz_fst]; ring
  refine ⟨congrFun e1 p, congrFun e2 p, ?_, ?_, ?_⟩
  · rw [e1, dy_add hu (h1.mul (dy_smooth hu)), dy_mul h1 (dy_smooth hu), dy_fst]; ring
  · rw [e2, dy_mul h1 (dz_smooth hu), dy_fst]; ring
  · rw [e2, dz_mul h1 (dz_smooth hu), dz_fst]; ring

/-- Jets of `R = 1 + β`. -/
theorem jet_R {b : Pt → ℝ} (hb : ContDiff ℝ ∞ b) :
    dy (fun p => 1 + b p) = dy b ∧ dz (fun p => 1 + b p) = dz b :=
  ⟨funext fun p => by rw [dy_add contDiff_const hb, dy_cst, zero_add],
   funext fun p => by rw [dz_add contDiff_const hb, dz_cst, zero_add]⟩

/-- Jets of `m = e^{2k-2U}` in terms of `k, U`. -/
theorem jet_lin {k U : Pt → ℝ} (hk : ContDiff ℝ ∞ k) (hU : ContDiff ℝ ∞ U) (a b : ℝ) :
    dy (fun p => a * k p + b * U p) = (fun p => a * dy k p + b * dy U p) ∧
    dz (fun p => a * k p + b * U p) = (fun p => a * dz k p + b * dz U p) :=
  ⟨funext fun p => by
      rw [dy_add (contDiff_const.mul hk) (contDiff_const.mul hU), dy_mul contDiff_const hk, dy_mul contDiff_const hU,
        dy_cst, dy_cst]; ring,
   funext fun p => by
      rw [dz_add (contDiff_const.mul hk) (contDiff_const.mul hU), dz_mul contDiff_const hk, dz_mul contDiff_const hU,
        dz_cst, dz_cst]; ring⟩

/-- The five equations at one point as pure algebra: `v = ϖ`, all other letters are values and derivatives at the point. -/
theorem eqs_alg {f : Cyl.Fields} {s : Cyl.Second} {w : Cyl.Matter} {q : Space}
    {v F m R al aly alz alyy alzz Uy Uz Uyy Uzz by_ bz byy bzz ky kz kyy kzz ch chy chz chyy chzz : ℝ}
    (hv : 0 < v) (hF : 0 < F) (hm : 0 < m) (hR : 0 < R)
    (f1 : f.F q = F) (f2 : f.F2 q = 2 * v * (F * (2 * Uy))) (f3 : f.F3 q = F * (2 * Uz))
    (o1 : f.om q = v ^ 2 * al) (o2 : f.om2 q = 2 * v * (al + v ^ 2 * aly)) (o3 : f.om3 q = v ^ 2 * alz)
    (y1 : f.Y q = v * R) (y2 : f.Y2 q = R + 2 * v ^ 2 * by_) (y3 : f.Y3 q = v * bz)
    (m1 : f.m q = m) (m2 : f.m2 q = 2 * v * (m * (2 * ky - 2 * Uy))) (m3 : f.m3 q = m * (2 * kz - 2 * Uz))
    (F22 : s.F22 = 2 * (F * (2 * Uy)) + 4 * v ^ 2 * (F * ((2 * Uy) ^ 2 + 2 * Uyy)))
    (F33 : s.F33 = F * ((2 * Uz) ^ 2 + 2 * Uzz))
    (o22 : s.om22 = 2 * (al + v ^ 2 * aly) + 4 * v ^ 2 * (2 * aly + v ^ 2 * alyy)) (o33 : s.om33 = v ^ 2 * alzz)
    (Y22 : s.Y22 = v * (6 * by_ + 4 * v ^ 2 * byy)) (Y33 : s.Y33 = v * bzz)
    (m22 : s.m22 = 2 * (m * (2 * ky - 2 * Uy)) + 4 * v ^ 2 * (m * ((2 * ky - 2 * Uy) ^ 2 + (2 * kyy - 2 * Uyy))))
    (m33 : s.m33 = m * ((2 * kz - 2 * Uz) ^ 2 + (2 * kzz - 2 * Uzz)))
    (p2 : w.ps2 = 2 * v * (ch + v ^ 2 * chy)) (p3 : w.ps3 = v ^ 2 * chz)
    (p22 : w.ps22 = 2 * (ch + v ^ 2 * chy) + 4 * v ^ 2 * (2 * chy + v ^ 2 * chyy)) (p33 : w.ps33 = v ^ 2 * chzz)
    (hU : Uzz + 4 * v ^ 2 * Uyy + 2 * (3 - 1) * Uy + (4 * v ^ 2 * by_ * Uy + bz * Uz) / R
      + F ^ 2 * (4 * v ^ 2 * (al + v ^ 2 * aly) * (al + v ^ 2 * aly) + v ^ 2 * alz * (v ^ 2 * alz)) / (2 * (v ^ 2 * R ^ 2))
      - m / F * (8 * Real.pi * w.wt ^ 2 - 4 * Real.pi * w.eps * F - 128 * Real.pi ^ 2 * w.Wt ^ 2 / (v ^ 2 * R ^ 2)) = 0)
    (ho : alzz + 4 * v ^ 2 * alyy + 2 * (5 - 1) * aly + 4 * (4 * v ^ 2 * aly * Uy + alz * Uz)
      - (4 * v ^ 2 * aly * by_ + alz * bz) / R + 4 * al * (4 * Uy - by_ / R)
      + 16 * Real.pi * m / (F * v ^ 2) * (w.wt * (w.wp + v ^ 2 * al * w.wt)
        - 16 * Real.pi * w.Wt * (w.Wp + v ^ 2 * al * w.Wt) / (v ^ 2 * R ^ 2)) = 0)
    (hY : bzz + 4 * v ^ 2 * byy + 2 * (4 - 1) * by_
      + 8 * Real.pi * m * R * (-w.wt ^ 2 / F + F * (w.wp + v ^ 2 * al * w.wt) ^ 2 / (v ^ 2 * R ^ 2) + w.eps)
      - 128 * Real.pi ^ 2 * m * (-w.Wt ^ 2 / F + F * (w.Wp + v ^ 2 * al * w.Wt) ^ 2 / (v ^ 2 * R ^ 2)) / (v ^ 2 * R) = 0)
    (hk : 2 * (kzz + 4 * v ^ 2 * kyy + 2 * (2 - 1) * ky)
      - 2 * m / F * (8 * Real.pi * w.wt ^ 2 - 4 * Real.pi * w.eps * F - 128 * Real.pi ^ 2 * w.Wt ^ 2 / (v ^ 2 * R ^ 2))
      + F ^ 2 * (4 * v ^ 2 * (al + v ^ 2 * aly) * (al + v ^ 2 * aly) + v ^ 2 * alz * (v ^ 2 * alz)) / (2 * (v ^ 2 * R ^ 2))
      + 2 * (4 * v ^ 2 * Uy * Uy + Uz * Uz)
      + 8 * Real.pi * (4 * v ^ 2 * (ch + v ^ 2 * chy) * (ch + v ^ 2 * chy) + v ^ 2 * chz * (v ^ 2 * chz)) / (v ^ 2 * R ^ 2)
      - 8 * Real.pi * m * (-w.wt ^ 2 / F + F * (w.wp + v ^ 2 * al * w.wt) ^ 2 / (v ^ 2 * R ^ 2))
      + 384 * Real.pi ^ 2 * m * (-w.Wt ^ 2 / F + F * (w.Wp + v ^ 2 * al * w.Wt) ^ 2 / (v ^ 2 * R ^ 2)) / (v ^ 2 * R ^ 2) = 0)
    (hp : chzz + 4 * v ^ 2 * chyy + 2 * (5 - 1) * chy - (4 * v ^ 2 * chy * by_ + chz * bz) / R - 4 * ch * by_ / R
      + m * R ^ 2 * (-w.wt * w.wt1 / F + F * (w.wp + v ^ 2 * al * w.wt) * (w.wp1 + v ^ 2 * al * w.wt1) / (v ^ 2 * R ^ 2))
      - 16 * Real.pi * m * (-w.wt * w.Wt / F + F * (w.wp + v ^ 2 * al * w.wt) * (w.Wp + v ^ 2 * al * w.Wt)
        / (v ^ 2 * R ^ 2)) / v ^ 2 = 0) :
    Cyl.eqU f s w q = 0 ∧ Cyl.eqO f s w q = 0 ∧ Cyl.eqY f s w q = 0 ∧ Cyl.eqK f s w q = 0 ∧ Cyl.eqPsi f w q = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Cyl.eqU, f1, f2, f3, o1, o2, o3, y1, y2, y3, m1, F22, F33]
    linear_combination (norm := (field_simp; ring1)) hU
  · simp only [Cyl.eqO, f1, f2, f3, o1, o2, o3, y1, y2, y3, m1, o22, o33]
    linear_combination (norm := (field_simp; ring1)) (F ^ 2 * v / R) * ho
  · simp only [Cyl.eqY, f1, o1, y1, m1, Y22, Y33]
    linear_combination (norm := (field_simp; ring1)) v * hY
  · simp only [Cyl.eqK, f1, f2, f3, o1, o2, o3, y1, y2, y3, m1, m2, m3, F22, F33, Y22, Y33, m22, m33, p2, p3]
    linear_combination (norm := (field_simp; ring1)) hk + (1 / R) * hY
  · simp only [Cyl.eqPsi, f1, o1, y1, y2, y3, m1, p2, p3, p22, p33]
    linear_combination (norm := (field_simp; ring1)) (v / R) * hp

end

end KerrPerfectFluid
