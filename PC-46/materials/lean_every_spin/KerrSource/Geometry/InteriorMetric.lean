import KerrSource.Geometry.ThetaInterior

/-! The interior metric in Cartesian coordinates. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

/-- Congruence of the special form of `gpre`. -/
theorem PreMetric_congr (J D D' : Components) (u v w u' v' w' : Vector) (a m q r s : ℝ)
    (hu : u ᵥ* J = u') (hv : v ᵥ* J = v') (hw : w ᵥ* J = w') (hD : Jᵀ * D * J = D') :
    Jᵀ * (Matrix.of fun i j => a * u i * u j + m * D i j + (q * v i * v j + r * (v i * w j + w i * v j) + s * w i * w j) : Components) * J =
      Matrix.of fun i j => a * u' i * u' j + m * D' i j + (q * v' i * v' j + r * (v' i * w' j + w' i * v' j) + s * w' i * w' j) := by
  subst hu hv hw hD
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  ring

theorem PreMetric_jac_cyl (q : Space) : jac (fun _ => 0) Data.cyl q =
    !![1, 0, 0, 0; 0, -(q 1 * Real.sin (q 0)), Real.cos (q 0), 0; 0, q 1 * Real.cos (q 0), Real.sin (q 0), 0; 0, 0, 0, 1] := by
  have a : ∀ i : Fin 3, HasFDerivAt (fun y : Space => y i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) q :=
    fun i => hasFDerivAt_apply i q
  have e0 : fderiv ℝ (fun y : Space => Data.cyl y 0) q = _ := ((a 1).mul (a 0).cos).fderiv
  have e1 : fderiv ℝ (fun y : Space => Data.cyl y 1) q = _ := ((a 1).mul (a 0).sin).fderiv
  have e2 : fderiv ℝ (fun y : Space => Data.cyl y 2) q = _ := (a 2).fderiv
  ext b i
  have hb : ∀ (c : Fin 3) (j : Fin 3), jac (fun _ => 0) Data.cyl q c.succ j.succ = fderiv ℝ (fun y => Data.cyl y c) q (Pi.single j 1) :=
    fun _ _ => rfl
  have h0 : ∀ j : Fin 3, jac (fun _ => 0) Data.cyl q 0 j.succ = 0 := fun j => by
    show fderiv ℝ (fun _ : Space => (0:ℝ)) q _ = 0
    simp
  have h1 : ∀ c : Fin 3, jac (fun _ => 0) Data.cyl q c.succ 0 = 0 := fun j => rfl
  refine Fin.cases ?_ (fun c => ?_) b <;> refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rw [h0]; fin_cases j <;> rfl
  · rw [h1]; fin_cases c <;> rfl
  · rw [hb]
    fin_cases c
    · show fderiv ℝ (fun y : Space => Data.cyl y 0) q _ = _
      rw [e0]; fin_cases j <;> simp
    · show fderiv ℝ (fun y : Space => Data.cyl y 1) q _ = _
      rw [e1]; fin_cases j <;> simp
    · show fderiv ℝ (fun y : Space => Data.cyl y 2) q _ = _
      rw [e2]; fin_cases j <;> simp

namespace Data

variable {d : Data} {δ ε : ℝ}

theorem PreMetric_pc_cyl (q : Space) : pc (cyl q) = pt q := by
  refine Prod.ext ?_ rfl
  show (q 1 * Real.cos (q 0)) ^ 2 + (q 1 * Real.sin (q 0)) ^ 2 = q 1 ^ 2
  linear_combination q 1 ^ 2 * Real.sin_sq_add_cos_sq (q 0)

theorem PreMetric_pc_rotate (θ : ℝ) (x : Space) : pc (rotate θ x) = pc x := by
  refine Prod.ext ?_ rfl
  show (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 + (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- `gpre` in the form of `PreMetric_congr`. -/
theorem PreMetric_form (x : Space) : d.gpre x = Matrix.of fun i j =>
    (-d.F (pc x)) * d.vpt x i * d.vpt x j + d.m (pc x) * (Matrix.diagonal ![0, 1, 1, 1] : Components) i j
    + (d.Dq (pc x) / d.F (pc x) * vph x i * vph x j
      + d.R (pc x) ^ 2 * d.cp (pc x) / d.F (pc x) * (vph x i * vdz j + vdz i * vph x j)
      + d.R (pc x) ^ 2 * (pc x).1 * d.cp (pc x) ^ 2 / d.F (pc x) * vdz i * vdz j) := by
  ext i j
  simp only [gpre, Matrix.of_apply]
  ring

theorem PreMetric_mF (p : Pt) : d.m p * d.F p = Real.exp (2 * d.k p) := by
  rw [m, F, ← Real.exp_add]; congr 1; ring

theorem PreMetric_pc_smooth : ContDiff ℝ ∞ pc := by unfold pc; fun_prop

theorem gpre_smooth (h : d.IsSol δ) : ContDiff ℝ ∞ d.gpre ∧ ContDiff ℝ ∞ d.wpre ∧ ContDiff ℝ ∞ d.upre := by
  obtain ⟨hF, hm, hR, -, hwt, -, -, hwp, -, -, hct, hcp, hDq, -⟩ := smooth_all h
  have c := PreMetric_pc_smooth
  have hF0 : ∀ x, d.F (pc x) ≠ 0 := fun x => (Real.exp_pos _).ne'
  have hm0 : ∀ x, d.m (pc x) ≠ 0 := fun x => (Real.exp_pos _).ne'
  have hR0 : ∀ x, d.R (pc x) ≠ 0 := fun x => (h.R_pos _).ne'
  have hF := hF.comp c
  have hm := hm.comp c
  have hR := hR.comp c
  have hwt := hwt.comp c
  have hwp := hwp.comp c
  have hct := hct.comp c
  have hcp := hcp.comp c
  have hDq := hDq.comp c
  have hα := h.smα.comp c
  have hχ := h.smχ.comp c
  have hχy := (dy_smooth h.smχ).comp c
  have hχz := (dz_smooth h.smχ).comp c
  have hy : ContDiff ℝ ∞ fun x => (pc x).1 := contDiff_fst.comp c
  simp only [Function.comp_def] at *
  have hvz : ContDiff ℝ ∞ fun x => d.vz (pc x) := by
    unfold vz
    exact ContDiff.div (by fun_prop) hR hR0
  have hu : ∀ i, ContDiff ℝ ∞ fun x => d.vpt x i := by
    intro i; fin_cases i <;> simp [vpt] <;> fun_prop
  have hv : ∀ i, ContDiff ℝ ∞ fun x => vph x i := by
    intro i; fin_cases i <;> simp [vph] <;> fun_prop
  refine ⟨?_, ?_, ?_⟩
  · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    have := hu i
    have := hu j
    have := hv i
    have := hv j
    simp only [gpre, Matrix.of_apply]
    exact ContDiff.add (by fun_prop) (ContDiff.div (by fun_prop) hF hF0)
  · have q1 := hχz.div hR hR0
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp [wpre] <;> fun_prop
  · have hR2 : ∀ x, d.R (pc x) ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (hR0 x)
    have hRm : ∀ x, d.R (pc x) * d.m (pc x) ≠ 0 := fun x => mul_ne_zero (hR0 x) (hm0 x)
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i <;> simp only [upre, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop (disch := assumption)

theorem gpre_symm (x : Space) : (d.gpre x)ᵀ = d.gpre x := by
  ext i j
  have : (Matrix.diagonal ![0, 1, 1, 1] : Components) j i = (Matrix.diagonal ![0, 1, 1, 1] : Components) i j :=
    congrFun (congrFun (Matrix.diagonal_transpose _) i) j
  simp only [gpre, Matrix.transpose_apply, Matrix.of_apply, this]
  ring

theorem gpre_axial (θ : ℝ) (x : Space) : (rotationJacobian θ)ᵀ * d.gpre (rotate θ x) * rotationJacobian θ = d.gpre x ∧
    d.upre (rotate θ x) = rotationJacobian θ *ᵥ d.upre x := by
  have hc := Real.sin_sq_add_cos_sq θ
  constructor
  · rw [PreMetric_form, PreMetric_form, PreMetric_pc_rotate]
    refine PreMetric_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · ext i
      simp only [vpt, PreMetric_pc_rotate]
      fin_cases i <;> simp [rotate, rotationJacobian, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      · linear_combination d.α (pc x) * x 1 * hc
      · linear_combination -d.α (pc x) * x 0 * hc
    · ext i
      fin_cases i <;> simp [vph, rotate, rotationJacobian, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      · linear_combination -x 1 * hc
      · linear_combination x 0 * hc
    · ext i
      fin_cases i <;> simp [vdz, rotationJacobian, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotationJacobian, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_four] <;>
        first | linear_combination hc | ring
  · ext i
    simp only [upre, PreMetric_pc_rotate]
    fin_cases i <;> simp [rotate, rotationJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem gpre_cyl (h : d.IsSol δ) (hδ : 0 < δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {q : Space} (hq : 0 < q 1)
    (hz : q 2 ^ 2 ≤ 1) :
    (jac (fun _ => 0) cyl q)ᵀ * d.gpre (cyl q) * jac (fun _ => 0) cyl q = Cyl.metric d.cf q := by
  have hD : q 1 ^ 2 * d.Dq (pt q) = d.R (pt q) ^ 2 - d.m (pt q) * d.F (pt q) := by
    rw [PreMetric_mF]; exact Dq_eq h hδ hs hε (p := pt q) hz
  have hF : d.F (pt q) ≠ 0 := (Real.exp_pos _).ne'
  have hc := Real.sin_sq_add_cos_sq (q 0)
  rw [PreMetric_form, PreMetric_pc_cyl, PreMetric_jac_cyl]
  rw [PreMetric_congr _ _ (!![0, 0, 0, 0; 0, q 1 ^ 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]) _ _ _
    ![1, -(q 1 ^ 2 * d.α (pt q)), 0, d.ct (pt q) - d.α (pt q) * q 1 ^ 2 * d.cp (pt q)] ![0, q 1 ^ 2, 0, 0] ![0, 0, 0, 1]
    _ _ _ _ _ ?_ ?_ ?_ ?_]
  · ext i j
    simp only [Cyl.metric, Cyl.E, Cyl.G, cf, om, show (pt q).1 = q 1 ^ 2 from rfl]
    generalize d.F (pt q) = F at *
    generalize d.m (pt q) = m at *
    generalize d.R (pt q) = R at *
    generalize d.Dq (pt q) = D at *
    generalize d.α (pt q) = a at *
    generalize d.ct (pt q) = ct at *
    generalize d.cp (pt q) = cp at *
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      first | (field_simp; done) | (field_simp; ring1) | (left; ring1) | linear_combination (norm := (field_simp; ring1)) (q 1 ^ 2 / F) * hD
  · ext i
    simp only [vpt, PreMetric_pc_cyl, show (pt q).1 = q 1 ^ 2 from rfl]
    fin_cases i <;> simp [cyl, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    · linear_combination -(q 1 ^ 2 * d.α (pt q)) * hc
    · ring
  · ext i
    fin_cases i <;> simp [vph, cyl, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    · linear_combination q 1 ^ 2 * hc
    · ring
  · ext i
    fin_cases i <;> simp [vdz, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_four] <;>
      first | linear_combination q 1 ^ 2 * hc | linear_combination hc | ring

theorem wpre_cyl (h : d.IsSol δ) {q : Space} (hq : 0 < q 1) :
    d.wpre (cyl q) ᵥ* jac (fun _ => 0) cyl q = Cyl.wh d.cf (d.cw q) q ᵥ* Cyl.E d.cf q := by
  have hR : d.R (pt q) ≠ 0 := (h.R_pos _).ne'
  have hw : d.wp (pt q) = q 1 ^ 2 * d.hwp (pt q) := (quot_eq h (pt q)).2.2
  have hc := Real.sin_sq_add_cos_sq (q 0)
  have e1 : dy d.ψ (pt q) = d.χ (pt q) + q 1 ^ 2 * dy d.χ (pt q) := (jet_ymul h.smχ (pt q)).1
  have e2 : dz d.ψ (pt q) = q 1 ^ 2 * dz d.χ (pt q) := (jet_ymul h.smχ (pt q)).2.1
  have hq' := hq.ne'
  rw [PreMetric_jac_cyl]
  ext i
  simp only [wpre, PreMetric_pc_cyl, Cyl.wh, Cyl.E, cf, cw, vz, hw, e1, e2, om, show (pt q).1 = q 1 ^ 2 from rfl]
  fin_cases i <;> simp [cyl, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  · linear_combination q 1 ^ 2 * d.hwp (pt q) * hc
  · linear_combination (norm := (field_simp; ring1)) q 1 * dz d.χ (pt q) / d.R (pt q) * hc
  · field_simp; ring

theorem gpre_upre (h : d.IsSol δ) (hδ : 0 < δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {x : Space} (hx : sq x ≤ 1) :
    d.gpre x *ᵥ d.upre x = d.wpre x ∧ dotProduct (d.upre x) (d.wpre x) = -(d.tp (pc x) + d.eps) := by
  have hz : (pc x).2 ^ 2 ≤ 1 := by
    have : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 := hx
    show x 2 ^ 2 ≤ 1
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hD : (x 0 ^ 2 + x 1 ^ 2) * d.Dq (pc x) = d.R (pc x) ^ 2 - d.m (pc x) * d.F (pc x) := by
    rw [PreMetric_mF]; exact Dq_eq h hδ hs hε (p := pc x) hz
  have hF : d.F (pc x) ≠ 0 := (Real.exp_pos _).ne'
  have hm : d.m (pc x) ≠ 0 := (Real.exp_pos _).ne'
  have hR : d.R (pc x) ≠ 0 := (h.R_pos _).ne'
  simp only [gpre, upre, wpre, vpt, vph, vdz, tp, vz, show (pc x).1 = x 0 ^ 2 + x 1 ^ 2 from rfl]
  generalize d.F (pc x) = F at *
  generalize d.m (pc x) = m at *
  generalize d.R (pc x) = R at *
  generalize d.Dq (pc x) = D at *
  generalize d.α (pc x) = a at *
  generalize d.ct (pc x) = ct at *
  generalize d.cp (pc x) = cp at *
  generalize d.wt (pc x) = wt at *
  generalize d.hwp (pc x) = H at *
  generalize d.χ (pc x) = ch at *
  generalize dy d.χ (pc x) = chy at *
  generalize dz d.χ (pc x) = chz at *
  generalize x 0 = X at *
  generalize x 1 = Y at *
  constructor
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.diagonal]
    · field_simp; ring
    · linear_combination (norm := (field_simp; ring1))
        -(Y * (F * (a * wt + H) / R ^ 2 - cp * (-(2 * (ch + (X ^ 2 + Y ^ 2) * chy)) / R) / m) / F) * hD
    · linear_combination (norm := (field_simp; ring1))
        (X * (F * (a * wt + H) / R ^ 2 - cp * (-(2 * (ch + (X ^ 2 + Y ^ 2) * chy)) / R) / m) / F) * hD
    · field_simp; ring
  · simp [dotProduct, Fin.sum_univ_four]
    field_simp; ring

/-! ### `gpre_near` -/

theorem PreMetric_vert_le {f : Pt → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) {p : Pt} (hp : 0 ≤ p.1) (h1 : p.1 + p.2 ^ 2 ≤ 1)
    (hf : ∀ s, 0 < s → s + p.2 ^ 2 ≤ 1 → |f (s, p.2)| ≤ κ) : |vert f p| ≤ κ := by
  rcases (by linarith : 0 ≤ 1 - p.2 ^ 2 - p.1).eq_or_lt with h0 | h0
  · simp only [vert, ← h0]; simpa using hκ
  · have hI : ‖∫ t in (0:ℝ)..1, f (p.1 + t * (1 - p.2 ^ 2 - p.1), p.2)‖ ≤ κ * |(1:ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      refine hf _ (by nlinarith [ht.1, mul_pos ht.1 h0]) ?_
      nlinarith [mul_le_mul_of_nonneg_right ht.2 h0.le]
    rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hI
    have h2 : |-(1 / 2) * (1 - p.2 ^ 2 - p.1)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg p.2]
    rw [vert, abs_mul]
    calc _ ≤ 1 * κ := mul_le_mul h2 hI (abs_nonneg _) zero_le_one
      _ = κ := one_mul _

theorem PreMetric_exp {t c : ℝ} (h : |t| ≤ c) (hc : c ≤ 1) : |Real.exp t - 1| ≤ 2 * c :=
  (Real.abs_exp_sub_one_le (h.trans hc)).trans (by linarith)

/-- `fht`, `fhp` as functions of `y` and of the values of `F, m, R, α, hWt, hWp`. -/
def PreMetric_T2 (x : ℝ × (Fin 6 → ℝ)) : ℝ × ℝ :=
  (16 * Real.pi * x.2 1 / x.2 2 *
    ((-1 / x.2 0 + x.2 0 * x.1 * x.2 3 ^ 2 / x.2 2 ^ 2) * x.2 4 + x.2 0 * x.2 3 * x.1 * x.2 5 / x.2 2 ^ 2),
   16 * Real.pi * x.2 1 * x.2 0 / x.2 2 ^ 3 * (x.2 3 * x.2 4 + x.2 5))

theorem PreMetric_fh_near {κ : ℝ} (hκ : 0 < κ) : ∃ ε > 0, ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ w : Fin 6 → ℝ,
    dist w ![1, 1, 1, 0, 0, 0] ≤ ε → ‖PreMetric_T2 (y, w)‖ < κ := by
  have hO : IsOpen {x : ℝ × (Fin 6 → ℝ) | x.2 0 ≠ 0 ∧ x.2 2 ≠ 0} :=
    (isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop) continuous_const)
  have hT : ContinuousOn PreMetric_T2 {x : ℝ × (Fin 6 → ℝ) | x.2 0 ≠ 0 ∧ x.2 2 ≠ 0} := by
    intro x hx
    obtain ⟨h0, h2⟩ := hx
    have h22 : x.2 2 ^ 2 ≠ 0 := pow_ne_zero 2 h2
    have h23 : x.2 2 ^ 3 ≠ 0 := pow_ne_zero 3 h2
    refine ContinuousAt.continuousWithinAt ?_
    unfold PreMetric_T2
    fun_prop (disch := assumption)
  obtain ⟨ε, he, H⟩ := compact_near (w0 := fun _ => ![1, 1, 1, 0, 0, 0]) (isCompact_Icc (a := (0:ℝ)) (b := 1)) continuousOn_const
    hO hT (fun y _ => ⟨by simp, by simp [PreMetric_T2]⟩) hκ
  exact ⟨ε, he, fun y hy w hw => (H y hy w hw).2⟩

theorem PreMetric_dyR (h : d.IsSol δ) (p : Pt) : dy (fun p => d.R p ^ 2 - Real.exp (2 * d.k p)) p =
    2 * d.R p * dy d.β p - 2 * Real.exp (2 * d.k p) * dy d.k p := by
  have hR : ContDiff ℝ ∞ d.R := (smooth_all h).2.2.1
  have hk : ContDiff ℝ ∞ fun p => 2 * d.k p := contDiff_const.mul h.smk
  have e : (fun p => d.R p ^ 2 - Real.exp (2 * d.k p)) = fun p => d.R p * d.R p + (-1) * Real.exp (2 * d.k p) := by
    funext p; ring
  have eR : dy d.R = dy d.β := (jet_R h.smβ).1
  rw [e, dy_add (hR.mul hR) (contDiff_const.mul hk.exp), dy_mul hR hR, dy_mul contDiff_const hk.exp, dy_exp hk,
    dy_mul contDiff_const h.smk, dy_cst, dy_cst, eR]
  ring

/-- The seven numbers. -/
theorem PreMetric_seven {κ : ℝ} (hκ : 0 < κ) : ∃ ε > 0, ∀ d : Data, d.IsSol δ → d.Small δ ε →
    ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 → |d.F p - 1| ≤ κ ∧ |d.m p - 1| ≤ κ ∧ |d.R p - 1| ≤ κ ∧ |d.α p| ≤ κ ∧
      |d.ct p| ≤ κ ∧ |d.cp p| ≤ κ ∧ |d.Dq p| ≤ κ := by
  obtain ⟨ε1, he1, H1⟩ := PreMetric_fh_near hκ
  have hpos : 0 < min (1 / 100) (min (ε1 / 8) (κ / 8)) := by positivity
  refine ⟨_, hpos, fun d h hs => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (1 / 100) (min (ε1 / 8) (κ / 8)) := ⟨_, rfl⟩
  rw [← hε] at hs hpos
  have a1 : ε ≤ 1 / 100 := hε ▸ min_le_left _ _
  have a2 : 8 * ε ≤ ε1 := by
    have : ε ≤ ε1 / 8 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have a3 : 8 * ε ≤ κ := by
    have : ε ≤ κ / 8 := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have B : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 → |d.F p - 1| ≤ 8 * ε ∧ |d.m p - 1| ≤ 8 * ε ∧ |d.R p - 1| ≤ 8 * ε ∧
      |d.α p| ≤ 8 * ε ∧ |dy (fun p => d.R p ^ 2 - Real.exp (2 * d.k p)) p| ≤ 8 * ε := by
    intro p hp h1
    obtain ⟨bU, bα, bβ, bk, bβy, bky⟩ := hs.fields p hp h1
    have b1 := abs_le.mp bU
    have b2 := abs_le.mp bk
    refine ⟨?_, ?_, ?_, by linarith, ?_⟩
    · exact (PreMetric_exp (c := 2 * ε) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)).trans (by linarith)
    · exact (PreMetric_exp (c := 4 * ε) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)).trans (by linarith)
    · rw [R, add_sub_cancel_left]; linarith
    · rw [PreMetric_dyR h]
      have e1 := abs_le.mp (PreMetric_exp (t := 2 * d.k p) (c := 2 * ε) (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith))
      have e2 := abs_le.mp bβ
      have r1 : |2 * d.R p| ≤ 3 := by rw [R, abs_le]; constructor <;> linarith
      have r2 : |2 * Real.exp (2 * d.k p)| ≤ 3 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ |2 * d.R p * dy d.β p| + |2 * Real.exp (2 * d.k p) * dy d.k p| := abs_sub _ _
        _ ≤ 3 * ε + 3 * ε := by
          rw [abs_mul, abs_mul (2 * Real.exp _)]
          exact add_le_add (mul_le_mul r1 bβy (abs_nonneg _) (by norm_num)) (mul_le_mul r2 bky (abs_nonneg _) (by norm_num))
        _ ≤ 8 * ε := by linarith
  have G : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 ≤ 1 → |d.fht p| ≤ κ ∧ |d.fhp p| ≤ κ := by
    intro p hp h1
    obtain ⟨q1, q2, -⟩ := quot_eq h p
    obtain ⟨l1, l2⟩ := hs.laws p hp.le h1
    have w1 : |d.hWt p| ≤ ε := by
      rw [q1, abs_mul, abs_of_pos hp, mul_comm] at l1
      exact le_of_mul_le_mul_right l1 hp
    have w2 : |d.hWp p| ≤ ε := by
      have hp2 : 0 < p.1 ^ 2 := by positivity
      rw [q2, abs_mul, abs_of_pos hp2, mul_comm] at l2
      exact le_of_mul_le_mul_right l2 hp2
    obtain ⟨c1, c2, c3, c4, -⟩ := B p hp.le h1
    have := H1 p.1 ⟨hp.le, by nlinarith [sq_nonneg p.2]⟩ ![d.F p, d.m p, d.R p, d.α p, d.hWt p, d.hWp p] (by
      refine (dist_pi_le_iff he1.le).mpr fun i => ?_
      rw [Real.dist_eq]
      fin_cases i <;> simp <;> linarith)
    have t := (Prod.norm_def _).symm.trans_lt this
    exact ⟨(le_max_left _ _).trans t.le, (le_max_right _ _).trans t.le⟩
  intro p hp h1
  obtain ⟨c1, c2, c3, c4, -⟩ := B p hp h1
  refine ⟨c1.trans a3, c2.trans a3, c3.trans a3, c4.trans a3, ?_, ?_, ?_⟩
  · exact PreMetric_vert_le hκ.le hp h1 fun s h0 h2 => (G (s, p.2) h0 h2).1
  · exact PreMetric_vert_le hκ.le hp h1 fun s h0 h2 => (G (s, p.2) h0 h2).2
  · have hI : ‖d.Dq p‖ ≤ κ * |(1:ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have : t * p.1 ≤ p.1 := mul_le_of_le_one_left hp ht.2
      exact (B (t * p.1, p.2) (mul_nonneg ht.1.le hp) (by show t * p.1 + p.2 ^ 2 ≤ 1; linarith)).2.2.2.2.trans a3
    simpa using hI

/-- `gpre - η` as a function of `x` and the seven numbers `F, m, R, α, ct, cp, Dq`. -/
def PreMetric_T (z : Space × (Fin 7 → ℝ)) : Components := Matrix.of fun i j =>
  let x := z.1
  let w := z.2
  let P : Vector := ![1, w 3 * x 1, -(w 3 * x 0), w 4 - w 3 * (x 0 ^ 2 + x 1 ^ 2) * w 5];
  -w 0 * P i * P j + w 1 * Matrix.diagonal ![0, 1, 1, 1] i j
  + (w 6 * vph x i * vph x j + w 2 ^ 2 * w 5 * (vph x i * vdz j + vdz i * vph x j)
      + w 2 ^ 2 * (x 0 ^ 2 + x 1 ^ 2) * w 5 ^ 2 * vdz i * vdz j) / w 0 - minkowski i j

theorem gpre_near (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ) : ∃ ε > 0, ∀ d : Data, d.IsSol δ → d.Small δ ε →
    ∀ x, sq x ≤ 1 → ∀ i j, |d.gpre x i j - minkowski i j| ≤ κ := by
  have hK : IsCompact {x : Space | sq x ≤ 1} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by unfold sq; fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := 1)).subset fun x hx => ?_
    have hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 := hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hO : IsOpen {z : Space × (Fin 7 → ℝ) | z.2 0 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have hT : ContinuousOn PreMetric_T {z : Space × (Fin 7 → ℝ) | z.2 0 ≠ 0} := by
    intro z hz
    have hz : z.2 0 ≠ 0 := hz
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have hP : ∀ i, Continuous fun z : Space × (Fin 7 → ℝ) =>
        (![1, z.2 3 * z.1 1, -(z.2 3 * z.1 0), z.2 4 - z.2 3 * (z.1 0 ^ 2 + z.1 1 ^ 2) * z.2 5] : Vector) i := by
      intro i; fin_cases i <;> simp <;> fun_prop
    have hv : ∀ i, Continuous fun z : Space × (Fin 7 → ℝ) => vph z.1 i := by
      intro i; fin_cases i <;> simp [vph] <;> fun_prop
    have := hP i
    have := hP j
    have := hv i
    have := hv j
    simp only [PreMetric_T, Matrix.of_apply]
    fun_prop (disch := assumption)
  obtain ⟨ε1, he1, H1⟩ := compact_near (w0 := fun _ => ![1, 1, 1, 0, 0, 0, 0]) hK continuousOn_const hO hT (fun x _ => ⟨by simp, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [PreMetric_T, minkowski, Matrix.diagonal]⟩) hκ
  obtain ⟨ε, he, H⟩ := PreMetric_seven (δ := δ) he1
  refine ⟨ε, he, fun d h hs x hx i j => ?_⟩
  have hx' : (pc x).1 + (pc x).2 ^ 2 ≤ 1 := hx
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := H d h hs (pc x) (by show 0 ≤ x 0 ^ 2 + x 1 ^ 2; positivity) hx'
  have := (H1 x hx ![d.F (pc x), d.m (pc x), d.R (pc x), d.α (pc x), d.ct (pc x), d.cp (pc x), d.Dq (pc x)] (by
      refine (dist_pi_le_iff he1.le).mpr fun i => ?_
      rw [Real.dist_eq]
      fin_cases i <;> simp <;> linarith)).2
  exact (Matrix.norm_entry_le_entrywise_sup_norm _ (i := i) (j := j)).trans this.le

end Data

end

end KerrPerfectFluid
