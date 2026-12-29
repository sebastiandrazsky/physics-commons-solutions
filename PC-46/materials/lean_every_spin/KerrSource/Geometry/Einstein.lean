import KerrSource.Geometry.ThetaInterior
import KerrSource.Geometry.InteriorMetric
import KerrSource.Geometry.GlobalChart
import KerrSource.Geometry.NearMinkowski
import KerrSource.Geometry.MatchMaps

/-! Einstein's equation off the axis and on it. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

theorem EinsteinL_christoffel {g : Space → Components} {x : Space} (hg : ContDiffAt ℝ ∞ g x) (hd : (g x).det ≠ 0)
    (k i j : Fin 4) : ContDiffAt ℝ ∞ (fun y => christoffel g y k i j) x := by
  have hi := MatchA_cd_iff.mp (MatchA_cd_inv hg hd)
  have h := MatchA_cd_iff.mp hg
  simp only [christoffel]
  refine ContDiffAt.div_const (ContDiffAt.sum fun l _ => (hi k l).mul ?_) 2
  exact ((MatchA_cd_sp (h l j) i).add (MatchA_cd_sp (h i l) j)).sub (MatchA_cd_sp (h i j) l)

/-- Cancelling an invertible matrix in a congruence. -/
theorem EinsteinL_cancel {A X Y : Components} (hA : A.det ≠ 0) (h : Aᵀ * X * A = Aᵀ * Y * A) : X = Y := by
  have hU := isUnit_iff_ne_zero.mpr hA
  have k : ∀ Z : Components, (A⁻¹)ᵀ * (Aᵀ * Z * A) * A⁻¹ = Z := fun Z => by
    have e1 : (A⁻¹)ᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hU, Matrix.transpose_one]
    calc (A⁻¹)ᵀ * (Aᵀ * Z * A) * A⁻¹ = ((A⁻¹)ᵀ * Aᵀ) * Z * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [e1, Matrix.mul_nonsing_inv _ hU, Matrix.one_mul, Matrix.mul_one]
  rw [← k X, h, k Y]

theorem EinsteinL_fluid (A G : Components) (W : Vector) (a b : ℝ) :
    Aᵀ * (Matrix.of fun i j => a * (W i * W j) + b * G i j) * A =
      Matrix.of fun i j => a * ((W ᵥ* A) i * (W ᵥ* A) j) + b * (Aᵀ * G * A) i j := by
  have e : ∀ (V : Vector) (H : Components), (Matrix.of fun i j => a * (V i * V j) + b * H i j) = a • Matrix.vecMulVec V V + b • H := by
    intro V H; ext i j; simp [Matrix.vecMulVec_apply]
  rw [e, e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_transpose]

theorem EinsteinL_polar {x : Space} (h : 0 < (Data.pc x).1) : ∃ q : Space, 0 < q 1 ∧ Data.cyl q = x := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : z ≠ 0 := by
    intro h0
    have a : x 0 = 0 := congrArg Complex.re h0
    have b : x 1 = 0 := congrArg Complex.im h0
    simp [Data.pc, a, b] at h
  refine ⟨![z.arg, ‖z‖, x 2], norm_pos_iff.mpr hz, ?_⟩
  ext i
  fin_cases i
  · exact Complex.norm_mul_cos_arg z
  · exact Complex.norm_mul_sin_arg z
  · rfl

theorem EinsteinL_cyl_smooth : ContDiff ℝ ∞ Data.cyl := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun q : Space => q 1 * Real.cos (q 0); fun_prop
  · show ContDiff ℝ ∞ fun q : Space => q 1 * Real.sin (q 0); fun_prop
  · show ContDiff ℝ ∞ fun q : Space => q 2; fun_prop

theorem EinsteinL_cyl_det (q : Space) (hq : 0 < q 1) : (jac (fun _ => 0) Data.cyl q).det ≠ 0 := by
  have : jac (fun _ => 0) Data.cyl q = !![1, 0, 0, 0; 0, -(q 1 * Real.sin (q 0)), Real.cos (q 0), 0;
      0, q 1 * Real.cos (q 0), Real.sin (q 0), 0; 0, 0, 0, 1] := by
    refine MatchA_jac_of rfl (fun c => by fin_cases c <;> rfl) (MatchA_H.const 0) fun c => ?_
    fin_cases c
    · refine (MatchA_H.c1.mul (MatchA_H.comp (Real.hasDerivAt_cos _) MatchA_H.c0)).of_eq ?_ ?_ ?_ <;> simp
    · refine (MatchA_H.c1.mul (MatchA_H.comp (Real.hasDerivAt_sin _) MatchA_H.c0)).of_eq ?_ ?_ ?_ <;> simp
    · exact MatchA_H.c2
  rw [this]
  have e : (!![1, 0, 0, 0; 0, -(q 1 * Real.sin (q 0)), Real.cos (q 0), 0;
      0, q 1 * Real.cos (q 0), Real.sin (q 0), 0; 0, 0, 0, 1] : Components).det = -q 1 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    linear_combination (-q 1) * Real.sin_sq_add_cos_sq (q 0)
  rw [e]; linarith

namespace Data

variable {d : Data} {δ ε : ℝ} {e : Space ≃ₜ Space} {κ : ℝ}

/-- Continuity of the Ricci tensor near one point. The determinant of `gin` may vanish outside the body,
because `gpre` is built from arbitrary cut-offs there, so `ricci_all` needs this local form. -/
theorem ricci_continuousAt {g : Space → Components} {x : Space} (hg : ContDiffAt ℝ ∞ g x) (hd : (g x).det ≠ 0) :
    ContinuousAt (ricci g) x := by
  have c := EinsteinL_christoffel hg hd
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  have : ContDiffAt ℝ ∞ (fun y => ricci g y i j) x := by
    simp only [ricci]
    exact ContDiffAt.sum fun k _ => ((MatchA_cd_sp (c k i j) k).sub (MatchA_cd_sp (c k i k) j)).add
      (ContDiffAt.sum fun l _ => ((c _ _ _).mul (c _ _ _)).sub ((c _ _ _).mul (c _ _ _)))
  exact this.continuousAt

theorem EinsteinL_gin_symm (X : Space) : (d.gin δ e X)ᵀ = d.gin δ e X := by
  simp only [gin, Matrix.transpose_mul, Matrix.transpose_transpose, gpre_symm, Matrix.mul_assoc]

theorem EinsteinL_gin_det (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) {X : Space} (hX : sq (e.symm X) ≤ 1) :
    (d.gin δ e X).det ≠ 0 := by
  have h1 : (d.gpre (e.symm X)).det ≠ 0 := det_G_ne fun i j => (g.gnear _ hX i j).trans hκ
  have h2 : ((d.J δ (e.symm X))⁻¹).det ≠ 0 :=
    (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr (MatchA_det_J g hκ _))).ne_zero
  rw [gin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero h2 h1) h2

theorem EinsteinL_symm_chart (g : d.Good δ e κ) (x : Space) : e.symm (d.Psi δ x) = x := by
  rw [← g.he, e.symm_apply_apply]

/-- `gin` pulled back to the cylindrical coordinates. -/
theorem EinsteinL_pull (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) {q : Space} (hq : 0 < q 1) (hz : q 2 ^ 2 ≤ 1) :
    (d.J δ (cyl q) * jac (fun _ => 0) cyl q)ᵀ * d.gin δ e (d.Psi δ (cyl q)) * (d.J δ (cyl q) * jac (fun _ => 0) cyl q) =
      Cyl.metric d.cf q := by
  rw [← gpre_cyl g.sol g.hδ g.small le_rfl hq hz, gin, EinsteinL_symm_chart g]
  have hU := isUnit_iff_ne_zero.mpr (MatchA_det_J g hκ (cyl q))
  generalize d.J δ (cyl q) = J at *
  generalize jac (fun _ => 0) cyl q = C
  generalize d.gpre (cyl q) = G
  have e1 : Jᵀ * (J⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hU, Matrix.transpose_one]
  calc (J * C)ᵀ * ((J⁻¹)ᵀ * G * J⁻¹) * (J * C) = Cᵀ * (Jᵀ * (J⁻¹)ᵀ) * G * (J⁻¹ * J) * C := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Cᵀ * G * C := by rw [e1, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one, Matrix.mul_one]

/-- The Ricci tensor of the reduced metric. -/
theorem EinsteinL_metric (g : d.Good δ e κ) {q : Space} (hq : 0 < q 1) (h1 : q 1 ^ 2 + q 2 ^ 2 < 1) :
    ricci (Cyl.metric d.cf) q = Matrix.of fun i j => 8 * Real.pi * ((d.wpre (cyl q) ᵥ* jac (fun _ => 0) cyl q) i *
      (d.wpre (cyl q) ᵥ* jac (fun _ => 0) cyl q) j) + 4 * Real.pi * d.eps * Cyl.metric d.cf q i j := by
  have h := g.sol
  have near : ∀ᶠ y : Space in nhds q, 0 < y 1 :=
    continuousAt_const.eventually_lt (by fun_prop : Continuous fun y : Space => y 1).continuousAt hq
  have ok := cyl_ok h hq
  obtain ⟨va, vb⟩ := cyl_val h hq
  obtain ⟨hU, ho, hY, hk, -⟩ := cyl_eqs h hq h1
  obtain ⟨tA, tB⟩ := th_cyl h hq
  obtain ⟨zA, zB⟩ := (th_zero h g.hδ g.small le_rfl).1 (pt q) (sq_nonneg _) h1.le
  rw [zA, mul_zero] at tA
  rw [zB] at tB
  have hRR : Cyl.RR d.cf q (d.cs q) = Matrix.of fun i j => 8 * Real.pi * (Cyl.wh d.cf (d.cw q) q i * Cyl.wh d.cf (d.cw q) q j)
      + 4 * Real.pi * d.eps * Cyl.G d.cf q i j := by
    ext i j
    exact Cyl.frame_fluid ok.F0 ok.Y0 ok.m0 va vb rfl rfl rfl rfl hU ho hY hk tA tB i j
  have key : ricci (Cyl.metric d.cf) q = (Cyl.E d.cf q)ᵀ * Cyl.RR d.cf q (d.cs q) * Cyl.E d.cf q := by
    ext i j
    exact Cyl.ricci_metric (near.mono fun y hy => cyl_ok h hy) (cyl_ok2 h hq) i j
  rw [key, hRR, EinsteinL_fluid, ← wpre_cyl h hq]
  rfl

theorem ricci_off (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) {X : Space} (hX : sq (e.symm X) < 1)
    (h0 : 0 < (pc (e.symm X)).1) (i j : Fin 4) :
    ricci (d.gin δ e) X i j = 8 * Real.pi * ((d.wpre (e.symm X) ᵥ* (d.J δ (e.symm X))⁻¹) i *
      (d.wpre (e.symm X) ᵥ* (d.J δ (e.symm X))⁻¹) j) + 4 * Real.pi * d.eps * d.gin δ e X i j := by
  obtain ⟨q, hq, hx⟩ := EinsteinL_polar h0
  have hXq : d.Psi δ (cyl q) = X := by rw [hx, ← g.he, e.apply_symm_apply]
  have h1 : q 1 ^ 2 + q 2 ^ 2 < 1 := by rwa [← hx, MatchA_cyl_sq] at hX
  have hz : q 2 ^ 2 < 1 := by nlinarith [sq_nonneg (q 1)]
  obtain ⟨sP, sh⟩ := chart_smooth g.hδ g.hδ1 g.sol g.small le_rfl
  have hc := EinsteinL_cyl_smooth
  have comp : ∀ y, jac (fun q => d.hT δ (cyl q)) (fun q => d.Psi δ (cyl q)) y = d.J δ (cyl y) * jac (fun _ => 0) cyl y := fun y =>
    MatchA_jac_comp (sh.differentiable (by simp) _) (sP.differentiable (by simp) _) (hc.differentiable (by simp) _)
  have near : ∀ᶠ y : Space in nhds q, 0 < y 1 ∧ y 2 ^ 2 < 1 :=
    (continuousAt_const.eventually_lt (by fun_prop : Continuous fun y : Space => y 1).continuousAt hq).and
      ((by fun_prop : Continuous fun y : Space => y 2 ^ 2).continuousAt.eventually_lt continuousAt_const hz)
  have hU := isUnit_iff_ne_zero.mpr (MatchA_det_J g hκ (cyl q))
  have hA : (d.J δ (cyl q) * jac (fun _ => 0) cyl q).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero (MatchA_det_J g hκ _) (EinsteinL_cyl_det q hq)
  have gs := gin_smooth g hκ
  have o3 : (3 : WithTop ℕ∞) ≤ ∞ := show ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top
  have o2 : (2 : WithTop ℕ∞) ≤ ∞ := show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top
  have pull : ricci (Cyl.metric d.cf) q = (d.J δ (cyl q) * jac (fun _ => 0) cyl q)ᵀ * ricci (d.gin δ e) X *
      (d.J δ (cyl q) * jac (fun _ => 0) cyl q) := by
    rw [← ricci_congr (g := fun y => (jac (fun q => d.hT δ (cyl q)) (fun q => d.Psi δ (cyl q)) y)ᵀ * d.gin δ e (d.Psi δ (cyl y)) *
      jac (fun q => d.hT δ (cyl q)) (fun q => d.Psi δ (cyl q)) y)
      (near.mono fun y hy => by simp only [comp]; exact EinsteinL_pull g hκ hy.1 hy.2.le)]
    ext a b
    have key := ricci_pull (g := d.gin δ e) (h := fun q => d.hT δ (cyl q)) (P := fun q => d.Psi δ (cyl q)) (x := q)
      ((sh.comp hc).contDiffAt.of_le o3) ((sP.comp hc).contDiffAt.of_le o3)
      (fun a b => (MatchA_cd_iff.mp gs.contDiffAt a b).of_le o2)
      (Filter.Eventually.of_forall EinsteinL_gin_symm) (by rw [hXq]; exact EinsteinL_gin_det g hκ hX.le) (by rw [comp]; exact hA) a b
    rw [key, comp, hXq]
  have main : ricci (d.gin δ e) X = Matrix.of fun i j => 8 * Real.pi * ((d.wpre (e.symm X) ᵥ* (d.J δ (e.symm X))⁻¹) i *
      (d.wpre (e.symm X) ᵥ* (d.J δ (e.symm X))⁻¹) j) + 4 * Real.pi * d.eps * d.gin δ e X i j := by
    refine EinsteinL_cancel hA ?_
    rw [← pull, EinsteinL_fluid, EinsteinL_metric g hq h1, ← EinsteinL_pull g hκ hq hz.le, hXq, ← hx, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc (d.J δ (cyl q))⁻¹, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
  rw [main]; rfl

theorem ricci_all (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) {X : Space} (hX : sq (e.symm X) < 1) (i j : Fin 4) :
    ricci (d.gin δ e) X i j = 8 * Real.pi * ((d.wpre (e.symm X) ᵥ* (d.J δ (e.symm X))⁻¹) i *
      (d.wpre (e.symm X) ᵥ* (d.J δ (e.symm X))⁻¹) j) + 4 * Real.pi * d.eps * d.gin δ e X i j := by
  by_cases h0 : 0 < (pc (e.symm X)).1
  · exact ricci_off g hκ hX h0 i j
  have h00 : (e.symm X) 0 ^ 2 + (e.symm X) 1 ^ 2 ≤ 0 := not_lt.mp h0
  have x0 : (e.symm X) 0 = 0 := by
    have : (e.symm X) 0 ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ((e.symm X) 1)]) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have gs := gin_smooth g hκ
  have cL : ContinuousAt (fun Y => ricci (d.gin δ e) Y i j) X :=
    continuousAt_pi.mp (continuousAt_pi.mp (ricci_continuousAt gs.contDiffAt (EinsteinL_gin_det g hκ hX.le)) i) j
  have cw : ∀ i, ContinuousAt (fun Y => (d.wpre (e.symm Y) ᵥ* (d.J δ (e.symm Y))⁻¹) i) X := by
    intro i
    have a : ContDiffAt ℝ ∞ (fun Y => (d.J δ (e.symm Y))⁻¹) X :=
      MatchA_cd_inv ((MatchA_J_smooth g _).comp X g.hsm.contDiffAt) (MatchA_det_J g hκ _)
    have b : ContDiffAt ℝ ∞ (fun Y => d.wpre (e.symm Y)) X := (gpre_smooth g.sol).2.1.contDiffAt.comp X g.hsm.contDiffAt
    have : ContDiffAt ℝ ∞ (fun Y => (d.wpre (e.symm Y) ᵥ* (d.J δ (e.symm Y))⁻¹) i) X := by
      simp only [Matrix.vecMul, dotProduct]
      exact ContDiffAt.sum fun k _ => (contDiffAt_pi.mp b k).mul (MatchA_cd_iff.mp a k i)
    exact this.continuousAt
  have cg : ContinuousAt (fun Y => d.gin δ e Y i j) X := (MatchA_cd_iff.mp gs.contDiffAt i j).continuousAt
  have cR : ContinuousAt (fun Y => 8 * Real.pi * ((d.wpre (e.symm Y) ᵥ* (d.J δ (e.symm Y))⁻¹) i *
      (d.wpre (e.symm Y) ᵥ* (d.J δ (e.symm Y))⁻¹) j) + 4 * Real.pi * d.eps * d.gin δ e Y i j) X :=
    (continuousAt_const.mul ((cw i).mul (cw j))).add (continuousAt_const.mul cg)
  let p : ℝ → Space := fun t => ![t, (e.symm X) 1, (e.symm X) 2]
  have p0 : p 0 = e.symm X := by ext k; fin_cases k <;> simp [p, x0]
  have pc' : Continuous p := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have γ : Filter.Tendsto (fun t => e (p t)) (nhdsWithin 0 {0}ᶜ) (nhds X) := by
    have := (e.continuous.comp pc').tendsto 0
    simp only [Function.comp, p0, e.apply_symm_apply] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (cL.tendsto.comp γ) (cR.tendsto.comp γ) ?_
  have hs : ∀ᶠ t in nhdsWithin (0:ℝ) {0}ᶜ, sq (p t) < 1 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine ContinuousAt.eventually_lt (f := fun t => sq (p t)) ?_ continuousAt_const (by rw [p0]; exact hX)
    exact ((by unfold sq; fun_prop : Continuous sq).comp pc').continuousAt
  filter_upwards [hs, self_mem_nhdsWithin] with t ht ht0
  refine ricci_off g hκ (by rw [e.symm_apply_apply]; exact ht) ?_ i j
  rw [e.symm_apply_apply]
  have : 0 < t ^ 2 := by have : t ≠ 0 := ht0; positivity
  show 0 < t ^ 2 + (e.symm X) 1 ^ 2
  positivity

end Data

end

end KerrPerfectFluid
