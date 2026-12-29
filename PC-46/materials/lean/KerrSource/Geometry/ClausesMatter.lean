import KerrSource.Geometry.GlobalChart
import KerrSource.Geometry.InteriorMetric
import KerrSource.Geometry.NearMinkowski
import KerrSource.Geometry.MatchMaps

/-! Clauses on the matter. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Data

variable {d : Data} {δ ε : ℝ} {e : Space ≃ₜ Space} {κ : ℝ}

private theorem ClausesB_pc (y : Space) : 0 ≤ (pc y).1 := by simp only [pc]; positivity

private theorem ClausesB_body {x : Space} (hx : x ∈ (d.src δ e).body) : sq (e.symm x) ≤ 1 := by
  have : sq (e.symm x) - 1 ≤ 0 := hx
  linarith

/-- The enthalpy `n² = 2p + ε_s` is positive on the body. -/
private theorem ClausesB_n (g : d.Good δ e κ) {x : Space} (hx : x ∈ (d.src δ e).body) :
    0 < d.tp (pc (e.symm x)) + d.eps :=
  add_pos_of_nonneg_of_pos (tp_nonneg g.sol (ClausesB_pc _) (ClausesB_body hx)) g.sol.eps_pos

theorem cl_smooth_matter (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) : ContDiffOn ℝ 1 (d.src δ e).density (d.src δ e).body ∧
    ContDiffOn ℝ 1 (d.src δ e).pressure (d.src δ e).body ∧ ContDiffOn ℝ 1 (d.src δ e).velocity (d.src δ e).body := by
  have ht : ContDiff ℝ ∞ fun X => d.tp (pc (e.symm X)) := (JetsA_smtp g.sol).comp (PreMetric_pc_smooth.comp g.hsm)
  have hp : ContDiff ℝ ∞ (d.src δ e).pressure := ht.div_const 2
  refine ⟨((hp.add contDiff_const).of_le (by simp)).contDiffOn, (hp.of_le (by simp)).contDiffOn, fun x hx => ?_⟩
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.of_le (n := ∞) ?_ (by simp))
  have hn := ClausesB_n g hx
  have hJ : ContDiffAt ℝ ∞ (fun X => d.J δ (e.symm X)) x := (MatchA_J_smooth g _).comp x g.hsm.contDiffAt
  have hu : ContDiffAt ℝ ∞ (fun X => d.upre (e.symm X)) x := (gpre_smooth g.sol).2.2.contDiffAt.comp x g.hsm.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun X => (Real.sqrt (d.tp (pc (e.symm X)) + d.eps))⁻¹) x :=
    ((ht.contDiffAt.add contDiffAt_const).sqrt hn.ne').inv (Real.sqrt_pos.mpr hn).ne'
  have h2 : ContDiffAt ℝ ∞ (fun X => d.J δ (e.symm X) *ᵥ d.upre (e.symm X)) x := by
    refine contDiffAt_pi.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun j _ => (MatchA_cd_iff.mp hJ i j).mul (contDiffAt_pi.mp hu j)
  exact h1.smul h2

theorem cl_pressure (g : d.Good δ e κ) : (∀ x ∈ (d.src δ e).body, 0 ≤ (d.src δ e).pressure x) ∧
    ∀ x ∈ (d.src δ e).boundary, (d.src δ e).pressure x = 0 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := tp_nonneg g.sol (ClausesB_pc (e.symm x)) (ClausesB_body hx)
    show 0 ≤ d.tp (pc (e.symm x)) / 2
    linarith
  · have h1 : sq (e.symm x) - 1 = 0 := hx
    have := tp_S g.sol (ClausesB_pc (e.symm x)) (show sq (e.symm x) = 1 by linarith)
    show d.tp (pc (e.symm x)) / 2 = 0
    rw [this, zero_div]

private theorem ClausesB_gin_symm (X : Space) : (d.gin δ e X)ᵀ = d.gin δ e X := by
  simp only [gin, Matrix.transpose_mul, Matrix.transpose_transpose, d.gpre_symm, Matrix.mul_assoc]

/-- `g u = n⁻¹ w`, `g(u,u) = -1`. -/
theorem cl_unit (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) {x : Space} (hx : x ∈ (d.src δ e).body) :
    d.gin δ e x *ᵥ (d.src δ e).velocity x = (Real.sqrt (d.tp (pc (e.symm x)) + d.eps))⁻¹ •
      (d.wpre (e.symm x) ᵥ* (d.J δ (e.symm x))⁻¹) ∧
    metricPair (d.gin δ e x) ((d.src δ e).velocity x) ((d.src δ e).velocity x) = -1 ∧
    (d.gin δ e x *ᵥ (d.src δ e).velocity x) 0 < 0 := by
  have hn := ClausesB_n g hx
  have hU : IsUnit (d.J δ (e.symm x)).det := isUnit_iff_ne_zero.mpr (MatchA_det_J g hκ _)
  obtain ⟨u1, u2⟩ := gpre_upre g.sol g.hδ g.small le_rfl (ClausesB_body hx)
  have hv : (d.src δ e).velocity x = (Real.sqrt (d.tp (pc (e.symm x)) + d.eps))⁻¹ •
    (d.J δ (e.symm x) *ᵥ d.upre (e.symm x)) := rfl
  have h1 : d.gin δ e x *ᵥ (d.src δ e).velocity x = (Real.sqrt (d.tp (pc (e.symm x)) + d.eps))⁻¹ •
      (d.wpre (e.symm x) ᵥ* (d.J δ (e.symm x))⁻¹) := by
    rw [hv, Matrix.mulVec_smul, gin, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, u1, Matrix.mulVec_transpose]
  refine ⟨h1, ?_, ?_⟩
  · rw [metricPair, h1, hv, dotProduct_smul, smul_dotProduct, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec, dotProduct_comm, u2, smul_eq_mul, smul_eq_mul]
    have hs := Real.sq_sqrt hn.le
    have hs0 := (Real.sqrt_pos.mpr hn).ne'
    generalize Real.sqrt (d.tp (pc (e.symm x)) + d.eps) = s at *
    rw [← hs]
    field_simp
  · rw [h1]
    have hc : (d.J δ (e.symm x))⁻¹ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      have : d.J δ (e.symm x) *ᵥ (Pi.single 0 1 : Vector) = Pi.single 0 1 := by
        rw [Matrix.mulVec_single_one]
        funext i
        fin_cases i <;> rfl
      nth_rw 1 [← this]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
    have h2 : (d.wpre (e.symm x) ᵥ* (d.J δ (e.symm x))⁻¹) 0 = d.wt (pc (e.symm x)) := by
      rw [← dotProduct_single_one (d.wpre (e.symm x) ᵥ* (d.J δ (e.symm x))⁻¹) 0, ← Matrix.dotProduct_mulVec, hc,
        dotProduct_single_one]
      rfl
    rw [Pi.smul_apply, h2, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr hn)) (g.sol.wt_neg _ (ClausesB_pc _) (ClausesB_body hx))

/-- The tangential derivative of `χ` vanishes on `S`. -/
private theorem ClausesB_chi (h : d.IsSol δ) {p : Pt} (hp : 0 ≤ p.1) (h1 : p.1 + p.2 ^ 2 = 1) :
    p.1 * (dz d.χ p - 2 * p.2 * dy d.χ p) = 0 := by
  rcases hp.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  have hχ : HasFDerivAt d.χ (fderiv ℝ d.χ p) p := (h.smχ.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hpz : ((1 - p.2 ^ 2, p.2) : Pt) = p := Prod.ext (by show 1 - p.2 ^ 2 = p.1; linarith) rfl
  have hc : HasDerivAt (fun z : ℝ => ((1 - z ^ 2, z) : Pt)) (-(2 * p.2), 1) p.2 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_id _)
    simpa using ((hasDerivAt_id p.2).pow 2).const_sub 1
  have hd : HasDerivAt (fun z : ℝ => d.χ (1 - z ^ 2, z)) (fderiv ℝ d.χ p (-(2 * p.2), 1)) p.2 :=
    HasFDerivAt.comp_hasDerivAt p.2 (by rw [hpz]; exact hχ) hc
  have hz : (fun z : ℝ => d.χ (1 - z ^ 2, z)) =ᶠ[nhds p.2] fun _ => 0 := by
    have hc' : Continuous fun z : ℝ => 1 - z ^ 2 := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hc').mem_nhds (show (0:ℝ) < 1 - p.2 ^ 2 by linarith)] with z hz
    exact h.bχ _ (le_of_lt hz) (by show 1 - z ^ 2 + z ^ 2 = 1; ring)
  have h2 := hd.unique ((hasDerivAt_const p.2 (0:ℝ)).congr_of_eventuallyEq hz)
  have h3 : ((-(2 * p.2), 1) : Pt) = (-(2 * p.2)) • ((1, 0) : Pt) + ((0, 1) : Pt) := by simp
  rw [h3, map_add, map_smul, smul_eq_mul] at h2
  have h4 : dz d.χ p - 2 * p.2 * dy d.χ p = 0 := by
    show fderiv ℝ d.χ p (0, 1) - 2 * p.2 * fderiv ℝ d.χ p (1, 0) = 0
    linarith
  rw [h4, mul_zero]

private theorem ClausesB_jac_space {h : Space → ℝ} {P : Space → Space} {y : Space} (hP : DifferentiableAt ℝ P y) (u : Vector) :
    (fun j : Fin 3 => (jac h P y *ᵥ u) j.succ) = fderiv ℝ P y (fun j : Fin 3 => u j.succ) := by
  funext c
  have hc : ∀ c, DifferentiableAt ℝ (fun y => P y c) y := fun c => (differentiableAt_pi.mp hP) c
  have e1 : fderiv ℝ P y (fun j : Fin 3 => u j.succ) c = fderiv ℝ (fun y => P y c) y (fun j : Fin 3 => u j.succ) := by
    rw [fderiv_apply hP]; rfl
  have e2 : (fun j : Fin 3 => u j.succ) = ∑ j : Fin 3, u j.succ • (Pi.single j (1:ℝ) : Space) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [e1, e2, map_sum, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have e3 : jac h P y c.succ 0 = 0 := rfl
  rw [e3, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

theorem cl_noflow (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) : ∀ x ∈ (d.src δ e).boundary,
    fderiv ℝ (d.src δ e).surface x (fun j : Fin 3 => (d.src δ e).velocity x j.succ) = 0 := by
  intro x hx
  have hs : ContDiff ℝ ∞ (d.src δ e).surface :=
    ((show ContDiff ℝ ∞ sq by unfold sq; fun_prop).comp g.hsm).sub contDiff_const
  have hv : (d.src δ e).velocity x = (Real.sqrt (d.tp (pc (e.symm x)) + d.eps))⁻¹ •
    (d.J δ (e.symm x) *ᵥ d.upre (e.symm x)) := rfl
  have hx1 : sq (e.symm x) = 1 := by have : sq (e.symm x) - 1 = 0 := hx; linarith
  have hxy : d.Psi δ (e.symm x) = x := by rw [← g.he, e.apply_symm_apply]
  generalize e.symm x = y at *
  have hPd : DifferentiableAt ℝ (d.Psi δ) y :=
    (chart_smooth g.hδ g.hδ1 g.sol g.small le_rfl).1.contDiffAt.differentiableAt (by simp)
  have e0 : (fun j : Fin 3 => (d.src δ e).velocity x j.succ) = (Real.sqrt (d.tp (pc y) + d.eps))⁻¹ •
      fderiv ℝ (d.Psi δ) y (fun j : Fin 3 => d.upre y j.succ) := by
    rw [← ClausesB_jac_space (h := d.hT δ) hPd, hv]; rfl
  rw [e0, map_smul]
  have hS : HasFDerivAt (d.src δ e).surface (fderiv ℝ (d.src δ e).surface x) (d.Psi δ y) := by
    rw [hxy]; exact (hs.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h1 := hS.comp y hPd.hasFDerivAt
  have e1 : (d.src δ e).surface ∘ d.Psi δ = fun y => sq y - 1 := by
    funext z
    show sq (e.symm (d.Psi δ z)) - 1 = sq z - 1
    rw [← g.he, e.symm_apply_apply]
  rw [e1] at h1
  have h2 : MatchA_H (fun y : Space => sq y - 1) (2 * y 0) (2 * y 1) (2 * y 2) y := by
    have k : ∀ i : Fin 3, HasFDerivAt (fun y : Space => y i ^ 2)
        ((2 * y i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) y := fun i => by
      simpa using (hasFDerivAt_apply (𝕜 := ℝ) i y).pow 2
    exact MatchA_H.of_fderiv ((((k 0).add (k 1)).add (k 2)).sub_const 1) fun v => by simp
  have h3 : fderiv ℝ (d.src δ e).surface x (fderiv ℝ (d.Psi δ) y (fun j : Fin 3 => d.upre y j.succ)) =
      2 * y 0 * d.upre y 1 + 2 * y 1 * d.upre y 2 + 2 * y 2 * d.upre y 3 := by
    have := h1.unique h2
    have := congrArg (fun L : Space →L[ℝ] ℝ => L (fun j : Fin 3 => d.upre y j.succ)) this
    simp only [MatchA_L_apply] at this
    exact this
  have hχ := g.sol.bχ (pc y) (ClausesB_pc y) hx1
  have hT := ClausesB_chi g.sol (ClausesB_pc y) hx1
  have hR := (g.sol.R_pos (pc y)).ne'
  have hm : d.m (pc y) ≠ 0 := (Real.exp_pos _).ne'
  rw [h3]
  have h4 : 2 * y 0 * d.upre y 1 + 2 * y 1 * d.upre y 2 + 2 * y 2 * d.upre y 3 = 0 := by
    have ey : (pc y).1 = y 0 ^ 2 + y 1 ^ 2 := rfl
    have ez : (pc y).2 = y 2 := rfl
    simp only [upre, vz, hχ, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
    generalize d.F (pc y) * (d.α (pc y) * d.wt (pc y) + d.hwp (pc y)) / d.R (pc y) ^ 2 = c
    rw [ez] at hT
    generalize pc y = p at *
    linear_combination (norm := (field_simp; ring1)) (2 / (d.R p * d.m p)) * hT
      - (2 / (d.R p * d.m p)) * dz d.χ p * ey
  rw [h4, smul_zero]

theorem cl_rotation (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) : ∃ x ∈ (d.src δ e).interior,
    metricPair ((d.src δ e).metric x) ((d.src δ e).velocity x) (axialGenerator x) ≠ 0 := by
  obtain ⟨p, hp, hp1, hw⟩ := g.sol.rotates
  set y : Space := ![Real.sqrt p.1, 0, p.2] with hy
  have hpc : pc y = p := by
    refine Prod.ext ?_ rfl
    show Real.sqrt p.1 ^ 2 + 0 ^ 2 = p.1
    rw [Real.sq_sqrt hp.le]; ring
  have hsy : sq y < 1 := by
    have : sq y = (pc y).1 + (pc y).2 ^ 2 := rfl
    rw [this, hpc]; exact hp1
  have hin : e y ∈ (d.src δ e).interior := by
    show sq (e.symm (e y)) - 1 < 0
    rw [e.symm_apply_apply]; linarith
  have hb : e y ∈ (d.src δ e).body := le_of_lt (show (d.src δ e).surface (e y) < 0 from hin)
  refine ⟨e y, hin, ?_⟩
  have hm : (d.src δ e).metric (e y) = d.gin δ e (e y) := ite_eq_left hb
  have hU : IsUnit (d.J δ y).det := isUnit_iff_ne_zero.mpr (MatchA_det_J g hκ _)
  have hn := ClausesB_n g hb
  have hu := (cl_unit g hκ hb).1
  have hax : axialGenerator (e y) = d.J δ y *ᵥ axialGenerator y := by
    rw [g.he]; exact (jac_axial g.hδ g.hδ1 g.sol g.small le_rfl y).symm
  rw [e.symm_apply_apply, hpc] at hn hu
  rw [hm, metricPair, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ClausesB_gin_symm, hu, hax, smul_dotProduct,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec, smul_eq_mul]
  have h1 : dotProduct (d.wpre y) (axialGenerator y) = d.wp p := by
    have h2 : p.1 = y 0 ^ 2 + y 1 ^ 2 := by rw [← hpc]; rfl
    rw [(quot_eq g.sol p).2.2, dotProduct, Fin.sum_univ_four]
    simp only [wpre, hpc, axialGenerator, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
    rw [h2]; ring
  rw [h1]
  exact mul_ne_zero (inv_pos.mpr (Real.sqrt_pos.mpr hn)).ne' hw

end Data

end

end KerrPerfectFluid
