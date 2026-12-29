import KerrSource.Geometry.KK

/-! The registered Ricci tensor is a tensor: change of chart `(t, q) ↦ (t + h q, P q)`. -/

open scoped BigOperators Matrix ContDiff

namespace KerrPerfectFluid

/-- Jacobian of `(t, q) ↦ (t + h q, P q)`: row = target index. -/
noncomputable def jac (h : Space → ℝ) (P : Space → Space) (q : Space) : Components :=
  Matrix.of fun b i => Fin.cases (Fin.cases 1 (fun j => stationaryPartial j.succ h q) i)
    (fun c => stationaryPartial i (fun y => P y c) q) b

/-- Connection matrices. -/
noncomputable def Gam (g : Space → Components) (b : Fin 4) (X : Space) : Components :=
  Matrix.of fun k j => christoffel g X k b j

theorem dM_symm {g : Space → Components} {X : Space} (hs : ∀ᶠ y in nhds X, (g y)ᵀ = g y)
    (i a b : Fin 4) : stationaryPartial i (fun y => g y a b) X = stationaryPartial i (fun y => g y b a) X :=
  sp_congr (hs.mono fun y hy => by
    show g y a b = g y b a
    conv_lhs => rw [← hy]
    rfl)

theorem christoffel_symm {g : Space → Components} {X : Space} (hs : ∀ᶠ y in nhds X, (g y)ᵀ = g y)
    (k i j : Fin 4) : christoffel g X k i j = christoffel g X k j i := by
  simp only [christoffel]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dM_symm hs i l j, dM_symm hs j i l, dM_symm hs l i j]
  ring

theorem Gam_lower {g : Space → Components} {X : Space} (hdet : (g X).det ≠ 0) (b a j : Fin 4) :
    (g X * Gam g b X) a j = (stationaryPartial b (fun y => g y a j) X +
      stationaryPartial j (fun y => g y b a) X - stationaryPartial a (fun y => g y b j) X) / 2 := by
  let S : Fin 4 → ℝ := fun l => (stationaryPartial b (fun y => g y l j) X +
      stationaryPartial j (fun y => g y b l) X - stationaryPartial l (fun y => g y b j) X) / 2
  have h1 : ∀ k, Gam g b X k j = ((g X)⁻¹ *ᵥ S) k := by
    intro k
    simp only [Gam, Matrix.of_apply, christoffel, Matrix.mulVec, dotProduct, S, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h2 : (g X * Gam g b X) a j = (g X *ᵥ ((g X)⁻¹ *ᵥ S)) a := by
    rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [h1]
  rw [h2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

theorem Gam_compat {g : Space → Components} {X : Space} (hs : ∀ᶠ y in nhds X, (g y)ᵀ = g y)
    (hdet : (g X).det ≠ 0) (b : Fin 4) :
    dM b g X = (Gam g b X)ᵀ * g X + g X * Gam g b X := by
  have e : (Gam g b X)ᵀ * g X = (g X * Gam g b X)ᵀ := by
    rw [Matrix.transpose_mul, hs.self_of_nhds]
  ext a j
  rw [e, Matrix.add_apply, Matrix.transpose_apply, Gam_lower hdet, Gam_lower hdet, dM, Matrix.of_apply,
    dM_symm hs b j a, dM_symm hs a b j, dM_symm hs j b a]
  ring

theorem DM_inv {M : Space → Components} {x : Space} (h : DM M x) (h0 : (M x).det ≠ 0) :
    DM (fun y => (M y)⁻¹) x := by
  have hdet : ∀ N : Space → Components, DM N x → DifferentiableAt ℝ (fun y => (N y).det) x := by
    intro N hN
    simp only [Matrix.det_apply, Fin.prod_univ_four]
    exact DifferentiableAt.fun_sum fun σ _ =>
      ((((hN _ _).fun_mul (hN _ _)).fun_mul (hN _ _)).fun_mul (hN _ _)).fun_const_smul _
  intro a b
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((hdet M h).fun_inv h0).fun_mul (hdet _ fun p q => ?_)
  by_cases hp : p = b
  · subst hp; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne hp]; exact h p q

theorem sp_diff {f : Space → ℝ} {x : Space} (hf : ContDiffAt ℝ 2 f x) (i : Fin 4) :
    DifferentiableAt ℝ (fun y => stationaryPartial i f y) x := by
  simp only [sp_eq]
  have : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact (this.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

theorem DM_Gam {g : Space → Components} {X : Space} (hg : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) X)
    (hdet : (g X).det ≠ 0) (b : Fin 4) : DM (Gam g b) X := by
  have hi := DM_inv (fun a b => (hg a b).differentiableAt (by norm_num)) hdet
  intro k j
  simp only [Gam, Matrix.of_apply, christoffel]
  simp only [div_eq_mul_inv]
  refine DifferentiableAt.mul_const (DifferentiableAt.fun_sum fun l _ => (hi k l).fun_mul ?_) _
  exact ((sp_diff (hg l j) b).add (sp_diff (hg b l) j)).sub (sp_diff (hg b j) l)

/-- Chain rule. -/
theorem sp_comp {f h : Space → ℝ} {P : Space → Space} {x : Space} (hf : DifferentiableAt ℝ f (P x))
    (hP : DifferentiableAt ℝ P x) (i : Fin 4) :
    stationaryPartial i (fun q => f (P q)) x = ∑ b, jac h P x b i * stationaryPartial b f (P x) := by
  have hc : ∀ c, DifferentiableAt ℝ (fun y => P y c) x := fun c => (differentiableAt_pi.mp hP) c
  set v : Space := Fin.cases 0 (fun j => Pi.single j 1) i with hv
  have e1 : stationaryPartial i (fun q => f (P q)) x = fderiv ℝ f (P x) (fderiv ℝ P x v) := by
    rw [sp_eq, show (fun q => f (P q)) = f ∘ P from rfl, fderiv_comp x hf hP]; rfl
  have e2 : ∀ c, fderiv ℝ P x v c = stationaryPartial i (fun y => P y c) x := fun c => by
    rw [sp_eq, fderiv_pi hc]; rfl
  have e3 : fderiv ℝ P x v = ∑ c, stationaryPartial i (fun y => P y c) x • (Pi.single c (1:ℝ) : Space) := by
    ext c'
    rw [e2, Finset.sum_apply]
    simp [Pi.single_apply]
  rw [e1, e3, map_sum, Fin.sum_univ_succ (n := 3)]
  simp [stationaryPartial, jac]

theorem sp_sp_symm {f : Space → ℝ} {x : Space} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 4) :
    stationaryPartial i (fun y => stationaryPartial j f y) x
      = stationaryPartial j (fun y => stationaryPartial i f y) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : ∀ v w : Space, fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
    intro v w
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]; simp
  simp only [sp_eq, e]
  exact (hf.isSymmSndFDerivAt (by simp)) _ _

theorem jac_grad {h : Space → ℝ} {P : Space → Space} {x : Space} (hh : ContDiffAt ℝ 3 h x)
    (hP : ContDiffAt ℝ 3 P x) (b i : Fin 4) : ContDiffAt ℝ 2 (fun y => jac h P y b i) x := by
  have key : ∀ (f : Space → ℝ), ContDiffAt ℝ 3 f x → ∀ i, ContDiffAt ℝ 2 (fun y => stationaryPartial i f y) x := by
    intro f hf i
    simp only [sp_eq]
    exact (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  refine Fin.cases ?_ (fun c => ?_) b
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact contDiffAt_const
    · exact key h hh j.succ
  · exact key _ (contDiffAt_pi.mp hP c) i

theorem jac_closed {h : Space → ℝ} {P : Space → Space} {y : Space} (h1 : ContDiffAt ℝ 3 h y)
    (h2 : ContDiffAt ℝ 3 P y) (i j a : Fin 4) : dM i (jac h P) y a j = dM j (jac h P) y a i := by
  revert a
  refine Fin.cases ?_ (fun c => ?_)
  · revert i j
    refine Fin.cases (Fin.cases rfl fun j => ?_) (fun i => Fin.cases ?_ fun j => ?_)
    · show stationaryPartial 0 (fun y => stationaryPartial j.succ h y) y = stationaryPartial j.succ (fun _ => (1:ℝ)) y
      rw [sp_eq j.succ]; simp [stationaryPartial]
    · show stationaryPartial i.succ (fun _ => (1:ℝ)) y = stationaryPartial 0 (fun y => stationaryPartial i.succ h y) y
      rw [sp_eq i.succ]; simp [stationaryPartial]
    · exact sp_sp_symm (h1.of_le (by norm_num)) i.succ j.succ
  · exact sp_sp_symm ((contDiffAt_pi.mp h2 c).of_le (by norm_num)) i j

/-- **Tensoriality of the registered Ricci tensor.** -/
theorem ricci_pull {g : Space → Components} {h : Space → ℝ} {P : Space → Space} {x : Space}
    (hh : ContDiffAt ℝ 3 h x) (hP : ContDiffAt ℝ 3 P x)
    (hg : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) (P x)) (hs : ∀ᶠ y in nhds (P x), (g y)ᵀ = g y)
    (hdet : (g (P x)).det ≠ 0) (hJ : (jac h P x).det ≠ 0) (i j : Fin 4) :
    ricci (fun q => (jac h P q)ᵀ * g (P q) * jac h P q) x i j
      = ((jac h P x)ᵀ * ricci g (P x) * jac h P x) i j := by
  have hPc : Filter.Tendsto P (nhds x) (nhds (P x)) := hP.continuousAt
  have hP1 : ∀ᶠ y in nhds x, ContDiffAt ℝ 3 P y := hP.eventually (by simp)
  have hh1 : ∀ᶠ y in nhds x, ContDiffAt ℝ 3 h y := hh.eventually (by simp)
  have hJd : ∀ᶠ y in nhds x, DM (jac h P) y := by
    filter_upwards [hP1, hh1] with y h1 h2 a b
    exact (jac_grad h2 h1 a b).differentiableAt (by norm_num)
  have detc : ∀ {M : Space → Components} {z : Space}, DM M z → (M z).det ≠ 0 →
      ∀ᶠ y in nhds z, (M y).det ≠ 0 := by
    intro M z hM h0
    have : ContinuousAt (fun y => (M y).det) z := by
      have hc : ContinuousAt M z := continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => (hM a b).continuousAt
      exact (Continuous.matrix_det continuous_id).continuousAt.comp hc
    exact this.eventually_ne h0
  have hg1 : ∀ᶠ y in nhds (P x), ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) y :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hg a b).eventually (by simp)
  have hgd : ∀ᶠ y in nhds (P x), (g y).det ≠ 0 :=
    detc (fun a b => (hg a b).differentiableAt (by norm_num)) hdet
  have key := ricci_frame' (g := fun q => (jac h P q)ᵀ * g (P q) * jac h P q) (G := fun q => g (P q))
    (E := jac h P) (Ei := fun q => (jac h P q)⁻¹) (Ah := fun b q => Gam g b (P q)) (x := x)
    (DA := fun b a => dM b (Gam g a) (P x)) (cc := fun _ _ _ => 0)
    (Filter.Eventually.of_forall fun y => rfl) (hPc.eventually hs)
    ((hPc.eventually hgd).mono fun y hy => isUnit_iff_ne_zero.mpr hy)
    ((detc hJd.self_of_nhds hJ).mono fun y hy => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy))
    hJd
    (by
      filter_upwards [hPc.eventually hg1, hP1] with y h1 h2 a b
      exact ((h1 a b).differentiableAt (by norm_num)).comp y (h2.differentiableAt (by norm_num)))
    (DM_inv hJd.self_of_nhds hJ)
    (fun a k j => (DM_Gam hg hdet a k j).comp x (hP.differentiableAt (by norm_num)))
    (fun i a b => sp_diff (jac_grad hh hP a b) i)
    (fun i j => by ext a b; exact sp_sp_symm (jac_grad hh hP a b) i j)
    (by
      filter_upwards [hPc.eventually hg1, hP1, hPc.eventually hs.eventually_nhds, hPc.eventually hgd]
        with y h1 h2 h3 h4 i
      ext a b
      rw [Matrix.sum_apply]
      refine (sp_comp (h := h) ((h1 a b).differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num)) i).trans ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.smul_apply, ← Gam_compat h3 h4 c]; rfl)
    (by
      filter_upwards [hPc.eventually hs.eventually_nhds, hP1, hh1] with y h3 h2 h1 i j a
      have hJs := jac_closed h1 h2 i j a
      rw [Matrix.add_apply, Matrix.add_apply, hJs]
      congr 1
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      rw [show Gam g c (P y) a b = Gam g b (P y) a c from christoffel_symm h3 a c b]
      ring)
    (by
      intro i a
      ext k j
      rw [Matrix.sum_apply]
      exact sp_comp (DM_Gam hg hdet a k j) (hP.differentiableAt (by norm_num)) i)
    (fun i j a => by
      rw [jac_closed hh hP i j a]; simp)
    i j
  rw [key]
  have e : (Matrix.of fun d b => ∑ a, (dM a (Gam g b) (P x) - dM b (Gam g a) (P x) + Gam g a (P x) * Gam g b (P x)
      - Gam g b (P x) * Gam g a (P x) - ∑ e : Fin 4, (0:ℝ) • Gam g e (P x)) a d) = ricci g (P x) := by
    ext d b
    rw [ricci_eq_trace (C := Gam g) (hs.eventually_nhds.mono fun y hy i j k => christoffel_symm hy k i j)
      (Filter.Eventually.of_forall fun y k i j => rfl)]
    simp
  rw [e]

end KerrPerfectFluid
