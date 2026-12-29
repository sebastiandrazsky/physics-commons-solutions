import KerrSource.Geometry.GlobalChart
import KerrSource.Geometry.InteriorMetric
import KerrSource.Geometry.NearMinkowski
import KerrSource.Geometry.MatchContact

/-! Clauses on the surface, the exterior, regularity, symmetry. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Data

variable {d : Data} {δ ε : ℝ} {e : Space ≃ₜ Space} {κ : ℝ}

/-! ### Rotations -/

private theorem ClausesA_sq_rotate (θ : ℝ) (x : Space) : sq (rotate θ x) = sq x := by
  simp only [sq, rotate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

private theorem ClausesA_Psi_rot (d : Data) (δ θ : ℝ) (x : Space) :
    d.Psi δ (rotate θ x) = rotate θ (d.Psi δ x) ∧ d.hT δ (rotate θ x) = d.hT δ x := by
  have hp : pc (rotate θ x) = pc x := PreMetric_pc_rotate θ x
  have hb : bump δ (rotate θ x) = bump δ x := by simp only [bump, ClausesA_sq_rotate]
  have hr : d.rot (rotate θ x) = d.rot x := by simp only [rot, hp]
  refine ⟨?_, by simp only [hT, h0, hp, hb]⟩
  simp only [Psi, hb, Psi0, hr, hp]
  generalize d.Q (pc x) / Real.sqrt (d.rho (pc x) ^ 2 + d.ka) = a
  generalize d.rho (pc x) + d.M = b
  generalize Real.cos (d.rot x) = C
  generalize Real.sin (d.rot x) = D
  funext i
  fin_cases i <;> simp [rotate, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem ClausesA_RR (θ : ℝ) : (rotationJacobian θ)ᵀ * rotationJacobian θ = 1 ∧
    rotationJacobian θ * (rotationJacobian θ)ᵀ = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  have key : (rotationJacobian θ)ᵀ * rotationJacobian θ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotationJacobian, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith
  exact ⟨key, mul_eq_one_comm.mp key⟩

private theorem ClausesA_jac_rotate (θ : ℝ) (x : Space) : jac (fun _ => 0) (rotate θ) x = rotationJacobian θ := by
  refine MatchA_jac_of rfl (fun c => by fin_cases c <;> rfl) (MatchA_H.const 0) fun c => ?_
  have h0 : HasFDerivAt (fun y : Space => y 0) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x :=
    hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have h1 : HasFDerivAt (fun y : Space => y 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) x :=
    hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  fin_cases c
  · refine MatchA_H.of_fderiv ((h0.const_mul (Real.cos θ)).sub (h1.const_mul (Real.sin θ))) fun v => ?_
    simp [rotationJacobian]; ring
  · refine MatchA_H.of_fderiv ((h0.const_mul (Real.sin θ)).add (h1.const_mul (Real.cos θ))) fun v => ?_
    simp [rotationJacobian]
  · refine MatchA_H.of_fderiv (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x) fun v => ?_
    simp [rotationJacobian]

private theorem ClausesA_rotate_jac (θ : ℝ) {h : Space → ℝ} {P : Space → Space} {x : Space} (hP : DifferentiableAt ℝ P x) :
    jac h (fun q => rotate θ (P q)) x = rotationJacobian θ * jac h P x := by
  have hc : ∀ c, DifferentiableAt ℝ (fun y => P y c) x := fun c => (differentiableAt_pi.mp hP) c
  have l1 : ∀ i (a b : ℝ), stationaryPartial i (fun y => a * P y 0 + b * P y 1) x =
      a * stationaryPartial i (fun y => P y 0) x + b * stationaryPartial i (fun y => P y 1) x := by
    intro i a b
    simp only [sp_eq]
    rw [fderiv_fun_add ((hc 0).const_mul a) ((hc 1).const_mul b), fderiv_const_mul (hc 0), fderiv_const_mul (hc 1)]
    rfl
  ext b i
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases b
  · simp [rotationJacobian, jac]
  · have := l1 i (Real.cos θ) (-Real.sin θ)
    simp only [neg_mul, ← sub_eq_add_neg] at this
    have e2 : jac h (fun q => rotate θ (P q)) x 1 i =
      stationaryPartial i (fun y => Real.cos θ * P y 0 - Real.sin θ * P y 1) x := rfl
    show jac h (fun q => rotate θ (P q)) x 1 i = _
    rw [e2, this]
    have a1 : jac h P x 1 i = stationaryPartial i (fun y => P y 0) x := rfl
    have a2 : jac h P x 2 i = stationaryPartial i (fun y => P y 1) x := rfl
    simp [rotationJacobian, a1, a2]; ring
  · have := l1 i (Real.sin θ) (Real.cos θ)
    have e2 : jac h (fun q => rotate θ (P q)) x 2 i =
      stationaryPartial i (fun y => Real.sin θ * P y 0 + Real.cos θ * P y 1) x := rfl
    show jac h (fun q => rotate θ (P q)) x 2 i = _
    rw [e2, this]
    have a1 : jac h P x 1 i = stationaryPartial i (fun y => P y 0) x := rfl
    have a2 : jac h P x 2 i = stationaryPartial i (fun y => P y 1) x := rfl
    simp [rotationJacobian, a1, a2]
  · have a1 : jac h (fun q => rotate θ (P q)) x 3 i = jac h P x 3 i := rfl
    show jac h (fun q => rotate θ (P q)) x 3 i = _
    rw [a1]
    simp [rotationJacobian]

private theorem ClausesA_J_rot (g : d.Good δ e κ) (θ : ℝ) (y : Space) :
    d.J δ (rotate θ y) = rotationJacobian θ * d.J δ y * (rotationJacobian θ)ᵀ := by
  obtain ⟨s1, s2⟩ := chart_smooth g.hδ g.hδ1 g.sol g.small le_rfl
  have hR : DifferentiableAt ℝ (rotate θ) y := by
    rw [differentiableAt_pi]; intro i; fin_cases i <;> simp [rotate] <;> fun_prop
  have h1 := MatchA_jac_comp (P := rotate θ) (q := y) (s2.contDiffAt.differentiableAt (by simp))
    (s1.contDiffAt.differentiableAt (by simp)) hR
  have h2 : (fun q => d.hT δ (rotate θ q)) = d.hT δ := funext fun q => (ClausesA_Psi_rot d δ θ q).2
  have h3 : (fun q => d.Psi δ (rotate θ q)) = fun q => rotate θ (d.Psi δ q) :=
    funext fun q => (ClausesA_Psi_rot d δ θ q).1
  rw [h2, h3, ClausesA_rotate_jac θ (s1.contDiffAt.differentiableAt (by simp)), ClausesA_jac_rotate] at h1
  show jac (d.hT δ) (d.Psi δ) (rotate θ y) = rotationJacobian θ * jac (d.hT δ) (d.Psi δ) y * (rotationJacobian θ)ᵀ
  rw [h1, Matrix.mul_assoc, (ClausesA_RR θ).2, Matrix.mul_one]

private theorem ClausesA_ks_rot (m a θ : ℝ) (x : Space) :
    (rotationJacobian θ)ᵀ * kerrSchild m a (rotate θ x) * rotationJacobian θ = kerrSchild m a x := by
  have h := Real.sin_sq_add_cos_sq θ
  have r1 : kerrRadius a (rotate θ x) = kerrRadius a x := by
    have : (rotate θ x) 0 ^ 2 + (rotate θ x) 1 ^ 2 + (rotate θ x) 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
      ClausesA_sq_rotate θ x
    simp only [kerrRadius, this]; rfl
  set r := kerrRadius a x with hr
  set H := 2 * m * r ^ 3 / (r ^ 4 + a ^ 2 * x 2 ^ 2) with hH
  have form : ∀ z : Space, kerrRadius a z = r → z 2 = x 2 → kerrSchild m a z = Matrix.of fun i j =>
      H * (![1, (r * z 0 + a * z 1) / (r ^ 2 + a ^ 2), (r * z 1 - a * z 0) / (r ^ 2 + a ^ 2), z 2 / r] : Vector) i *
        (![1, (r * z 0 + a * z 1) / (r ^ 2 + a ^ 2), (r * z 1 - a * z 0) / (r ^ 2 + a ^ 2), z 2 / r] : Vector) j +
      1 * minkowski i j + (0 * (0 : Vector) i * (0 : Vector) j + 0 * ((0 : Vector) i * (0 : Vector) j + (0 : Vector) i * (0 : Vector) j)
        + 0 * (0 : Vector) i * (0 : Vector) j) := by
    intro z h1 h2
    ext i j
    simp only [kerrSchild, h1, h2, Matrix.of_apply, hH]
    ring
  rw [form x hr.symm rfl, form (rotate θ x) r1 rfl]
  refine PreMetric_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ (Matrix.zero_vecMul _) (Matrix.zero_vecMul _) ?_
  · funext i
    generalize r ^ 2 + a ^ 2 = N
    fin_cases i <;> simp [rotationJacobian, rotate, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    · linear_combination (r * x 0 + a * x 1) / N * h
    · linear_combination (r * x 1 - a * x 0) / N * h
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotationJacobian, minkowski, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;> linarith

private theorem ClausesA_symm_rot (g : d.Good δ e κ) (θ : ℝ) (x : Space) : e.symm (rotate θ x) = rotate θ (e.symm x) := by
  apply e.injective
  rw [e.apply_symm_apply, g.he, (ClausesA_Psi_rot d δ θ _).1, ← g.he, e.apply_symm_apply]

private theorem ClausesA_sq_smooth : ContDiff ℝ ∞ sq := by unfold sq; fun_prop

theorem cl_surface (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) : ContDiff ℝ ∞ (d.src δ e).surface ∧
    (∀ x ∈ (d.src δ e).boundary, fderiv ℝ (d.src δ e).surface x ≠ 0) ∧ IsConnected (d.src δ e).interior ∧
    IsCompact (d.src δ e).body ∧ IsConnected (d.src δ e).exterior ∧
    ∀ θ x, (d.src δ e).surface (rotate θ x) = (d.src δ e).surface x := by
  have hs : ContDiff ℝ ∞ (d.src δ e).surface := (ClausesA_sq_smooth.comp g.hsm).sub contDiff_const
  refine ⟨hs, fun x hx h0 => ?_, ?_, ?_, ?_, fun θ x => ?_⟩
  · set y := e.symm x with hy
    have hx1 : sq y = 1 := by have : sq (e.symm x) - 1 = 0 := hx; linarith
    have hxy : d.Psi δ y = x := by rw [← g.he, hy, e.apply_symm_apply]
    have hP : HasFDerivAt (d.Psi δ) (fderiv ℝ (d.Psi δ) y) y :=
      ((chart_smooth g.hδ g.hδ1 g.sol g.small le_rfl).1.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hS : HasFDerivAt (d.src δ e).surface (0 : Space →L[ℝ] ℝ) (d.Psi δ y) := by
      rw [hxy, ← h0]; exact (hs.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have h1 := hS.comp y hP
    have e1 : (d.src δ e).surface ∘ d.Psi δ = fun y => sq y - 1 := by
      funext z
      show sq (e.symm (d.Psi δ z)) - 1 = sq z - 1
      rw [← g.he, e.symm_apply_apply]
    rw [e1, ContinuousLinearMap.zero_comp] at h1
    have h2 : HasDerivAt (fun t : ℝ => sq ((1 + t) • y) - 1) 0 0 := by
      have hl : HasDerivAt (fun t : ℝ => (1 + t) • y) y 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).smul_const y
      have h1' : HasFDerivAt (fun y => sq y - 1) (0 : Space →L[ℝ] ℝ) ((1 + (0:ℝ)) • y) := by simpa using h1
      have h5 := HasFDerivAt.comp_hasDerivAt (0:ℝ) h1' hl
      exact h5
    have h3 : (fun t : ℝ => sq ((1 + t) • y) - 1) = fun t => (1 + t) ^ 2 - 1 := by
      funext t
      have : sq ((1 + t) • y) = (1 + t) ^ 2 * sq y := by simp only [sq, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, hx1, mul_one]
    rw [h3] at h2
    have h4 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 - 1) 2 0 := by
      simpa using ((((hasDerivAt_id (0:ℝ)).const_add 1).pow 2).sub_const 1)
    exact absurd (h2.unique h4) (by norm_num)
  · have : (d.src δ e).interior = e.symm ⁻¹' {x | sq x < 1} := by
      ext x; show sq (e.symm x) - 1 < 0 ↔ sq (e.symm x) < 1; exact sub_neg
    rw [this]; exact e.symm.isConnected_preimage.mpr ball_connected
  · have : (d.src δ e).body = e.symm ⁻¹' {x | sq x ≤ 1} := by
      ext x; show sq (e.symm x) - 1 ≤ 0 ↔ sq (e.symm x) ≤ 1; exact sub_nonpos
    rw [this]; exact e.symm.isCompact_preimage.mpr ball_compact
  · have : (d.src δ e).exterior = e.symm ⁻¹' {x | 1 < sq x} := by
      ext x; show 0 < sq (e.symm x) - 1 ↔ 1 < sq (e.symm x); exact sub_pos
    rw [this]; exact e.symm.isConnected_preimage.mpr exterior_connected
  · show sq (e.symm (rotate θ x)) - 1 = sq (e.symm x) - 1
    rw [ClausesA_symm_rot g, ClausesA_sq_rotate]

private theorem ClausesA_sq_near (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) {x : Space} (hx : 1 ≤ sq (e.symm x)) :
    1 / 2 ≤ sq x := by
  set y := e.symm x with hy
  have h1 : ‖x - y‖ ≤ 1 / 100 := by
    have := g.near y
    rw [hy, e.apply_symm_apply, ← hy] at this
    exact this.trans hκ
  have h2 : ∀ i, |x i - y i| ≤ 1 / 100 := fun i => (norm_le_pi_norm (x - y) i).trans h1
  have a0 := abs_le.mp (h2 0)
  have a1 := abs_le.mp (h2 1)
  have a2 := abs_le.mp (h2 2)
  have k : ∀ a b : ℝ, -(1 / 100) ≤ a - b → a - b ≤ 1 / 100 → 3 / 4 * b ^ 2 - 1 / 100 ≤ a ^ 2 := by
    intro a b h h'
    nlinarith [sq_nonneg (4 * a - 3 * b), sq_nonneg (a - b)]
  have b0 := k _ _ a0.1 a0.2
  have b1 := k _ _ a1.1 a1.2
  have b2 := k _ _ a2.1 a2.2
  simp only [sq] at hx ⊢
  linarith

theorem cl_exterior (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) (x : Space) (hx : 0 ≤ (d.src δ e).surface x) :
    2 * d.M < kerrRadius d.a x ∧ (d.src δ e).metric x = kerrSchild d.M d.a x := by
  have hx' : 0 ≤ sq (e.symm x) - 1 := hx
  have hM := g.sol.M_pos
  have hM1 := g.M_small
  refine ⟨?_, ?_⟩
  · have h1 := ClausesA_sq_near g hκ (x := x) (by linarith)
    refine Real.lt_sqrt_of_sq_lt ?_
    show (2 * d.M) ^ 2 < (sq x - d.a ^ 2 + Real.sqrt ((sq x - d.a ^ 2) ^ 2 + 4 * d.a ^ 2 * x 2 ^ 2)) / 2
    have h2 : sq x - d.a ^ 2 ≤ Real.sqrt ((sq x - d.a ^ 2) ^ 2 + 4 * d.a ^ 2 * x 2 ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (sq_nonneg d.a) (sq_nonneg (x 2))])
    have h3 : d.a ^ 2 ≤ (1 / 100) ^ 2 := sq_le_sq' (abs_le.mp g.small.a_le).1 (abs_le.mp g.small.a_le).2
    nlinarith
  · show (if sq (e.symm x) - 1 ≤ 0 then d.gin δ e x else kerrSchild d.M d.a x) = _
    split_ifs with h
    · exact (contact g hκ (by linarith)).1
    · rfl

theorem cl_regular (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) : ContDiff ℝ 1 (d.src δ e).metric ∧
    ContDiffOn ℝ ∞ (d.src δ e).metric (d.src δ e).interior ∧ ContDiffOn ℝ 2 (d.src δ e).metric (d.src δ e).body := by
  have hg := gin_smooth g hκ
  have hb : ∀ x ∈ (d.src δ e).body, (d.src δ e).metric x = d.gin δ e x := fun x hx => ite_eq_left hx
  refine ⟨?_, ?_, ?_⟩
  · refine glue_C1 (s := fun X => sq (e.symm X) - 1) ?_ (fun x _ => (hg.of_le (by simp)).contDiffAt) (fun x hx => ?_)
      (fun x hx => (contact g hκ (by linarith)).1) (fun x hx => (contact g hκ (by linarith)).2)
    · exact (ClausesA_sq_smooth.continuous.comp e.symm.continuous).sub continuous_const
    · exact (ks_smooth g.small.a_le (ClausesA_sq_near g hκ (by linarith))).of_le (by simp)
  · exact hg.contDiffOn.congr fun x hx => hb x (le_of_lt (show (d.src δ e).surface x < 0 from hx))
  · exact (show ContDiff ℝ 2 (d.gin δ e) from mod_cast contDiff_infty.mp hg 2).contDiffOn.congr hb

theorem cl_axial (g : d.Good δ e κ) (θ : ℝ) (x : Space) :
    (rotationJacobian θ)ᵀ * (d.src δ e).metric (rotate θ x) * rotationJacobian θ = (d.src δ e).metric x ∧
    (d.src δ e).density (rotate θ x) = (d.src δ e).density x ∧ (d.src δ e).pressure (rotate θ x) = (d.src δ e).pressure x ∧
    (d.src δ e).velocity (rotate θ x) = rotationJacobian θ *ᵥ (d.src δ e).velocity x := by
  have hy := ClausesA_symm_rot g θ x
  have hp : pc (rotate θ (e.symm x)) = pc (e.symm x) := PreMetric_pc_rotate θ _
  obtain ⟨R1, R2⟩ := ClausesA_RR θ
  have hJ := ClausesA_J_rot g θ (e.symm x)
  obtain ⟨G1, G2⟩ := gpre_axial (d := d) θ (e.symm x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (rotationJacobian θ)ᵀ * (if sq (e.symm (rotate θ x)) - 1 ≤ 0 then d.gin δ e (rotate θ x)
      else kerrSchild d.M d.a (rotate θ x)) * rotationJacobian θ = if sq (e.symm x) - 1 ≤ 0 then d.gin δ e x
      else kerrSchild d.M d.a x
    rw [hy, ClausesA_sq_rotate]
    split_ifs with h
    · have hI : (d.J δ (rotate θ (e.symm x)))⁻¹ = rotationJacobian θ * (d.J δ (e.symm x))⁻¹ * (rotationJacobian θ)ᵀ := by
        rw [hJ, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv R1, Matrix.inv_eq_left_inv R2, Matrix.mul_assoc]
      simp only [gin, hy, hI]
      rw [← G1]
      generalize rotationJacobian θ = R at *
      generalize (d.J δ (e.symm x))⁻¹ = K
      generalize d.gpre (rotate θ (e.symm x)) = G
      calc Rᵀ * ((R * K * Rᵀ)ᵀ * G * (R * K * Rᵀ)) * R = (Rᵀ * R) * Kᵀ * (Rᵀ * G * R) * K * (Rᵀ * R) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = _ := by rw [R1]; simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    · exact ClausesA_ks_rot _ _ θ x
  · show d.tp (pc (e.symm (rotate θ x))) / 2 + d.eps = d.tp (pc (e.symm x)) / 2 + d.eps
    rw [hy, hp]
  · show d.tp (pc (e.symm (rotate θ x))) / 2 = d.tp (pc (e.symm x)) / 2
    rw [hy, hp]
  · show (Real.sqrt (d.tp (pc (e.symm (rotate θ x))) + d.eps))⁻¹ • (d.J δ (e.symm (rotate θ x)) *ᵥ d.upre (e.symm (rotate θ x)))
      = rotationJacobian θ *ᵥ ((Real.sqrt (d.tp (pc (e.symm x)) + d.eps))⁻¹ • (d.J δ (e.symm x) *ᵥ d.upre (e.symm x)))
    rw [hy, hp, G2, hJ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, R1, Matrix.mul_one]

end Data

end

end KerrPerfectFluid
