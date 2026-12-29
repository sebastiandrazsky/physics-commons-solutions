import KerrSource.Geometry.ThetaInterior
import KerrSource.Geometry.InteriorMetric
import KerrSource.Geometry.GlobalChart
import KerrSource.Geometry.NearMinkowski

/-! Smoothness of the pushed forward metric and of Kerr-Schild; pull-back of Kerr-Schild. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

/-! ## Matrix valued maps -/

theorem MatchA_cd_iff {n : WithTop ℕ∞} {M : Space → Components} {x : Space} :
    ContDiffAt ℝ n M x ↔ ∀ i j, ContDiffAt ℝ n (fun y => M y i j) x :=
  ⟨fun h i j => contDiffAt_pi.mp (contDiffAt_pi.mp h i) j,
    fun h => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => h i j⟩

theorem MatchA_cd_mul {n : WithTop ℕ∞} {M N : Space → Components} {x : Space} (hM : ContDiffAt ℝ n M x)
    (hN : ContDiffAt ℝ n N x) : ContDiffAt ℝ n (fun y => M y * N y) x := by
  rw [MatchA_cd_iff] at *
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (hM i k).mul (hN k j)

theorem MatchA_cd_transpose {n : WithTop ℕ∞} {M : Space → Components} {x : Space} (hM : ContDiffAt ℝ n M x) :
    ContDiffAt ℝ n (fun y => (M y)ᵀ) x := by
  rw [MatchA_cd_iff] at *
  exact fun i j => hM j i

theorem MatchA_cd_det {n : WithTop ℕ∞} {M : Space → Components} {x : Space} (hM : ContDiffAt ℝ n M x) :
    ContDiffAt ℝ n (fun y => (M y).det) x := by
  rw [MatchA_cd_iff] at hM
  simp only [Matrix.det_apply, Fin.prod_univ_four]
  exact ContDiffAt.sum fun σ _ => ((((hM _ _).mul (hM _ _)).mul (hM _ _)).mul (hM _ _)).const_smul _

theorem MatchA_cd_inv {n : WithTop ℕ∞} {M : Space → Components} {x : Space} (hM : ContDiffAt ℝ n M x)
    (h0 : (M x).det ≠ 0) : ContDiffAt ℝ n (fun y => (M y)⁻¹) x := by
  rw [MatchA_cd_iff]
  intro a b
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((MatchA_cd_det hM).inv h0).mul (MatchA_cd_det (M := fun y => (M y).updateRow b (Pi.single a 1)) ?_)
  rw [MatchA_cd_iff] at hM ⊢
  intro p q
  by_cases hp : p = b
  · subst hp; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hp]; exact hM p q

theorem MatchA_cd_sp {f : Space → ℝ} {x : Space} (hf : ContDiffAt ℝ ∞ f x) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => stationaryPartial i f y) x := by
  simp only [sp_eq]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem MatchA_cd_jac {h : Space → ℝ} {P : Space → Space} {x : Space} (hh : ContDiffAt ℝ ∞ h x)
    (hP : ContDiffAt ℝ ∞ P x) : ContDiffAt ℝ ∞ (fun y => jac h P y) x := by
  rw [MatchA_cd_iff]
  refine fun b i => Fin.cases ?_ (fun c => ?_) b
  · refine Fin.cases contDiffAt_const (fun j => ?_) i
    exact MatchA_cd_sp hh j.succ
  · exact MatchA_cd_sp (contDiffAt_pi.mp hP c) i

/-! ## Jacobians -/

theorem MatchA_jac_congr {h h' : Space → ℝ} {P P' : Space → Space} {q : Space} (e1 : h =ᶠ[nhds q] h')
    (e2 : P =ᶠ[nhds q] P') : jac h P q = jac h' P' q := by
  ext b i
  refine Fin.cases ?_ (fun c => ?_) b
  · refine Fin.cases rfl (fun j => ?_) i
    exact sp_congr (i := j.succ) e1
  · exact sp_congr (e2.mono fun y hy => by show P y c = P' y c; rw [hy])

/-- The Jacobian of a composition is the product of the Jacobians. -/
theorem MatchA_jac_comp {h : Space → ℝ} {P Q : Space → Space} {q : Space} (hh : DifferentiableAt ℝ h (P q))
    (hQ : DifferentiableAt ℝ Q (P q)) (hP : DifferentiableAt ℝ P q) :
    jac (fun q => h (P q)) (fun q => Q (P q)) q = jac h Q (P q) * jac (fun _ => 0) P q := by
  have z : ∀ i : Fin 4, stationaryPartial i (fun _ : Space => (0:ℝ)) q = 0 := fun i => by rw [sp_eq]; simp
  ext b i
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun c => ?_) b
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.sum_univ_succ]
      simp [jac, stationaryPartial]
    · have := sp_comp (h := fun _ => 0) hh hP j.succ
      show stationaryPartial j.succ (fun q => h (P q)) q = _
      rw [this, Fin.sum_univ_succ (n := 3), Fin.sum_univ_succ (n := 3)]
      congr 1
      · show stationaryPartial j.succ (fun _ => (0:ℝ)) q * 0 = 1 * stationaryPartial j.succ (fun _ => (0:ℝ)) q
        rw [z]; ring
      · exact Finset.sum_congr rfl fun k _ => mul_comm (_ : ℝ) _
  · have := sp_comp (f := fun y => Q y c) (h := fun _ => 0) (differentiableAt_pi.mp hQ c) hP i
    show stationaryPartial i (fun q => Q (P q) c) q = _
    rw [this]
    exact Finset.sum_congr rfl fun k _ => mul_comm (_ : ℝ) _

/-! ## First derivatives as triples -/

def MatchA_L (a b c : ℝ) : Space →L[ℝ] ℝ := a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
  + b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1 + c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2

theorem MatchA_L_apply (a b c : ℝ) (v : Space) : MatchA_L a b c v = a * v 0 + b * v 1 + c * v 2 := by
  simp [MatchA_L]

/-- `f` has the partials `a, b, c` at `x`. -/
def MatchA_H (f : Space → ℝ) (a b c : ℝ) (x : Space) : Prop := HasFDerivAt f (MatchA_L a b c) x

namespace MatchA_H

variable {f g : Space → ℝ} {a b c a' b' c' : ℝ} {x : Space}

theorem of_eq (h : MatchA_H f a b c x) (ha : a = a') (hb : b = b') (hc : c = c') : MatchA_H f a' b' c' x := ha ▸ hb ▸ hc ▸ h

theorem of_fderiv {L : Space →L[ℝ] ℝ} (h : HasFDerivAt f L x) (hL : ∀ v, L v = a * v 0 + b * v 1 + c * v 2) : MatchA_H f a b c x :=
  h.congr_fderiv (ContinuousLinearMap.ext fun v => by rw [hL, MatchA_L_apply])

theorem const (r : ℝ) : MatchA_H (fun _ => r) 0 0 0 x := of_fderiv (hasFDerivAt_const r x) fun v => by simp
theorem c0 : MatchA_H (fun y => y 0) 1 0 0 x := of_fderiv (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x) fun v => by simp
theorem c1 : MatchA_H (fun y => y 1) 0 1 0 x := of_fderiv (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x) fun v => by simp
theorem c2 : MatchA_H (fun y => y 2) 0 0 1 x := of_fderiv (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x) fun v => by simp

theorem add (h : MatchA_H f a b c x) (h' : MatchA_H g a' b' c' x) : MatchA_H (fun y => f y + g y) (a + a') (b + b') (c + c') x :=
  of_fderiv (HasFDerivAt.add h h') fun v => by simp only [add_apply, MatchA_L_apply]; ring
theorem sub (h : MatchA_H f a b c x) (h' : MatchA_H g a' b' c' x) : MatchA_H (fun y => f y - g y) (a - a') (b - b') (c - c') x :=
  of_fderiv (HasFDerivAt.sub h h') fun v => by simp only [sub_apply, MatchA_L_apply]; ring
theorem mul (h : MatchA_H f a b c x) (h' : MatchA_H g a' b' c' x) :
    MatchA_H (fun y => f y * g y) (a * g x + f x * a') (b * g x + f x * b') (c * g x + f x * c') x :=
  of_fderiv (HasFDerivAt.mul h h') fun v => by
    simp only [add_apply, smul_apply, smul_eq_mul, MatchA_L_apply]; ring
theorem comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (f x)) (h : MatchA_H f a b c x) :
    MatchA_H (fun y => φ (f y)) (φ' * a) (φ' * b) (φ' * c) x :=
  of_fderiv (HasDerivAt.comp_hasFDerivAt x hφ h) fun v => by
    simp only [smul_apply, smul_eq_mul, MatchA_L_apply]; ring
theorem div (h : MatchA_H f a b c x) (h' : MatchA_H g a' b' c' x) (h0 : g x ≠ 0) :
    MatchA_H (fun y => f y / g y) ((a * g x - f x * a') / g x ^ 2) ((b * g x - f x * b') / g x ^ 2) ((c * g x - f x * c') / g x ^ 2) x := by
  have := h.mul (comp (hasDerivAt_inv h0) h')
  simp only [← div_eq_mul_inv] at this
  exact this.of_eq (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)

theorem sp (h : MatchA_H f a b c x) : stationaryPartial 1 f x = a ∧ stationaryPartial 2 f x = b ∧ stationaryPartial 3 f x = c := by
  have e : fderiv ℝ f x = MatchA_L a b c := HasFDerivAt.fderiv h
  refine ⟨?_, ?_, ?_⟩
  · show fderiv ℝ f x (Pi.single 0 1) = a; rw [e, MatchA_L_apply]; simp
  · show fderiv ℝ f x (Pi.single 1 1) = b; rw [e, MatchA_L_apply]; simp
  · show fderiv ℝ f x (Pi.single 2 1) = c; rw [e, MatchA_L_apply]; simp

end MatchA_H

theorem MatchA_jac_of {h : Space → ℝ} {P : Space → Space} {x : Space} {K : Components} (h00 : K 0 0 = 1)
    (hc0 : ∀ c : Fin 3, K c.succ 0 = 0) (hh : MatchA_H h (K 0 1) (K 0 2) (K 0 3) x)
    (hP : ∀ c : Fin 3, MatchA_H (fun y => P y c) (K c.succ 1) (K c.succ 2) (K c.succ 3) x) : jac h P x = K := by
  ext b i
  refine Fin.cases ?_ (fun c => ?_) b
  · fin_cases i
    · exact h00.symm
    · exact hh.sp.1
    · exact hh.sp.2.1
    · exact hh.sp.2.2
  · fin_cases i
    · exact (hc0 c).symm
    · exact (hP c).sp.1
    · exact (hP c).sp.2.1
    · exact (hP c).sp.2.2

/-! ## The Kerr map in the coordinates `(φ, Y, Z)` -/

def MatchA_r (u : Space) : ℝ := Real.sqrt (u 2 ^ 2 + u 1 ^ 2)
def MatchA_K (M : ℝ) (u : Space) : Space :=
  ![u 1 / MatchA_r u * ((MatchA_r u + M) * Real.cos (u 0 - M / MatchA_r u) - M * Real.sin (u 0 - M / MatchA_r u)),
    u 1 / MatchA_r u * ((MatchA_r u + M) * Real.sin (u 0 - M / MatchA_r u) + M * Real.cos (u 0 - M / MatchA_r u)),
    (MatchA_r u + M) * (u 2 / MatchA_r u)]
def MatchA_h (M : ℝ) (u : Space) : ℝ := 2 * M * Real.log (MatchA_r u) - 2 * M ^ 2 / MatchA_r u

theorem MatchA_K_eq {M R s c : ℝ} {u : Space} (hR : MatchA_r u = R) (hR0 : 0 < R) (h1 : u 1 = R * s) (h2 : u 2 = R * c) :
    MatchA_K M u = kX M R s c (Real.cos (u 0 - M / R)) (Real.sin (u 0 - M / R)) := by
  ext i
  fin_cases i <;> simp only [MatchA_K, kX, hR, h1, h2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> field_simp

theorem MatchA_K_partials {M R s c : ℝ} {u : Space} (hR : MatchA_r u = R) (hR0 : 0 < R) (h1 : u 1 = R * s) (h2 : u 2 = R * c)
    (hsc : c ^ 2 + s ^ 2 = 1) :
    MatchA_H (MatchA_h M) 0 (2 * M * s * (M + R) / R ^ 2) (2 * M * c * (M + R) / R ^ 2) u ∧
    ∀ i : Fin 3, MatchA_H (fun y => MatchA_K M y i)
      (kJ M R s c (Real.cos (u 0 - M / R)) (Real.sin (u 0 - M / R)) i.succ 1)
      (kJ M R s c (Real.cos (u 0 - M / R)) (Real.sin (u 0 - M / R)) i.succ 2)
      (kJ M R s c (Real.cos (u 0 - M / R)) (Real.sin (u 0 - M / R)) i.succ 3) u := by
  have hR' := hR0.ne'
  have r0 : MatchA_r u ≠ 0 := by rw [hR]; exact hR'
  have hq : 0 < u 2 ^ 2 + u 1 ^ 2 := by
    by_contra h
    exact r0 (Real.sqrt_eq_zero_of_nonpos (not_lt.mp h))
  have hr : MatchA_H MatchA_r 0 s c u := by
    have a := MatchA_H.comp (Real.hasDerivAt_sqrt hq.ne') ((MatchA_H.c2.mul MatchA_H.c2).add (MatchA_H.c1.mul MatchA_H.c1) |> fun h =>
      (show MatchA_H (fun y => y 2 ^ 2 + y 1 ^ 2) _ _ _ u by simpa only [← pow_two] using h))
    refine MatchA_H.of_eq a ?_ ?_ ?_ <;> rw [show Real.sqrt (u 2 ^ 2 + u 1 ^ 2) = R from hR]
    · ring
    · rw [h1]; field_simp; ring
    · rw [h2]; field_simp; ring
  have f1 : MatchA_H (fun y => y 1 / MatchA_r y) 0 (c ^ 2 / R) (-(s * c) / R) u := by
    refine (MatchA_H.c1.div hr r0).of_eq ?_ ?_ ?_ <;> rw [hR]
    · ring
    · rw [h1]; field_simp; linear_combination -hsc
    · rw [h1]; field_simp; ring
  have f2 : MatchA_H (fun y => y 2 / MatchA_r y) 0 (-(s * c) / R) (s ^ 2 / R) u := by
    refine (MatchA_H.c2.div hr r0).of_eq ?_ ?_ ?_ <;> rw [hR]
    · ring
    · rw [h2]; field_simp; ring
    · rw [h2]; field_simp; linear_combination -hsc
  have hΦ : MatchA_H (fun y => y 0 - M / MatchA_r y) 1 (M * s / R ^ 2) (M * c / R ^ 2) u := by
    refine (MatchA_H.c0.sub ((MatchA_H.const M).div hr r0)).of_eq ?_ ?_ ?_ <;> rw [hR] <;> ring
  have hC := MatchA_H.comp (Real.hasDerivAt_cos _) hΦ
  have hS := MatchA_H.comp (Real.hasDerivAt_sin _) hΦ
  simp only [hR] at hC hS
  have hrM := hr.add (MatchA_H.const M)
  generalize hCd : Real.cos (u 0 - M / R) = C at *
  generalize hDd : Real.sin (u 0 - M / R) = D at *
  refine ⟨?_, ?_⟩
  · refine (((MatchA_H.const (2 * M)).mul (MatchA_H.comp (Real.hasDerivAt_log r0) hr)).sub
      ((MatchA_H.const (2 * M ^ 2)).div hr r0)).of_eq ?_ ?_ ?_ <;> rw [hR]
    · ring
    · field_simp; ring
    · field_simp; ring
  · intro i
    fin_cases i
    · refine (f1.mul ((hrM.mul hC).sub ((MatchA_H.const M).mul hS))).of_eq ?_ ?_ ?_ <;>
        simp only [hR, hCd, hDd, h1] <;> simp [kJ] <;> field_simp <;> ring
    · refine (f1.mul ((hrM.mul hS).add ((MatchA_H.const M).mul hC))).of_eq ?_ ?_ ?_ <;>
        simp only [hR, hCd, hDd, h1] <;> simp [kJ] <;> field_simp <;> ring
    · refine (hrM.mul f2).of_eq ?_ ?_ ?_ <;>
        simp only [hR, hCd, hDd, h2] <;> simp [kJ] <;> field_simp <;> ring

theorem MatchA_kerr_jac {M R s c : ℝ} {u : Space} (hR : MatchA_r u = R) (hR0 : 0 < R) (h1 : u 1 = R * s) (h2 : u 2 = R * c)
    (hsc : c ^ 2 + s ^ 2 = 1) :
    jac (MatchA_h M) (MatchA_K M) u = kJ M R s c (Real.cos (u 0 - M / R)) (Real.sin (u 0 - M / R)) := by
  obtain ⟨a, b⟩ := MatchA_K_partials (M := M) hR hR0 h1 h2 hsc
  refine MatchA_jac_of rfl (fun c => by fin_cases c <;> rfl) (a.of_eq rfl ?_ ?_) b <;> simp [kJ]

namespace Data

variable {d : Data} {δ ε : ℝ} {e : Space ≃ₜ Space} {κ : ℝ}

theorem MatchA_det_J (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) (x : Space) : (d.J δ x).det ≠ 0 :=
  det_J_ne fun i j => (g.Jnear x i j).trans hκ

theorem MatchA_J_smooth (g : d.Good δ e κ) (x : Space) : ContDiffAt ℝ ∞ (d.J δ) x := by
  obtain ⟨h1, h2⟩ := chart_smooth g.hδ g.hδ1 g.sol g.small le_rfl
  exact MatchA_cd_jac h2.contDiffAt h1.contDiffAt

theorem gin_smooth (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) : ContDiff ℝ ∞ (d.gin δ e) := by
  rw [contDiff_iff_contDiffAt]
  intro X
  have hs : ContDiffAt ℝ ∞ e.symm X := g.hsm.contDiffAt
  have hJ : ContDiffAt ℝ ∞ (fun X => d.J δ (e.symm X)) X := (MatchA_J_smooth g _).comp X hs
  have hG : ContDiffAt ℝ ∞ (fun X => d.gpre (e.symm X)) X := (gpre_smooth g.sol).1.contDiffAt.comp X hs
  have hI := MatchA_cd_inv hJ (MatchA_det_J g hκ _)
  exact MatchA_cd_mul (MatchA_cd_mul (MatchA_cd_transpose hI) hG) hI

theorem ks_smooth {M : ℝ} (hM : 0 < M) (hM1 : M ≤ 1 / 100) {X : Space} (hX : 1 / 2 ≤ sq X) :
    ContDiffAt ℝ ∞ (kerrSchild M M) X := by
  have hd : 0 < X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - M ^ 2 := by unfold sq at hX; nlinarith
  have h1 : 0 < (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - M ^ 2) ^ 2 + 4 * M ^ 2 * X 2 ^ 2 := by positivity
  have s1 : ContDiffAt ℝ ∞ (fun x : Space =>
      Real.sqrt ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - M ^ 2) ^ 2 + 4 * M ^ 2 * x 2 ^ 2)) X :=
    ContDiffAt.sqrt (by fun_prop) h1.ne'
  have hr : ContDiffAt ℝ ∞ (kerrRadius M) X := by
    refine ContDiffAt.sqrt (ContDiffAt.div_const (ContDiffAt.add (by fun_prop) s1) 2) (ne_of_gt ?_)
    have := Real.sqrt_nonneg ((X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - M ^ 2) ^ 2 + 4 * M ^ 2 * X 2 ^ 2)
    linarith
  have r0 : 0 < kerrRadius M X := by
    refine Real.sqrt_pos.mpr ?_
    have := Real.sqrt_nonneg ((X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - M ^ 2) ^ 2 + 4 * M ^ 2 * X 2 ^ 2)
    linarith
  have c : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun x : Space => x i) X := fun i => by fun_prop
  have hk : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun x : Space => (![1, (kerrRadius M x * x 0 + M * x 1) / (kerrRadius M x ^ 2 + M ^ 2),
      (kerrRadius M x * x 1 - M * x 0) / (kerrRadius M x ^ 2 + M ^ 2), x 2 / kerrRadius M x] : Vector) i) X := by
    have hden : kerrRadius M X ^ 2 + M ^ 2 ≠ 0 := by positivity
    have hD : ContDiffAt ℝ ∞ (fun x : Space => kerrRadius M x ^ 2 + M ^ 2) X := (hr.pow 2).add contDiffAt_const
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact ((hr.mul (c 0)).add (contDiffAt_const.mul (c 1))).div hD hden
    · exact ((hr.mul (c 1)).sub (contDiffAt_const.mul (c 0))).div hD hden
    · exact (c 2).div hr r0.ne'
  have hh : ContDiffAt ℝ ∞ (fun x : Space => 2 * M * kerrRadius M x ^ 3 / (kerrRadius M x ^ 4 + M ^ 2 * x 2 ^ 2)) X :=
    (contDiffAt_const.mul (hr.pow 3)).div ((hr.pow 4).add (contDiffAt_const.mul ((c 2).pow 2))) (by positivity)
  rw [MatchA_cd_iff]
  intro i j
  exact contDiffAt_const.add ((hh.mul (hk i)).mul (hk j))

/-! ## Composition with `(φ, ϖ, z) ↦ (φ, ϖ Q, P)` -/

theorem MatchA_H_pt {f : Pt → ℝ} {q : Space} (hf : DifferentiableAt ℝ f (pt q)) :
    MatchA_H (fun q => f (pt q)) 0 (2 * q 1 * dy f (pt q)) (dz f (pt q)) q := by
  have hp : HasFDerivAt pt ((MatchA_L 0 (2 * q 1) 0).prod (MatchA_L 0 0 1)) q := by
    refine HasFDerivAt.prodMk (f₁ := fun q : Space => q 1 ^ 2) (f₂ := fun q : Space => q 2) ?_ MatchA_H.c2
    have h := (MatchA_H.c1 (x := q)).mul MatchA_H.c1
    simp only [← pow_two] at h
    exact h.of_eq (by ring) (by ring) (by ring)
  refine MatchA_H.of_fderiv (hf.hasFDerivAt.comp q hp) fun v => ?_
  have e : ((MatchA_L 0 (2 * q 1) 0).prod (MatchA_L 0 0 1)) v = (2 * q 1 * v 1) • ((1, 0) : Pt) + v 2 • ((0, 1) : Pt) := by
    ext <;> simp [MatchA_L_apply]
  rw [ContinuousLinearMap.comp_apply, e, map_add, map_smul, map_smul]
  simp only [dy, dz, smul_eq_mul]; ring

def MatchA_Phi (d : Data) (q : Space) : Space := ![q 0, q 1 * d.Q (pt q), d.P (pt q)]

def MatchA_Jf (a b : ℝ) : Components := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, a, b; 0, 0, -b, a]

theorem MatchA_Phi_jac (h : d.IsSol δ) {q : Space} (h1 : |q 1 ^ 2 + q 2 ^ 2 - 1| < δ) :
    jac (fun _ => 0) (MatchA_Phi d) q = MatchA_Jf (dz d.P (pt q)) (q 1 * dz d.Q (pt q)) := by
  have hQ := MatchA_H_pt (q := q) (h.smQ.differentiable (by simp) (pt q))
  have hP := MatchA_H_pt (q := q) (h.smP.differentiable (by simp) (pt q))
  have r1 := h.cr1 (pt q) (sq_nonneg _) h1
  have r2 := h.cr2 (pt q) (sq_nonneg _) h1
  have r3 : (pt q).1 = q 1 ^ 2 := rfl
  rw [r3] at r2
  refine MatchA_jac_of rfl (fun c => by fin_cases c <;> rfl) (MatchA_H.const 0) (fun c => ?_)
  fin_cases c
  · exact MatchA_H.c0
  · refine (MatchA_H.c1.mul hQ).of_eq ?_ ?_ ?_
    · simp [MatchA_Jf]
    · show _ = dz d.P (pt q)
      linear_combination r2
    · show _ = q 1 * dz d.Q (pt q)
      ring
  · refine hP.of_eq rfl ?_ rfl
    show _ = -(q 1 * dz d.Q (pt q))
    linear_combination q 1 * r1

theorem MatchA_rho (d : Data) (q : Space) : MatchA_r (MatchA_Phi d q) = d.rho (pt q) := by
  show Real.sqrt ((d.P (pt q)) ^ 2 + (q 1 * d.Q (pt q)) ^ 2) = Real.sqrt ((d.P (pt q)) ^ 2 + q 1 ^ 2 * d.Q (pt q) ^ 2)
  congr 1; ring

theorem MatchA_rho_gt (h : d.IsSol δ) (hδ1 : δ ≤ 1 / 2) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {p : Pt}
    (hp : 0 ≤ p.1) (h1 : |p.1 + p.2 ^ 2 - 1| ≤ δ) : 1 / 2 < d.rho p := by
  obtain ⟨a, b, -⟩ := hs.collar p hp h1
  have a' := abs_le.mp (a.trans hε)
  have b' := abs_le.mp (b.trans hε)
  have c' := abs_le.mp (h1.trans hδ1)
  refine Real.lt_sqrt_of_sq_lt ?_
  have hQ : 49 / 50 ≤ d.Q p ^ 2 := by nlinarith
  have hP : p.2 ^ 2 * (9 / 10) - 1 / 100 ≤ d.P p ^ 2 := by
    obtain ⟨t, ht⟩ : ∃ t, d.P p = p.2 + t := ⟨d.P p - p.2, by ring⟩
    rw [ht] at a' ⊢
    have ht2 : t ^ 2 ≤ 1 / 10000 := by nlinarith
    nlinarith [sq_nonneg (p.2 + 10 * t)]
  nlinarith [mul_le_mul_of_nonneg_left hQ hp]

theorem MatchA_cyl_pc (q : Space) : pc (cyl q) = pt q := by
  refine Prod.ext ?_ rfl
  show (q 1 * Real.cos (q 0)) ^ 2 + (q 1 * Real.sin (q 0)) ^ 2 = q 1 ^ 2
  linear_combination q 1 ^ 2 * Real.sin_sq_add_cos_sq (q 0)

theorem MatchA_cyl_sq (q : Space) : sq (cyl q) = q 1 ^ 2 + q 2 ^ 2 := by
  show (q 1 * Real.cos (q 0)) ^ 2 + (q 1 * Real.sin (q 0)) ^ 2 + q 2 ^ 2 = q 1 ^ 2 + q 2 ^ 2
  linear_combination q 1 ^ 2 * Real.sin_sq_add_cos_sq (q 0)

theorem MatchA_bump (hδ : 0 < δ) {x : Space} (h : |sq x - 1| < δ / 2) : bump δ x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h2 := abs_lt.mp h
  have : |2 * (sq x - 1) / δ| ≤ 1 := by
    rw [abs_le]; constructor
    · rw [le_div_iff₀ hδ]; linarith
    · rw [div_le_iff₀ hδ]; linarith
  have := (sq_le_one_iff_abs_le_one _).mpr this
  linarith

/-- Near `S` the chart in cylindrical coordinates is the Kerr map after `f`. -/
theorem MatchA_chart (hδ : 0 < δ) {q : Space} (h1 : |q 1 ^ 2 + q 2 ^ 2 - 1| < δ / 2) :
    d.Psi δ (cyl q) = MatchA_K d.M (MatchA_Phi d q) ∧ d.hT δ (cyl q) = MatchA_h d.M (MatchA_Phi d q) := by
  have hb : bump δ (cyl q) = 1 := MatchA_bump hδ (by rwa [MatchA_cyl_sq])
  constructor
  · have e : d.Psi δ (cyl q) = d.Psi0 (cyl q) := by simp only [Psi, hb, one_smul]; abel
    rw [e]
    ext i
    fin_cases i <;>
      simp only [Psi0, MatchA_K, MatchA_rho, rot, MatchA_cyl_pc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      simp only [cyl, MatchA_Phi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_sub, Real.sin_sub] <;> ring
  · simp only [hT, hb, one_mul, h0, MatchA_h, MatchA_rho, MatchA_cyl_pc]

theorem MatchA_alg {M R s c F om m a b Y : ℝ} (hM : 0 < M) (hR : 0 < R) (hMR : M < R) (h1 : c ^ 2 + s ^ 2 = 1)
    (hY : Y = R * s) (hF : F = -gK M R s c 0 0) (ho : F * om = gK M R s c 0 1)
    (hm : m = gK M R s c 2 2 * (a ^ 2 + b ^ 2)) :
    (MatchA_Jf a b)ᵀ * gK M R s c * MatchA_Jf a b =
      !![-F, F * om, 0, 0; F * om, Y ^ 2 / F - F * om ^ 2, 0, 0; 0, 0, m, 0; 0, 0, 0, m] := by
  have hs : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hd : 0 < R ^ 2 - M ^ 2 * s ^ 2 := by nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hs)]
  have F0 : F ≠ 0 := by
    rw [hF]
    have : -gK M R s c 0 0 = (R ^ 2 - M ^ 2 * s ^ 2) / (M ^ 2 * c ^ 2 + (M + R) ^ 2) := by
      show -((M ^ 2 * s ^ 2 + (-1) * R ^ 2) / (M ^ 2 * c ^ 2 + (M + R) ^ 2)) = _
      ring
    rw [this]; positivity
  have e11 : gK M R s c 1 1 = Y ^ 2 / F - F * om ^ 2 := by
    rw [gK_phiphi hM hR hMR h1, ← hF, ← ho, hY]; field_simp
  have e00 : gK M R s c 0 0 = -F := by rw [hF, neg_neg]
  have e33 : gK M R s c 3 3 = gK M R s c 2 2 := rfl
  have key : gK M R s c = !![-F, F * om, 0, 0; F * om, Y ^ 2 / F - F * om ^ 2, 0, 0; 0, 0, gK M R s c 2 2, 0; 0, 0, 0, gK M R s c 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact e00 | exact ho.symm | exact e11 | rfl
  rw [hm]
  generalize gK M R s c 2 2 = g at key ⊢
  rw [key]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [MatchA_Jf] <;> ring

/-- Kerr-Schild pulled back by the chart, near `S` and off the axis, is the reduced form with the exterior scalars. -/
theorem ext_pull (g : d.Good δ e κ) {q : Space} (hq : 0 < q 1) (h1 : |q 1 ^ 2 + q 2 ^ 2 - 1| < δ / 2) :
    (jac (fun q => d.hT δ (cyl q)) (fun q => d.Psi δ (cyl q)) q)ᵀ * kerrSchild d.M d.M (d.Psi δ (cyl q)) *
      jac (fun q => d.hT δ (cyl q)) (fun q => d.Psi δ (cyl q)) q =
    (Cyl.E { d.cf with om := fun q => q 1 ^ 2 * d.aK (pt q), Kt := 0, Kp := 0 } q)ᵀ *
      Cyl.G { d.cf with F := fun q => d.FK (pt q), Y := fun q => q 1 * d.Q (pt q), m := fun q => d.EK (pt q) / d.FK (pt q) } q *
      Cyl.E { d.cf with om := fun q => q 1 ^ 2 * d.aK (pt q), Kt := 0, Kp := 0 } q := by
  have hM := g.sol.M_pos
  have hδ := g.hδ
  have h1' : |q 1 ^ 2 + q 2 ^ 2 - 1| < δ := by linarith
  have hr : 1 / 2 < d.rho (pt q) := MatchA_rho_gt g.sol g.hδ1 g.small le_rfl (sq_nonneg _) h1'.le
  have hMR : d.M < d.rho (pt q) := by linarith [g.M_small]
  set R := d.rho (pt q) with hRd
  have hR : 0 < R := by linarith
  have hR2 : R ^ 2 = d.P (pt q) ^ 2 + (q 1 * d.Q (pt q)) ^ 2 := by
    rw [hRd, Data.rho, Real.sq_sqrt (by have := sq_nonneg (q 1); show 0 ≤ _ + q 1 ^ 2 * _; positivity)]
    show _ + q 1 ^ 2 * _ = _
    ring
  have near : ∀ᶠ y : Space in nhds q, |y 1 ^ 2 + y 2 ^ 2 - 1| < δ / 2 :=
    (by fun_prop : Continuous fun y : Space => |y 1 ^ 2 + y 2 ^ 2 - 1|).continuousAt.eventually_lt continuousAt_const h1
  have hrr : MatchA_r (MatchA_Phi d q) = R := MatchA_rho d q
  obtain ⟨s, hs⟩ : ∃ s, q 1 * d.Q (pt q) = R * s := ⟨q 1 * d.Q (pt q) / R, by field_simp⟩
  obtain ⟨c, hc⟩ : ∃ c, d.P (pt q) = R * c := ⟨d.P (pt q) / R, by field_simp⟩
  have hsc : c ^ 2 + s ^ 2 = 1 := by
    rw [hs, hc] at hR2
    have : R ^ 2 * (c ^ 2 + s ^ 2 - 1) = 0 := by linear_combination -hR2
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    linarith
  obtain ⟨p1, p2⟩ := MatchA_K_partials (M := d.M) (u := MatchA_Phi d q) hrr hR hs hc hsc
  have hΦ : DifferentiableAt ℝ (MatchA_Phi d) q := by
    refine differentiableAt_pi.mpr fun i => ?_
    have a := MatchA_H_pt (q := q) (g.sol.smQ.differentiable (by simp) (pt q))
    have b := MatchA_H_pt (q := q) (g.sol.smP.differentiable (by simp) (pt q))
    fin_cases i
    · exact HasFDerivAt.differentiableAt (MatchA_H.c0)
    · exact HasFDerivAt.differentiableAt (MatchA_H.c1.mul a)
    · exact HasFDerivAt.differentiableAt b
  have hj : jac (fun q => d.hT δ (cyl q)) (fun q => d.Psi δ (cyl q)) q =
      kJ d.M R s c (Real.cos (q 0 - d.M / R)) (Real.sin (q 0 - d.M / R)) * MatchA_Jf (dz d.P (pt q)) (q 1 * dz d.Q (pt q)) := by
    rw [MatchA_jac_congr (near.mono fun y hy => (MatchA_chart hδ hy).2) (near.mono fun y hy => (MatchA_chart hδ hy).1),
      MatchA_jac_comp (HasFDerivAt.differentiableAt p1) (differentiableAt_pi.mpr fun i => HasFDerivAt.differentiableAt (p2 i)) hΦ,
      MatchA_Phi_jac g.sol h1', MatchA_kerr_jac hrr hR hs hc hsc]
    rfl
  have hX : d.Psi δ (cyl q) = kX d.M R s c (Real.cos (q 0 - d.M / R)) (Real.sin (q 0 - d.M / R)) := by
    rw [(MatchA_chart hδ h1).1, MatchA_K_eq hrr hR hs hc]; rfl
  rw [hj, hX]
  have hkp := kerr_pull (C := Real.cos (q 0 - d.M / R)) (D := Real.sin (q 0 - d.M / R)) hM hR hMR hsc (Real.cos_sq_add_sin_sq _)
  have e1 : ∀ A B K : Components, (A * B)ᵀ * K * (A * B) = Bᵀ * (Aᵀ * K * A) * B := fun A B K => by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [e1, hkp]
  have hs1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hdp : 0 < R ^ 2 - d.M ^ 2 * s ^ 2 := by nlinarith [mul_nonneg (sq_nonneg d.M) (sub_nonneg.mpr hs1)]
  have hS : 0 < d.M ^ 2 * c ^ 2 + (d.M + R) ^ 2 := by positivity
  have yQ : (pt q).1 * d.Q (pt q) ^ 2 = (R * s) ^ 2 := by rw [← hs]; show q 1 ^ 2 * _ = _; ring
  have eF : d.FK (pt q) = (R ^ 2 - d.M ^ 2 * s ^ 2) / (d.M ^ 2 * c ^ 2 + (d.M + R) ^ 2) := by
    rw [Data.FK, mul_assoc, yQ, ← hRd, hc,
      div_eq_div_iff (by positivity) hS.ne']
    ring
  have eo : q 1 ^ 2 * d.aK (pt q) = -2 * d.M ^ 2 * (R + d.M) * s ^ 2 / (R ^ 2 - d.M ^ 2 * s ^ 2) := by
    have : q 1 ^ 2 * d.aK (pt q) = -2 * d.M ^ 2 * (R + d.M) * ((pt q).1 * d.Q (pt q) ^ 2) /
        (R ^ 4 - d.M ^ 2 * ((pt q).1 * d.Q (pt q) ^ 2)) := by
      rw [Data.aK, ← hRd]; show q 1 ^ 2 * _ = -2 * d.M ^ 2 * (R + d.M) * (q 1 ^ 2 * _) / _; ring
    rw [this, yQ, div_eq_div_iff (by
      have : R ^ 4 - d.M ^ 2 * (R * s) ^ 2 = R ^ 2 * (R ^ 2 - d.M ^ 2 * s ^ 2) := by ring
      rw [this]; positivity) hdp.ne']
    ring
  have eE : d.EK (pt q) = (R ^ 2 - d.M ^ 2 * s ^ 2) / R ^ 2 * (dz d.P (pt q) ^ 2 + (q 1 * dz d.Q (pt q)) ^ 2) := by
    rw [Data.EK, mul_assoc, yQ, ← hRd]
    have : (pt q).1 * dz d.Q (pt q) ^ 2 = (q 1 * dz d.Q (pt q)) ^ 2 := by show q 1 ^ 2 * _ = _; ring
    rw [this]; congr 1; field_simp
  rw [MatchA_alg (F := d.FK (pt q)) (om := q 1 ^ 2 * d.aK (pt q)) (m := d.EK (pt q) / d.FK (pt q)) (Y := q 1 * d.Q (pt q))
    hM hR hMR hsc hs]
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [Cyl.E, Cyl.G] <;> ring
  · rw [eF]
    show _ = -((d.M ^ 2 * s ^ 2 + (-1) * R ^ 2) / (d.M ^ 2 * c ^ 2 + (d.M + R) ^ 2))
    ring
  · rw [eF, eo]
    show _ = (-1) * 2 * d.M ^ 2 * s ^ 2 * (d.M + R) / (d.M ^ 2 * c ^ 2 + (d.M + R) ^ 2)
    field_simp; ring
  · rw [eF, eE]
    show _ = (d.M ^ 2 * c ^ 2 + (d.M + R) ^ 2) / R ^ 2 * _
    field_simp

end Data

end

end KerrPerfectFluid
