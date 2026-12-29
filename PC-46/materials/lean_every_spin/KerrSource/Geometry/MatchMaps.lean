import KerrSource.Geometry.ThetaInterior
import KerrSource.Geometry.InteriorMetric
import KerrSource.Geometry.GlobalChart
import KerrSource.Geometry.NearMinkowski
import KerrSource.Geometry.Rho
import KerrSource.Geometry.Angle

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

def MatchA_r (σ : ℝ) (u : Space) : ℝ := rhoF σ (u 2) (u 1 ^ 2)
def MatchA_w (σ : ℝ) (u : Space) : ℝ := Real.sqrt (MatchA_r σ u ^ 2 + σ)
def MatchA_K (M a : ℝ) (u : Space) : Space :=
  let r := MatchA_r (a ^ 2 - M ^ 2) u
  let w := MatchA_w (a ^ 2 - M ^ 2) u
  ![u 1 / w * ((r + M) * Real.cos (u 0 + a * ang (r, a ^ 2 - M ^ 2)) - a * Real.sin (u 0 + a * ang (r, a ^ 2 - M ^ 2))),
    u 1 / w * ((r + M) * Real.sin (u 0 + a * ang (r, a ^ 2 - M ^ 2)) + a * Real.cos (u 0 + a * ang (r, a ^ 2 - M ^ 2))),
    (r + M) * (u 2 / r)]
def MatchA_h (M a : ℝ) (u : Space) : ℝ :=
  M * Real.log (MatchA_r (a ^ 2 - M ^ 2) u ^ 2 + (a ^ 2 - M ^ 2)) + 2 * M ^ 2 * ang (MatchA_r (a ^ 2 - M ^ 2) u, a ^ 2 - M ^ 2)

theorem MatchA_K_eq {M a R w s c : ℝ} {u : Space} (hR : MatchA_r (a ^ 2 - M ^ 2) u = R) (hw : MatchA_w (a ^ 2 - M ^ 2) u = w)
    (hR0 : 0 < R) (hw0 : 0 < w) (h1 : u 1 = w * s) (h2 : u 2 = R * c) :
    MatchA_K M a u = kX M a R s c (Real.cos (u 0 + a * ang (R, a ^ 2 - M ^ 2))) (Real.sin (u 0 + a * ang (R, a ^ 2 - M ^ 2))) := by
  have e1 : u 1 / w = s := by rw [h1]; field_simp
  have e2 : u 2 / R = c := by rw [h2]; field_simp
  ext i
  fin_cases i <;> simp only [MatchA_K, kX, hR, hw, e1, e2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring

/-- The partials of `r`, of `s = Y / w`, of `c = Z / r`. -/
theorem MatchA_r_partials {σ R w s c : ℝ} {u : Space} (hσ : |σ| < u 2 ^ 2 + u 1 ^ 2) (hR : MatchA_r σ u = R)
    (hw : MatchA_w σ u = w) (hR0 : 0 < R) (hw0 : 0 < w) (h3 : w ^ 2 = R ^ 2 + σ) (hH : 0 < R ^ 2 + σ * c ^ 2)
    (h1 : u 1 = w * s) (h2 : u 2 = R * c) (hsc : c ^ 2 + s ^ 2 = 1) :
    MatchA_H (MatchA_r σ) 0 (R * w * s / (R ^ 2 + σ * c ^ 2)) (c * w ^ 2 / (R ^ 2 + σ * c ^ 2)) u ∧
    MatchA_H (fun y => y 1 / MatchA_w σ y) 0 (c ^ 2 * w / (R ^ 2 + σ * c ^ 2)) (-(c * s * R) / (R ^ 2 + σ * c ^ 2)) u ∧
    MatchA_H (fun y => y 2 / MatchA_r σ y) 0 (-(c * s * w) / (R ^ 2 + σ * c ^ 2)) (s ^ 2 * R / (R ^ 2 + σ * c ^ 2)) u := by
  have hY : MatchA_H (fun y => y 1 ^ 2) 0 (2 * (w * s)) 0 u := by
    have h := (MatchA_H.c1 (x := u)).mul MatchA_H.c1
    simp only [← pow_two] at h
    exact h.of_eq (by ring) (by rw [h1]; ring) (by ring)
  have hr : MatchA_H (MatchA_r σ) 0 (R * w * s / (R ^ 2 + σ * c ^ 2)) (c * w ^ 2 / (R ^ 2 + σ * c ^ 2)) u := by
    have h := rhoF_hasFDerivAt (κ := σ) (MatchA_H.c2 (x := u)) hY (sq_nonneg _) hσ
    have hR' : rhoF σ (u 2) (u 1 ^ 2) = R := hR
    rw [hR', h2, ← h3] at h
    refine MatchA_H.of_fderiv h fun v => ?_
    simp only [add_apply, smul_apply, smul_eq_mul, MatchA_L_apply]
    have e : R ^ 4 + σ * (R * c) ^ 2 = R ^ 2 * (R ^ 2 + σ * c ^ 2) := by ring
    rw [e]
    generalize R ^ 2 + σ * c ^ 2 = H at *
    field_simp; ring
  have hq : 0 < MatchA_r σ u ^ 2 + σ := by rw [hR, ← h3]; positivity
  have hs : Real.sqrt (MatchA_r σ u ^ 2 + σ) = w := hw
  have hr2 := (hr.mul hr).add (MatchA_H.const σ)
  simp only [← pow_two] at hr2
  have hW : MatchA_H (MatchA_w σ) 0 (R ^ 2 * s / (R ^ 2 + σ * c ^ 2)) (R * c * w / (R ^ 2 + σ * c ^ 2)) u := by
    have h := MatchA_H.comp (Real.hasDerivAt_sqrt hq.ne') hr2
    refine MatchA_H.of_eq h ?_ ?_ ?_ <;> rw [hs, hR]
    · ring
    · field_simp; ring
    · field_simp; ring
  refine ⟨hr, ?_, ?_⟩
  · refine (MatchA_H.c1.div hW (by rw [hw]; exact hw0.ne')).of_eq ?_ ?_ ?_ <;> rw [hw]
    · ring
    · rw [h1]
      have e : R ^ 2 + σ * c ^ 2 - R ^ 2 * s ^ 2 = c ^ 2 * w ^ 2 := by rw [h3]; linear_combination (-R ^ 2) * hsc
      generalize R ^ 2 + σ * c ^ 2 = H at *
      field_simp; linear_combination e
    · rw [h1]; field_simp; ring
  · refine (MatchA_H.c2.div hr (by rw [hR]; exact hR0.ne')).of_eq ?_ ?_ ?_ <;> rw [hR]
    · ring
    · rw [h2]; field_simp; ring
    · rw [h2]
      have e : R ^ 2 + σ * c ^ 2 - c ^ 2 * w ^ 2 = R ^ 2 * s ^ 2 := by rw [h3]; linear_combination (-R ^ 2) * hsc
      generalize R ^ 2 + σ * c ^ 2 = H at *
      field_simp; linear_combination e

theorem MatchA_K_partials {M a R w s c : ℝ} {u : Space} (hσ : |a ^ 2 - M ^ 2| < u 2 ^ 2 + u 1 ^ 2)
    (hR : MatchA_r (a ^ 2 - M ^ 2) u = R) (hw : MatchA_w (a ^ 2 - M ^ 2) u = w) (hR0 : 0 < R) (hw0 : 0 < w)
    (hw2 : 1 / 2 ≤ R ^ 2 + (a ^ 2 - M ^ 2)) (h3 : w ^ 2 = R ^ 2 + a ^ 2 - M ^ 2) (hH : 0 < R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2)
    (h1 : u 1 = w * s) (h2 : u 2 = R * c) (hsc : c ^ 2 + s ^ 2 = 1) :
    MatchA_H (MatchA_h M a) 0 (2 * M * R * s * (M + R) / ((R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) * w))
      (2 * M * c * (M + R) / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2)) u ∧
    ∀ i : Fin 3, MatchA_H (fun y => MatchA_K M a y i)
      (kJ M a R w s c (Real.cos (u 0 + a * ang (R, a ^ 2 - M ^ 2))) (Real.sin (u 0 + a * ang (R, a ^ 2 - M ^ 2))) i.succ 1)
      (kJ M a R w s c (Real.cos (u 0 + a * ang (R, a ^ 2 - M ^ 2))) (Real.sin (u 0 + a * ang (R, a ^ 2 - M ^ 2))) i.succ 2)
      (kJ M a R w s c (Real.cos (u 0 + a * ang (R, a ^ 2 - M ^ 2))) (Real.sin (u 0 + a * ang (R, a ^ 2 - M ^ 2))) i.succ 3) u := by
  have h3' : w ^ 2 = R ^ 2 + (a ^ 2 - M ^ 2) := by rw [h3]; ring
  obtain ⟨hr, f1, f2⟩ := MatchA_r_partials hσ hR hw hR0 hw0 h3' hH h1 h2 hsc
  have e1 : u 1 / w = s := by rw [h1]; field_simp
  have e2 : u 2 / R = c := by rw [h2]; field_simp
  have hA : MatchA_H (fun y => ang (MatchA_r (a ^ 2 - M ^ 2) y, a ^ 2 - M ^ 2)) 0 (R * s / ((R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) * w))
      (c / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2)) u := by
    have h := MatchA_H.comp (φ := fun x => ang (x, a ^ 2 - M ^ 2)) (ang_deriv (by rw [hR]; exact hw2)) hr
    refine MatchA_H.of_eq h ?_ ?_ ?_ <;> rw [hR, ← h3']
    · ring
    · field_simp
    · field_simp
  have hΦ : MatchA_H (fun y => y 0 + a * ang (MatchA_r (a ^ 2 - M ^ 2) y, a ^ 2 - M ^ 2)) 1
      (a * (R * s / ((R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) * w))) (a * (c / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2))) u := by
    refine (MatchA_H.c0.add ((MatchA_H.const a).mul hA)).of_eq ?_ ?_ ?_ <;> ring
  have hC := MatchA_H.comp (Real.hasDerivAt_cos _) hΦ
  have hS := MatchA_H.comp (Real.hasDerivAt_sin _) hΦ
  simp only [hR] at hC hS
  have hrM := hr.add (MatchA_H.const M)
  have hr2 := (hr.mul hr).add (MatchA_H.const (a ^ 2 - M ^ 2))
  simp only [← pow_two] at hr2
  have hq : MatchA_r (a ^ 2 - M ^ 2) u ^ 2 + (a ^ 2 - M ^ 2) ≠ 0 := by rw [hR, ← h3']; positivity
  have hH0 := hH.ne'
  have hw' := hw0.ne'
  generalize hCd : Real.cos (u 0 + a * ang (R, a ^ 2 - M ^ 2)) = C at *
  generalize hDd : Real.sin (u 0 + a * ang (R, a ^ 2 - M ^ 2)) = D at *
  refine ⟨?_, ?_⟩
  · refine (((MatchA_H.const M).mul (MatchA_H.comp (Real.hasDerivAt_log hq) hr2)).add
      ((MatchA_H.const (2 * M ^ 2)).mul hA)).of_eq ?_ ?_ ?_ <;> rw [hR, ← h3']
    · ring
    · generalize R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2 = H at *
      field_simp; ring
    · generalize R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2 = H at *
      field_simp; ring
  · intro i
    fin_cases i
    · refine (f1.mul ((hrM.mul hC).sub ((MatchA_H.const a).mul hS))).of_eq ?_ ?_ ?_ <;>
        simp only [hR, hw, hCd, hDd, e1] <;> simp [kJ] <;> generalize R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2 = H at * <;>
        field_simp <;> ring
    · refine (f1.mul ((hrM.mul hS).add ((MatchA_H.const a).mul hC))).of_eq ?_ ?_ ?_ <;>
        simp only [hR, hw, hCd, hDd, e1] <;> simp [kJ] <;> generalize R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2 = H at * <;>
        field_simp <;> ring
    · refine (hrM.mul f2).of_eq ?_ ?_ ?_ <;>
        simp only [hR, hw, hCd, hDd, e2] <;> simp [kJ] <;> generalize R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2 = H at * <;>
        field_simp <;> ring

theorem MatchA_kerr_jac {M a R w s c : ℝ} {u : Space} (hσ : |a ^ 2 - M ^ 2| < u 2 ^ 2 + u 1 ^ 2)
    (hR : MatchA_r (a ^ 2 - M ^ 2) u = R) (hw : MatchA_w (a ^ 2 - M ^ 2) u = w) (hR0 : 0 < R) (hw0 : 0 < w)
    (hw2 : 1 / 2 ≤ R ^ 2 + (a ^ 2 - M ^ 2)) (h3 : w ^ 2 = R ^ 2 + a ^ 2 - M ^ 2) (hH : 0 < R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2)
    (h1 : u 1 = w * s) (h2 : u 2 = R * c) (hsc : c ^ 2 + s ^ 2 = 1) :
    jac (MatchA_h M a) (MatchA_K M a) u =
      kJ M a R w s c (Real.cos (u 0 + a * ang (R, a ^ 2 - M ^ 2))) (Real.sin (u 0 + a * ang (R, a ^ 2 - M ^ 2))) := by
  obtain ⟨p, q⟩ := MatchA_K_partials hσ hR hw hR0 hw0 hw2 h3 hH h1 h2 hsc
  exact MatchA_jac_of rfl (fun c => by fin_cases c <;> rfl) (p.of_eq rfl rfl rfl) q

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

theorem ks_smooth {M a : ℝ} (ha : |a| ≤ 1 / 100) {X : Space} (hX : 1 / 2 ≤ sq X) :
    ContDiffAt ℝ ∞ (kerrSchild M a) X := by
  have hd : 0 < X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - a ^ 2 := by unfold sq at hX; have := abs_le.mp ha; nlinarith
  have h1 : 0 < (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * X 2 ^ 2 := by positivity
  have s1 : ContDiffAt ℝ ∞ (fun x : Space =>
      Real.sqrt ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * x 2 ^ 2)) X :=
    ContDiffAt.sqrt (by fun_prop) h1.ne'
  have hr : ContDiffAt ℝ ∞ (kerrRadius a) X := by
    refine ContDiffAt.sqrt (ContDiffAt.div_const (ContDiffAt.add (by fun_prop) s1) 2) (ne_of_gt ?_)
    have := Real.sqrt_nonneg ((X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * X 2 ^ 2)
    linarith
  have r0 : 0 < kerrRadius a X := by
    refine Real.sqrt_pos.mpr ?_
    have := Real.sqrt_nonneg ((X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * X 2 ^ 2)
    linarith
  have c : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun x : Space => x i) X := fun i => by fun_prop
  have hk : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun x : Space => (![1, (kerrRadius a x * x 0 + a * x 1) / (kerrRadius a x ^ 2 + a ^ 2),
      (kerrRadius a x * x 1 - a * x 0) / (kerrRadius a x ^ 2 + a ^ 2), x 2 / kerrRadius a x] : Vector) i) X := by
    have hden : kerrRadius a X ^ 2 + a ^ 2 ≠ 0 := by positivity
    have hD : ContDiffAt ℝ ∞ (fun x : Space => kerrRadius a x ^ 2 + a ^ 2) X := (hr.pow 2).add contDiffAt_const
    intro i
    fin_cases i
    · exact contDiffAt_const
    · exact ((hr.mul (c 0)).add (contDiffAt_const.mul (c 1))).div hD hden
    · exact ((hr.mul (c 1)).sub (contDiffAt_const.mul (c 0))).div hD hden
    · exact (c 2).div hr r0.ne'
  have hh : ContDiffAt ℝ ∞ (fun x : Space => 2 * M * kerrRadius a x ^ 3 / (kerrRadius a x ^ 4 + a ^ 2 * x 2 ^ 2)) X :=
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

theorem MatchA_rho (d : Data) (q : Space) : MatchA_r (d.a ^ 2 - d.M ^ 2) (MatchA_Phi d q) = d.rho (pt q) := by
  show rhoF (d.a ^ 2 - d.M ^ 2) (d.P (pt q)) ((q 1 * d.Q (pt q)) ^ 2) = rhoF (d.a ^ 2 - d.M ^ 2) (d.P (pt q)) (q 1 ^ 2 * d.Q (pt q) ^ 2)
  rw [mul_pow]

theorem MatchA_ka (hs : d.Small δ ε) (hM : 0 < d.M) (hε : ε ≤ 1 / 100) : |d.a ^ 2 - d.M ^ 2| ≤ 1 / 10000 := by
  have h1 := abs_le.mp (hs.a_le.trans hε)
  have h2 := hs.M_le.trans hε
  rw [abs_le]; constructor <;> nlinarith

/-- `|f|²` on the collar. -/
theorem MatchA_ff (hδ1 : δ ≤ 1 / 2) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {p : Pt}
    (hp : 0 ≤ p.1) (h1 : |p.1 + p.2 ^ 2 - 1| ≤ δ) : 9 / 10 * (p.1 + p.2 ^ 2) - 1 / 100 ≤ d.P p ^ 2 + p.1 * d.Q p ^ 2 := by
  obtain ⟨a, b, -⟩ := hs.collar p hp h1
  have a' := abs_le.mp (a.trans hε)
  have b' := abs_le.mp (b.trans hε)
  have hQ : 49 / 50 ≤ d.Q p ^ 2 := by nlinarith
  have hP : p.2 ^ 2 * (9 / 10) - 1 / 100 ≤ d.P p ^ 2 := by
    obtain ⟨t, ht⟩ : ∃ t, d.P p = p.2 + t := ⟨d.P p - p.2, by ring⟩
    rw [ht] at a' ⊢
    have ht2 : t ^ 2 ≤ 1 / 10000 := by nlinarith
    nlinarith [sq_nonneg (p.2 + 10 * t)]
  nlinarith [mul_le_mul_of_nonneg_left hQ hp]

theorem MatchA_rho_gt (h : d.IsSol δ) (hδ1 : δ ≤ 1 / 2) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {p : Pt}
    (hp : 0 ≤ p.1) (h1 : |p.1 + p.2 ^ 2 - 1| ≤ δ) : 1 / 2 < d.rho p := by
  have hk := MatchA_ka hs h.M_pos hε
  have hf := MatchA_ff hδ1 hs hε hp h1
  have c' := abs_le.mp (h1.trans hδ1)
  have hX : 0 ≤ p.1 * d.Q p ^ 2 := by positivity
  have hl := rhoF_lower (κ := d.a ^ 2 - d.M ^ 2) (P := d.P p) hX (by linarith)
  have h0 := rhoF_nonneg (d.a ^ 2 - d.M ^ 2) (d.P p) (p.1 * d.Q p ^ 2)
  show 1 / 2 < rhoF (d.a ^ 2 - d.M ^ 2) (d.P p) (p.1 * d.Q p ^ 2)
  nlinarith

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
    d.Psi δ (cyl q) = MatchA_K d.M d.a (MatchA_Phi d q) ∧ d.hT δ (cyl q) = MatchA_h d.M d.a (MatchA_Phi d q) := by
  have hb : bump δ (cyl q) = 1 := MatchA_bump hδ (by rwa [MatchA_cyl_sq])
  constructor
  · have e : d.Psi δ (cyl q) = d.Psi0 (cyl q) := by simp only [Psi, hb, one_smul]; abel
    rw [e]
    have eΦ : q 0 + d.a * ang (d.rho (pt q), d.a ^ 2 - d.M ^ 2) = q 0 - (-d.a * ang (d.rho (pt q), d.a ^ 2 - d.M ^ 2)) := by ring
    ext i
    fin_cases i <;>
      simp only [Psi0, MatchA_K, MatchA_w, MatchA_rho, rot, ka, MatchA_cyl_pc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      simp only [cyl, MatchA_Phi, eΦ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.cos_sub, Real.sin_sub] <;> ring
  · simp only [hT, hb, one_mul, h0, MatchA_h, MatchA_rho, MatchA_cyl_pc, ka]

theorem MatchA_alg {M a R w s c F om m p b Y : ℝ} (hM : 0 < M) (hR : 0 < R) (hd : 0 < R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2)
    (h3 : w ^ 2 = R ^ 2 + a ^ 2 - M ^ 2) (h1 : c ^ 2 + s ^ 2 = 1)
    (hY : Y = w * s) (hF : F = -gK M a R s c 0 0) (ho : F * om = gK M a R s c 0 1)
    (hm : m = gK M a R s c 2 2 * (p ^ 2 + b ^ 2)) :
    (MatchA_Jf p b)ᵀ * gK M a R s c * MatchA_Jf p b =
      !![-F, F * om, 0, 0; F * om, Y ^ 2 / F - F * om ^ 2, 0, 0; 0, 0, m, 0; 0, 0, 0, m] := by
  have F0 : F ≠ 0 := by
    rw [hF]
    have : -gK M a R s c 0 0 = (R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2) / ((R + M) ^ 2 + a ^ 2 * c ^ 2) := by
      show -(-(R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2) / ((R + M) ^ 2 + a ^ 2 * c ^ 2)) = _
      ring
    rw [this]; positivity
  have e11 : gK M a R s c 1 1 = Y ^ 2 / F - F * om ^ 2 := by
    rw [gK_phiphi hM hR hd h3 h1, ← hF, ← ho, hY]; field_simp
  have e00 : gK M a R s c 0 0 = -F := by rw [hF, neg_neg]
  have e33 : gK M a R s c 3 3 = gK M a R s c 2 2 := rfl
  have key : gK M a R s c = !![-F, F * om, 0, 0; F * om, Y ^ 2 / F - F * om ^ 2, 0, 0; 0, 0, gK M a R s c 2 2, 0; 0, 0, 0, gK M a R s c 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact e00 | exact ho.symm | exact e11 | rfl
  rw [hm]
  generalize gK M a R s c 2 2 = g at key ⊢
  rw [key]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [MatchA_Jf] <;> ring

theorem MatchA_num {M a R c : ℝ} (hr : 1 / 2 < R) (hk : |a ^ 2 - M ^ 2| ≤ 1 / 10000) (hc1 : c ^ 2 ≤ 1) (hM : 0 < M) (hM1 : M ≤ 1 / 100) :
    0 < R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2 ∧ 0 < R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2 := by
  have hR4 : 1 / 4 < R ^ 2 := by nlinarith
  have hMs : M ^ 2 ≤ 1 / 10000 := by nlinarith
  have hc0 := sq_nonneg c
  constructor
  · have h : -(1 / 10000) * c ^ 2 ≤ (a ^ 2 - M ^ 2) * c ^ 2 := mul_le_mul_of_nonneg_right (abs_le.mp hk).1 hc0
    linarith
  · have h := mul_nonneg (sq_nonneg a) hc0
    linarith

/-- The coordinates `R, w, s, c` of a point near `S`. -/
theorem MatchA_coord (g : d.Good δ e κ) {q : Space} (h1 : |q 1 ^ 2 + q 2 ^ 2 - 1| < δ / 2) : ∃ R w s c : ℝ,
    d.rho (pt q) = R ∧ 0 < R ∧ 0 < w ∧ 1 / 2 ≤ R ^ 2 + (d.a ^ 2 - d.M ^ 2) ∧ w ^ 2 = R ^ 2 + (d.a ^ 2 - d.M ^ 2) ∧
    MatchA_w (d.a ^ 2 - d.M ^ 2) (MatchA_Phi d q) = w ∧ q 1 * d.Q (pt q) = w * s ∧ d.P (pt q) = R * c ∧ c ^ 2 + s ^ 2 = 1 ∧
    |d.a ^ 2 - d.M ^ 2| < MatchA_Phi d q 2 ^ 2 + MatchA_Phi d q 1 ^ 2 ∧
    0 < R ^ 2 + (d.a ^ 2 - d.M ^ 2) * c ^ 2 ∧ 0 < R ^ 2 - d.M ^ 2 + d.a ^ 2 * c ^ 2 := by
  have hM := g.sol.M_pos
  have hδ := g.hδ
  have h1' : |q 1 ^ 2 + q 2 ^ 2 - 1| < δ := by linarith
  have hr : 1 / 2 < d.rho (pt q) := MatchA_rho_gt g.sol g.hδ1 g.small le_rfl (sq_nonneg _) h1'.le
  have hk := MatchA_ka g.small hM le_rfl
  have hff : 9 / 10 * (q 1 ^ 2 + q 2 ^ 2) - 1 / 100 ≤ d.P (pt q) ^ 2 + q 1 ^ 2 * d.Q (pt q) ^ 2 :=
    MatchA_ff g.hδ1 g.small le_rfl (p := pt q) (sq_nonneg _) h1'.le
  have hq34 : 3 / 4 ≤ q 1 ^ 2 + q 2 ^ 2 := by have := (abs_lt.mp h1).1; linarith [g.hδ1]
  have hX : 0 ≤ q 1 ^ 2 * d.Q (pt q) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hσ : |d.a ^ 2 - d.M ^ 2| < d.P (pt q) ^ 2 + q 1 ^ 2 * d.Q (pt q) ^ 2 := by linarith
  have hrr : MatchA_r (d.a ^ 2 - d.M ^ 2) (MatchA_Phi d q) = d.rho (pt q) := MatchA_rho d q
  have hrF : rhoF (d.a ^ 2 - d.M ^ 2) (d.P (pt q)) (q 1 ^ 2 * d.Q (pt q) ^ 2) = d.rho (pt q) := by
    rw [← hrr, MatchA_r]
    show _ = rhoF (d.a ^ 2 - d.M ^ 2) (d.P (pt q)) ((q 1 * d.Q (pt q)) ^ 2)
    rw [mul_pow]
  have hlow := rhoF_lower hX hσ
  have hqu := rhoF_quartic hX hσ
  rw [hrF] at hlow hqu
  have hk2 := abs_le.mp hk
  have hMa := g.M_small
  generalize d.rho (pt q) = R at *
  have hR : 0 < R := by linarith
  have hw2 : 1 / 2 ≤ R ^ 2 + (d.a ^ 2 - d.M ^ 2) := by linarith
  obtain ⟨w, hwd⟩ : ∃ w, Real.sqrt (R ^ 2 + (d.a ^ 2 - d.M ^ 2)) = w := ⟨_, rfl⟩
  have hw : 0 < w := by rw [← hwd]; exact Real.sqrt_pos.mpr (by linarith)
  have h3' : w ^ 2 = R ^ 2 + (d.a ^ 2 - d.M ^ 2) := by rw [← hwd]; exact Real.sq_sqrt (by linarith)
  have hww : MatchA_w (d.a ^ 2 - d.M ^ 2) (MatchA_Phi d q) = w := by rw [MatchA_w, hrr]; exact hwd
  obtain ⟨s, hs⟩ : ∃ s, q 1 * d.Q (pt q) = w * s := ⟨q 1 * d.Q (pt q) / w, (mul_div_cancel₀ _ hw.ne').symm⟩
  obtain ⟨c, hc⟩ : ∃ c, d.P (pt q) = R * c := ⟨d.P (pt q) / R, (mul_div_cancel₀ _ hR.ne').symm⟩
  have yQ : q 1 ^ 2 * d.Q (pt q) ^ 2 = (w * s) ^ 2 := by rw [← hs]; ring
  have hsc : c ^ 2 + s ^ 2 = 1 := by
    rw [yQ, ← h3', hc] at hqu
    have : (w * R) ^ 2 * (c ^ 2 + s ^ 2 - 1) = 0 := by linear_combination hqu
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 (mul_ne_zero hw.ne' hR.ne'))
    linarith
  have hσ' : |d.a ^ 2 - d.M ^ 2| < MatchA_Phi d q 2 ^ 2 + MatchA_Phi d q 1 ^ 2 := by
    show _ < d.P (pt q) ^ 2 + (q 1 * d.Q (pt q)) ^ 2
    rw [mul_pow]; exact hσ
  have hc1 : c ^ 2 ≤ 1 := by linarith [sq_nonneg s]
  obtain ⟨hH, hdp⟩ := MatchA_num hr hk hc1 hM hMa
  exact ⟨R, w, s, c, rfl, hR, hw, hw2, h3', hww, hs, hc, hsc, hσ', hH, hdp⟩

/-- The exterior scalars in the coordinates `R, s, c`. -/
theorem MatchA_scal {M a R w s c P X f : ℝ} (hM : 0 < M) (hR : 0 < R) (hw : 0 < w) (h3 : w ^ 2 = R ^ 2 + (a ^ 2 - M ^ 2))
    (hsc : c ^ 2 + s ^ 2 = 1) (hP : P = R * c) (hX : X = (w * s) ^ 2) (hH : 0 < R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2)
    (hdp : 0 < R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2) :
    (R ^ 4 - M ^ 2 * R ^ 2 + a ^ 2 * P ^ 2) / (R ^ 2 * (R + M) ^ 2 + a ^ 2 * P ^ 2) =
      (R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2) / ((R + M) ^ 2 + a ^ 2 * c ^ 2) ∧
    -2 * a * M * (R + M) * X / ((R ^ 2 + (a ^ 2 - M ^ 2)) ^ 2 - a ^ 2 * X) =
      -2 * a * M * (R + M) * s ^ 2 / (R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2) ∧
    (R ^ 4 - M ^ 2 * R ^ 2 + a ^ 2 * P ^ 2) / (R ^ 4 + (a ^ 2 - M ^ 2) * P ^ 2) * f =
      (R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2) / (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) * f := by
  have hR0 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  have hw0 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw.ne'
  have n1 : R ^ 4 - M ^ 2 * R ^ 2 + a ^ 2 * P ^ 2 = R ^ 2 * (R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2) := by rw [hP]; ring
  have n2 : R ^ 2 * (R + M) ^ 2 + a ^ 2 * P ^ 2 = R ^ 2 * ((R + M) ^ 2 + a ^ 2 * c ^ 2) := by rw [hP]; ring
  have n3 : R ^ 4 + (a ^ 2 - M ^ 2) * P ^ 2 = R ^ 2 * (R ^ 2 + (a ^ 2 - M ^ 2) * c ^ 2) := by rw [hP]; ring
  have n4 : (R ^ 2 + (a ^ 2 - M ^ 2)) ^ 2 - a ^ 2 * X = w ^ 2 * (R ^ 2 - M ^ 2 + a ^ 2 * c ^ 2) := by
    rw [hX, ← h3]; linear_combination w ^ 2 * h3 - w ^ 2 * a ^ 2 * hsc
  have n5 : -2 * a * M * (R + M) * X = w ^ 2 * (-2 * a * M * (R + M) * s ^ 2) := by rw [hX]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [n1, n2, mul_div_mul_left _ _ hR0]
  · rw [n4, n5, mul_div_mul_left _ _ hw0]
  · rw [n1, n3, mul_div_mul_left _ _ hR0]

/-- The jacobian of the chart near `S` and the image point. -/
theorem MatchA_ext_jac (g : d.Good δ e κ) {q : Space} (h1 : |q 1 ^ 2 + q 2 ^ 2 - 1| < δ / 2) {R w s c : ℝ}
    (hRd : d.rho (pt q) = R) (hR : 0 < R) (hw : 0 < w) (hw2 : 1 / 2 ≤ R ^ 2 + (d.a ^ 2 - d.M ^ 2))
    (h3' : w ^ 2 = R ^ 2 + (d.a ^ 2 - d.M ^ 2)) (hww : MatchA_w (d.a ^ 2 - d.M ^ 2) (MatchA_Phi d q) = w)
    (hs : q 1 * d.Q (pt q) = w * s) (hc : d.P (pt q) = R * c) (hsc : c ^ 2 + s ^ 2 = 1)
    (hσ' : |d.a ^ 2 - d.M ^ 2| < MatchA_Phi d q 2 ^ 2 + MatchA_Phi d q 1 ^ 2) (hH : 0 < R ^ 2 + (d.a ^ 2 - d.M ^ 2) * c ^ 2) :
    ∃ C D : ℝ, C ^ 2 + D ^ 2 = 1 ∧ d.Psi δ (cyl q) = kX d.M d.a R s c C D ∧
      jac (fun q => d.hT δ (cyl q)) (fun q => d.Psi δ (cyl q)) q =
        kJ d.M d.a R w s c C D * MatchA_Jf (dz d.P (pt q)) (q 1 * dz d.Q (pt q)) := by
  have hδ := g.hδ
  have h1' : |q 1 ^ 2 + q 2 ^ 2 - 1| < δ := by linarith
  have h3 : w ^ 2 = R ^ 2 + d.a ^ 2 - d.M ^ 2 := by rw [h3']; ring
  have hrr : MatchA_r (d.a ^ 2 - d.M ^ 2) (MatchA_Phi d q) = R := (MatchA_rho d q).trans hRd
  have near : ∀ᶠ y : Space in nhds q, |y 1 ^ 2 + y 2 ^ 2 - 1| < δ / 2 :=
    (by fun_prop : Continuous fun y : Space => |y 1 ^ 2 + y 2 ^ 2 - 1|).continuousAt.eventually_lt continuousAt_const h1
  have hs' : MatchA_Phi d q 1 = w * s := hs
  have hc' : MatchA_Phi d q 2 = R * c := hc
  obtain ⟨p1, p2⟩ := MatchA_K_partials (M := d.M) (a := d.a) (u := MatchA_Phi d q) hσ' hrr hww hR hw hw2 h3 hH hs' hc' hsc
  have hΦ : DifferentiableAt ℝ (MatchA_Phi d) q := by
    refine differentiableAt_pi.mpr fun i => ?_
    have a := MatchA_H_pt (q := q) (g.sol.smQ.differentiable (by simp) (pt q))
    have b := MatchA_H_pt (q := q) (g.sol.smP.differentiable (by simp) (pt q))
    fin_cases i
    · exact HasFDerivAt.differentiableAt (MatchA_H.c0)
    · exact HasFDerivAt.differentiableAt (MatchA_H.c1.mul a)
    · exact HasFDerivAt.differentiableAt b
  refine ⟨Real.cos (MatchA_Phi d q 0 + d.a * ang (R, d.a ^ 2 - d.M ^ 2)), Real.sin (MatchA_Phi d q 0 + d.a * ang (R, d.a ^ 2 - d.M ^ 2)),
    Real.cos_sq_add_sin_sq _, ?_, ?_⟩
  · rw [(MatchA_chart hδ h1).1]; exact MatchA_K_eq hrr hww hR hw hs' hc'
  · rw [MatchA_jac_congr (near.mono fun y hy => (MatchA_chart hδ hy).2) (near.mono fun y hy => (MatchA_chart hδ hy).1),
      MatchA_jac_comp (HasFDerivAt.differentiableAt p1) (differentiableAt_pi.mpr fun i => HasFDerivAt.differentiableAt (p2 i)) hΦ,
      MatchA_Phi_jac g.sol h1', MatchA_kerr_jac hσ' hrr hww hR hw hw2 h3 hH hs' hc' hsc]

theorem MatchA_EG (f : Cyl.Fields) (F om m Y : Space → ℝ) (q : Space) :
    !![-F q, F q * om q, 0, 0; F q * om q, Y q ^ 2 / F q - F q * om q ^ 2, 0, 0; 0, 0, m q, 0; 0, 0, 0, m q] =
      (Cyl.E { f with om := om, Kt := 0, Kp := 0 } q)ᵀ * Cyl.G { f with F := F, Y := Y, m := m } q *
        Cyl.E { f with om := om, Kt := 0, Kp := 0 } q := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [Cyl.E, Cyl.G] <;> ring

/-- Kerr-Schild pulled back by the chart, near `S` and off the axis, is the reduced form with the exterior scalars. -/
theorem ext_pull (g : d.Good δ e κ) {q : Space} (hq : 0 < q 1) (h1 : |q 1 ^ 2 + q 2 ^ 2 - 1| < δ / 2) :
    (jac (fun q => d.hT δ (cyl q)) (fun q => d.Psi δ (cyl q)) q)ᵀ * kerrSchild d.M d.a (d.Psi δ (cyl q)) *
      jac (fun q => d.hT δ (cyl q)) (fun q => d.Psi δ (cyl q)) q =
    (Cyl.E { d.cf with om := fun q => q 1 ^ 2 * d.aK (pt q), Kt := 0, Kp := 0 } q)ᵀ *
      Cyl.G { d.cf with F := fun q => d.FK (pt q), Y := fun q => q 1 * d.Q (pt q), m := fun q => d.EK (pt q) / d.FK (pt q) } q *
      Cyl.E { d.cf with om := fun q => q 1 ^ 2 * d.aK (pt q), Kt := 0, Kp := 0 } q := by
  have hM := g.sol.M_pos
  obtain ⟨R, w, s, c, hRd, hR, hw, hw2, h3', hww, hs, hc, hsc, hσ', hH, hdp⟩ := MatchA_coord g h1
  obtain ⟨C, D, hCD, hX, hj⟩ := MatchA_ext_jac g h1 hRd hR hw hw2 h3' hww hs hc hsc hσ' hH
  have h3 : w ^ 2 = R ^ 2 + d.a ^ 2 - d.M ^ 2 := by rw [h3']; ring
  have yQ : q 1 ^ 2 * d.Q (pt q) ^ 2 = (w * s) ^ 2 := by rw [← hs]; ring
  have hS : 0 < (R + d.M) ^ 2 + d.a ^ 2 * c ^ 2 := by positivity
  obtain ⟨n1, n2, n3⟩ := MatchA_scal (f := dz d.P (pt q) ^ 2 + (q 1 * dz d.Q (pt q)) ^ 2) hM hR hw h3' hsc hc yQ hH hdp
  have eF : d.FK (pt q) = (R ^ 2 - d.M ^ 2 + d.a ^ 2 * c ^ 2) / ((R + d.M) ^ 2 + d.a ^ 2 * c ^ 2) := by
    rw [← n1, Data.FK, hRd]
  have eo : q 1 ^ 2 * d.aK (pt q) = -2 * d.a * d.M * (R + d.M) * s ^ 2 / (R ^ 2 - d.M ^ 2 + d.a ^ 2 * c ^ 2) := by
    rw [← n2, Data.aK, hRd, Data.ka]
    show q 1 ^ 2 * (_ / (_ - d.a ^ 2 * q 1 ^ 2 * d.Q (pt q) ^ 2)) = _
    rw [mul_assoc (d.a ^ 2)]; ring
  have eE : d.EK (pt q) = (R ^ 2 - d.M ^ 2 + d.a ^ 2 * c ^ 2) / (R ^ 2 + (d.a ^ 2 - d.M ^ 2) * c ^ 2) *
      (dz d.P (pt q) ^ 2 + (q 1 * dz d.Q (pt q)) ^ 2) := by
    rw [← n3, Data.EK, hRd, Data.ka, mul_pow (q 1)]; rfl
  clear n1 n2 n3 yQ hww hσ' hw2
  have e1 : ∀ A B K : Components, (A * B)ᵀ * K * (A * B) = Bᵀ * (Aᵀ * K * A) * B := fun A B K => by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hj, hX, e1, kerr_pull hM hR hw hH h3 hsc hCD]
  refine (MatchA_alg (F := d.FK (pt q)) (om := q 1 ^ 2 * d.aK (pt q)) (m := d.EK (pt q) / d.FK (pt q)) (Y := q 1 * d.Q (pt q))
    hM hR hdp h3 hsc hs ?_ ?_ ?_).trans (MatchA_EG d.cf (fun q => d.FK (pt q)) (fun q => q 1 ^ 2 * d.aK (pt q))
      (fun q => d.EK (pt q) / d.FK (pt q)) (fun q => q 1 * d.Q (pt q)) q)
  · rw [eF]
    show _ = -(-(R ^ 2 - d.M ^ 2 + d.a ^ 2 * c ^ 2) / ((R + d.M) ^ 2 + d.a ^ 2 * c ^ 2))
    rw [neg_div, neg_neg]
  · rw [eF, eo]
    show _ = -(2 * d.M * d.a * (R + d.M) * s ^ 2) / ((R + d.M) ^ 2 + d.a ^ 2 * c ^ 2)
    generalize R ^ 2 - d.M ^ 2 + d.a ^ 2 * c ^ 2 = G at *
    generalize (R + d.M) ^ 2 + d.a ^ 2 * c ^ 2 = S at *
    field_simp
  · rw [eF, eE]
    show _ = ((R + d.M) ^ 2 + d.a ^ 2 * c ^ 2) / (R ^ 2 + (d.a ^ 2 - d.M ^ 2) * c ^ 2) * _
    generalize R ^ 2 - d.M ^ 2 + d.a ^ 2 * c ^ 2 = G at *
    generalize (R + d.M) ^ 2 + d.a ^ 2 * c ^ 2 = S at *
    generalize R ^ 2 + (d.a ^ 2 - d.M ^ 2) * c ^ 2 = H at *
    field_simp

end Data

end

end KerrPerfectFluid
