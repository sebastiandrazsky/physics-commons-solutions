import KerrSource.Geometry.MatchMaps

/-! First-order contact on `S`. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Data

open Asymptotics Filter Topology
variable {d : Data} {δ ε : ℝ} {e : Space ≃ₜ Space} {κ : ℝ}

/-! ### Functions with the same value and gradient at a point -/

def MatchB_Tan {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → ℝ) (x : E) : Prop :=
  ContinuousAt f x ∧ ContinuousAt g x ∧ (fun y => f y - g y) =o[𝓝 x] fun y => ‖y - x‖

namespace MatchB_Tan

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {f g f' g' : E → ℝ} {x : E}

theorem refl' (h : ContinuousAt f x) : MatchB_Tan f f x :=
  ⟨h, h, by simpa only [sub_self] using isLittleO_zero (fun y => ‖y - x‖) (𝓝 x)⟩

theorem val (h : MatchB_Tan f g x) : f x = g x := by
  have := (h.2.2.def one_pos).self_of_nhds
  simp only [sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

theorem add (h : MatchB_Tan f g x) (h' : MatchB_Tan f' g' x) : MatchB_Tan (fun y => f y + f' y) (fun y => g y + g' y) x :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, (h.2.2.add h'.2.2).congr_left fun y => by ring⟩

theorem mul (h : MatchB_Tan f g x) (h' : MatchB_Tan f' g' x) : MatchB_Tan (fun y => f y * f' y) (fun y => g y * g' y) x := by
  refine ⟨h.1.mul h'.1, h.2.1.mul h'.2.1, ?_⟩
  have a := h.2.2.mul_isBigO (h'.1.tendsto.isBigO_one ℝ)
  have b := h'.2.2.mul_isBigO (h.2.1.tendsto.isBigO_one ℝ)
  exact ((a.add b).congr_left fun y => by ring).congr_right fun y => by ring

theorem inv (h : MatchB_Tan f g x) (h0 : g x ≠ 0) : MatchB_Tan (fun y => (f y)⁻¹) (fun y => (g y)⁻¹) x := by
  have hf0 : f x ≠ 0 := by rw [h.val]; exact h0
  have c1 := h.1.inv₀ hf0
  have c2 := h.2.1.inv₀ h0
  refine ⟨c1, c2, ?_⟩
  have a := h.2.2.mul_isBigO (((c1.mul c2).neg).tendsto.isBigO_one ℝ)
  refine a.congr' ?_ (Eventually.of_forall fun y => by ring)
  filter_upwards [h.1.eventually_ne hf0, h.2.1.eventually_ne h0] with y h1 h2
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.inv_apply]
  field_simp
  ring

theorem div (h : MatchB_Tan f g x) (h' : MatchB_Tan f' g' x) (h0 : g' x ≠ 0) :
    MatchB_Tan (fun y => f y / f' y) (fun y => g y / g' y) x := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv h0)

theorem comp {φ : E' → E} {y : E'} (h : MatchB_Tan f g (φ y)) (hφ : DifferentiableAt ℝ φ y) :
    MatchB_Tan (fun z => f (φ z)) (fun z => g (φ z)) y :=
  ⟨ContinuousAt.comp (g := f) h.1 hφ.continuousAt, ContinuousAt.comp (g := g) h.2.1 hφ.continuousAt,
    (h.2.2.comp_tendsto hφ.continuousAt).trans_isBigO hφ.isBigO_sub.norm_norm⟩

theorem congr' (h : MatchB_Tan f g x) (h1 : f =ᶠ[𝓝 x] f') (h2 : g =ᶠ[𝓝 x] g') : MatchB_Tan f' g' x :=
  ⟨h.1.congr h1, h.2.1.congr h2, h.2.2.congr' (h1.sub h2) EventuallyEq.rfl⟩

theorem of_fderiv (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h0 : f x = g x)
    (h1 : fderiv ℝ (fun y => f y - g y) x = 0) : MatchB_Tan f g x := by
  refine ⟨hf.continuousAt, hg.continuousAt, ?_⟩
  have := (hf.fun_sub hg).hasFDerivAt
  rw [h1, hasFDerivAt_iff_isLittleO] at this
  exact (this.congr_left fun y => by simp [h0]).norm_right

end MatchB_Tan

/-- The same for matrices, entry by entry. -/
def MatchB_TanM (A B : Space → Components) (x : Space) : Prop :=
  ∀ i j, MatchB_Tan (fun q => A q i j) (fun q => B q i j) x

theorem MatchB_TanM.mul {A B A' B' : Space → Components} {x : Space} (h : MatchB_TanM A B x) (h' : MatchB_TanM A' B' x) :
    MatchB_TanM (fun q => A q * A' q) (fun q => B q * B' q) x := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four]
  exact ((((h i 0).mul (h' 0 j)).add ((h i 1).mul (h' 1 j))).add ((h i 2).mul (h' 2 j))).add ((h i 3).mul (h' 3 j))

theorem MatchB_TanM.tr {A B : Space → Components} {x : Space} (h : MatchB_TanM A B x) :
    MatchB_TanM (fun q => (A q)ᵀ) (fun q => (B q)ᵀ) x := fun i j => h j i

theorem MatchB_TanM.congr' {A B A' B' : Space → Components} {x : Space} (h : MatchB_TanM A B x) (h1 : A =ᶠ[𝓝 x] A')
    (h2 : B =ᶠ[𝓝 x] B') : MatchB_TanM A' B' x := fun i j =>
  (h i j).congr' (h1.mono fun y hy => by simp only [hy]) (h2.mono fun y hy => by simp only [hy])

/-- Pulled back tensors in contact, chart with a local inverse: the tensors are in contact. -/
theorem MatchB_push {A B : Space → Components} {h : Space → ℝ} {P σ : Space → Space} {X : Space}
    (hσ : DifferentiableAt ℝ σ X) (hP : ∀ᶠ Y in 𝓝 X, P (σ Y) = Y) (hJ : DM (jac h P) (σ X))
    (hdet : ∀ᶠ q in 𝓝 (σ X), (jac h P q).det ≠ 0)
    (hD : MatchB_TanM (fun q => (jac h P q)ᵀ * A (P q) * jac h P q) (fun q => (jac h P q)ᵀ * B (P q) * jac h P q) (σ X)) :
    MatchB_TanM A B X := by
  have hi : MatchB_TanM (fun q => (jac h P q)⁻¹) (fun q => (jac h P q)⁻¹) (σ X) := fun i j =>
    MatchB_Tan.refl' (DM_inv hJ hdet.self_of_nhds i j).continuousAt
  have key : ∀ C : Space → Components, (fun q => ((jac h P q)⁻¹)ᵀ * ((jac h P q)ᵀ * C (P q) * jac h P q) * (jac h P q)⁻¹)
      =ᶠ[𝓝 (σ X)] fun q => C (P q) := by
    intro C
    filter_upwards [hdet] with q hq
    have hu := isUnit_iff_ne_zero.mpr hq
    have e1 : ((jac h P q)⁻¹)ᵀ * (jac h P q)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one]
    calc _ = (((jac h P q)⁻¹)ᵀ * (jac h P q)ᵀ) * C (P q) * (jac h P q * (jac h P q)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [e1, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, Matrix.mul_one]
  have h2 := ((hi.tr.mul hD).mul hi).congr' (key A) (key B)
  intro i j
  exact ((h2 i j).comp hσ).congr' (hP.mono fun Y hY => by simp only [hY]) (hP.mono fun Y hY => by simp only [hY])

/-- Contact in the sense above is equality of value and derivative. -/
theorem MatchB_fderiv {A B : Space → Components} {X : Space} (h : MatchB_TanM A B X) (hA : DifferentiableAt ℝ A X) :
    A X = B X ∧ fderiv ℝ A X = fderiv ℝ B X := by
  refine ⟨Matrix.ext fun i j => (h i j).val, ?_⟩
  have h0 : HasFDerivAt (fun Y => A Y - B Y) (0 : Space →L[ℝ] Components) X := by
    refine hasFDerivAt_pi'' fun i => hasFDerivAt_pi'' fun j => ?_
    rw [hasFDerivAt_iff_isLittleO]
    refine IsLittleO.congr_left (h i j).2.2.of_norm_right fun Y => ?_
    have := (h i j).val
    show A Y i j - B Y i j = (A Y i j - B Y i j) - (A X i j - B X i j) - 0
    rw [this]; ring
  have h1 : HasFDerivAt (A - fun Y => A Y - B Y) (fderiv ℝ A X) X := (hA.hasFDerivAt.sub h0).congr_fderiv (sub_zero _)
  exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun Y => by simp)).fderiv.symm

/-! ### The chart `cyl` -/

/-- The jacobian of a composition is the product of the jacobians. -/
theorem MatchB_jac_comp {h : Space → ℝ} {Q P : Space → Space} {x : Space} (hh : DifferentiableAt ℝ h (P x))
    (hQ : DifferentiableAt ℝ Q (P x)) (hP : DifferentiableAt ℝ P x) :
    jac (fun q => h (P q)) (fun q => Q (P q)) x = jac h Q (P x) * jac (fun _ => 0) P x := by
  have h0 : ∀ i : Fin 4, jac (fun _ => 0) P x 0 i = if i = 0 then 1 else 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · show stationaryPartial j.succ (fun _ => (0:ℝ)) x = _
      rw [sp_eq]; simp
  ext b i
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun c => ?_) b
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.sum_univ_succ]
      show (1:ℝ) = 1 * 1 + ∑ k : Fin 3, stationaryPartial k.succ h (P x) * 0
      simp
    · show stationaryPartial j.succ (fun q => h (P q)) x = _
      rw [sp_comp (h := fun _ => 0) hh hP]
      refine Finset.sum_congr rfl fun k _ => Fin.cases ?_ (fun k => ?_) k
      · rw [h0]; simp [Fin.succ_ne_zero]
      · exact mul_comm _ _
  · show stationaryPartial i (fun q => Q (P q) c) x = _
    rw [sp_comp (h := fun _ => 0) (f := fun y => Q y c) (differentiableAt_pi.mp hQ c) hP]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem MatchB_cyl_smooth : ContDiff ℝ ∞ cyl := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun q : Space => q 1 * Real.cos (q 0); fun_prop
  · show ContDiff ℝ ∞ fun q : Space => q 1 * Real.sin (q 0); fun_prop
  · show ContDiff ℝ ∞ fun q : Space => q 2; fun_prop

theorem MatchB_det_cyl (q : Space) : (jac (fun _ => 0) cyl q).det = -q 1 := by
  have p : ∀ i : Fin 3, HasFDerivAt (fun q : Space => q i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) q :=
    fun i => hasFDerivAt_apply i q
  have a0 := ((p 1).mul (p 0).cos).fderiv
  have a1 := ((p 1).mul (p 0).sin).fderiv
  have a2 := (p 2).fderiv
  have e : jac (fun _ => 0) cyl q = !![1, 0, 0, 0; 0, -(q 1 * Real.sin (q 0)), Real.cos (q 0), 0;
      0, q 1 * Real.cos (q 0), Real.sin (q 0), 0; 0, 0, 0, 1] := by
    have c0 : ∀ v : Space, fderiv ℝ (fun y => cyl y 0) q v = -(q 1 * Real.sin (q 0)) * v 0 + Real.cos (q 0) * v 1 := by
      intro v
      refine (congrArg (fun L : Space →L[ℝ] ℝ => L v) a0).trans ?_
      simp; ring
    have c1 : ∀ v : Space, fderiv ℝ (fun y => cyl y 1) q v = q 1 * Real.cos (q 0) * v 0 + Real.sin (q 0) * v 1 := by
      intro v
      refine (congrArg (fun L : Space →L[ℝ] ℝ => L v) a1).trans ?_
      simp; ring
    have c2 : ∀ v : Space, fderiv ℝ (fun y => cyl y 2) q v = v 2 := by
      intro v
      refine (congrArg (fun L : Space →L[ℝ] ℝ => L v) a2).trans ?_
      simp
    ext b i
    refine Fin.cases ?_ (fun c => ?_) b
    · refine Fin.cases rfl (fun j => ?_) i
      show stationaryPartial j.succ (fun _ => (0:ℝ)) q = _
      rw [sp_eq]; fin_cases j <;> simp
    · show stationaryPartial i (fun y => cyl y c) q = _
      rw [sp_eq]
      fin_cases c
      · refine (c0 _).trans ?_
        fin_cases i <;> simp [Fin.cases, Fin.induction, Fin.induction.go]
      · refine (c1 _).trans ?_
        fin_cases i <;> simp [Fin.cases, Fin.induction, Fin.induction.go]
      · refine (c2 _).trans ?_
        fin_cases i <;> simp [Fin.cases, Fin.induction, Fin.induction.go]
  rw [e]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination (-q 1) * Real.sin_sq_add_cos_sq (q 0)

theorem MatchB_div {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0) :
    DifferentiableAt ℝ (fun y => f y / g y) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv h0)

/-- A local inverse of `cyl` near a point with angle `θ`. -/
def MatchB_inv (θ : ℝ) (x : Space) : Space :=
  ![θ + Real.arctan ((x 1 * Real.cos θ - x 0 * Real.sin θ) / (x 0 * Real.cos θ + x 1 * Real.sin θ)),
    Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2]

theorem MatchB_cyl_inv {θ : ℝ} {x : Space} (h : 0 < x 0 * Real.cos θ + x 1 * Real.sin θ) : cyl (MatchB_inv θ x) = x := by
  set C := x 0 * Real.cos θ + x 1 * Real.sin θ with hC
  set S := x 1 * Real.cos θ - x 0 * Real.sin θ with hS
  have cs := Real.sin_sq_add_cos_sq θ
  have hr : x 0 ^ 2 + x 1 ^ 2 = C ^ 2 + S ^ 2 := by
    rw [hC, hS]; linear_combination (-(x 0 ^ 2 + x 1 ^ 2)) * cs
  have hr0 : 0 < Real.sqrt (C ^ 2 + S ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hq : Real.sqrt (1 + (S / C) ^ 2) = Real.sqrt (C ^ 2 + S ^ 2) / C := by
    rw [show 1 + (S / C) ^ 2 = (C ^ 2 + S ^ 2) / C ^ 2 by field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq h.le]
  have hco : Real.cos (Real.arctan (S / C)) = C / Real.sqrt (C ^ 2 + S ^ 2) := by
    rw [Real.cos_arctan, hq, one_div_div]
  have hsi : Real.sin (Real.arctan (S / C)) = S / Real.sqrt (C ^ 2 + S ^ 2) := by
    rw [Real.sin_arctan, hq]; field_simp
  ext i
  fin_cases i
  · show Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * Real.cos (θ + Real.arctan (S / C)) = x 0
    rw [hr, Real.cos_add, hco, hsi]
    field_simp
    rw [hC, hS]; linear_combination (x 0) * cs
  · show Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * Real.sin (θ + Real.arctan (S / C)) = x 1
    rw [hr, Real.sin_add, hco, hsi]
    field_simp
    rw [hC, hS]; linear_combination (x 1) * cs
  · rfl

theorem MatchB_inv_diff {θ : ℝ} {x : Space} (h : 0 < x 0 * Real.cos θ + x 1 * Real.sin θ)
    (h1 : 0 < x 0 ^ 2 + x 1 ^ 2) : DifferentiableAt ℝ (MatchB_inv θ) x := by
  refine differentiableAt_pi.mpr fun i => ?_
  fin_cases i
  · show DifferentiableAt ℝ (fun x : Space => θ + Real.arctan ((x 1 * Real.cos θ - x 0 * Real.sin θ) /
      (x 0 * Real.cos θ + x 1 * Real.sin θ))) x
    have a : DifferentiableAt ℝ (fun x : Space => x 1 * Real.cos θ - x 0 * Real.sin θ) x := by fun_prop
    have b : DifferentiableAt ℝ (fun x : Space => x 0 * Real.cos θ + x 1 * Real.sin θ) x := by fun_prop
    have c := MatchB_div (f := fun x : Space => x 1 * Real.cos θ - x 0 * Real.sin θ)
      (g := fun x : Space => x 0 * Real.cos θ + x 1 * Real.sin θ) a b h.ne'
    exact c.arctan.const_add θ
  · show DifferentiableAt ℝ (fun x : Space => Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) x
    exact DifferentiableAt.sqrt (by fun_prop) h1.ne'
  · show DifferentiableAt ℝ (fun x : Space => x 2) x
    fun_prop

/-! ### Contact of the scalars on `S` -/

theorem MatchB_grad {N : Pt → ℝ} {p : Pt} (hN : DifferentiableAt ℝ N p)
    (h0 : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 = 1 → N p = 0) (h5 : rad N p = 0) (hp : 0 < p.1)
    (hS : p.1 + p.2 ^ 2 = 1) : fderiv ℝ N p = 0 := by
  have hγ : HasDerivAt (fun z : ℝ => ((1 - z ^ 2, z) : Pt)) (-(2 * p.2), 1) p.2 := by
    have := ((hasDerivAt_pow 2 p.2).const_sub 1).prodMk (hasDerivAt_id p.2)
    simpa using this
  have hpe : ((1 - p.2 ^ 2, p.2) : Pt) = p := Prod.ext (by simp; linarith) rfl
  have h1 : HasDerivAt (fun z : ℝ => N (1 - z ^ 2, z)) (fderiv ℝ N p (-(2 * p.2), 1)) p.2 := by
    refine HasFDerivAt.comp_hasDerivAt p.2 ?_ hγ
    rw [hpe]; exact hN.hasFDerivAt
  have h2 : (fun z : ℝ => N (1 - z ^ 2, z)) =ᶠ[nhds p.2] fun _ => 0 := by
    have : ∀ᶠ z in nhds p.2, 0 < 1 - z ^ 2 :=
      (by fun_prop : Continuous fun z : ℝ => 1 - z ^ 2).continuousAt.eventually_const_lt (by linarith)
    filter_upwards [this] with z hz using h0 (1 - z ^ 2, z) hz (by simp)
  have h3 : fderiv ℝ N p (-(2 * p.2), 1) = 0 := h1.unique ((hasDerivAt_const p.2 (0:ℝ)).congr_of_eventuallyEq h2)
  have dec : ∀ a b : ℝ, fderiv ℝ N p (a, b) = a * dy N p + b * dz N p := by
    intro a b
    have : ((a, b) : Pt) = a • ((1, 0) : Pt) + b • ((0, 1) : Pt) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul]; rfl
  rw [dec] at h3
  simp only [rad] at h5
  have h6 : dy N p = 0 := by
    have : 2 * (p.1 + p.2 ^ 2) * dy N p = 0 := by linear_combination h5 - p.2 * h3
    rw [hS] at this; linarith
  have h7 : dz N p = 0 := by rw [h6] at h3; linarith
  ext
  · simpa [dy] using h6
  · simpa [dz] using h7

/-- Equal values on `S` and equal radial derivatives give contact. -/
theorem MatchB_tanS {f g : Pt → ℝ} {p : Pt} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (h0 : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 = 1 → f p = g p) (hr : rad f p = rad g p) (hp : 0 < p.1)
    (hS : p.1 + p.2 ^ 2 = 1) : MatchB_Tan f g p := by
  refine MatchB_Tan.of_fderiv hf hg (h0 p hp hS) (MatchB_grad (hf.fun_sub hg) (fun p h1 h2 => ?_) ?_ hp hS)
  · simp only [h0 p h1 h2, sub_self]
  · simp only [rad, dy, dz] at hr ⊢
    rw [fderiv_fun_sub hf hg]
    simp only [_root_.sub_apply]
    linear_combination hr

theorem MatchB_rho (hδ : 0 < δ) (hs : d.Small δ (1 / 100)) {p : Pt} (hp : 0 < p.1) (hS : p.1 + p.2 ^ 2 = 1) :
    1 / 2 < d.P p ^ 2 + p.1 * d.Q p ^ 2 := by
  obtain ⟨h1, h2, -⟩ := hs.collar p hp.le (by rw [hS]; simpa using hδ.le)
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have hz : -1 ≤ p.2 ∧ p.2 ≤ 1 := by constructor <;> nlinarith
  have b1 : p.2 ^ 2 - 1 / 50 ≤ d.P p ^ 2 := by nlinarith [sq_nonneg (d.P p - p.2)]
  have b2 : 49 / 50 ≤ d.Q p ^ 2 := by nlinarith
  nlinarith

theorem MatchB_ext_diff (hδ : 0 < δ) (h : d.IsSol δ) (hs : d.Small δ (1 / 100)) (hM : d.M ≤ 1 / 100) {p : Pt} (hp : 0 < p.1)
    (hS : p.1 + p.2 ^ 2 = 1) : DifferentiableAt ℝ d.FK p ∧ DifferentiableAt ℝ d.aK p ∧ DifferentiableAt ℝ d.EK p := by
  have h1 := MatchB_rho hδ hs hp hS
  have hP := h.smP.differentiable (by simp) p
  have hQ := h.smQ.differentiable (by simp) p
  have hPz := (dz_smooth h.smP).differentiable (by simp) p
  have hQz := (dz_smooth h.smQ).differentiable (by simp) p
  have h0 := h.M_pos
  have hk : |d.a ^ 2 - d.M ^ 2| ≤ 1 / 10000 := MatchA_ka hs h0 le_rfl
  have hX : 0 ≤ p.1 * d.Q p ^ 2 := by positivity
  have hσ : |d.a ^ 2 - d.M ^ 2| < d.P p ^ 2 + p.1 * d.Q p ^ 2 := by linarith
  have hlow : d.P p ^ 2 + p.1 * d.Q p ^ 2 - |d.a ^ 2 - d.M ^ 2| ≤ d.rho p ^ 2 := rhoF_lower hX hσ
  have hqu : p.1 * d.Q p ^ 2 * d.rho p ^ 2 = (d.rho p ^ 2 + d.ka) * (d.rho p ^ 2 - d.P p ^ 2) := rhoF_quartic hX hσ
  have hH : 0 < d.rho p ^ 4 + d.ka * d.P p ^ 2 := rhoF_H_pos hX hσ
  have hr0 : 0 < d.rho p := rhoF_pos hσ
  have hr : DifferentiableAt ℝ d.rho p := by
    have : ContDiffAt ℝ 1 (fun p : Pt => rhoF (d.a ^ 2 - d.M ^ 2) (d.P p) (p.1 * d.Q p ^ 2)) p :=
      rhoF_contDiffAt contDiffAt_const (h.smP.of_le (by simp)).contDiffAt
        (contDiffAt_fst.mul ((h.smQ.of_le (by simp)).contDiffAt.pow 2)) hX hσ
    exact this.differentiableAt (by simp)
  have hr4 : 2 / 5 < d.rho p ^ 2 := by linarith
  have ha : d.a ^ 2 ≤ 1 / 10000 := by have := abs_le.mp hs.a_le; nlinarith
  have hM2 : d.M ^ 2 ≤ 1 / 10000 := by nlinarith
  have hk' : |d.ka| ≤ 1 / 10000 := hk
  have hk2 := abs_le.mp hk'
  have hw : 3 / 10 < d.rho p ^ 2 + d.ka := by linarith
  have hN : 0 < (d.rho p ^ 2 + d.ka) ^ 2 - d.a ^ 2 * p.1 * d.Q p ^ 2 := by
    have i1 : p.1 * d.Q p ^ 2 * d.rho p ^ 2 ≤ (d.rho p ^ 2 + d.ka) * d.rho p ^ 2 := by
      rw [hqu]; exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (d.P p)]) (by linarith)
    have i2 : p.1 * d.Q p ^ 2 ≤ d.rho p ^ 2 + d.ka := le_of_mul_le_mul_right i1 (by positivity)
    nlinarith [mul_le_mul ha i2 hX (by norm_num : (0:ℝ) ≤ 1 / 10000)]
  have hD : 0 < d.rho p ^ 2 * (d.rho p + d.M) ^ 2 + d.a ^ 2 * d.P p ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact MatchB_div (f := fun p : Pt => d.rho p ^ 4 - d.M ^ 2 * d.rho p ^ 2 + d.a ^ 2 * d.P p ^ 2)
      (g := fun p : Pt => d.rho p ^ 2 * (d.rho p + d.M) ^ 2 + d.a ^ 2 * d.P p ^ 2) (by fun_prop) (by fun_prop) hD.ne'
  · exact MatchB_div (f := fun p : Pt => -2 * d.a * d.M * (d.rho p + d.M) * d.Q p ^ 2)
      (g := fun p : Pt => (d.rho p ^ 2 + d.ka) ^ 2 - d.a ^ 2 * p.1 * d.Q p ^ 2) (by fun_prop) (by fun_prop) hN.ne'
  · have a : DifferentiableAt ℝ (fun p : Pt => (d.rho p ^ 4 - d.M ^ 2 * d.rho p ^ 2 + d.a ^ 2 * d.P p ^ 2) /
        (d.rho p ^ 4 + d.ka * d.P p ^ 2)) p := MatchB_div (by fun_prop) (by fun_prop) hH.ne'
    show DifferentiableAt ℝ (fun p : Pt => (d.rho p ^ 4 - d.M ^ 2 * d.rho p ^ 2 + d.a ^ 2 * d.P p ^ 2) /
        (d.rho p ^ 4 + d.ka * d.P p ^ 2) * (dz d.P p ^ 2 + p.1 * dz d.Q p ^ 2)) p
    fun_prop

/-- All scalars of the reduced metric are in contact with those of Kerr. -/
theorem MatchB_scalars (hδ : 0 < δ) (h : d.IsSol δ) (hs : d.Small δ (1 / 100)) (hM : d.M ≤ 1 / 100) {p : Pt} (hp : 0 < p.1)
    (hS : p.1 + p.2 ^ 2 = 1) : MatchB_Tan d.F d.FK p ∧ MatchB_Tan d.α d.aK p ∧ MatchB_Tan d.R d.Q p ∧
      MatchB_Tan d.m (fun p => d.EK p / d.FK p) p ∧ MatchB_Tan d.ct (fun _ => 0) p ∧ MatchB_Tan d.cp (fun _ => 0) p := by
  obtain ⟨sF, sm, sR, -, -, -, -, -, sft, sfp, sct, scp, -, -⟩ := smooth_all h
  obtain ⟨dF, da, dE⟩ := MatchB_ext_diff hδ h hs hM hp hS
  have df : ∀ {f : Pt → ℝ}, ContDiff ℝ ∞ f → DifferentiableAt ℝ f p := fun hf => hf.differentiable (by simp) p
  have tF : MatchB_Tan d.F d.FK p :=
    MatchB_tanS (df sF) dF (fun p h1 h2 => (h.bU p h1.le h2).1) (h.bU p hp.le hS).2 hp hS
  have sE : ContDiff ℝ ∞ fun p => Real.exp (2 * d.k p) := (contDiff_const.mul h.smk).exp
  have tE : MatchB_Tan (fun p => Real.exp (2 * d.k p)) d.EK p := by
    refine MatchB_tanS (df sE) dE (fun p h1 h2 => h.bk p h1.le h2) ?_ hp hS
    have hv := h.bk p hp.le hS
    have hE : 0 < d.EK p := by rw [← hv]; exact Real.exp_pos _
    have hn := (th_zero h hδ hs le_rfl).2 p hp hS
    simp only [nu] at hn
    have e1 : dy (fun p => Real.exp (2 * d.k p)) p = Real.exp (2 * d.k p) * (2 * dy d.k p) := by
      rw [dy_exp (contDiff_const.mul h.smk), dy_mul contDiff_const h.smk, dy_cst]; ring
    have e2 : dz (fun p => Real.exp (2 * d.k p)) p = Real.exp (2 * d.k p) * (2 * dz d.k p) := by
      rw [dz_exp (contDiff_const.mul h.smk), dz_mul contDiff_const h.smk, dz_cst]; ring
    have e3 : rad (fun p => Real.exp (2 * d.k p)) p = 2 * d.EK p * rad d.k p := by
      simp only [rad, e1, e2, hv]; ring
    rw [e3, sub_eq_zero.mp hn]; field_simp
  have hF0 : d.FK p ≠ 0 := by rw [← tF.val]; exact (Real.exp_pos _).ne'
  obtain ⟨f1, f2⟩ := fh_S h hp.le hS
  have tv : ∀ {f : Pt → ℝ}, ContDiff ℝ ∞ f → f p = 0 → MatchB_Tan (vert f) (fun _ => 0) p := by
    intro f hf h0
    obtain ⟨v1, v2⟩ := vert_S hf hS h0
    exact MatchB_Tan.of_fderiv (df (vert_smooth hf)) (differentiableAt_const _) v1 (by simpa only [sub_zero] using v2)
  refine ⟨tF, MatchB_tanS (df h.smα) da (fun p h1 h2 => (h.bα p h1.le h2).1) (h.bα p hp.le hS).2 hp hS,
    MatchB_tanS (df sR) (df h.smQ) (fun p h1 h2 => (h.bβ p h1.le h2).1) (h.bβ p hp.le hS).2 hp hS,
    (tE.div tF hF0).congr' (Eventually.of_forall fun p => ?_) EventuallyEq.rfl, tv sft f1, tv sfp f2⟩
  show Real.exp (2 * d.k p) / Real.exp (2 * d.U p) = Real.exp (2 * d.k p - 2 * d.U p)
  rw [Real.exp_sub]

/-- Contact of the reduced metrics. -/
theorem MatchB_reduced (hδ : 0 < δ) (h : d.IsSol δ) (hs : d.Small δ (1 / 100)) (hM : d.M ≤ 1 / 100) {q : Space} (hq : 0 < q 1)
    (hS : q 1 ^ 2 + q 2 ^ 2 = 1) :
    MatchB_TanM (Cyl.metric d.cf) (fun q => (Cyl.E { d.cf with om := fun q => q 1 ^ 2 * d.aK (pt q), Kt := 0, Kp := 0 } q)ᵀ *
      Cyl.G { d.cf with F := fun q => d.FK (pt q), Y := fun q => q 1 * d.Q (pt q), m := fun q => d.EK (pt q) / d.FK (pt q) } q *
      Cyl.E { d.cf with om := fun q => q 1 ^ 2 * d.aK (pt q), Kt := 0, Kp := 0 } q) q := by
  have hp : 0 < (pt q).1 := by show 0 < q 1 ^ 2; positivity
  obtain ⟨tF, ta, tR, tm, tt, tp⟩ := MatchB_scalars hδ h hs hM hp hS
  have hpt : DifferentiableAt ℝ pt q := by
    show DifferentiableAt ℝ (fun q : Space => ((q 1 ^ 2, q 2) : Pt)) q
    fun_prop
  have hF0 : d.FK (pt q) ≠ 0 := by rw [← tF.val]; exact (Real.exp_pos _).ne'
  have c1 : ContinuousAt (fun q : Space => q 1) q := (continuous_apply 1).continuousAt
  have k : ∀ c : ℝ, MatchB_Tan (fun _ : Space => c) (fun _ => c) q := fun c => MatchB_Tan.refl' continuousAt_const
  have uF := tF.comp hpt
  have ua := ta.comp hpt
  have uR := tR.comp hpt
  have um := tm.comp hpt
  have ut := tt.comp hpt
  have up := tp.comp hpt
  have uo : MatchB_Tan d.cf.om (fun q => q 1 ^ 2 * d.aK (pt q)) q := (MatchB_Tan.refl' (c1.pow 2)).mul ua
  have uY : MatchB_Tan d.cf.Y (fun q => q 1 * d.Q (pt q)) q := (MatchB_Tan.refl' c1).mul uR
  have hE : MatchB_TanM (Cyl.E d.cf) (Cyl.E { d.cf with om := fun q => q 1 ^ 2 * d.aK (pt q), Kt := 0, Kp := 0 }) q := by
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact k 1
      | exact k 0
      | exact (k (-1)).mul uo
      | exact (((k (-1)).mul up).mul uo).add ut
      | exact up
  have hG : MatchB_TanM (Cyl.G d.cf) (Cyl.G { d.cf with
      F := fun q => d.FK (pt q), Y := fun q => q 1 * d.Q (pt q), m := fun q => d.EK (pt q) / d.FK (pt q) }) q := by
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact k 0
      | exact (k (-1)).mul uF
      | exact um
      | exact ((uY.mul uY).div uF hF0).congr' (Eventually.of_forall fun q => by simp [Cyl.G, cf, pow_two])
          (Eventually.of_forall fun q => by simp [Cyl.G, pow_two])
  exact (hE.tr.mul hG).mul hE

theorem contact_off (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) {X : Space} (hX : sq (e.symm X) = 1) (h0 : 0 < (pc (e.symm X)).1) :
    d.gin δ e X = kerrSchild d.M d.a X ∧ fderiv ℝ (d.gin δ e) X = fderiv ℝ (kerrSchild d.M d.a) X := by
  obtain ⟨sP, sh⟩ := chart_smooth g.hδ g.hδ1 g.sol g.small le_rfl
  set x := e.symm X with hx
  have h0' : 0 < x 0 ^ 2 + x 1 ^ 2 := h0
  -- polar angle of the point
  obtain ⟨θ, t1, t2⟩ : ∃ θ : ℝ, x 0 = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * Real.cos θ ∧
      x 1 = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) * Real.sin θ := by
    refine ⟨Complex.arg ⟨x 0, x 1⟩, ?_⟩
    have n : ‖(⟨x 0, x 1⟩ : ℂ)‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
    rw [← n]
    exact ⟨(Complex.norm_mul_cos_arg ⟨x 0, x 1⟩).symm, (Complex.norm_mul_sin_arg ⟨x 0, x 1⟩).symm⟩
  set r := Real.sqrt (x 0 ^ 2 + x 1 ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr h0'
  have hC : x 0 * Real.cos θ + x 1 * Real.sin θ = r := by
    rw [t1, t2]; linear_combination r * Real.sin_sq_add_cos_sq θ
  have hC0 : 0 < x 0 * Real.cos θ + x 1 * Real.sin θ := by rw [hC]; exact hr0
  -- the local inverse of the chart
  set σ : Space → Space := fun Y => MatchB_inv θ (e.symm Y) with hσ
  have dσ : DifferentiableAt ℝ σ X :=
    DifferentiableAt.comp (g := MatchB_inv θ) X (MatchB_inv_diff hC0 h0') (g.hsm.differentiable (by simp) X)
  have cσ : cyl (σ X) = x := MatchB_cyl_inv hC0
  have q1 : 0 < σ X 1 := hr0
  have qS : σ X 1 ^ 2 + σ X 2 ^ 2 = 1 := by
    show r ^ 2 + x 2 ^ 2 = 1
    rw [hr, Real.sq_sqrt h0'.le]; exact hX
  have hP : ∀ᶠ Y in 𝓝 X, d.Psi δ (cyl (σ Y)) = Y := by
    have c : Continuous fun Y : Space => e.symm Y 0 * Real.cos θ + e.symm Y 1 * Real.sin θ :=
      (((continuous_apply 0).comp e.symm.continuous).mul continuous_const).add
        (((continuous_apply 1).comp e.symm.continuous).mul continuous_const)
    filter_upwards [c.continuousAt.eventually_const_lt hC0] with Y hY
    rw [hσ]
    simp only [MatchB_cyl_inv hY]
    rw [← g.he, Homeomorph.apply_symm_apply]
  -- the jacobian of the composed chart
  have sc := MatchB_cyl_smooth
  have jc : ∀ q, jac (fun q => d.hT δ (cyl q)) (fun q => d.Psi δ (cyl q)) q = d.J δ (cyl q) * jac (fun _ => 0) cyl q :=
    fun q => MatchB_jac_comp (sh.differentiable (by simp) _) (sP.differentiable (by simp) _) (sc.differentiable (by simp) _)
  have dJ : ∀ x, (d.J δ x).det ≠ 0 := fun x => det_J_ne fun i j => (g.Jnear x i j).trans hκ
  have c1 : Continuous fun q : Space => q 1 := continuous_apply 1
  have c2 : Continuous fun q : Space => q 2 := continuous_apply 2
  have ev1 : ∀ᶠ q in 𝓝 (σ X), 0 < q 1 := c1.continuousAt.eventually_const_lt q1
  have ev2 : ∀ᶠ q in 𝓝 (σ X), |q 1 ^ 2 + q 2 ^ 2 - 1| < δ / 2 := by
    refine Tendsto.eventually_lt_const ?_ (((c1.pow 2).add (c2.pow 2)).sub continuous_const).abs.continuousAt.tendsto
    show |σ X 1 ^ 2 + σ X 2 ^ 2 - 1| < δ / 2
    rw [qS, sub_self, abs_zero]; linarith [g.hδ]
  have ev3 : ∀ᶠ q in 𝓝 (σ X), q 2 ^ 2 < 1 := by
    refine Tendsto.eventually_lt_const ?_ (c2.pow 2).continuousAt.tendsto
    show σ X 2 ^ 2 < 1
    nlinarith
  refine MatchB_fderiv (MatchB_push (h := fun q => d.hT δ (cyl q)) (P := fun q => d.Psi δ (cyl q)) dσ hP ?_ ?_ ?_)
    ((gin_smooth g hκ).differentiable (by simp) X)
  · have a1 : ContDiffAt ℝ 3 (fun q => d.hT δ (cyl q)) (σ X) := by
      exact_mod_cast (contDiff_infty.mp (sh.comp sc) 3).contDiffAt
    have a2 : ContDiffAt ℝ 3 (fun q => d.Psi δ (cyl q)) (σ X) := by
      exact_mod_cast (contDiff_infty.mp (sP.comp sc) 3).contDiffAt
    exact fun a b => (jac_grad a1 a2 a b).differentiableAt (by norm_num)
  · filter_upwards [ev1] with q hq
    rw [jc, Matrix.det_mul, MatchB_det_cyl]
    exact mul_ne_zero (dJ _) (neg_ne_zero.mpr hq.ne')
  · refine (MatchB_reduced g.hδ g.sol g.small g.M_small q1 qS).congr' ?_ ?_
    · filter_upwards [ev1, ev3] with q hq h3
      have hu := isUnit_iff_ne_zero.mpr (dJ (cyl q))
      have es : e.symm (d.Psi δ (cyl q)) = cyl q := by rw [← g.he, Homeomorph.symm_apply_apply]
      have e1 : (d.J δ (cyl q))ᵀ * ((d.J δ (cyl q))⁻¹)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
      rw [← gpre_cyl g.sol g.hδ g.small le_rfl hq h3.le, jc, gin, es, Matrix.transpose_mul]
      symm
      calc _ = (jac (fun _ => 0) cyl q)ᵀ * (((d.J δ (cyl q))ᵀ * ((d.J δ (cyl q))⁻¹)ᵀ) * d.gpre (cyl q) *
              ((d.J δ (cyl q))⁻¹ * d.J δ (cyl q))) * jac (fun _ => 0) cyl q := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [e1, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_one]
    · filter_upwards [ev1, ev2] with q hq h2
      exact (ext_pull g hq h2).symm

/-- Equal value and derivative along a sequence pass to the limit. -/
theorem MatchB_lim {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : E → F} {X : E} {u : ℝ → E} {l : Filter ℝ} [l.NeBot] (hu : Tendsto u l (𝓝 X)) (hA : ContDiffAt ℝ 1 A X)
    (hB : ContDiffAt ℝ 1 B X) (h : ∀ᶠ t in l, A (u t) = B (u t) ∧ fderiv ℝ A (u t) = fderiv ℝ B (u t)) :
    A X = B X ∧ fderiv ℝ A X = fderiv ℝ B X :=
  ⟨tendsto_nhds_unique_of_eventuallyEq (hA.continuousAt.tendsto.comp hu) (hB.continuousAt.tendsto.comp hu)
      (h.mono fun _ h => h.1),
    tendsto_nhds_unique_of_eventuallyEq ((hA.fderiv_right (m := 0) (by norm_num)).continuousAt.tendsto.comp hu)
      ((hB.fderiv_right (m := 0) (by norm_num)).continuousAt.tendsto.comp hu) (h.mono fun _ h => h.2)⟩

theorem contact (g : d.Good δ e κ) (hκ : κ ≤ 1 / 100) {X : Space} (hX : sq (e.symm X) = 1) :
    d.gin δ e X = kerrSchild d.M d.a X ∧ fderiv ℝ (d.gin δ e) X = fderiv ℝ (kerrSchild d.M d.a) X := by
  by_cases h0 : 0 < (pc (e.symm X)).1
  · exact contact_off g hκ hX h0
  have hxS : (e.symm X) 0 ^ 2 + (e.symm X) 1 ^ 2 + (e.symm X) 2 ^ 2 = 1 := hX
  have h00 : ¬ 0 < (e.symm X) 0 ^ 2 + (e.symm X) 1 ^ 2 := h0
  have z0 : (e.symm X) 0 = 0 := by nlinarith [sq_nonneg ((e.symm X) 0), sq_nonneg ((e.symm X) 1)]
  have z1 : (e.symm X) 1 = 0 := by nlinarith [sq_nonneg ((e.symm X) 0), sq_nonneg ((e.symm X) 1)]
  have z2 : (e.symm X) 2 ^ 2 = 1 := by rw [z0, z1] at hxS; linarith
  -- a path on `S` that leaves the axis
  set γ : ℝ → Space := fun t => ![Real.sin t, 0, (e.symm X) 2 * Real.cos t] with hγ
  have cγ : Continuous γ := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Real.continuous_sin
    · exact continuous_const
    · exact continuous_const.mul Real.continuous_cos
  have γ0 : e (γ 0) = X := by
    have : γ 0 = e.symm X := by
      ext i
      fin_cases i
      · show Real.sin 0 = (e.symm X) 0; rw [z0, Real.sin_zero]
      · exact z1.symm
      · show (e.symm X) 2 * Real.cos 0 = (e.symm X) 2; rw [Real.cos_zero, mul_one]
    rw [this, Homeomorph.apply_symm_apply]
  have ht : Tendsto (fun t => e (γ t)) (𝓝[>] 0) (𝓝 X) := by
    have := (e.continuous.comp cγ).tendsto 0
    simp only [Function.comp_apply, γ0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hoff : ∀ᶠ t in 𝓝[>] (0:ℝ), d.gin δ e (e (γ t)) = kerrSchild d.M d.a (e (γ t)) ∧
      fderiv ℝ (d.gin δ e) (e (γ t)) = fderiv ℝ (kerrSchild d.M d.a) (e (γ t)) := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    refine contact_off g hκ ?_ ?_
    · rw [Homeomorph.symm_apply_apply]
      show Real.sin t ^ 2 + 0 ^ 2 + ((e.symm X) 2 * Real.cos t) ^ 2 = 1
      linear_combination Real.sin_sq_add_cos_sq t + Real.cos t ^ 2 * z2
    · rw [Homeomorph.symm_apply_apply]
      show 0 < Real.sin t ^ 2 + 0 ^ 2
      positivity
  have hn : 1 / 2 ≤ sq X := by
    have h1 := g.near (e.symm X)
    rw [Homeomorph.apply_symm_apply] at h1
    have h2 : |X 2 - (e.symm X) 2| ≤ 1 / 100 := (norm_le_pi_norm (X - e.symm X) 2).trans (h1.trans hκ)
    have h3 := abs_le.mp h2
    have h4 : 1 / 2 ≤ X 2 ^ 2 := by
      have h5 : -1 ≤ (e.symm X) 2 ∧ (e.symm X) 2 ≤ 1 := by constructor <;> nlinarith
      nlinarith [sq_nonneg (X 2 - (e.symm X) 2)]
    show 1 / 2 ≤ X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
    nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
  have sG := gin_smooth g hκ
  have sK := ks_smooth (M := d.M) g.small.a_le hn
  exact MatchB_lim ht (sG.contDiffAt.of_le (by exact_mod_cast le_top)) (sK.of_le (by exact_mod_cast le_top)) hoff

end Data

end

end KerrPerfectFluid
