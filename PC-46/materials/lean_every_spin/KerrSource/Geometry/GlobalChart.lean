import KerrSource.Geometry.SourceDefs
import KerrSource.Geometry.Rho

/-! The global chart. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Data

variable {d : Data} {δ ε : ℝ}

/-! ### The chart as `x + η 𝒦(Γ_d x)` -/

private theorem ChartL_gen {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → V} {O : Set E} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {K U : Set Space} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {γ0 : Space → E} (h0 : ContDiff ℝ ∞ γ0) (hz : ∀ x ∈ U, γ0 x ∈ O ∧ g (γ0 x) = 0)
    {κ : ℝ} (hκ : 0 < κ) : ∃ ε > 0, ∀ x ∈ K, ∀ γ : Space → E, DifferentiableAt ℝ γ x → ‖γ x - γ0 x‖ ≤ ε →
      ‖fderiv ℝ γ x - fderiv ℝ γ0 x‖ ≤ ε →
      γ x ∈ O ∧ ‖g (γ x)‖ < κ ∧ ‖fderiv ℝ (fun y => g (γ y)) x‖ < κ := by
  have hgd : ∀ w ∈ O, DifferentiableAt ℝ g w := fun w hw =>
    (hg.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
  have hD : ContinuousOn (fderiv ℝ g) O := hg.continuousOn_fderiv_of_isOpen hO (by simp)
  have m1 : Set.MapsTo (fun p : Space × (E × (Space →L[ℝ] E)) => p.2.1) {p | p.2.1 ∈ O} O := fun p hp => hp
  have c1 : Continuous (fun p : Space × (E × (Space →L[ℝ] E)) => p.2.1) := by fun_prop
  have c2 : Continuous (fun p : Space × (E × (Space →L[ℝ] E)) => p.2.2) := by fun_prop
  obtain ⟨ε, hε, H⟩ := compact_near (X := Space) (W := E × (Space →L[ℝ] E)) (V := V × (Space →L[ℝ] V)) hK
    (w0 := fun x => (γ0 x, fderiv ℝ γ0 x))
    (h0.continuous.prodMk (h0.continuous_fderiv (by simp))).continuousOn
    (O := {p | p.2.1 ∈ O}) (hO.preimage c1)
    (T := fun p => (g p.2.1, (fderiv ℝ g p.2.1).comp p.2.2))
    ((hg.continuousOn.comp c1.continuousOn m1).prodMk
      ((hD.comp c1.continuousOn m1).clm_comp c2.continuousOn))
    (fun x hx => by
      obtain ⟨a, b⟩ := hz x (hKU hx)
      refine ⟨a, Prod.ext b ?_⟩
      show (fderiv ℝ g (γ0 x)).comp (fderiv ℝ γ0 x) = 0
      rw [← fderiv_comp x (hgd _ a) (h0.differentiable (by simp) x)]
      have : g ∘ γ0 =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [hU.mem_nhds (hKU hx)] with y hy using (hz y hy).2
      rw [this.fderiv_eq]; simp) hκ
  refine ⟨ε, hε, fun x hx γ hγ h1 h2 => ?_⟩
  obtain ⟨a, b⟩ := H x hx (γ x, fderiv ℝ γ x) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_le h1 h2)
  refine ⟨a, (norm_fst_le _).trans_lt b, ?_⟩
  rw [show (fun y => g (γ y)) = g ∘ γ from rfl, fderiv_comp x (hgd _ a) hγ]
  exact (norm_snd_le _).trans_lt b

abbrev ChartL_E := Space × ℝ × ℝ × ℝ × ℝ

def ChartL_X (w : ChartL_E) : ℝ := (w.1 0 ^ 2 + w.1 1 ^ 2) * w.2.2.1 ^ 2
def ChartL_k (w : ChartL_E) : ℝ := w.2.2.2.2 ^ 2 - w.2.2.2.1 ^ 2
def ChartL_r (w : ChartL_E) : ℝ := rhoF (ChartL_k w) w.2.1 (ChartL_X w)

/-- `(Ψ₀ - x, h₀)` as a function of `(x, P, Q, M, a)`. -/
def ChartL_K (w : ChartL_E) : Space × ℝ :=
  let r := ChartL_r w
  let θ := -w.2.2.2.2 * ang (r, ChartL_k w)
  let A := w.1 0 * Real.cos θ + w.1 1 * Real.sin θ
  let B := w.1 1 * Real.cos θ - w.1 0 * Real.sin θ
  let v := Real.sqrt (r ^ 2 + ChartL_k w)
  (![w.2.2.1 / v * ((r + w.2.2.2.1) * A - w.2.2.2.2 * B) - w.1 0, w.2.2.1 / v * ((r + w.2.2.2.1) * B + w.2.2.2.2 * A) - w.1 1,
    (r + w.2.2.2.1) * w.2.1 / r - w.1 2],
    w.2.2.2.1 * Real.log (r ^ 2 + ChartL_k w) + 2 * w.2.2.2.1 ^ 2 * ang (r, ChartL_k w))

def ChartL_Γ (d : Data) (x : Space) : ChartL_E := (x, d.P (pc x), d.Q (pc x), d.M, d.a)

def ChartL_Γ0 (x : Space) : ChartL_E := (x, x 2, 1, 0, 0)

def ChartL_O : Set ChartL_E := {w | |ChartL_k w| < w.2.1 ^ 2 + ChartL_X w}

private theorem ChartL_isOpen_O : IsOpen ChartL_O := isOpen_lt (by unfold ChartL_k; fun_prop) (by unfold ChartL_X; fun_prop)

private theorem ChartL_X_nonneg (w : ChartL_E) : 0 ≤ ChartL_X w := by unfold ChartL_X; positivity

private theorem ChartL_K_smooth : ContDiffOn ℝ ∞ ChartL_K ChartL_O := by
  intro w hw
  refine ContDiffAt.contDiffWithinAt ?_
  have hk : ContDiffAt ℝ ∞ ChartL_k w := by unfold ChartL_k; fun_prop
  have hr : ContDiffAt ℝ ∞ ChartL_r w :=
    rhoF_contDiffAt hk (by fun_prop) (by unfold ChartL_X; fun_prop) (ChartL_X_nonneg w) hw
  have hr0 : ChartL_r w ≠ 0 := (rhoF_pos hw).ne'
  have hΔ : ChartL_r w ^ 2 + ChartL_k w ≠ 0 := (rhoF_add_pos hw).ne'
  have hv : ContDiffAt ℝ ∞ (fun w => Real.sqrt (ChartL_r w ^ 2 + ChartL_k w)) w := ((hr.pow 2).add hk).sqrt hΔ
  have hv0 : Real.sqrt (ChartL_r w ^ 2 + ChartL_k w) ≠ 0 := (Real.sqrt_pos.mpr (rhoF_add_pos hw)).ne'
  have hl : ContDiffAt ℝ ∞ (fun w => Real.log (ChartL_r w ^ 2 + ChartL_k w)) w := ((hr.pow 2).add hk).log hΔ
  have hg : ContDiffAt ℝ ∞ (fun w => ang (ChartL_r w, ChartL_k w)) w := ang_smooth.contDiffAt.comp w (hr.prodMk hk)
  have hc : ContDiffAt ℝ ∞ (fun w : ChartL_E => Real.cos (-w.2.2.2.2 * ang (ChartL_r w, ChartL_k w))) w :=
    Real.contDiff_cos.contDiffAt.comp w (ContDiffAt.mul (by fun_prop) hg)
  have hs : ContDiffAt ℝ ∞ (fun w : ChartL_E => Real.sin (-w.2.2.2.2 * ang (ChartL_r w, ChartL_k w))) w :=
    Real.contDiff_sin.contDiffAt.comp w (ContDiffAt.mul (by fun_prop) hg)
  unfold ChartL_K
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_) ?_
  · fin_cases i
    · show ContDiffAt ℝ ∞ (fun w : ChartL_E => _) w
      simp only [Matrix.cons_val_zero, Fin.zero_eta, Fin.isValue]
      fun_prop (disch := assumption)
    · show ContDiffAt ℝ ∞ (fun w : ChartL_E => _) w
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Fin.mk_one, Fin.isValue]
      fun_prop (disch := assumption)
    · show ContDiffAt ℝ ∞ (fun w : ChartL_E => _) w
      simp only [Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]
      fun_prop (disch := assumption)
  · show ContDiffAt ℝ ∞ (fun w : ChartL_E => w.2.2.2.1 * Real.log (ChartL_r w ^ 2 + ChartL_k w)
      + 2 * w.2.2.2.1 ^ 2 * ang (ChartL_r w, ChartL_k w)) w
    exact (ContDiffAt.mul (by fun_prop) hl).add (ContDiffAt.mul (by fun_prop) hg)

private theorem ChartL_K_zero {x : Space} (hx : 0 < sq x) : ChartL_Γ0 x ∈ ChartL_O ∧ ChartL_K (ChartL_Γ0 x) = 0 := by
  have ek : ChartL_k (ChartL_Γ0 x) = 0 := by simp only [ChartL_k, ChartL_Γ0]; ring
  have e : (ChartL_Γ0 x).2.1 ^ 2 + ChartL_X (ChartL_Γ0 x) = sq x := by simp only [ChartL_X, ChartL_Γ0, sq]; ring
  refine ⟨by rw [ChartL_O, Set.mem_ofPred_eq, e, ek, abs_zero]; exact hx, ?_⟩
  have er : ChartL_r (ChartL_Γ0 x) = Real.sqrt (sq x) := by
    rw [ChartL_r, ek, rhoF_zero (ChartL_X_nonneg _), e]
  have h0 : Real.sqrt (sq x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have ev : Real.sqrt (Real.sqrt (sq x) ^ 2 + 0) = Real.sqrt (sq x) := by
    rw [add_zero, Real.sqrt_sq (Real.sqrt_nonneg _)]
  simp only [ChartL_K, er, ek, ev]
  simp only [ChartL_Γ0]
  refine Prod.ext ?_ (by simp)
  funext i
  fin_cases i <;> simp <;> field_simp <;> simp

def ChartL_F (d : Data) (δ : ℝ) (x : Space) : Space × ℝ := bump δ x • ChartL_K (ChartL_Γ d x)

private theorem ChartL_Psi (x : Space) : d.Psi δ x = x + (ChartL_F d δ x).1 := by
  have : d.Psi0 x - x = (ChartL_K (ChartL_Γ d x)).1 := by
    funext i; fin_cases i <;> rfl
  rw [Psi, this]; rfl

private theorem ChartL_hT (x : Space) : d.hT δ x = (ChartL_F d δ x).2 := rfl

private theorem ChartL_Γ_smooth (h : d.IsSol δ) : ContDiff ℝ ∞ (ChartL_Γ d) := by
  have hp : ContDiff ℝ ∞ pc := by unfold pc; fun_prop
  exact contDiff_id.prodMk ((h.smP.comp hp).prodMk ((h.smQ.comp hp).prodMk (contDiff_const.prodMk contDiff_const)))

private theorem ChartL_bump_smooth : ContDiff ℝ ∞ (bump δ) := by
  unfold bump sq
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem ChartL_Γ_mem (hδ1 : δ ≤ 1 / 2) (h : d.IsSol δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {x : Space}
    (hx : |sq x - 1| ≤ δ) : ChartL_Γ d x ∈ ChartL_O := by
  have hy : 0 ≤ (pc x).1 := by simp only [pc]; positivity
  obtain ⟨h1, h2, -⟩ := hs.collar (pc x) hy hx
  have hk : |d.a ^ 2 - d.M ^ 2| ≤ 1 / 10000 := by
    have a0 := h.M_pos
    have a1 := abs_le.mp (hs.a_le.trans hε)
    have a2 := hs.M_le.trans hε
    rw [abs_le]
    constructor <;> nlinarith
  show |d.a ^ 2 - d.M ^ 2| < d.P (pc x) ^ 2 + (pc x).1 * d.Q (pc x) ^ 2
  refine hk.trans_lt ?_
  have h3 : 1 / 2 ≤ (pc x).1 + (pc x).2 ^ 2 := by
    have := (abs_le.mp hx).1
    have e : sq x = (pc x).1 + (pc x).2 ^ 2 := rfl
    linarith
  generalize d.P (pc x) = P at *
  generalize d.Q (pc x) = Q at *
  generalize (pc x).1 = y at *
  generalize (pc x).2 = z at *
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have q1 : 1 / 2 ≤ Q ^ 2 := by nlinarith
  have q2 : (z - P) ^ 2 ≤ 1 / 10000 := by nlinarith
  nlinarith [sq_nonneg (z - 2 * P), mul_le_mul_of_nonneg_left q1 hy]

private theorem ChartL_F_off (hδ : 0 < δ) {x : Space} (hx : ¬ |sq x - 1| < δ) : ChartL_F d δ =ᶠ[nhds x] fun _ => 0 := by
  have hc : Continuous (fun x : Space => 2 - (2 * (sq x - 1) / δ) ^ 2) := by unfold sq; fun_prop
  have h1 : 2 - (2 * (sq x - 1) / δ) ^ 2 < 0 := by
    have : 1 ≤ |(sq x - 1) / δ| := by
      rw [abs_div, abs_of_pos hδ, le_div_iff₀ hδ]; linarith [not_lt.mp hx]
    have h2 : 1 ≤ ((sq x - 1) / δ) ^ 2 := by rw [← sq_abs]; nlinarith
    rw [mul_div_assoc]; nlinarith
  filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h1] with y hy
  show Real.smoothTransition _ • _ = _
  rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hy), zero_smul]

private theorem ChartL_F_smooth (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (h : d.IsSol δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) :
    ContDiff ℝ ∞ (ChartL_F d δ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |sq x - 1| < δ
  · have := (ChartL_K_smooth.contDiffAt (ChartL_isOpen_O.mem_nhds (ChartL_Γ_mem hδ1 h hs hε hx.le))).comp x
      (ChartL_Γ_smooth h).contDiffAt
    exact ChartL_bump_smooth.contDiffAt.smul this
  · exact contDiffAt_const.congr_of_eventuallyEq (ChartL_F_off hδ hx)

theorem chart_smooth (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (h : d.IsSol δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) :
    ContDiff ℝ ∞ (d.Psi δ) ∧ ContDiff ℝ ∞ (d.hT δ) := by
  have hF := ChartL_F_smooth hδ hδ1 h hs hε
  refine ⟨?_, hF.snd⟩
  rw [show d.Psi δ = fun x => x + (ChartL_F d δ x).1 from funext ChartL_Psi]
  exact contDiff_id.add hF.fst

private theorem ChartL_pc_deriv (x v : Space) : DifferentiableAt ℝ pc x ∧
    fderiv ℝ pc x v = (2 * x 0 * v 0 + 2 * x 1 * v 1, v 2) := by
  have a : ∀ i : Fin 3, HasFDerivAt (fun x : Space => x i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) x :=
    fun i => hasFDerivAt_apply i x
  have h : HasFDerivAt pc _ x := (((a 0).pow 2).add ((a 1).pow 2)).prodMk (a 2)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  refine Prod.ext ?_ ?_ <;> simp

private theorem ChartL_pull {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (x v : Space) :
    fderiv ℝ (fun y => f (pc y)) x v = (2 * x 0 * v 0 + 2 * x 1 * v 1) * dy f (pc x) + v 2 * dz f (pc x) := by
  obtain ⟨h1, h2⟩ := ChartL_pc_deriv x v
  rw [show (fun y => f (pc y)) = f ∘ pc from rfl, fderiv_comp x (hf.differentiable (by simp) _) h1,
    ContinuousLinearMap.comp_apply, h2]
  have e : ((2 * x 0 * v 0 + 2 * x 1 * v 1, v 2) : Pt) = (2 * x 0 * v 0 + 2 * x 1 * v 1) • ((1, 0) : Pt) + v 2 • ((0, 1) : Pt) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul]; rfl

private theorem ChartL_coord (hδ1 : δ ≤ 1 / 2) {x : Space} (hx : |sq x - 1| ≤ δ) (i : Fin 3) : |x i| ≤ 2 := by
  have h := (abs_le.mp hx).2
  unfold sq at h
  refine abs_le_of_sq_le_sq (?_ : x i ^ 2 ≤ 2 ^ 2) (by norm_num)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private theorem ChartL_Γ_near (hδ1 : δ ≤ 1 / 2) (h : d.IsSol δ) (hs : d.Small δ ε) {x : Space}
    (hx : |sq x - 1| ≤ δ) : ‖ChartL_Γ d x - ChartL_Γ0 x‖ ≤ 9 * ε ∧
      ‖fderiv ℝ (ChartL_Γ d) x - fderiv ℝ ChartL_Γ0 x‖ ≤ 9 * ε := by
  have hy : 0 ≤ (pc x).1 := by simp only [pc]; positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs.collar (pc x) hy hx
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have hM : |d.M| ≤ ε := by rw [abs_of_pos h.M_pos]; exact hs.M_le
  constructor
  · refine (norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩⟩ : _ ≤ ε).trans (by linarith)
    · show ‖x - x‖ ≤ ε
      simpa using hε
    · exact h1
    · exact h2
    · show |d.M - 0| ≤ ε
      simpa using hM
    · show |d.a - 0| ≤ ε
      simpa using hs.a_le
  · have hp : ContDiff ℝ ∞ pc := by unfold pc; fun_prop
    have dP : DifferentiableAt ℝ (fun y => d.P (pc y)) x := (h.smP.comp hp).differentiable (by simp) x
    have dQ : DifferentiableAt ℝ (fun y => d.Q (pc y)) x := (h.smQ.comp hp).differentiable (by simp) x
    have g1 : HasFDerivAt (ChartL_Γ d) _ x :=
      (hasFDerivAt_id x).prodMk (dP.hasFDerivAt.prodMk (dQ.hasFDerivAt.prodMk ((hasFDerivAt_const d.M x).prodMk (hasFDerivAt_const d.a x))))
    have g2 : HasFDerivAt ChartL_Γ0 _ x :=
      (hasFDerivAt_id x).prodMk ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 x).prodMk
        ((hasFDerivAt_const (1:ℝ) x).prodMk ((hasFDerivAt_const (0:ℝ) x).prodMk (hasFDerivAt_const (0:ℝ) x))))
    rw [g1.fderiv, g2.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => ?_
    have hv : ∀ i, |v i| ≤ ‖v‖ := fun i => norm_le_pi_norm v i
    have x0 := ChartL_coord hδ1 hx 0
    have x1 := ChartL_coord hδ1 hx 1
    have key : ∀ A B : ℝ, |A| ≤ ε → |B| ≤ ε → |(2 * x 0 * v 0 + 2 * x 1 * v 1) * A + v 2 * B| ≤ 9 * ε * ‖v‖ := by
      intro A B hA hB
      have b1 : |2 * x 0 * v 0 + 2 * x 1 * v 1| ≤ 8 * ‖v‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
        have := mul_le_mul x0 (hv 0) (abs_nonneg _) (by norm_num)
        have := mul_le_mul x1 (hv 1) (abs_nonneg _) (by norm_num)
        linarith
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul b1 hA (abs_nonneg _) (by positivity)
      have := mul_le_mul (hv 2) hB (abs_nonneg _) (norm_nonneg v)
      linarith
    have hr : 0 ≤ 9 * ε * ‖v‖ := by positivity
    refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩⟩
    · show ‖v - v‖ ≤ _
      simpa using hr
    · show |fderiv ℝ (fun y => d.P (pc y)) x v - v 2| ≤ _
      rw [ChartL_pull h.smP]
      convert key _ _ h3 h4 using 2; ring
    · show |fderiv ℝ (fun y => d.Q (pc y)) x v - 0| ≤ _
      rw [ChartL_pull h.smQ, sub_zero]
      exact key _ _ h5 h6
    · show ‖(0:ℝ) - 0‖ ≤ _
      simpa using hr
    · show ‖(0:ℝ) - 0‖ ≤ _
      simpa using hr

private theorem ChartL_compact (hδ1 : δ ≤ 1 / 2) : IsCompact {x : Space | |sq x - 1| ≤ δ} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by unfold sq; fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := 2)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  exact ChartL_coord hδ1 hx

private theorem ChartL_F_near (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > 0, ε ≤ 1 / 100 ∧ ∀ d : Data, d.IsSol δ → d.Small δ ε → ∀ x,
      ‖ChartL_F d δ x‖ ≤ κ ∧ ‖fderiv ℝ (ChartL_F d δ) x‖ ≤ κ := by
  have hb := ChartL_bump_smooth (δ := δ)
  obtain ⟨B, hB⟩ := (ChartL_compact hδ1).exists_bound_of_continuousOn
    (hb.continuous_fderiv (by simp)).continuousOn
  set C := max B 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  have hU : IsOpen {x : Space | 0 < sq x} := isOpen_lt continuous_const (by unfold sq; fun_prop)
  have h0 : ContDiff ℝ ∞ ChartL_Γ0 := by unfold ChartL_Γ0; fun_prop
  obtain ⟨ε, hε, H⟩ := ChartL_gen ChartL_isOpen_O ChartL_K_smooth (ChartL_compact hδ1) hU
    (fun x hx => by
      have := (abs_le.mp (show |sq x - 1| ≤ δ from hx)).1
      show 0 < sq x
      linarith) h0 (fun x hx => ChartL_K_zero hx) (κ := κ / (1 + C)) (by positivity)
  refine ⟨min (ε / 9) (1 / 100), by positivity, min_le_right _ _, fun d hd hs x => ?_⟩
  by_cases hx : |sq x - 1| ≤ δ
  · have hΓ := ChartL_Γ_smooth hd
    have hle : 9 * min (ε / 9) (1 / 100) ≤ ε := by linarith [min_le_left (ε / 9) (1 / 100)]
    obtain ⟨n1, n2⟩ := ChartL_Γ_near hδ1 hd hs hx
    obtain ⟨m, k1, k2⟩ := H x hx (ChartL_Γ d) (hΓ.differentiable (by simp) x) (n1.trans hle) (n2.trans hle)
    have dK : DifferentiableAt ℝ (fun y => ChartL_K (ChartL_Γ d y)) x :=
      ((ChartL_K_smooth.contDiffAt (ChartL_isOpen_O.mem_nhds m)).comp x hΓ.contDiffAt).differentiableAt (by simp)
    have b0 : |bump δ x| ≤ 1 := by
      rw [bump, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
    have b1 : ‖fderiv ℝ (bump δ) x‖ ≤ C := (hB x hx).trans (le_max_left _ _)
    have e : κ / (1 + C) + C * (κ / (1 + C)) = κ := by field_simp
    have p : 0 ≤ κ / (1 + C) := by positivity
    have q1 : |bump δ x| * ‖ChartL_K (ChartL_Γ d x)‖ ≤ 1 * (κ / (1 + C)) :=
      mul_le_mul b0 k1.le (norm_nonneg _) zero_le_one
    constructor
    · rw [ChartL_F, norm_smul, Real.norm_eq_abs]
      linarith [mul_nonneg hC0 p]
    · rw [show ChartL_F d δ = bump δ • fun y => ChartL_K (ChartL_Γ d y) from rfl,
        fderiv_smul (hb.differentiable (by simp) x) dK]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
      have q2 := mul_le_mul b0 k2.le (norm_nonneg _) zero_le_one
      have q3 := mul_le_mul b1 k1.le (norm_nonneg _) hC0
      linarith
  · have := ChartL_F_off (d := d) hδ (fun h => hx h.le)
    rw [this.fderiv_eq, this.self_of_nhds]
    simp [hκ.le]

theorem chart_near (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > 0, ∀ d : Data, d.IsSol δ → d.Small δ ε → ∀ x,
      ‖fderiv ℝ (d.Psi δ) x - ContinuousLinearMap.id ℝ Space‖ ≤ κ ∧ ‖d.Psi δ x - x‖ ≤ κ ∧
      ∀ i j, |jac (d.hT δ) (d.Psi δ) x i j - (1 : Components) i j| ≤ κ := by
  obtain ⟨ε, hε, hε1, H⟩ := ChartL_F_near hδ hδ1 hκ
  refine ⟨ε, hε, fun d hd hs x => ?_⟩
  obtain ⟨h1, h2⟩ := H d hd hs x
  have hF := (ChartL_F_smooth hδ hδ1 hd hs hε1).differentiable (by simp) x
  have hP : HasFDerivAt (d.Psi δ) (ContinuousLinearMap.id ℝ Space +
      (ContinuousLinearMap.fst ℝ Space ℝ).comp (fderiv ℝ (ChartL_F d δ) x)) x := by
    rw [show d.Psi δ = fun x => x + (ChartL_F d δ x).1 from funext ChartL_Psi]
    exact (hasFDerivAt_id x).add (hasFDerivAt_fst.comp x hF.hasFDerivAt)
  have hh : HasFDerivAt (d.hT δ) ((ContinuousLinearMap.snd ℝ Space ℝ).comp (fderiv ℝ (ChartL_F d δ) x)) x := by
    rw [show d.hT δ = fun x => (ChartL_F d δ x).2 from funext ChartL_hT]
    exact hasFDerivAt_snd.comp x hF.hasFDerivAt
  have hv : ∀ v : Space, ‖fderiv ℝ (ChartL_F d δ) x v‖ ≤ κ * ‖v‖ := fun v =>
    (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  have hs1 : ∀ j : Fin 3, ‖(Pi.single j 1 : Space)‖ = 1 := fun j => by rw [Pi.norm_single]; simp
  refine ⟨?_, ?_, fun i j => ?_⟩
  · rw [hP.fderiv, add_sub_cancel_left]
    exact ContinuousLinearMap.opNorm_le_bound _ hκ.le fun v => (norm_fst_le _).trans (hv v)
  · rw [ChartL_Psi, add_sub_cancel_left]; exact (norm_fst_le _).trans h1
  · refine Fin.cases ?_ (fun c => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · show |(1:ℝ) - 1| ≤ κ
      simpa using hκ.le
    · show |fderiv ℝ (d.hT δ) x (Pi.single j 1) - (1 : Components) 0 j.succ| ≤ κ
      rw [Matrix.one_apply_ne (Fin.succ_ne_zero j).symm, sub_zero, hh.fderiv]
      have := (norm_snd_le _).trans (hv (Pi.single j 1))
      rw [hs1, mul_one] at this
      exact this
    · show |(0:ℝ) - (1 : Components) c.succ 0| ≤ κ
      rw [Matrix.one_apply_ne (Fin.succ_ne_zero c)]
      simpa using hκ.le
    · show |fderiv ℝ (fun y => d.Psi δ y c) x (Pi.single j 1) - (1 : Components) c.succ j.succ| ≤ κ
      have e : (1 : Components) c.succ j.succ = (Pi.single j 1 : Space) c := by
        simp [Matrix.one_apply, Pi.single_apply]
      rw [(hasFDerivAt_pi'.mp hP c).fderiv, e]
      have := (norm_le_pi_norm _ c).trans ((norm_fst_le _).trans (hv (Pi.single j 1)))
      rw [hs1, mul_one] at this
      convert this using 1
      show |((Pi.single j 1 : Space) c + (fderiv ℝ (ChartL_F d δ) x (Pi.single j 1)).1 c) - (Pi.single j 1 : Space) c| = _
      rw [add_sub_cancel_left]; rfl

private theorem ChartL_pc_rot (θ : ℝ) (x : Space) : pc (rotate θ x) = pc x := by
  refine Prod.ext ?_ rfl
  show (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 + (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The chart commutes with the rotations; no hypothesis on the data. -/
theorem ChartL_axial_val (θ : ℝ) (x : Space) :
    d.Psi δ (rotate θ x) = rotate θ (d.Psi δ x) ∧ d.hT δ (rotate θ x) = d.hT δ x := by
  have hp := ChartL_pc_rot θ x
  have hsq : sq (rotate θ x) = sq x := by
    have a := congrArg Prod.fst hp
    have b := congrArg Prod.snd hp
    simp only [pc] at a b
    unfold sq; rw [a, b]
  have hb : bump δ (rotate θ x) = bump δ x := by unfold bump; rw [hsq]
  have hr : d.rot (rotate θ x) = d.rot x := by unfold rot; rw [hp]
  constructor
  · have R0 : ∀ X, rotate θ X 0 = Real.cos θ * X 0 - Real.sin θ * X 1 := fun _ => rfl
    have R1 : ∀ X, rotate θ X 1 = Real.sin θ * X 0 + Real.cos θ * X 1 := fun _ => rfl
    have R2 : ∀ X, rotate θ X 2 = X 2 := fun _ => rfl
    have Pe : ∀ X i, d.Psi δ X i = X i + bump δ X * (d.Psi0 X i - X i) := fun _ _ => rfl
    funext i
    fin_cases i
    · show d.Psi δ (rotate θ x) 0 = rotate θ (d.Psi δ x) 0
      rw [R0]
      simp only [Pe, hb]
      simp only [Psi0, hr, hp, R0, R1, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · show d.Psi δ (rotate θ x) 1 = rotate θ (d.Psi δ x) 1
      rw [R1]
      simp only [Pe, hb]
      simp only [Psi0, hr, hp, R0, R1, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · show d.Psi δ (rotate θ x) 2 = rotate θ (d.Psi δ x) 2
      rw [R2]
      simp only [Pe, hb]
      simp only [Psi0, hp, R2, Matrix.cons_val]
  · unfold hT h0; rw [hb, hp]

theorem jac_axial (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (h : d.IsSol δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) (x : Space) :
    jac (d.hT δ) (d.Psi δ) x *ᵥ axialGenerator x = axialGenerator (d.Psi δ x) := by
  obtain ⟨sP, sh⟩ := chart_smooth hδ hδ1 h hs hε
  -- velocity of the rotation at `θ = 0`
  have rot0 : ∀ X : Space, rotate 0 X = X := fun X => by funext i; fin_cases i <;> simp [rotate]
  have vel : ∀ X : Space, HasDerivAt (fun θ => rotate θ X) (![-X 1, X 0, 0] : Space) 0 := by
    intro X
    have c := Real.hasDerivAt_cos 0
    have s := Real.hasDerivAt_sin 0
    rw [Real.sin_zero, neg_zero] at c
    rw [Real.cos_zero] at s
    refine hasDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · show HasDerivAt (fun θ => Real.cos θ * X 0 - Real.sin θ * X 1) (-X 1) 0
      convert (c.mul_const (X 0)).sub (s.mul_const (X 1)) using 1; ring
    · show HasDerivAt (fun θ => Real.sin θ * X 0 + Real.cos θ * X 1) (X 0) 0
      convert (s.mul_const (X 0)).add (c.mul_const (X 1)) using 1; ring
    · exact hasDerivAt_const 0 (X 2)
  have ch : ∀ f : Space → ℝ, DifferentiableAt ℝ f x →
      HasDerivAt (fun θ => f (rotate θ x)) (fderiv ℝ f x ![-x 1, x 0, 0]) 0 := by
    intro f hf
    have := hf.hasFDerivAt
    rw [← rot0 x] at this
    have h2 := this.comp_hasDerivAt 0 (vel x)
    rw [rot0] at h2
    exact h2
  have ex : ∀ f : Space → ℝ, fderiv ℝ f x ![-x 1, x 0, 0]
      = ∑ j : Fin 3, fderiv ℝ f x (Pi.single j 1) * axialGenerator x j.succ := by
    intro f
    have e : (![-x 1, x 0, 0] : Space) = (-x 1) • Pi.single 0 1 + x 0 • Pi.single 1 1 := by
      funext i; fin_cases i <;> simp
    rw [e, map_add, map_smul, map_smul, Fin.sum_univ_three]
    simp [axialGenerator]; ring
  have a0 : axialGenerator x 0 = 0 := rfl
  funext b
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, a0, mul_zero, zero_add]
  refine Fin.cases ?_ (fun c => ?_) b
  · refine (show _ = _ from (ex (d.hT δ)).symm).trans ?_
    have h1 := ch (d.hT δ) (sh.differentiable (by simp) x)
    simp only [(ChartL_axial_val _ x).2] at h1
    exact h1.unique (hasDerivAt_const 0 _)
  · refine (show _ = _ from (ex (fun y => d.Psi δ y c)).symm).trans ?_
    have h1 := ch (fun y => d.Psi δ y c) ((differentiableAt_pi.mp (sP.differentiable (by simp) x)) c)
    simp only [(ChartL_axial_val _ x).1] at h1
    rw [h1.unique (hasDerivAt_pi.mp (vel (d.Psi δ x)) c)]
    fin_cases c <;> rfl

end Data

end

end KerrPerfectFluid
