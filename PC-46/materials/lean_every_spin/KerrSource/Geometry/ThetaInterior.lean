import KerrSource.Geometry.CylJets
import KerrSource.Geometry.ThetaSurface

/-! `Θ = 0`, regularity on the axis. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Data

variable {d : Data} {δ ε : ℝ}

theorem ThetaI_smR (h : d.IsSol δ) : ContDiff ℝ ∞ d.R := contDiff_const.add h.smβ
theorem ThetaI_smF (h : d.IsSol δ) : ContDiff ℝ ∞ d.F := (contDiff_const.mul h.smU).exp

theorem ThetaI_smAh (h : d.IsSol δ) : ContDiff ℝ ∞ d.Ah := by
  have hR := ThetaI_smR h
  have hF := ThetaI_smF h
  have R0 : ∀ p, d.R p ≠ 0 := fun p => (h.R_pos p).ne'
  have a := h.smα
  have a1 := dy_smooth h.smα
  have a2 := dz_smooth h.smα
  have u1 := dy_smooth h.smU
  have u2 := dz_smooth h.smU
  have k1 := dy_smooth h.smk
  have k2 := dz_smooth h.smk
  have c := h.smχ
  have c1 := dy_smooth h.smχ
  have c2 := dz_smooth h.smχ
  have r1 := dy_smooth hR
  have r2 := dz_smooth hR
  have r11 := dy_smooth r1
  have r22 := dz_smooth r2
  show ContDiff ℝ ∞ fun p => d.Ah p
  unfold Data.Ah
  generalize d.F = F at *
  generalize d.R = R at *
  fun_prop (disch := intro p; first | exact R0 p | exact mul_ne_zero two_ne_zero (R0 p))

theorem ThetaI_smBh (h : d.IsSol δ) : ContDiff ℝ ∞ d.Bh := by
  have hR := ThetaI_smR h
  have hF := ThetaI_smF h
  have R0 : ∀ p, d.R p ≠ 0 := fun p => (h.R_pos p).ne'
  have a := h.smα
  have a1 := dy_smooth h.smα
  have a2 := dz_smooth h.smα
  have u1 := dy_smooth h.smU
  have u2 := dz_smooth h.smU
  have k1 := dy_smooth h.smk
  have k2 := dz_smooth h.smk
  have c := h.smχ
  have c1 := dy_smooth h.smχ
  have c2 := dz_smooth h.smχ
  have r1 := dy_smooth hR
  have r2 := dz_smooth hR
  have r12 := dy_smooth r2
  show ContDiff ℝ ∞ fun p => d.Bh p
  unfold Data.Bh
  generalize d.F = F at *
  generalize d.R = R at *
  fun_prop (disch := exact R0)

theorem ThetaI_jets (h : d.IsSol δ) (p : Pt) :
    dy d.F p = d.F p * (2 * dy d.U p) ∧ dz d.F p = d.F p * (2 * dz d.U p) ∧
    dy d.m p = d.m p * (2 * dy d.k p - 2 * dy d.U p) ∧ dz d.m p = d.m p * (2 * dz d.k p - 2 * dz d.U p) ∧
    dy d.om p = d.α p + p.1 * dy d.α p ∧ dz d.om p = p.1 * dz d.α p ∧
    dy d.ψ p = d.χ p + p.1 * dy d.χ p ∧ dz d.ψ p = p.1 * dz d.χ p := by
  have eF : d.F = fun p => Real.exp (0 * d.k p + 2 * d.U p) := funext fun p => by simp [Data.F]
  have em : d.m = fun p => Real.exp (2 * d.k p + (-2) * d.U p) := funext fun p => by
    simp only [Data.m]; congr 1; ring
  have sm : ∀ a b : ℝ, ContDiff ℝ ∞ fun p => a * d.k p + b * d.U p := fun a b =>
    (contDiff_const.mul h.smk).add (contDiff_const.mul h.smU)
  obtain ⟨a1, a2, -⟩ := jet_exp (sm 0 2) p
  obtain ⟨b1, b2, -⟩ := jet_exp (sm 2 (-2)) p
  rw [(jet_lin h.smk h.smU _ _).1, ← eF] at a1
  rw [(jet_lin h.smk h.smU _ _).2, ← eF] at a2
  rw [(jet_lin h.smk h.smU _ _).1, ← em] at b1
  rw [(jet_lin h.smk h.smU _ _).2, ← em] at b2
  obtain ⟨o1, o2, -⟩ := jet_ymul h.smα p
  obtain ⟨c1, c2, -⟩ := jet_ymul h.smχ p
  exact ⟨a1.trans (by ring), a2.trans (by ring), b1.trans (by ring), b2.trans (by ring), o1, o2, c1, c2⟩

theorem th_cyl (h : d.IsSol δ) {q : Space} (hq : 0 < q 1) :
    Cyl.thA d.cf (d.cs q) (d.cw q) q = q 1 * d.Ah (pt q) ∧ Cyl.thB d.cf (d.cs q) (d.cw q) q = d.Bh (pt q) := by
  obtain ⟨a1, a2, b1, b2, o1, o2, c1, c2⟩ := ThetaI_jets h (pt q)
  have F0 : 0 < d.F (pt q) := Real.exp_pos _
  have m0 : 0 < d.m (pt q) := Real.exp_pos _
  have R0 := h.R_pos (pt q)
  have e : (pt q).1 = q 1 ^ 2 := rfl
  constructor
  · simp only [Cyl.thA, Data.Ah, cf, cs, cw, a1, a2, b1, b2, o1, o2, c1, c2, e]
    field_simp; ring1
  · simp only [Cyl.thB, Data.Bh, cf, cs, cw, a1, a2, b1, b2, o1, o2, c1, c2, e]
    field_simp; ring1

theorem ThetaI_gr_pt {g : Pt → ℝ} (hg : ContDiff ℝ ∞ g) (q : Space) :
    Gr (fun q => g (pt q)) (2 * q 1 * dy g (pt q)) (dz g (pt q)) q := by
  have h1 : HasFDerivAt (fun q : Space => q 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Space => q 2) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt
  have h3 := (h1.pow 2).prodMk h2
  have h4 : HasFDerivAt (fun q => g (pt q)) _ q :=
    ((hg.differentiable (by simp) (pt q)).hasFDerivAt).comp q h3
  have e : (((2 * q 1 : ℝ), (0:ℝ)) : Pt) = (2 * q 1) • ((1, 0) : Pt) := by ext <;> simp
  have e2 : fderiv ℝ g (pt q) (2 * q 1, 0) = 2 * q 1 * dy g (pt q) := by rw [e, map_smul]; rfl
  refine ⟨h4.differentiableAt, ?_, ?_, ?_⟩
  · show fderiv ℝ (fun q => g (pt q)) q (Pi.single 0 1) = 0
    rw [h4.fderiv]; simp; exact map_zero (fderiv ℝ g (pt q))
  · show fderiv ℝ (fun q => g (pt q)) q (Pi.single 1 1) = _
    rw [h4.fderiv]; simpa using e2
  · show fderiv ℝ (fun q => g (pt q)) q (Pi.single 2 1) = _
    rw [h4.fderiv]; simp [dz]

theorem ThetaI_gr_v (q : Space) : Gr (fun q => q 1) 1 0 q := by
  have h1 : HasFDerivAt (fun q : Space => q 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt
  refine ⟨h1.differentiableAt, ?_, ?_, ?_⟩
  · show fderiv ℝ (fun q : Space => q 1) q (Pi.single 0 1) = 0
    rw [h1.fderiv]; simp
  · show fderiv ℝ (fun q : Space => q 1) q (Pi.single 1 1) = _
    rw [h1.fderiv]; simp
  · show fderiv ℝ (fun q : Space => q 1) q (Pi.single 2 1) = _
    rw [h1.fderiv]; simp

set_option maxHeartbeats 4000000 in
theorem ThetaI_thA_gr {f : Cyl.Fields} {s : Space → Cyl.Second} {w : Space → Cyl.Matter} {x : Space}
    {Y222 Y223 Y233 Y333 : ℝ} (o : Cyl.Ok f x) (o2 : Cyl.Ok2 f (s x) x)
    (y22 : Gr (fun q => (s q).Y22) Y222 Y223 x) (y33 : Gr (fun q => (s q).Y33) Y233 Y333 x)
    (p2 : Gr (fun q => (w q).ps2) (w x).ps22 (w x).ps23 x) (p3 : Gr (fun q => (w q).ps3) (w x).ps23 (w x).ps33 x) :
    Gr (fun q => Cyl.thA f (s q) (w q) q) (Cyl.thA2 f (s x) (w x) x Y222 Y233) (Cyl.thA3 f (s x) (w x) x Y223 Y333) x := by
  obtain ⟨gF, gom, gY, gm, -, -, F0, Y0, m0, -, -⟩ := o
  obtain ⟨gF2, gF3, gom2, gom3, gY2, gY3, gm2, gm3, -, -, -, -⟩ := o2
  have F1 := F0.ne'
  have Y1 := Y0.ne'
  have m1 := m0.ne'
  unfold Cyl.thA
  refine Gr.of_eq (by repeat' grad_step
                      all_goals simp [F1, Y1, m1]) ?_ ?_
  · simp only [Cyl.thA2]; push_cast; field_simp; ring1
  · simp only [Cyl.thA3]; push_cast; field_simp; ring1

set_option maxHeartbeats 4000000 in
theorem ThetaI_thB_gr {f : Cyl.Fields} {s : Space → Cyl.Second} {w : Space → Cyl.Matter} {x : Space}
    {Y223 Y233 : ℝ} (o : Cyl.Ok f x) (o2 : Cyl.Ok2 f (s x) x)
    (y23 : Gr (fun q => (s q).Y23) Y223 Y233 x)
    (p2 : Gr (fun q => (w q).ps2) (w x).ps22 (w x).ps23 x) (p3 : Gr (fun q => (w q).ps3) (w x).ps23 (w x).ps33 x) :
    Gr (fun q => Cyl.thB f (s q) (w q) q) (Cyl.thB2 f (s x) (w x) x Y223) (Cyl.thB3 f (s x) (w x) x Y233) x := by
  obtain ⟨gF, gom, gY, gm, -, -, F0, Y0, m0, -, -⟩ := o
  obtain ⟨gF2, gF3, gom2, gom3, gY2, gY3, gm2, gm3, -, -, -, -⟩ := o2
  have F1 := F0.ne'
  have Y1 := Y0.ne'
  have m1 := m0.ne'
  unfold Cyl.thB
  refine Gr.of_eq (by repeat' grad_step
                      all_goals simp [F1, Y1, m1]) ?_ ?_
  · simp only [Cyl.thB2]; push_cast; field_simp; ring1
  · simp only [Cyl.thB3]; push_cast; field_simp; ring1

theorem ThetaI_cr_pos (h : d.IsSol δ) {p : Pt} (hp : 0 < p.1) (h1 : p.1 + p.2 ^ 2 < 1) :
    dz d.Ah p + 2 * dy d.Bh p = 0 ∧ d.Ah p + 2 * p.1 * dy d.Ah p - dz d.Bh p = 0 := by
  obtain ⟨q, hq, hpq⟩ : ∃ q : Space, 0 < q 1 ∧ pt q = p :=
    ⟨![0, Real.sqrt p.1, p.2], Real.sqrt_pos.mpr hp, Prod.ext (Real.sq_sqrt hp.le) rfl⟩
  subst hpq
  have h1' : q 1 ^ 2 + q 2 ^ 2 < 1 := h1
  obtain ⟨eU, eO, eY, eK, eP⟩ := cyl_eqs h hq h1'
  obtain ⟨eY2, eY3⟩ := cyl_eqY' h hq h1'
  have o := cyl_ok h hq
  have o2 := cyl_ok2 h hq
  have sR := ThetaI_smR h
  have v := ThetaI_gr_v q
  have r1 := ThetaI_gr_pt (dy_smooth sR) q
  have r2 := ThetaI_gr_pt (dz_smooth sR) q
  have r11 := ThetaI_gr_pt (dy_smooth (dy_smooth sR)) q
  have r12 := ThetaI_gr_pt (dy_smooth (dz_smooth sR)) q
  have r22 := ThetaI_gr_pt (dz_smooth (dz_smooth sR)) q
  have sψ : ContDiff ℝ ∞ d.ψ := contDiff_fst.mul h.smχ
  have s1 := ThetaI_gr_pt (dy_smooth sψ) q
  have s2 := ThetaI_gr_pt (dz_smooth sψ) q
  have y22 : Gr (fun q => (d.cs q).Y22) _ _ q :=
    v.mul (((Gr.const 6).mul r1).add (((Gr.const 4).mul (v.pow 2)).mul r11))
  have y23 : Gr (fun q => (d.cs q).Y23) _ _ q := r2.add (((Gr.const 2).mul (v.pow 2)).mul r12)
  have y33 : Gr (fun q => (d.cs q).Y33) _ _ q := v.mul r22
  have c1 : dz (dy d.R) = dy (dz d.R) := (funext fun p => dy_dz sR p).symm
  have c2 : dz (dy (dy d.R)) (pt q) = dy (dy (dz d.R)) (pt q) := by rw [← dy_dz (dy_smooth sR), c1]
  have c3 : dz (dy (dz d.R)) (pt q) = dy (dz (dz d.R)) (pt q) := (dy_dz (dz_smooth sR) _).symm
  have y22' : Gr (fun q => (d.cs q).Y22) (sp 2 (fun q => (d.cs q).Y22) q) (sp 3 (fun q => (d.cs q).Y22) q) q :=
    ⟨y22.diff, y22.s0, rfl, rfl⟩
  have y33' : Gr (fun q => (d.cs q).Y33) (sp 2 (fun q => (d.cs q).Y33) q) (sp 3 (fun q => (d.cs q).Y33) q) q :=
    ⟨y33.diff, y33.s0, rfl, rfl⟩
  have y23' : Gr (fun q => (d.cs q).Y23) (sp 3 (fun q => (d.cs q).Y22) q) (sp 2 (fun q => (d.cs q).Y33) q) q := by
    refine y23.of_eq ?_ ?_
    · rw [y22.s2, congrFun c1 (pt q), c2]; push_cast; ring
    · rw [y33.s1, c3]; push_cast; ring
  have p2 : Gr (fun q => (d.cw q).ps2) (d.cw q).ps22 (d.cw q).ps23 q := by
    refine (((Gr.const 2).mul v).mul s1).of_eq ?_ ?_
    · simp only [cw]; ring
    · simp only [cw]; rw [dy_dz sψ]; ring
  have p3 : Gr (fun q => (d.cw q).ps3) (d.cw q).ps23 (d.cw q).ps33 q := s2
  have gA := ThetaI_thA_gr o o2 y22' y33' p2 p3
  have gB := ThetaI_thB_gr o o2 y23' p2 p3
  have b1 := Cyl.bianchi1 o.F0 o.Y0 o.m0 eU eO eY eK eY3
  have b2 := Cyl.bianchi2 o.F0 o.Y0 o.m0 eU eO eY eK eY2
  rw [eP, mul_zero] at b1 b2
  have hn : ∀ᶠ q' : Space in nhds q, 0 < q' 1 := (continuous_apply (1 : Fin 3)).continuousAt.eventually_const_lt hq
  have gA' := (v.mul (ThetaI_gr_pt (ThetaI_smAh h) q)).congr (hn.mono fun q' h' => (th_cyl h h').1)
  have gB' := (ThetaI_gr_pt (ThetaI_smBh h) q).congr (hn.mono fun q' h' => (th_cyl h h').2)
  rw [← gA.s2, ← gB.s1, gA'.s2, gB'.s1] at b1
  rw [← gA.s1, ← gB.s2, gA'.s1, gB'.s2] at b2
  have e : (pt q).1 = q 1 ^ 2 := rfl
  constructor
  · refine mul_left_cancel₀ hq.ne' ?_
    linear_combination b1
  · rw [e]; linear_combination b2

theorem th_cr (h : d.IsSol δ) {p : Pt} (hp : 0 ≤ p.1) (h1 : p.1 + p.2 ^ 2 < 1) :
    dz d.Ah p + 2 * dy d.Bh p = 0 ∧ d.Ah p + 2 * p.1 * dy d.Ah p - dz d.Bh p = 0 := by
  have key : ∀ f : Pt → ℝ, Continuous f → (∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 → f p = 0) → f p = 0 := by
    intro f hf h0
    have t1 : Filter.Tendsto (fun t : ℝ => f (p.1 + t, p.2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f p)) := by
      have : Continuous fun t : ℝ => f (p.1 + t, p.2) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using this
    refine tendsto_nhds_unique (t1.congr' ?_) tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 - (p.1 + p.2 ^ 2) by linarith)] with t ht
    exact h0 _ (by have := ht.1; show 0 < p.1 + t; linarith) (by have := ht.2; show p.1 + t + p.2 ^ 2 < 1; linarith)
  have hA := ThetaI_smAh h
  have hB := ThetaI_smBh h
  have a0 := hA.continuous
  have a1 := (dy_smooth hA).continuous
  have a2 := (dz_smooth hA).continuous
  have b1 := (dy_smooth hB).continuous
  have b2 := (dz_smooth hB).continuous
  exact ⟨key (fun p => dz d.Ah p + 2 * dy d.Bh p) (by fun_prop) fun p a b => (ThetaI_cr_pos h a b).1,
    key (fun p => d.Ah p + 2 * p.1 * dy d.Ah p - dz d.Bh p) (by fun_prop) fun p a b => (ThetaI_cr_pos h a b).2⟩

theorem ThetaI_line {g : Pt → ℝ} (hg : ContDiff ℝ ∞ g) (ζ : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun ζ : ℂ => g (ζ.im ^ 2, ζ.re)) L ζ ∧ L 1 = dz g (ζ.im ^ 2, ζ.re) ∧
      L Complex.I = 2 * ζ.im * dy g (ζ.im ^ 2, ζ.re) := by
  have h1 : HasFDerivAt (fun ζ : ℂ => ζ.re) Complex.reCLM ζ := Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun ζ : ℂ => ζ.im) Complex.imCLM ζ := Complex.imCLM.hasFDerivAt
  have h3 := (h2.pow 2).prodMk h1
  have h4 := ((hg.differentiable (by simp) (ζ.im ^ 2, ζ.re)).hasFDerivAt).comp ζ h3
  refine ⟨_, h4, ?_, ?_⟩
  · simp [dz]
  · have e : (((2 * ζ.im : ℝ), (0:ℝ)) : Pt) = (2 * ζ.im) • ((1, 0) : Pt) := by ext <;> simp
    have e2 : fderiv ℝ g (ζ.im ^ 2, ζ.re) (2 * ζ.im, 0) = 2 * ζ.im * dy g (ζ.im ^ 2, ζ.re) := by
      rw [e, map_smul]; rfl
    simpa using e2

theorem ThetaI_qf_eq (ζ : ℂ) : d.qf ζ =
    ((ζ.re * d.Bh (ζ.im ^ 2, ζ.re) - ζ.im ^ 2 * d.Ah (ζ.im ^ 2, ζ.re) : ℝ) : ℂ)
      + ((ζ.im * (ζ.re * d.Ah (ζ.im ^ 2, ζ.re) + d.Bh (ζ.im ^ 2, ζ.re)) : ℝ) : ℂ) * Complex.I :=
  Complex.mk_eq_add_mul_I _ _

theorem ThetaI_qf_cont (h : d.IsSol δ) : Continuous d.qf := by
  have hA := (ThetaI_smAh h).continuous
  have hB := (ThetaI_smBh h).continuous
  rw [funext ThetaI_qf_eq]
  fun_prop

theorem qf_holo (h : d.IsSol δ) : DiffContOnCl ℂ d.qf (Metric.ball 0 1) := by
  refine ⟨fun ζ hζ => DifferentiableAt.differentiableWithinAt ?_, (ThetaI_qf_cont h).continuousOn⟩
  obtain ⟨LA, hA, A1, AI⟩ := ThetaI_line (ThetaI_smAh h) ζ
  obtain ⟨LB, hB, B1, BI⟩ := ThetaI_line (ThetaI_smBh h) ζ
  have hin : ζ.im ^ 2 + ζ.re ^ 2 < 1 := by
    have h0 : ‖ζ‖ < 1 := by simpa using hζ
    have h2 : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
    rw [Complex.sq_norm, Complex.normSq_apply] at h2; nlinarith
  obtain ⟨c1, c2⟩ := th_cr h (p := (ζ.im ^ 2, ζ.re)) (sq_nonneg _) hin
  have h1 : HasFDerivAt (fun ζ : ℂ => ζ.re) Complex.reCLM ζ := Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun ζ : ℂ => ζ.im) Complex.imCLM ζ := Complex.imCLM.hasFDerivAt
  have hu := (h1.mul hB).sub ((h2.pow 2).mul hA)
  have hw := h2.mul ((h1.mul hA).add hB)
  have hq := (Complex.ofRealCLM.hasFDerivAt.comp ζ hu).add
    ((Complex.ofRealCLM.hasFDerivAt.comp ζ hw).mul_const Complex.I)
  have hq' : HasFDerivAt d.qf _ ζ := hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ζ => ThetaI_qf_eq ζ)
  rw [differentiableAt_complex_iff_differentiableAt_real]
  refine ⟨hq'.differentiableAt, ?_⟩
  rw [hq'.fderiv]
  simp only [] at c1 c2
  have p1 : ((ζ.im : ℂ) ^ 2).re = ζ.im ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have p2 : ((ζ.im : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
  apply Complex.ext
  · simp [A1, AI, B1, BI, p1, p2]
    linear_combination ζ.im * ζ.re * c1 - ζ.im * c2
  · simp [A1, AI, B1, BI, p1, p2]
    linear_combination ζ.im ^ 2 * c1 + ζ.re * c2

/-- `R` and its gradient on the surface. -/
theorem ThetaI_R_S (h : d.IsSol δ) (hδ : 0 < δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {p : Pt} (hp : 0 < p.1)
    (h1 : p.1 + p.2 ^ 2 = 1) : |dz d.R p| ≤ 1 / 100 ∧ 97 / 100 ≤ d.R p + 2 * p.1 * dy d.R p := by
  have hd : ∀ p, DifferentiableAt ℝ d.R p := (ThetaI_smR h).differentiable (by simp)
  have hq : ∀ p, DifferentiableAt ℝ d.Q p := h.smQ.differentiable (by simp)
  have sy : ∀ p, dy (fun p => d.R p - d.Q p) p = dy d.R p - dy d.Q p := fun p => by
    simp only [dy]; rw [fderiv_fun_sub (hd p) (hq p)]; rfl
  have sz : ∀ p, dz (fun p => d.R p - d.Q p) p = dz d.R p - dz d.Q p := fun p => by
    simp only [dz]; rw [fderiv_fun_sub (hd p) (hq p)]; rfl
  obtain ⟨g1, g2⟩ := grad_of_rad (N := fun p => d.R p - d.Q p) (fun p _ _ => (hd p).sub (hq p))
    (fun p a b => by
      obtain ⟨e1, e2⟩ := h.bβ p a b
      refine ⟨by simp [e1], ?_⟩
      simp only [rad] at e2 ⊢
      rw [sy, sz]; linear_combination e2) hp h1
  rw [sy] at g1; rw [sz] at g2
  obtain ⟨-, c2, -, -, c5, c6⟩ := hs.collar p hp.le (by rw [h1]; simpa using hδ.le)
  have e1 := (h.bβ p hp.le h1).1
  rw [abs_le] at *
  have hp1 : p.1 ≤ 1 := by nlinarith [sq_nonneg p.2]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have : -(1 / 100) ≤ p.1 * dy d.R p := by nlinarith
  linarith

theorem th_zero (h : d.IsSol δ) (hδ : 0 < δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) :
    (∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 → d.Ah p = 0 ∧ d.Bh p = 0) ∧
    (∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 = 1 → d.nu p = 0) := by
  have hq0 : d.qf 0 = 0 := by simp [Data.qf]; rfl
  have hb : ∀ ζ : ℂ, ‖ζ‖ = 1 → |(d.qf ζ).im| ≤ 1 / 2 * |(d.qf ζ).re| := by
    intro ζ hζ
    have hn : ζ.im ^ 2 + ζ.re ^ 2 = 1 := by
      have h2 : ‖ζ‖ ^ 2 = 1 := by rw [hζ]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at h2; linarith
    by_cases h0 : ζ.im = 0
    · simp [Data.qf, h0]; positivity
    have hp : 0 < ((ζ.im ^ 2, ζ.re) : Pt).1 := by positivity
    obtain ⟨j1, j2⟩ := th_jump h hδ hs hε hp hn
    obtain ⟨r1, r2⟩ := ThetaI_R_S h hδ hs hε hp hn
    have e1 : (d.qf ζ).re = 2 * d.nu (ζ.im ^ 2, ζ.re) *
        (d.R (ζ.im ^ 2, ζ.re) + 2 * ζ.im ^ 2 * dy d.R (ζ.im ^ 2, ζ.re)) := j1
    have e2 : (d.qf ζ).im = ζ.im * (2 * d.nu (ζ.im ^ 2, ζ.re) * dz d.R (ζ.im ^ 2, ζ.re)) := by
      rw [← j2]; rfl
    have hi : |ζ.im| ≤ 1 := by rw [← hζ]; exact Complex.abs_im_le_norm ζ
    rw [e1, e2, abs_mul, abs_mul, abs_mul (2 * _)]
    have r3 := r2.trans (le_abs_self _)
    have n0 := abs_nonneg (2 * d.nu (ζ.im ^ 2, ζ.re))
    have z0 := abs_nonneg (dz d.R (ζ.im ^ 2, ζ.re))
    calc |ζ.im| * (|2 * d.nu (ζ.im ^ 2, ζ.re)| * |dz d.R (ζ.im ^ 2, ζ.re)|)
        ≤ 1 * (|2 * d.nu (ζ.im ^ 2, ζ.re)| * (1 / 100)) := by gcongr
      _ ≤ 1 / 2 * (|2 * d.nu (ζ.im ^ 2, ζ.re)| * (97 / 100)) := by nlinarith
      _ ≤ _ := by gcongr
  have hz := disc_zero (qf_holo h) hq0 (by norm_num : (1:ℝ) / 2 < 1) (by norm_num) hb
  have hpos : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 ≤ 1 → d.Ah p = 0 ∧ d.Bh p = 0 := by
    intro p hp h1
    have hsq := Real.sq_sqrt hp.le
    have hs0 := Real.sqrt_pos.mpr hp
    have hn : ‖(⟨p.2, Real.sqrt p.1⟩ : ℂ)‖ ≤ 1 := by
      rw [← abs_of_nonneg (norm_nonneg _), ← sq_le_one_iff_abs_le_one, Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    have e := hz _ hn
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [Data.qf, hsq, Prod.mk.eta, Complex.zero_re, Complex.zero_im] at e1 e2
    have e3 : p.2 * d.Ah p + d.Bh p = 0 := (mul_eq_zero.mp e2).resolve_left hs0.ne'
    have e4 : (p.1 + p.2 ^ 2) * d.Ah p = 0 := by linear_combination p.2 * e3 - e1
    have e5 : d.Ah p = 0 := (mul_eq_zero.mp e4).resolve_left (by positivity)
    exact ⟨e5, by rw [e5] at e3; linarith⟩
  refine ⟨fun p hp h1 => ?_, fun p hp h1 => ?_⟩
  · rcases hp.lt_or_eq with hp | hp
    · exact hpos p hp h1
    · obtain ⟨y, z⟩ := p
      simp only at hp h1
      subst hp
      have key : ∀ f : Pt → ℝ, Continuous f → (∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 ≤ 1 → f p = 0) → f (0, z) = 0 := by
        intro f hf h0
        have t1 : Filter.Tendsto (fun t : ℝ => f (t, (1 - t) * z)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f (0, z))) := by
          have : Continuous fun t : ℝ => f (t, (1 - t) * z) := by fun_prop
          have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
          simpa using this
        refine tendsto_nhds_unique (t1.congr' ?_) tendsto_const_nhds
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        refine h0 _ ht.1 ?_
        have a1 : (1 - t) ^ 2 * z ^ 2 ≤ (1 - t) ^ 2 * 1 := by gcongr; linarith
        have a2 : (1 - t) ^ 2 ≤ 1 - t := by nlinarith [ht.1, ht.2]
        show t + ((1 - t) * z) ^ 2 ≤ 1
        nlinarith
      exact ⟨key _ (ThetaI_smAh h).continuous fun p a b => (hpos p a b).1,
        key _ (ThetaI_smBh h).continuous fun p a b => (hpos p a b).2⟩
  · obtain ⟨a, b⟩ := hpos p hp h1.le
    have j := (th_jump h hδ hs hε hp h1).1
    have r := (ThetaI_R_S h hδ hs hε hp h1).2
    rw [a, b, mul_zero, mul_zero, sub_zero] at j
    have := (mul_eq_zero.mp j.symm).resolve_right (by linarith)
    linarith

theorem axis_reg (h : d.IsSol δ) (hδ : 0 < δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {z : ℝ} (hz : z ^ 2 ≤ 1) :
    d.R (0, z) ^ 2 = Real.exp (2 * d.k (0, z)) := by
  have line : ∀ {f : Pt → ℝ}, ContDiff ℝ ∞ f → ∀ s : ℝ, HasDerivAt (fun s => f (0, s)) (dz f (0, s)) s := by
    intro f hf s
    have h1 : HasDerivAt (fun s : ℝ => (((0:ℝ), s) : Pt)) (0, 1) s := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact HasFDerivAt.comp_hasDerivAt s ((hf.differentiable (by simp) _).hasFDerivAt) h1
  have hR := line (ThetaI_smR h)
  have hk := line h.smk
  have hg : ∀ s, HasDerivAt (fun s => d.R (0, s) ^ 2 * Real.exp (-(2 * d.k (0, s))))
      (2 * d.R (0, s) * Real.exp (-(2 * d.k (0, s))) * (dz d.R (0, s) - d.R (0, s) * dz d.k (0, s))) s := fun s => by
    refine (((hR s).pow 2).mul (((hk s).const_mul 2).neg.exp)).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply]; push_cast; ring
  have hz1 : z ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp ((sq_le_one_iff_abs_le_one z).mp hz)
  have hc := constant_of_has_deriv_right_zero (f := fun s => d.R (0, s) ^ 2 * Real.exp (-(2 * d.k (0, s))))
    (a := -1) (b := 1) (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s hs' => by
      have hB := ((th_zero h hδ hs hε).1 (0, s) le_rfl (by
        have := (sq_le_one_iff_abs_le_one s).mpr (abs_le.mpr ⟨hs'.1, hs'.2.le⟩)
        simpa using this)).2
      have e : dz d.R (0, s) - d.R (0, s) * dz d.k (0, s) = 0 := by
        simp only [Data.Bh] at hB
        linear_combination (-1 / 2) * hB
      have := hg s
      rw [e, mul_zero] at this
      exact this.hasDerivWithinAt)
  have h1 : d.R (0, 1) ^ 2 = Real.exp (2 * d.k (0, 1)) := by
    have e1 := (h.bβ (0, 1) le_rfl (by norm_num)).1
    have e2 := h.bk (0, 1) le_rfl (by norm_num)
    have e3 := h.cr2 (0, 1) le_rfl (by simpa using hδ)
    have hs0 : d.Small 0 ε := ⟨hs.M_le, hs.a_le, hs.fields, hs.laws, fun p hp h => hs.collar p hp (h.trans hδ.le)⟩
    have hκ := (hs0.ka_lt (p := (0, 1)) h.M_pos (by norm_num) hε le_rfl (by norm_num)).1
    have e4 := rho_axis (p := (0, 1)) rfl hκ
    have e5 := rho_H_pos (p := (0, 1)) le_rfl hκ
    have e6 : d.rho (0, 1) ^ 4 - d.M ^ 2 * d.rho (0, 1) ^ 2 + d.a ^ 2 * d.P (0, 1) ^ 2
        = d.rho (0, 1) ^ 4 + d.ka * d.P (0, 1) ^ 2 := by rw [e4, ka]; ring
    rw [e2, e1, Data.EK, e6, div_self e5.ne']
    simp only [mul_zero, zero_mul, add_zero, one_mul] at e3 ⊢
    rw [e3]
  have a := hc z hz1
  have b := hc 1 (by constructor <;> norm_num)
  rw [← b, h1, Real.exp_neg, Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero _)] at a
  field_simp at a
  exact a

theorem Dq_eq (h : d.IsSol δ) (hδ : 0 < δ) (hs : d.Small δ ε) (hε : ε ≤ 1 / 100) {p : Pt} (hz : p.2 ^ 2 ≤ 1) :
    p.1 * d.Dq p = d.R p ^ 2 - Real.exp (2 * d.k p) := by
  have sm : ContDiff ℝ ∞ fun p => d.R p ^ 2 - Real.exp (2 * d.k p) :=
    ((ThetaI_smR h).pow 2).sub (contDiff_const.mul h.smk).exp
  have e := divY_eq sm p
  rw [axis_reg h hδ hs hε hz, sub_self, zero_add] at e
  exact e.symm

end Data

end

end KerrPerfectFluid
