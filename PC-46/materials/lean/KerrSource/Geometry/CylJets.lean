import KerrSource.Geometry.Quotients

/-! Jets in cylindrical coordinates. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Data

variable {d : Data} {δ ε : ℝ}

/-! ### Chain rule for `f(ϖ², z)` -/

theorem JetsB_gr {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (q : Space) :
    Gr (fun q => f (pt q)) (2 * q 1 * dy f (pt q)) (dz f (pt q)) q := by
  have h1 : ∀ i : Fin 3, HasFDerivAt (fun q : Space => q i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) q :=
    fun i => hasFDerivAt_apply i q
  have hp : HasFDerivAt pt _ q := ((h1 1).pow 2).prodMk (h1 2)
  have h : HasFDerivAt (fun q => f (pt q)) _ q := (hf.differentiable (by simp) (pt q)).hasFDerivAt.comp q hp
  have key : ∀ v : Space, fderiv ℝ f (pt q) (2 * q 1 * v 1, v 2) = 2 * q 1 * v 1 * dy f (pt q) + v 2 * dz f (pt q) := by
    intro v
    have : ((2 * q 1 * v 1, v 2) : Pt) = (2 * q 1 * v 1) • ((1, 0) : Pt) + (v 2) • ((0, 1) : Pt) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul]; rfl
  have e : ∀ v : Space, fderiv ℝ (fun q => f (pt q)) q v = 2 * q 1 * v 1 * dy f (pt q) + v 2 * dz f (pt q) := by
    intro v
    rw [h.fderiv, ← key]
    simp [ContinuousLinearMap.comp_apply]
  refine ⟨h.differentiableAt, ?_, ?_, ?_⟩
  · show fderiv ℝ _ q (Pi.single 0 1) = _; rw [e]; simp
  · show fderiv ℝ _ q (Pi.single 1 1) = _; rw [e]; simp
  · show fderiv ℝ _ q (Pi.single 2 1) = _; rw [e]; simp

theorem JetsB_gr1 (q : Space) : Gr (fun q => q 1) 1 0 q := by
  have h : HasFDerivAt (fun q : Space => q 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) q :=
    hasFDerivAt_apply 1 q
  refine ⟨h.differentiableAt, ?_, ?_, ?_⟩
  · show fderiv ℝ _ q (Pi.single 0 1) = _; rw [h.fderiv]; simp
  · show fderiv ℝ _ q (Pi.single 1 1) = _; rw [h.fderiv]; simp
  · show fderiv ℝ _ q (Pi.single 2 1) = _; rw [h.fderiv]; simp

/-- Chain rule for a law composed with the stream function. -/
theorem JetsB_law {W : ℝ → ℝ} (hW : ContDiff ℝ ∞ W) {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (p : Pt) :
    dy (fun p => W (f p)) p = deriv W (f p) * dy f p ∧ dz (fun p => W (f p)) p = deriv W (f p) * dz f p := by
  have h := ((hW.differentiable (by simp) (f p)).hasDerivAt.comp_hasFDerivAt p
    (hf.differentiable (by simp) p).hasFDerivAt).fderiv
  constructor
  · show fderiv ℝ (W ∘ f) p _ = _; rw [h]; simp [dy]
  · show fderiv ℝ (W ∘ f) p _ = _; rw [h]; simp [dz]

/-- `f(ϖ², z)`, first derivative in `ϖ`. -/
theorem JetsB_gr2 {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (q : Space) :
    Gr (fun q => 2 * q 1 * dy f (pt q)) (j22 f q) (j23 f q) q :=
  (((Gr.const 2).mul (JetsB_gr1 q)).mul (JetsB_gr (dy_smooth hf) q)).of_eq (by simp only [j22]; ring)
    (by simp only [j23, dy_dz hf]; ring)
theorem JetsB_gr3 {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (q : Space) :
    Gr (fun q => dz f (pt q)) (j23 f q) (j33 f q) q := JetsB_gr (dz_smooth hf) q

theorem cyl_eqs (h : d.IsSol δ) {q : Space} (hq : 0 < q 1) (h1 : q 1 ^ 2 + q 2 ^ 2 < 1) :
    Cyl.eqU d.cf (d.cs q) (d.cw q) q = 0 ∧ Cyl.eqO d.cf (d.cs q) (d.cw q) q = 0 ∧
    Cyl.eqY d.cf (d.cs q) (d.cw q) q = 0 ∧ Cyl.eqK d.cf (d.cs q) (d.cw q) q = 0 ∧
    Cyl.eqPsi d.cf (d.cw q) q = 0 := by
  have hp : 0 < (pt q).1 := by show 0 < q 1 ^ 2; positivity
  have hp1 : (pt q).1 + (pt q).2 ^ 2 < 1 := h1
  have two : ∀ a b : ℝ, dy (fun p => a * d.k p + b * d.U p) = (fun p => a * dy d.k p + b * dy d.U p) ∧
      dz (fun p => a * d.k p + b * d.U p) = (fun p => a * dz d.k p + b * dz d.U p) := jet_lin h.smk h.smU
  have eF : d.F = fun p => Real.exp (0 * d.k p + 2 * d.U p) := funext fun p => by simp [Data.F]
  have em : d.m = fun p => Real.exp (2 * d.k p + (-2) * d.U p) := funext fun p => by
    simp only [Data.m]; congr 1; ring
  have lin2 : ∀ a b : ℝ, dy (fun p => a * dy d.k p + b * dy d.U p) (pt q) = a * dy (dy d.k) (pt q) + b * dy (dy d.U) (pt q) ∧
      dz (fun p => a * dz d.k p + b * dz d.U p) (pt q) = a * dz (dz d.k) (pt q) + b * dz (dz d.U) (pt q) := fun a b =>
    ⟨congrFun (jet_lin (dy_smooth h.smk) (dy_smooth h.smU) a b).1 _, congrFun (jet_lin (dz_smooth h.smk) (dz_smooth h.smU) a b).2 _⟩
  have smF : ContDiff ℝ ∞ fun p => 0 * d.k p + 2 * d.U p := (contDiff_const.mul h.smk).add (contDiff_const.mul h.smU)
  have smm : ContDiff ℝ ∞ fun p => 2 * d.k p + (-2) * d.U p := (contDiff_const.mul h.smk).add (contDiff_const.mul h.smU)
  obtain ⟨a1, a2, a3, -, a5⟩ := jet_exp smF (pt q)
  obtain ⟨b1, b2, b3, -, b5⟩ := jet_exp smm (pt q)
  rw [(two _ _).1, ← eF] at a1 a3
  rw [(two _ _).2, ← eF] at a2 a5
  rw [(two _ _).1, ← em] at b1 b3
  rw [(two _ _).2, ← em] at b2 b5
  rw [(lin2 _ _).1] at a3 b3
  rw [(lin2 _ _).2] at a5 b5
  obtain ⟨o1, o2, o3, -, o5⟩ := jet_ymul h.smα (pt q)
  obtain ⟨c1, c2, c3, -, c5⟩ := jet_ymul h.smχ (pt q)
  obtain ⟨r1, r2⟩ := jet_R h.smβ
  change dy d.om (pt q) = _ at o1; change dz d.om (pt q) = _ at o2
  change dy (dy d.om) (pt q) = _ at o3; change dz (dz d.om) (pt q) = _ at o5
  change dy d.ψ (pt q) = _ at c1; change dz d.ψ (pt q) = _ at c2
  change dy (dy d.ψ) (pt q) = _ at c3; change dz (dz d.ψ) (pt q) = _ at c5
  change dy d.R = _ at r1; change dz d.R = _ at r2
  have hU := h.eqU _ hp hp1
  have ho := h.eqω _ hp hp1
  have hY := h.eqY _ hp hp1
  have hk := h.eqk _ hp hp1
  have hs := h.eqψ _ hp hp1
  simp only [Lap, gdot, Data.Ysq, Data.Stt, Data.ww, Data.wW, Data.WW, Data.ww', Data.v, Data.v1, Data.V,
    o1, o2, c1, c2] at hU ho hY hk hs
  refine eqs_alg (v := q 1) (F := d.F (pt q)) (m := d.m (pt q)) (R := d.R (pt q)) (al := d.α (pt q))
    (aly := dy d.α (pt q)) (alz := dz d.α (pt q)) (alyy := dy (dy d.α) (pt q)) (alzz := dz (dz d.α) (pt q))
    (Uy := dy d.U (pt q)) (Uz := dz d.U (pt q)) (Uyy := dy (dy d.U) (pt q)) (Uzz := dz (dz d.U) (pt q))
    (by_ := dy d.β (pt q)) (bz := dz d.β (pt q)) (byy := dy (dy d.β) (pt q)) (bzz := dz (dz d.β) (pt q))
    (ky := dy d.k (pt q)) (kz := dz d.k (pt q)) (kyy := dy (dy d.k) (pt q)) (kzz := dz (dz d.k) (pt q))
    (ch := d.χ (pt q)) (chy := dy d.χ (pt q)) (chz := dz d.χ (pt q)) (chyy := dy (dy d.χ) (pt q)) (chzz := dz (dz d.χ) (pt q))
    hq (Real.exp_pos _) (Real.exp_pos _) (h.R_pos _) rfl ?_ ?_ rfl ?_ ?_ rfl ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (simp only [cf, cs, cw, j22, j33, a1, a2, a3, a5, b1, b2, b3, b5, o1, o2, o3, o5, c1, c2, c3, c5, r1, r2]
        <;> (try simp only [pt]) <;> ring1)
    | (simp only [cw, pt, Data.om] at hU ⊢; linear_combination hU)
    | (simp only [cw, pt, Data.om] at ho ⊢; linear_combination ho)
    | (simp only [cw, pt, Data.om] at hY ⊢; linear_combination hY)
    | (simp only [cw, pt, Data.om] at hk ⊢; linear_combination hk)
    | (simp only [cw, pt, Data.om] at hs ⊢; linear_combination hs)

theorem cyl_ok (h : d.IsSol δ) {q : Space} (hq : 0 < q 1) : Cyl.Ok d.cf q := by
  obtain ⟨sF, sm, sR, -, -, -, -, -, sft, sfp, sct, scp, -, -⟩ := smooth_all h
  refine ⟨JetsB_gr sF q, JetsB_gr (contDiff_fst.mul h.smα) q, ?_, JetsB_gr sm q, JetsB_gr sct q, JetsB_gr scp q,
    Real.exp_pos _, mul_pos hq (h.R_pos _), Real.exp_pos _, ?_, ?_⟩
  · exact ((JetsB_gr1 q).mul (JetsB_gr sR q)).of_eq (by simp only [cf]; ring) (by simp only [cf]; ring)
  · simp only [cf, Data.ct, Data.cp, vert_dy sft, vert_dy sfp]; ring
  · simp only [cf, Data.cp, vert_dy sfp]; ring

theorem cyl_val (h : d.IsSol δ) {q : Space} (hq : 0 < q 1) :
    d.cf.a q = Cyl.valA d.cf (d.cw q) q ∧ d.cf.b q = Cyl.valB d.cf (d.cw q) q := by
  obtain ⟨e1, e2, -⟩ := quot_eq h (pt q)
  have hF : d.F (pt q) ≠ 0 := (Real.exp_pos _).ne'
  have hR : d.R (pt q) ≠ 0 := (h.R_pos _).ne'
  have hq0 := hq.ne'
  have e3 : (pt q).1 = q 1 ^ 2 := rfl
  constructor
  · simp only [Cyl.valA, cf, cw, Data.fht, Data.fhp, Data.om, e1, e3]
    field_simp
    ring
  · simp only [Cyl.valB, cf, cw, Data.fhp, Data.om, e1, e2, e3]
    field_simp
    ring

/-- Gradients of the matter functions at `q`. -/
structure JetsB_W (w : Space → Cyl.Matter) (q : Space) : Prop where
  Wt : Gr (fun q => (w q).Wt) ((w q).wt * (w q).ps2) ((w q).wt * (w q).ps3) q
  Wp : Gr (fun q => (w q).Wp) ((w q).wp * (w q).ps2) ((w q).wp * (w q).ps3) q
  wt : Gr (fun q => (w q).wt) ((w q).wt1 * (w q).ps2) ((w q).wt1 * (w q).ps3) q
  wp : Gr (fun q => (w q).wp) ((w q).wp1 * (w q).ps2) ((w q).wp1 * (w q).ps3) q

theorem JetsB_cw (h : d.IsSol δ) (q : Space) : JetsB_W d.cw q := by
  have hψ := (smooth_all h).2.2.2.1
  have s1 := (contDiff_infty_iff_deriv.mp h.smWt).2
  have s2 := (contDiff_infty_iff_deriv.mp h.smWp).2
  have key : ∀ {W : ℝ → ℝ}, ContDiff ℝ ∞ W → Gr (fun q => W (d.ψ (pt q)))
      (deriv W (d.ψ (pt q)) * (2 * q 1 * dy d.ψ (pt q))) (deriv W (d.ψ (pt q)) * dz d.ψ (pt q)) q := by
    intro W hW
    refine (JetsB_gr (f := fun p => W (d.ψ p)) (hW.comp hψ) q).of_eq ?_ ?_
    · rw [(JetsB_law hW hψ _).1]; ring
    · rw [(JetsB_law hW hψ _).2]
  exact ⟨key h.smWt, key h.smWp, key s1, key s2⟩

theorem JetsB_valA {f : Cyl.Fields} {w : Space → Cyl.Matter} {x : Space} (h : Cyl.Ok f x) (hw : JetsB_W w x) :
    Gr (fun q => Cyl.valA f (w q) q) (Cyl.valA2 f (w x) x) (Cyl.valA3 f (w x) x) x := by
  obtain ⟨F, om, Y, m, -, -, F0, Y0, m0, -, -⟩ := h
  obtain ⟨Wt, Wp, wt, wp⟩ := hw
  simp only [Cyl.valA, Cyl.valA2, Cyl.valA3]
  eapply Gr.of_eq
  · (repeat' grad_step) <;> positivity
  · field_simp; ring
  · field_simp; ring

theorem JetsB_valB {f : Cyl.Fields} {w : Space → Cyl.Matter} {x : Space} (h : Cyl.Ok f x) (hw : JetsB_W w x) :
    Gr (fun q => Cyl.valB f (w q) q) (Cyl.valB2 f (w x) x) (Cyl.valB3 f (w x) x) x := by
  obtain ⟨F, om, Y, m, -, -, F0, Y0, m0, -, -⟩ := h
  obtain ⟨Wt, Wp, wt, wp⟩ := hw
  simp only [Cyl.valB, Cyl.valB2, Cyl.valB3]
  eapply Gr.of_eq
  · (repeat' grad_step) <;> positivity
  · field_simp; ring
  · field_simp; ring

theorem cyl_ok2 (h : d.IsSol δ) {q : Space} (hq : 0 < q 1) : Cyl.Ok2 d.cf (d.cs q) q := by
  obtain ⟨sF, sm, sR, -, -, -, -, -, -, -, sct, scp, -, -⟩ := smooth_all h
  have so : ContDiff ℝ ∞ d.om := contDiff_fst.mul h.smα
  have hev : ∀ᶠ x in nhds q, 0 < x 1 := (continuous_apply 1).continuousAt.eventually_const_lt hq
  refine ⟨JetsB_gr2 sF q, JetsB_gr3 sF q, JetsB_gr2 so q, JetsB_gr3 so q, ?_, ?_, JetsB_gr2 sm q, JetsB_gr3 sm q,
    JetsB_gr2 sct q, JetsB_gr3 sct q, JetsB_gr2 scp q, JetsB_gr3 scp q, ?_, ?_⟩
  · refine ((JetsB_gr sR q).add (((Gr.const 2).mul ((JetsB_gr1 q).pow 2)).mul (JetsB_gr (dy_smooth sR) q))).of_eq ?_ ?_
    · simp only [cs]; push_cast; ring
    · simp only [cs, dy_dz sR]; ring
  · refine ((JetsB_gr1 q).mul (JetsB_gr (dz_smooth sR) q)).of_eq ?_ ?_
    · simp only [cs]; ring
    · simp only [cs]; ring
  · exact (JetsB_valA (cyl_ok h hq) (JetsB_cw h q)).congr (hev.mono fun x hx => (cyl_val h hx).1)
  · exact (JetsB_valB (cyl_ok h hq) (JetsB_cw h q)).congr (hev.mono fun x hx => (cyl_val h hx).2)

theorem JetsB_eqY {f : Cyl.Fields} {w : Space → Cyl.Matter} {s : Space → Cyl.Second} {x : Space} {A2 A3 B2 B3 : ℝ}
    (h : Cyl.Ok f x) (hw : JetsB_W w x) (he : ∀ q, (w q).eps = (w x).eps)
    (hA : Gr (fun q => (s q).Y22) A2 A3 x) (hB : Gr (fun q => (s q).Y33) B2 B3 x) :
    Gr (fun q => Cyl.eqY f (s q) (w q) q) (Cyl.eqY2 f (w x) x A2 B2) (Cyl.eqY3 f (w x) x A3 B3) x := by
  obtain ⟨F, om, Y, m, -, -, F0, Y0, m0, -, -⟩ := h
  obtain ⟨Wt, Wp, wt, wp⟩ := hw
  simp only [Cyl.eqY, Cyl.eqY2, Cyl.eqY3, he]
  eapply Gr.of_eq
  · (repeat' grad_step) <;> positivity
  · field_simp; ring
  · field_simp; ring

/-- The differentiated `Y` equation (third jet of `Y`). -/
theorem cyl_eqY' (h : d.IsSol δ) {q : Space} (hq : 0 < q 1) (h1 : q 1 ^ 2 + q 2 ^ 2 < 1) :
    Cyl.eqY2 d.cf (d.cw q) q (sp 2 (fun q => (d.cs q).Y22) q) (sp 2 (fun q => (d.cs q).Y33) q) = 0 ∧
    Cyl.eqY3 d.cf (d.cw q) q (sp 3 (fun q => (d.cs q).Y22) q) (sp 3 (fun q => (d.cs q).Y33) q) = 0 := by
  have sR := (smooth_all h).2.2.1
  have g1 := (JetsB_gr1 q).mul (((Gr.const 6).mul (JetsB_gr (dy_smooth sR) q)).add
    (((Gr.const 4).mul ((JetsB_gr1 q).pow 2)).mul (JetsB_gr (dy_smooth (dy_smooth sR)) q)))
  have g2 := (JetsB_gr1 q).mul (JetsB_gr (dz_smooth (dz_smooth sR)) q)
  have hA : Gr (fun q => (d.cs q).Y22) (sp 2 (fun q => (d.cs q).Y22) q) (sp 3 (fun q => (d.cs q).Y22) q) q :=
    ⟨g1.diff, g1.s0, rfl, rfl⟩
  have hB : Gr (fun q => (d.cs q).Y33) (sp 2 (fun q => (d.cs q).Y33) q) (sp 3 (fun q => (d.cs q).Y33) q) q :=
    ⟨g2.diff, g2.s0, rfl, rfl⟩
  have g := JetsB_eqY (s := d.cs) (cyl_ok h hq) (JetsB_cw h q) (fun _ => rfl) hA hB
  have c1 : ∀ᶠ x : Space in nhds q, 0 < x 1 := (continuous_apply 1).continuousAt.eventually_const_lt hq
  have c2 : ∀ᶠ x : Space in nhds q, x 1 ^ 2 + x 2 ^ 2 < 1 :=
    (by fun_prop : Continuous fun x : Space => x 1 ^ 2 + x 2 ^ 2).continuousAt.eventually_lt_const h1
  have z : Gr (fun _ : Space => (0:ℝ)) _ _ q := g.congr
    ((c1.and c2).mono fun x hx => ((cyl_eqs h hx.1 hx.2).2.2.1).symm)
  have z0 := Gr.const (x := q) 0
  exact ⟨z.s1.symm.trans z0.s1, z.s2.symm.trans z0.s2⟩

end Data

end

end KerrPerfectFluid
