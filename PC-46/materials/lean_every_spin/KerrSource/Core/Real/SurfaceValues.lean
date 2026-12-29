import KerrSource.Core.Real.SurfaceData

/-! # The entries of the rows on `S` are the values of `Data` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

theorem ce_nle {q Z ν μ : ℝ} (h : Ra q Z ν) (hZ : 1 ≤ Z) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z : ℂ} (hz : ‖z‖ = 1) {F : Mu Fld} (hF : F ∈ SA h) :
    ‖ce μ z z⁻¹ F‖ ≤ (Nq q Z ν F).toReal := by
  have hn : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have hq : ‖z * z⁻¹‖ ≤ q := by rw [norm_mul, hz, hn, one_mul]; exact h.q1
  have := RealEv.ce_le h0 hμ (hz.trans_le hZ) (hn.trans_le hZ) hq F
  have h2 := ENNReal.toReal_mono (ne_of_lt hF) this
  rwa [toReal_enorm] at h2

/-- `P`, `Q` of `Data` from `P1`, `Q1`. -/
theorem jPQ {S : Scaled} {e : ℝ} {p : Pt} (h : DifferentiableAt ℝ S.P1 p) (h' : DifferentiableAt ℝ S.Q1 p) :
    dz (S.toData e).P p = 1 + e ^ 2 * dz S.P1 p ∧ dz (S.toData e).Q p = e ^ 2 * dz S.Q1 p ∧ rad (S.toData e).Q p = e ^ 2 * rad S.Q1 p := by
  have a : HasFDerivAt (S.toData e).P (ContinuousLinearMap.snd ℝ ℝ ℝ + e ^ 2 • fderiv ℝ S.P1 p) p :=
    hasFDerivAt_snd.add (h.hasFDerivAt.const_mul (e ^ 2))
  have b : HasFDerivAt (S.toData e).Q (e ^ 2 • fderiv ℝ S.Q1 p) p := (h'.hasFDerivAt.const_mul (e ^ 2)).const_add 1
  have b1 : dy (S.toData e).Q p = e ^ 2 * dy S.Q1 p := by rw [dy, b.fderiv]; rfl
  have b2 : dz (S.toData e).Q p = e ^ 2 * dz S.Q1 p := by rw [dz, b.fderiv]; rfl
  refine ⟨?_, b2, ?_⟩
  · rw [dz, a.fderiv]; simp [dz]
  · rw [rad, rad, b1, b2]; ring

section

variable {t : ℝ} {w : St} {Z ν r : ℝ} {B0 : ℝ≥0} (hB : Bds w Z ν r B0) (hw : ∀ n, w.Sol t n) {C : ℝ} {W : ExB.Raw} {au : ExB.Arr}
    (ok : W.Ok C (3 / 2) r) {μ : ℝ} (rv : RVal t w μ r W au) (h0 : 0 < μ) (hμ : μ ≤ ν)
include hB hw ok rv h0 hμ

theorem bval (h1 : μ < 1) {M : ℝ} (he : 0 ≤ eμ μ) (heM : eμ μ * M ≤ 1 / 100)
    (hM : (Nq 4 4 ν w.ba.p1').toReal ≤ M ∧ (Nq 4 4 ν w.ba.q1').toReal ≤ M ∧ (Nq 4 4 ν w.ba.rr).toReal ≤ M ∧ (Nq 4 4 ν w.ba.bh).toReal ≤ M)
    {p : Pt} (hy : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) :
    BVal W.toScaled (eμ μ) μ p (w.ba.map (ce μ (zt p) (zt p)⁻¹)) := by
  obtain ⟨hz, hc⟩ := zt_S hy hS
  have F := sfacts hB hw h0.le hμ hz
  have H := ht_S hB h0.le hμ hz
  have hU := UU_S hy hS
  have hn := (ExB.isOpen_UU (3 / 2)).mem_nhds hU
  obtain ⟨sP, sQ⟩ := ExB.cPQ_smooth (c := 3 / 2) (by norm_num) ok.hA.1 ok.hA'.1
  have dP : DifferentiableAt ℝ W.toScaled.P1 p := (sP.contDiffAt hn).differentiableAt (by simp)
  have dQ : DifferentiableAt ℝ W.toScaled.Q1 p := (sQ.contDiffAt hn).differentiableAt (by simp)
  obtain ⟨j1, j2, j3⟩ := jPQ (e := eμ μ) dP dQ
  obtain ⟨f1, f2⟩ := conf_cx (by norm_num) ok.hA.1 ok.hA'.1 hy hU hz
  obtain ⟨g1, g2⟩ := rv.f _ hz
  rw [g1] at f1
  rw [g2] at f2
  have z0 : zt p ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  replace f2 := mul_left_cancel₀ z0 f2
  obtain ⟨b1, -, -, b2, -⟩ := rv.b.2 p hy hS.le
  obtain ⟨u1, -, -, u2, -⟩ := rv.u.1.2 p hy hS.le
  obtain ⟨k1, -⟩ := rv.k.2 p hy hS.le
  obtain ⟨a1, -, -, a2, -⟩ := rv.a.2 p hy hS.le
  rw [hc] at b1 b2 u1 u2 k1 a1 a2
  obtain ⟨q1, q2⟩ := Q1_val hB hw ok rv h0.le hμ hy hS
  have hcs := ce_cs H
  have ez : zt p = p.2 + Complex.I * Real.sqrt p.1 := by apply Complex.ext <;> simp [zt]
  have ob : (W.toScaled.bh p : ℂ) = 1 / 2 + ce μ (zt p) (zt p)⁻¹ w.bhh := by
    show (ExB.ev W.b p : ℂ) = _; rw [b1, F.b.1]
  have or' : (rad W.toScaled.bh p : ℂ) = 2 * ((1 / 4 + ce μ (zt p) (zt p)⁻¹ w.ba.Vbh : ℂ).re : ℂ) := by
    show (rad (ExB.ev W.b) p : ℂ) = _; rw [b2, F.b.2, F.Vbh]
  have or2 : rad W.toScaled.bh p = 2 * (1 / 4 + ce μ (zt p) (zt p)⁻¹ w.ba.Vbh : ℂ).re := by exact_mod_cast or'
  have mem := ba_mem hB
  have sm : ∀ {F : Mu Fld}, F ∈ SA (ra4 hB.ν0 hB.ν1) → (Nq 4 4 ν F).toReal ≤ M → ‖((eμ μ : ℝ) : ℂ) * ce μ (zt p) (zt p)⁻¹ F‖ ≤ 1 / 100 :=
    fun hF hb => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
      exact (mul_le_mul_of_nonneg_left ((ce_nle _ (by norm_num) h0.le hμ hz hF).trans hb) he).trans heM
  refine
    { c := ⟨ce_eps H, ?_, ?_, ?_⟩
      T := ⟨?_, ?_⟩
      f := ⟨?_, ?_⟩
      cj := ⟨F.cp.1.symm, F.cp.2.symm⟩
      re := F.im
      fQ := ⟨?_, ?_⟩
      b := ⟨ob, or2⟩
      u := ⟨u1.trans F.u.1, ?_⟩
      k := k1.trans F.k
      a := ⟨a1, ?_⟩
      ch := chi_S hB hw ok rv h0.le hμ hy hS
      th := ?_
      sm := ⟨(ev_sm rv.u.1.1 hy hS.le).differentiableAt (by norm_num), (ev_sm rv.a.1 hy hS.le).differentiableAt (by norm_num),
        (ev_sm rv.b.1 hy hS.le).differentiableAt (by norm_num), dP, dQ, (ev_sm rv.ch.1 hy hS.le).differentiableAt (by norm_num)⟩
      sml := ⟨sm mem.2.2.1 hM.1, sm mem.2.2.2.2.1 hM.2.1, sm mem.2.2.2.2.2.2.1 hM.2.2.1, sm mem.2.2.2.2.2.2.2.1 hM.2.2.2⟩ }
  · show 0 < (ce μ (zt p) (zt p)⁻¹ csM).re
    rw [hcs, Complex.ofReal_re]; nlinarith
  · show (ce μ (zt p) (zt p)⁻¹ csM).im = 0
    rw [hcs, Complex.ofReal_im]
  · show (ce μ (zt p) (zt p)⁻¹ csM) ^ 2 = _
    rw [hcs, eμ]; push_cast; ring
  · show ce μ (zt p) (zt p)⁻¹ (K0 (ze ^ 2)) = _
    rw [show (K0 (ze ^ 2) : Mu Fld) = K0 ze ^ 2 from map_pow _ _ _, H.pow (mem_K0 _ _), ce_ze]
  · show ce μ (zt p) (zt p)⁻¹ (K0 (et ^ 2)) = _
    rw [show (K0 (et ^ 2) : Mu Fld) = K0 et ^ 2 from map_pow _ _ _, H.pow (mem_K0 _ _), ce_et, hc]
  · show zt p * (1 + (eμ μ : ℂ) ^ 2 * ce μ (zt p) (zt p)⁻¹ w.ba.p1') = ((p.2 + eμ μ ^ 2 * ExB.cP W.A W.A' p : ℝ) : ℂ) +
      Complex.I * Real.sqrt p.1 * ((1 + eμ μ ^ 2 * ExB.cQ W.A W.A' p : ℝ) : ℂ)
    push_cast
    linear_combination ez - (eμ μ : ℂ) ^ 2 * f1
  · rw [j1, j2]
    show 1 + (eμ μ : ℂ) ^ 2 * ce μ (zt p) (zt p)⁻¹ w.ba.q1' = ((1 + eμ μ ^ 2 * dz (ExB.cP W.A W.A') p : ℝ) : ℂ) +
      Complex.I * Real.sqrt p.1 * ((eμ μ ^ 2 * dz (ExB.cQ W.A W.A') p : ℝ) : ℂ)
    push_cast
    linear_combination -(eμ μ : ℂ) ^ 2 * f2
  · show ((1 + eμ μ ^ 2 * W.toScaled.Q1 p : ℝ) : ℂ) = 1 + (eμ μ : ℂ) ^ 2 * (1 / 2 + ce μ (zt p) (zt p)⁻¹ w.bhh)
    rw [q1, ← ob]; push_cast; ring
  · rw [j3, q2, or2]
    show _ = 2 * eμ μ ^ 2 * (1 / 4 + ce μ (zt p) (zt p)⁻¹ w.ba.Vbh : ℂ).re
    ring
  · have : (rad W.toScaled.u2 p : ℂ) = ((2 * eμ μ * (ce μ (zt p) (zt p)⁻¹ (mc V w.uu)).re : ℝ) : ℂ) := by
      show (rad (ExB.ev W.u) p : ℂ) = _
      rw [u2, F.u.2, Complex.re_ofReal_mul]; push_cast; ring
    exact_mod_cast this
  · have : (rad W.toScaled.α p : ℂ) = ((2 * (ce μ (zt p) (zt p)⁻¹ (mc V w.al)).re : ℝ) : ℂ) := by
      show (rad (ExB.ev W.α) p : ℂ) = _
      rw [a2]; push_cast; ring
    exact_mod_cast this
  · show (ce μ (zt p) (zt p)⁻¹ (cM w.th)).im = 0
    rw [ce_cM, Complex.ofReal_im]

end

theorem vals_bdy' (t : ℝ) (w : St) (hw : ∀ n, w.Sol t n) (Z ν r : ℝ) (B0 : ℝ≥0) (hB : Bds w Z ν r B0) (C : ℝ) :
    ∃ ν1 : ℝ, 0 < ν1 ∧ ν1 < ν ∧ ∀ μ, 0 < μ → μ ≤ ν1 → ∀ (W : ExB.Raw) (au : ExB.Arr), W.Ok C (3 / 2) r → RVal t w μ r W au →
    (∃ th : ℝ, W.toScaled.q2 (eμ μ) 0 = (Real.exp (-eμ μ) * (1 + eμ μ ^ 3 * th)) ^ 2 ∧
      ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → ∃ x : BA ℂ, x.th = th ∧ BVal W.toScaled (eμ μ) μ p x ∧
        (∀ i, Tendsto (fun K => x.rows K ((5 / 8 - 5 / 16 * μ ^ 2 : ℝ) : ℂ) i) atTop (𝓝 0))) ∧
    (∀ᶠ s in 𝓝 0, ContinuousAt W.toScaled.L s) ∧ W.toScaled.L 0 = 0 ∧ ∀ᶠ s in 𝓝 0, ContinuousAt W.toScaled.B s := by
  have mem := ba_mem hB
  obtain ⟨ν', p', l', lh, hI⟩ := eps_small hB.ν0 hB.ν1 (add_mem (mem_cF (ra4 hB.ν0 hB.ν1) (1 / 2)) (bhh4 hB).1.1)
  have hr4 := ra4 p' (l'.trans hB.ν1)
  obtain ⟨B1, HB⟩ := ba_ub (ba_mono (fun F hF => mem_mono _ hr4 le_rfl le_rfl l' hF) mem)
  obtain ⟨M, hM⟩ : ∃ M, M = (Nq 4 4 ν w.ba.p1').toReal + (Nq 4 4 ν w.ba.q1').toReal + (Nq 4 4 ν w.ba.rr).toReal + (Nq 4 4 ν w.ba.bh).toReal + 1 :=
    ⟨_, rfl⟩
  have n1 : 0 ≤ (Nq 4 4 ν w.ba.p1').toReal := ENNReal.toReal_nonneg
  have n2 : 0 ≤ (Nq 4 4 ν w.ba.q1').toReal := ENNReal.toReal_nonneg
  have n3 : 0 ≤ (Nq 4 4 ν w.ba.rr).toReal := ENNReal.toReal_nonneg
  have n4 : 0 ≤ (Nq 4 4 ν w.ba.bh).toReal := ENNReal.toReal_nonneg
  have M1 : 1 ≤ M := by rw [hM]; linarith
  refine ⟨min (ν' / 2) (1 / (100 * M)), lt_min (half_pos p') (by positivity), (min_le_left _ _).trans_lt ((half_lt_self p').trans_le l'),
    fun μ m0 m1 W au ok rv => ?_⟩
  have l1 : μ < ν' := (m1.trans (min_le_left _ _)).trans_lt (half_lt_self p')
  have lν : μ ≤ ν := l1.le.trans l'
  have lM : μ * M ≤ 1 / 100 := by
    have := m1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨e0, e1, -⟩ := eμ_bd m0 (by nlinarith : μ ≤ 1 / 20)
  have hr := hB.r0
  have L0 : W.toScaled.L 0 = 0 := by
    have := rv.l 0 (by rw [abs_zero]; exact hr.le)
    rw [zero_mul] at this; exact this
  have cont : ∀ {l : ℕ → ℝ}, ExB.WS1 r l → ∀ᶠ s in 𝓝 (0:ℝ), ContinuousAt (ExB.ev1 l) s := fun hl => by
    have o : IsOpen {s : ℝ | |s| < r} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [o.mem_nhds (show |(0:ℝ)| < r by rwa [abs_zero])] with s hs
    exact ((ExB.Cut_contDiffOn hl).contDiffAt (o.mem_nhds hs)).continuousAt
  refine ⟨⟨∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th, ?_, fun p hy hS => ?_⟩, cont ok.hl.1, L0, cont ok.hB.1⟩
  · rw [q2_val rv (by rw [abs_zero]; exact hr.le)]
    have : le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) 0 = 0 := by
      rw [le_]
      refine (tsum_congr fun k => ?_).trans tsum_zero
      rw [coeff_mc, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, mul_zero]
    rw [this, mul_zero, add_zero]
  · obtain ⟨hz, -⟩ := zt_S hy hS
    refine ⟨w.ba.map (ce μ (zt p) (zt p)⁻¹), ce_cM _ _ _ _, bval hB hw ok rv m0 lν (by linarith) e0.le
      ((mul_le_mul_of_nonneg_right e1 (by linarith)).trans lM) ⟨by rw [hM]; linarith, by rw [hM]; linarith, by rw [hM]; linarith, by rw [hM]; linarith⟩
      hy hS, fun i => ?_⟩
    have T := bdy_van hr4 (by norm_num) w hw B1 HB hI m0.le l1 hz i
    rwa [ce_epr (ht_S hB m0.le lν hz)] at T

end

end RV

end ExA

end KerrPerfectFluid
