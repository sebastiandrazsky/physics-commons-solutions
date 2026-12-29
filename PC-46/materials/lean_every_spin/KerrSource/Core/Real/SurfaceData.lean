import KerrSource.Core.Real.ConformalOnSurface
import KerrSource.Core.Real.SurfaceEntryValues
import KerrSource.Core.Real.InteriorEntries
import KerrSource.Core.Real.SurfaceRows

/-! # The quantities of `Data` on `S`, axis included -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

/-! ## Points of `S` -/

theorem zt_S {p : Pt} (hy : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) : ‖zt p‖ = 1 ∧ (starRingEnd ℂ) (zt p) = (zt p)⁻¹ := by
  have h1 : ‖zt p‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [zt]
    rw [Real.mul_self_sqrt hy, ← hS]; ring
  have h2 : ‖zt p‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h1
  exact ⟨h2, (Complex.inv_eq_conj h2).symm⟩
theorem UU_S {p : Pt} (hy : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) : p ∈ ExB.UU (3 / 2) := by
  have h5 := box_of hy hS.le
  exact ⟨h5, by rw [hS]; norm_num, by rwa [show ExB.inv p = p by simp [ExB.inv, hS]]⟩
/-- An equation on `S` extends to the axis. -/
theorem S_lim {f g : Pt → ℝ} {p : Pt} (hy : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h : ∀ q : Pt, 0 < q.1 → q.1 + q.2 ^ 2 = 1 → f q = g q) : f p = g p := by
  rcases hy.lt_or_eq with h1 | h1
  · exact h p h1 hS
  have h2 : p.2 ^ 2 = 1 := by rw [← hS, ← h1]; ring
  let γ : ℝ → Pt := fun t => (1 - t ^ 2, t * p.2)
  have e : γ 1 = p := Prod.ext (by simp [γ, ← h1]) (by simp [γ])
  have hc : Tendsto γ (𝓝[<] 1) (𝓝 p) := by
    have : Continuous γ := by fun_prop
    have := this.tendsto 1
    rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp hc) (hg.tendsto.comp hc) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  refine h _ ?_ ?_
  · show 0 < 1 - t ^ 2; nlinarith [ht.1, ht.2]
  · show 1 - t ^ 2 + (t * p.2) ^ 2 = 1; rw [mul_pow, h2]; ring
theorem rad_cont {f : Pt → ℝ} {p : Pt} (hf : ContDiffAt ℝ 3 f p) : ContinuousAt (rad f) p := by
  have h1 : ContinuousAt (fderiv ℝ f) p := (hf.fderiv_right (m := 2) (by norm_num)).continuousAt
  have a : ContinuousAt (dy f) p := h1.clm_apply continuousAt_const
  have b : ContinuousAt (dz f) p := h1.clm_apply continuousAt_const
  exact ((continuousAt_const.mul continuousAt_fst).mul a).add (continuousAt_snd.mul b)

section

variable {t : ℝ} {w : St} {Z ν r : ℝ} {B0 : ℝ≥0} (hB : Bds w Z ν r B0) (hw : ∀ n, w.Sol t n) {C : ℝ} {W : ExB.Raw} {au : ExB.Arr}
    (ok : W.Ok C (3 / 2) r) {μ : ℝ} (rv : RVal t w μ r W au) (h0 : 0 ≤ μ) (hμ : μ ≤ ν)
include hB hw ok rv h0 hμ

/-- The conformal map, without the axis. -/
theorem Q1_pos {p : Pt} (hy : 0 < p.1) (hS : p.1 + p.2 ^ 2 = 1) : W.toScaled.Q1 p = W.toScaled.bh p ∧ rad W.toScaled.Q1 p = rad W.toScaled.bh p := by
  obtain ⟨hz, hc⟩ := zt_S hy.le hS
  have F := sfacts hB hw h0 hμ hz
  have hU := UU_S hy.le hS
  obtain ⟨f1, f2⟩ := conf_cx (by norm_num) ok.hA.1 ok.hA'.1 hy.le hU hz
  obtain ⟨g1, g2⟩ := rv.f _ hz
  rw [g1] at f1
  rw [g2] at f2
  have z0 : zt p ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  replace f2 := mul_left_cancel₀ z0 f2
  obtain ⟨-, cr⟩ := ExB.cPQ_cr (by norm_num) ok.hA.1 ok.hA'.1 hU
  obtain ⟨b1, -, -, b2, -⟩ := rv.b.2 p hy.le hS.le
  rw [hc] at b1 b2
  have eP : W.toScaled.Q1 = ExB.cQ W.A W.A' := rfl
  have eb : W.toScaled.bh = ExB.ev W.b := rfl
  rw [eP, eb]
  set ϖ := Real.sqrt p.1 with hϖ
  have w0 : (ϖ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hy).ne'
  have i0 : 2 * Complex.I * ϖ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) w0
  have zs : zt p - (zt p)⁻¹ = 2 * Complex.I * ϖ := by
    have := zt_sub (p := p)
    rw [zc, hc] at this
    linear_combination -this
  have ez : zt p = p.2 + Complex.I * ϖ := by apply Complex.ext <;> simp [zt, hϖ]
  have f1' := congrArg (starRingEnd ℂ) f1
  have f2' := congrArg (starRingEnd ℂ) f2
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, F.cp.1, F.cp.2, hc] at f1' f2'
  have ez' : (zt p)⁻¹ = p.2 - Complex.I * ϖ := by linear_combination ez - zs
  have hQ : (ExB.cQ W.A W.A' p : ℂ) = 1 / 2 + ce μ (zt p) (zt p)⁻¹ w.bhh := by
    refine mul_left_cancel₀ i0 ?_
    have := F.fp
    rw [zs] at this
    linear_combination f1 - f1' + this
  have hQ' : (dz (ExB.cP W.A W.A') p : ℂ) + p.2 * dz (ExB.cQ W.A W.A') p = 1 + 2 * ce μ (zt p) (zt p)⁻¹ w.bS + ce μ (zt p) (zt p)⁻¹ w.bhh +
      ce μ (zt p) (zt p)⁻¹ (mc V w.bhh) + ce μ (zt p) (zt p)⁻¹ (mc Vb w.bhh) := by
    refine mul_left_cancel₀ i0 ?_
    have := F.fq
    rw [zs, ← f2, ← f2'] at this
    rw [← this, ez, ← ez, ez', ez]; ring
  constructor
  · have : (ExB.cQ W.A W.A' p : ℂ) = ExB.ev W.b p := by rw [hQ, b1, F.b.1]
    exact_mod_cast this
  · have h1 : (rad (ExB.cQ W.A W.A') p : ℂ) = rad (ExB.ev W.b) p := by
      have c1 : (rad (ExB.cQ W.A W.A') p : ℂ) = dz (ExB.cP W.A W.A') p - ExB.cQ W.A W.A' p + p.2 * dz (ExB.cQ W.A W.A') p := by
        rw [← cr, rad]; push_cast; ring
      have c2 : (2 * ((ce μ (zt p) (zt p)⁻¹ (mc V w.bb)).re : ℂ)) = ce μ (zt p) (zt p)⁻¹ (mc V w.bb) + (starRingEnd ℂ) (ce μ (zt p) (zt p)⁻¹ (mc V w.bb)) := by
        rw [Complex.add_conj]; push_cast; rfl
      have c14 : (starRingEnd ℂ) (1 / 4) = 1 / 4 := by
        rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
      rw [b2, c2, F.b.2, map_add, map_add, F.cb.1, F.cb.2, c14, c1]
      linear_combination hQ' - hQ
    exact_mod_cast h1
theorem Q1_val {p : Pt} (hy : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) : W.toScaled.Q1 p = W.toScaled.bh p ∧ rad W.toScaled.Q1 p = rad W.toScaled.bh p := by
  have hU := (ExB.isOpen_UU (3 / 2)).mem_nhds (UU_S hy hS)
  have a : ContDiffAt ℝ 3 W.toScaled.Q1 p := (((ExB.cPQ_smooth (by norm_num) ok.hA.1 ok.hA'.1).2).contDiffAt hU).of_le le3
  have b : ContDiffAt ℝ 3 W.toScaled.bh p := ev_sm rv.b.1 hy hS.le
  exact ⟨S_lim hy hS a.continuousAt b.continuousAt fun q h1 h2 => (Q1_pos hB hw ok rv h0 hμ h1 h2).1,
    S_lim hy hS (rad_cont a) (rad_cont b) fun q h1 h2 => (Q1_pos hB hw ok rv h0 hμ h1 h2).2⟩
/-- `|∇χ|²` on `S`. -/
theorem chi_S {p : Pt} (hy : 0 ≤ p.1) (hS : p.1 + p.2 ^ 2 = 1) : W.toScaled.χ p = 0 ∧
    gdot W.toScaled.χ W.toScaled.χ p = μ ^ 2 * (ce μ (zt p) (zt p)⁻¹ w.Xs).re ^ 2 := by
  obtain ⟨hz, hc⟩ := zt_S hy hS
  have F := sfacts hB hw h0 hμ hz
  have H := ht_pt (ra4 hB.ν0 hB.ν1) (by norm_num) h0 hμ hy hS.le
  have a : At _ _ p W.toScaled.χ w.ch := At.of_ev rv.ch (sw_of fun k => (hB.sym k).1) H hy hS.le (ch4 hB).1
  have m1 := a.m.2.1
  have m2 := a.m.2.2.1
  have v := a.v
  have g := a.gdot a H hy
  have hvb := ce_conj (Sw.VVb (sw_of fun k => (hB.sym k).1)) μ (zt p)
  have e1 := congrArg (ce μ (zt p) (zc p)) (vD w.ch)
  have e2 := congrArg (ce μ (zt p) (zc p)) (vbD w.ch)
  rw [H.mul (mem_K0 _ _) m1, ce_ze] at e1
  rw [H.mul (mem_K0 _ _) m2, ce_et] at e2
  rw [gM, H.mul (mem_cF _ _) (add_mem (mul_mem m1 m2) (mul_mem m2 m1)), H.add (mul_mem m1 m2) (mul_mem m2 m1), H.mul m1 m2, H.mul m2 m1, H.cF] at g
  have z0 : zt p ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  have zn : zt p * zc p = 1 := by rw [zc, hc]; exact mul_inv_cancel₀ z0
  have hX : ce μ (zt p) (zt p)⁻¹ w.Xs = ((ce μ (zt p) (zt p)⁻¹ w.Xs).re : ℂ) := by
    apply Complex.ext <;> simp [F.im.2.2.2.2.2]
  have c := F.c.2
  rw [hX] at c
  rw [← hc] at c
  rw [zc] at e1 e2 g v zn
  rw [c] at hvb e1
  simp only [map_mul, Complex.conj_ofReal, map_div₀, map_one, Complex.conj_ofNat] at hvb
  rw [← hvb] at e2
  constructor
  · have := F.c.1
    rw [← hc, ← v] at this
    exact_mod_cast this
  · rw [hc] at *
    set X := (ce μ (zt p) (zt p)⁻¹ w.Xs).re
    have : (gdot W.toScaled.χ W.toScaled.χ p : ℂ) = ((μ ^ 2 * X ^ 2 : ℝ) : ℂ) := by
      rw [g]; push_cast
      set A := ce μ (zt p) (zt p)⁻¹ (mc Dz w.ch)
      set B := ce μ (zt p) (zt p)⁻¹ (mc Dn w.ch)
      calc 2 * (A * B + B * A) = 4 * (A * B) * (zt p * (zt p)⁻¹) := by rw [zn]; ring
        _ = 4 * ((zt p * A) * ((zt p)⁻¹ * B)) := by ring
        _ = _ := by rw [← e1, ← e2]; ring
    exact_mod_cast this

end

end

end RV

end ExA

end KerrPerfectFluid
