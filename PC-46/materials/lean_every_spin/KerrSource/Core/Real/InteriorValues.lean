import KerrSource.Core.Real.InteriorEntries

/-! # The entries of the rows in the interior are the values of `Data` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

theorem seg_le {x s : ℝ} (hs : s ∈ uIcc 0 x) : |s| ≤ |x| := by
  have := abs_sub_left_of_mem_uIcc hs
  simpa using this

/-- The real functions satisfy `SReg`. -/
theorem sreg {t μ : ℝ} {w : St} {Z ν r : ℝ} {B0 : ℝ≥0} (hB : Bds w Z ν r B0) {C : ℝ} {W : ExB.Raw} {au : ExB.Arr} (ok : W.Ok C (3 / 2) r)
    (rv : RVal t w μ r W au) (h0 : 0 < μ) (hμ : μ ≤ ν) {M T : ℝ} (hM : M = (Nl (3 / 4 * r) ν (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t))).toReal)
    (hT : T = |C| + B0 + M + 1) (h1 : μ ≤ 1 / (20 * T)) {p : Pt} (hy : 0 < p.1) (hp : p.1 + p.2 ^ 2 < 1) :
    SReg W.toScaled (eμ μ) (∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th) (ExB.ev au)
      (le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t))) (le_ μ (w.L1 t)) p := by
  have hr := hB.r0
  have M0 : 0 ≤ M := hM ▸ ENNReal.toReal_nonneg
  have B00 : (0:ℝ) ≤ B0 := B0.2
  have T1 : 1 ≤ T := by rw [hT]; linarith [abs_nonneg C]
  have hT1 : μ * T ≤ 1 / 20 := by
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have m1 : μ ≤ 1 / 20 := by nlinarith
  obtain ⟨e0, e1, e2, e3, e4⟩ := eμ_bd h0 m1
  have tC : μ * |C| ≤ 1 / 20 := (mul_le_mul_of_nonneg_left (by rw [hT]; linarith) h0.le).trans hT1
  have tB : μ * B0 ≤ 1 / 20 := (mul_le_mul_of_nonneg_left (by rw [hT]; linarith [abs_nonneg C]) h0.le).trans hT1
  have tM : μ * M ≤ 1 / 20 := (mul_le_mul_of_nonneg_left (by rw [hT]; linarith [abs_nonneg C]) h0.le).trans hT1
  have s0 : |p.1 * ExB.ev W.χ p| ≤ r / 2 := ok.range p ⟨hy.le, hp.le⟩
  have hsub : uIcc 0 (p.1 * W.toScaled.χ p) ⊆ {s | |s| < 3 / 4 * r} := fun s hs =>
    ((seg_le hs).trans s0).trans_lt (by linarith)
  have op : IsOpen {s : ℝ | |s| < 3 / 4 * r} := isOpen_lt (by fun_prop) continuous_const
  have nb := op.mem_nhdsSet.2 hsub
  have fQ := (laws_fin hB t (s := 3 / 4 * r) (by positivity) (by linarith)).2.2.1
  refine ⟨e0, by linarith, ?_, ⟨ev_sm rv.u.2.1 hy.le hp.le, ev_sm rv.a.1 hy.le hp.le, ev_sm rv.b.1 hy.le hp.le, ev_sm rv.k.1 hy.le hp.le,
    ev_sm rv.ch.1 hy.le hp.le⟩, fun s hs => ?_, ?_, ?_, ?_⟩
  · have o : IsOpen {x : Pt | 0 < x.1 ∧ x.1 + x.2 ^ 2 < 1} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (f := fun x : Pt => x.1 + x.2 ^ 2) (by fun_prop) continuous_const)
    filter_upwards [o.mem_nhds ⟨hy, hp⟩] with x hx
    have H := ht_pt (ra4 hB.ν0 hB.ν1) (by norm_num) h0.le hμ hx.1.le hx.2.le
    have a := (rv.u.1.2 x hx.1.le hx.2.le).1
    have b := (rv.u.2.2 x hx.1.le hx.2.le).1
    have c : ce μ (zt x) (zc x) (U1F + eps * w.uu) = ((U1r x + eμ μ * ExB.ev au x : ℝ) : ℂ) := by
      rw [H.add (U14 hB).1.1 (mul_mem (mem_eps _) (uu4 hB).1.1), H.mul (mem_eps _) (uu4 hB).1.1, val_U1 H hx.1.le, ce_eps H, ← b]
      push_cast; rfl
    have d := a.trans c
    exact_mod_cast d
  · obtain ⟨a, b, -⟩ := law_pack hr h0.le hμ (L1_fin hB t) (Qp_fin hB t) (Ls := W.toScaled.L) rv.l (x := s) ((hsub hs).trans (by linarith))
    exact ⟨b, a⟩
  · filter_upwards [nb] with s hs
    have hs' : |s| < 3 / 4 * r := hs
    refine ⟨?_, q2_val rv (hs'.le.trans (by linarith))⟩
    have a := th_bd hB h0.le hμ
    have b := le_bd (by positivity) h0.le hμ fQ hs'.le
    rw [← hM] at b
    set θ := ∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th
    set q := le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) s
    have c : 9 / 10 ≤ Real.exp (-eμ μ) := by linarith [Real.add_one_le_exp (-eμ μ)]
    have d : |eμ μ ^ 3 * θ| ≤ 1 / 20 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul e4 a (abs_nonneg _) h0.le).trans tB
    have f : |eμ μ ^ 2 * q| ≤ 1 / 20 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact (mul_le_mul e3 b (abs_nonneg _) h0.le).trans tM
    have d' := (abs_le.1 d).1
    have f' := (abs_le.1 f).1
    nlinarith
  · filter_upwards [nb] with s hs
    exact rv.l s (hs.le.trans (by linarith))
  · have hb := box_of hy.le hp.le
    have a := (ExB.ev_abs_le ok.hb.1 hb.1.le hb.2.le).trans (ok.hb.2.trans (le_abs_self C))
    show |eμ μ ^ 2 * ExB.ev W.b p| < 1
    rw [abs_mul, abs_of_pos (by positivity)]
    exact ((mul_le_mul e3 a (abs_nonneg _) h0.le).trans tC).trans_lt (by norm_num)

/-- The entries have the values `IVal`. -/
theorem ival {t μ : ℝ} {w : St} {Z ν r : ℝ} {B0 : ℝ≥0} (hB : Bds w Z ν r B0) {C : ℝ} {W : ExB.Raw} {au : ExB.Arr} (ok : W.Ok C (3 / 2) r)
    (rv : RVal t w μ r W au) (h0 : 0 < μ) (hμ : μ ≤ ν) (h1 : μ < 1) {p : Pt} (hy : 0 < p.1) (hp : p.1 + p.2 ^ 2 < 1) :
    IVal W.toScaled (eμ μ) (∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th) (ExB.ev au)
      (le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t))) (le_ μ (w.L1 t)) p (xI t w μ W.toScaled (ExB.ev au) p) := by
  have s0 : |p.1 * ExB.ev W.χ p| ≤ r / 2 := ok.range p ⟨hy.le, hp.le⟩
  obtain ⟨-, -, a, b, c, d⟩ := law_pack hB.r0 h0.le hμ (L1_fin hB t) (Qp_fin hB t) (Ls := W.toScaled.L) rv.l (x := p.1 * W.toScaled.χ p)
    (lt_of_le_of_lt s0 (half_lt_self hB.r0))
  exact {
    c := ⟨rfl, by show 0 < 1 - μ ^ 2; nlinarith, by show (1 - μ ^ 2) ^ 2 = 1 - 16 * eμ μ / 5; rw [eμ]; ring, rfl, rfl⟩
    v := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    l := ⟨rfl, a.symm, rfl, b.symm, c, d⟩
    ga := ⟨rfl, rfl, rfl, rfl⟩
    gb := ⟨rfl, rfl, rfl, rfl⟩
    gU := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    gy := ⟨rfl, rfl⟩
    y1 := ⟨rfl, rfl, rfl, rfl⟩
    la := by simp only [xI]; norm_num }

theorem vals_int' (t : ℝ) (w : St) (hw : ∀ n, w.Sol t n) (Z ν r : ℝ) (B0 : ℝ≥0) (hB : Bds w Z ν r B0) (C : ℝ) :
    ∃ ν1 : ℝ, 0 < ν1 ∧ ν1 < ν ∧ ∀ μ, 0 < μ → μ ≤ ν1 → ∀ (W : ExB.Raw) (au : ExB.Arr), W.Ok C (3 / 2) r → RVal t w μ r W au →
    ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 → ∃ (th : ℝ) (uf : Pt → ℝ) (Qf L1f : ℝ → ℝ) (x : IA ℝ),
      SReg W.toScaled (eμ μ) th uf Qf L1f p ∧ IVal W.toScaled (eμ μ) th uf Qf L1f p x ∧
      ∀ i, Tendsto (fun K => x.rows K i) atTop (𝓝 0) := by
  obtain ⟨ν', p', l', lh, hI⟩ := eps_small hB.ν0 hB.ν1 (bb4 hB).1.1
  have hr4 := ra4 p' (l'.trans hB.ν1)
  have mem' : RealEv.IAf (· ∈ SA hr4) (w.ia t) := iaf_mono (fun F hF => mem_mono _ hr4 le_rfl le_rfl l' hF) (ia_mem hB t)
  obtain ⟨B1, HB⟩ := ia_ub mem'
  obtain ⟨M, hM⟩ : ∃ M, M = (Nl (3 / 4 * r) ν (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t))).toReal := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = |C| + B0 + M + 1 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := hM ▸ ENNReal.toReal_nonneg
  have B00 : (0:ℝ) ≤ B0 := B0.2
  have T1 : 1 ≤ T := by rw [hT]; linarith [abs_nonneg C]
  refine ⟨min (ν' / 2) (1 / (20 * T)), lt_min (half_pos p') (by positivity), (min_le_left _ _).trans_lt ((half_lt_self p').trans_le l'),
    fun μ m0 m1 W au ok rv p hy hp => ⟨_, _, _, _, xI t w μ W.toScaled (ExB.ev au) p, sreg hB ok rv m0 ?_ hM hT (m1.trans (min_le_right _ _)) hy hp,
      ival hB ok rv m0 ?_ ?_ hy hp, fun i => ?_⟩⟩
  all_goals have l1 : μ < ν' := (m1.trans (min_le_left _ _)).trans_lt (half_lt_self p')
  · exact l1.le.trans l'
  · exact l1.le.trans l'
  · linarith
  · have a := zt_norm hy.le hp.le
    have b : ‖zc p‖ ≤ 1 := by rwa [RCLike.norm_conj]
    have T := int_van hr4 w hw B1 HB hI m0.le l1 (z := zt p) (n := zc p) (a.trans (by norm_num)) (b.trans (by norm_num))
      (by rw [norm_mul]; exact (mul_le_one₀ a (norm_nonneg _) b).trans (by norm_num)) i
    rw [← xI_map hB rv m0 (l1.le.trans l') hy hp] at T
    have T' := (Complex.continuous_re.tendsto 0).comp T
    rw [Complex.zero_re] at T'
    refine T'.congr fun K => ?_
    simp only [Function.comp_apply]
    rw [IA.rows_map]
    rfl

end

end RV

end ExA

end KerrPerfectFluid
