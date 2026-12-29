import KerrSource.Core.Real.SurfaceEntries

/-! # Values of the entries of the rows on `S` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

open ModeAlg (rL)

/-- The facts that the conditions on `S` need; `n = z⁻¹`. -/
structure SF (w : St) (μ : ℝ) (z n : ℂ) (e : Mu Fld → ℂ) : Prop where
  cp : (starRingEnd ℂ) (e w.ba.p1') = e w.ba.p2' ∧ (starRingEnd ℂ) (e w.ba.q1') = e w.ba.q2'
  fp : z * e w.ba.p1' - n * e w.ba.p2' = (z - n) * (1 / 2 + e w.bhh)
  fq : z * e w.ba.q1' - n * e w.ba.q2' = (z - n) * (1 + 2 * e w.bS + e w.bhh + e (mc V w.bhh) + e (mc Vb w.bhh))
  cb : (starRingEnd ℂ) (e (mc V w.bhh)) = e (mc Vb w.bhh) ∧ (starRingEnd ℂ) (e w.bS) = e w.bS
  b : e w.bb = 1 / 2 + e w.bhh ∧ e (mc V w.bb) = 1 / 4 + (e (mc V w.bhh) + e w.bS)
  k : e w.kk = 1 / 2 + e w.ba.ka
  u : e (U1F + eps * w.uu) = eμ μ * e w.uu ∧ e (mc V (U1F + eps * w.uu)) = eμ μ * e (mc V w.uu)
  c : e w.ch = 0 ∧ e (mc V w.ch) = 1 / 2 * (μ * e w.Xs)
  im : (e w.rr).im = 0 ∧ (e w.bhh).im = 0 ∧ (e w.uu).im = 0 ∧ (e w.ba.ka).im = 0 ∧ (e w.al).im = 0 ∧ (e w.Xs).im = 0
  Vbh : e w.ba.Vbh = e (mc V w.bhh) + e w.bS

section

variable {t : ℝ} {w : St} {Z ν r : ℝ} {B0 : ℝ≥0} (hB : Bds w Z ν r B0) (hw : ∀ n, w.Sol t n) {μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z : ℂ} (hz : ‖z‖ = 1)
include hB h0 hμ hz

theorem ht_S : Ht (ra4 hB.ν0 hB.ν1) (ce μ z z⁻¹) := by
  have hn : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  exact ht_ce _ h0 hμ (by rw [hz]; norm_num) (by rw [hn]; norm_num) (by rw [norm_mul, hz, hn]; norm_num)

include hw

theorem bS_conj : (starRingEnd ℂ) (ce μ z z⁻¹ w.bS) = ce μ z z⁻¹ w.bS := by
  refine ce_S_conj _ (by norm_num) h0 hμ hz (bS4 hB) (bS4 hB) fun k d => ?_
  rw [St.bS, coeff_mc]
  exact (Core.V_S _ (hB.sym k).2.2.1.1 ((hw (k + 1)).bsS k (Nat.lt_succ_self k)) d).symm
theorem hs_conj : (starRingEnd ℂ) (ce μ z z⁻¹ w.hs) = z ^ 2 * ce μ z z⁻¹ w.hs := by
  have H := ht_S hB h0 hμ hz
  have e1 : z ^ 2 * ce μ z z⁻¹ w.hs = ce μ z z⁻¹ (K0 (ze ^ 2) * w.hs) := by
    rw [H.mul (mem_K0 _ _) (hs4 hB), show (K0 (ze ^ 2) : Mu Fld) = K0 ze ^ 2 from map_pow _ _ _, H.pow (mem_K0 _ _), ce_ze]
  rw [e1]
  refine ce_S_conj _ (by norm_num) h0 hμ hz (hs4 hB) (mul_mem (mem_K0 _ _) (hs4 hB)) fun k d => ?_
  have s : ∀ d, rL (-d) (V (PowerSeries.coeff k w.bs)) = rL d (V (PowerSeries.coeff k w.bs)) := fun d =>
    (Core.V_S _ (hB.sym k).2.2.1.1 ((hw (k + 1)).bsS k (Nat.lt_succ_self k)) d).symm
  rw [PowerSeries.coeff_C_mul, St.hs, coeff_mc, St.bS, coeff_mc, rL_ze2, rL_hs, rL_hs]
  by_cases hd : Even d
  · rw [ite_eq_left hd.neg, ite_eq_left (hd.add even_two), s, show -d - 2 = -(d + 2) by ring, s, show d + 2 - 2 = d by ring,
      show (1:ℝ) - ((d + 2 : ℤ) : ℝ) = -(1 - ((-d : ℤ) : ℝ)) by push_cast; ring, div_neg, ← neg_div, neg_sub]
  · rw [ite_eq_right (by rwa [even_neg]), ite_eq_right (fun h => hd (by simpa using h.sub even_two))]

theorem sfacts : SF w μ z z⁻¹ (ce μ z z⁻¹) := by
  have H := ht_S hB h0 hμ hz
  have hc : (starRingEnd ℂ) z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  have z0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  have zn : z * z⁻¹ = 1 := mul_inv_cancel₀ z0
  have cj : ∀ {F G : Mu Fld}, Sw F G → (starRingEnd ℂ) (ce μ z z⁻¹ F) = ce μ z z⁻¹ G := fun s => by
    have := ce_conj s μ z
    rwa [hc] at this
  have im : ∀ {F : Mu Fld}, Sw F F → (ce μ z z⁻¹ F).im = 0 := fun s => Complex.conj_eq_iff_im.1 (cj s)
  have hc' : (starRingEnd ℂ) z⁻¹ = z := by rw [← hc, Complex.conj_conj]
  have K : ∀ G : Fld, K0 G ∈ SA (ra4 hB.ν0 hB.ν1) := fun G => mem_K0 _ G
  have c : ∀ x : ℝ, cF x ∈ SA (ra4 hB.ν0 hB.ν1) := fun x => mem_cF _ x
  have et2 : ce μ z z⁻¹ (K0 (et ^ 2)) = z⁻¹ ^ 2 := by rw [show (K0 (et ^ 2) : Mu Fld) = K0 et ^ 2 from map_pow _ _ _, H.pow (K _), ce_et]
  have ze2 : ce μ z z⁻¹ (K0 (ze ^ 2)) = z ^ 2 := by rw [show (K0 (ze ^ 2) : Mu Fld) = K0 ze ^ 2 from map_pow _ _ _, H.pow (K _), ce_ze]
  have rh : ce μ z z⁻¹ (K0 rhF) = 1 := by rw [ce_rh H, zn]
  have p1 : ce μ z z⁻¹ w.ba.p1' = 3 / 4 + 1 / 4 * z⁻¹ ^ 2 + ce μ z z⁻¹ w.hz + ce μ z z⁻¹ w.hs := by
    show ce μ z z⁻¹ (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w.hz + w.hs) = _
    rw [H.add (add_mem (add_mem (c _) (mul_mem (c _) (K _))) (hz4 hB)) (hs4 hB), H.add (add_mem (c _) (mul_mem (c _) (K _))) (hz4 hB),
      H.add (c _) (mul_mem (c _) (K _)), H.mul (c _) (K _), H.cF, H.cF, et2]
    push_cast; ring
  have p2 : ce μ z z⁻¹ w.ba.p2' = 3 / 4 + 1 / 4 * z ^ 2 + ce μ z z⁻¹ w.hn + z ^ 2 * ce μ z z⁻¹ w.hs := by
    show ce μ z z⁻¹ (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + w.hn + K0 (ze ^ 2) * w.hs) = _
    rw [H.add (add_mem (add_mem (c _) (mul_mem (c _) (K _))) (hn4 hB)) (mul_mem (K _) (hs4 hB)), H.add (add_mem (c _) (mul_mem (c _) (K _))) (hn4 hB),
      H.add (c _) (mul_mem (c _) (K _)), H.mul (c _) (K _), H.mul (K _) (hs4 hB), H.cF, H.cF, ze2]
    push_cast; ring
  have mz := to54 hB (Dzz5 hB)
  have mn := to54 hB (Dnn5 hB)
  have q1 : ce μ z z⁻¹ w.ba.q1' = 3 / 4 - 1 / 4 * z⁻¹ ^ 2 + ce μ z z⁻¹ (mc Dz (K0 ze * w.hz)) + (1 - z⁻¹ ^ 2) * ce μ z z⁻¹ w.bS := by
    show ce μ z z⁻¹ (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * w.hz) + (1 - K0 (et ^ 2)) * w.bS) = _
    have m := sub_mem (one_mem _) (K (et ^ 2))
    rw [H.add (add_mem (sub_mem (c _) (mul_mem (c _) (K _))) mz) (mul_mem m (bS4 hB)), H.add (sub_mem (c _) (mul_mem (c _) (K _))) mz,
      H.sub (c _) (mul_mem (c _) (K _)), H.mul (c _) (K _), H.mul m (bS4 hB), H.sub (one_mem _) (K _), H.one, H.cF, H.cF, et2]
    push_cast; ring
  have q2 : ce μ z z⁻¹ w.ba.q2' = 3 / 4 - 1 / 4 * z ^ 2 + ce μ z z⁻¹ (mc Dn (K0 et * w.hn)) + (1 - z ^ 2) * ce μ z z⁻¹ w.bS := by
    show ce μ z z⁻¹ (cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * w.hn) + (1 - K0 (ze ^ 2)) * w.bS) = _
    have m := sub_mem (one_mem _) (K (ze ^ 2))
    rw [H.add (add_mem (sub_mem (c _) (mul_mem (c _) (K _))) mn) (mul_mem m (bS4 hB)), H.add (sub_mem (c _) (mul_mem (c _) (K _))) mn,
      H.sub (c _) (mul_mem (c _) (K _)), H.mul (c _) (K _), H.mul m (bS4 hB), H.sub (one_mem _) (K _), H.one, H.cF, H.cF, ze2]
    push_cast; ring
  have mb := (bhh4 hB).1.1
  have mv := (bhh4 hB).2.1
  have mvb := (bhh4 hB).2.2.1
  have mbs := (bs4 hB).1.1
  have I1 : (z - z⁻¹) * ce μ z z⁻¹ w.bhh = z * ce μ z z⁻¹ w.hz - z⁻¹ * ce μ z z⁻¹ w.hn := by
    have := congrArg (ce μ z z⁻¹) (harm_id w).2.2.2.2.2.1
    rwa [H.mul (sub_mem (K _) (K _)) mb, H.sub (K _) (K _), H.sub (mul_mem (K _) (hz4 hB)) (mul_mem (K _) (hn4 hB)), H.mul (K _) (hz4 hB),
      H.mul (K _) (hn4 hB), ce_ze, ce_et] at this
  have I2 : (z - z⁻¹) * (ce μ z z⁻¹ w.bhh + ce μ z z⁻¹ (mc V w.bhh) + ce μ z z⁻¹ (mc Vb w.bhh)) =
      z * ce μ z z⁻¹ (mc Dz (K0 ze * w.hz)) - z⁻¹ * ce μ z z⁻¹ (mc Dn (K0 et * w.hn)) := by
    have := congrArg (ce μ z z⁻¹) (bhh_rad w)
    rwa [H.mul (sub_mem (K _) (K _)) (add_mem (add_mem mb mv) mvb), H.sub (K _) (K _), H.add (add_mem mb mv) mvb, H.add mb mv,
      H.sub (mul_mem (K _) mz) (mul_mem (K _) mn), H.mul (K _) mz, H.mul (K _) mn, ce_ze, ce_et] at this
  have bs0 : ce μ z z⁻¹ w.bs = 0 := ce_S_zero _ (by norm_num) h0 hμ hz mbs fun k => (hw (k + 1)).bsS k (Nat.lt_succ_self k)
  have sY : ∀ k, _ := fun k => (hw (k + 1)).sym k (Nat.lt_succ_self k)
  have sbh : Sw w.bhh w.bhh := Sw.dv_ _
  have ska : Sw w.ba.ka w.ba.ka := by
    have h1 := ((Sw.K SwF.ze).mul (sw_hz w)).DzDn
    have h2 := h1.add h1.symm
    rw [add_comm (mc Dn _)] at h2
    exact ((Sw.const _).mul h2).add (sw_of fun k => (hB.sym k).2.2.2.1)
  have mka : w.ba.ka ∈ SA (ra4 hB.ν0 hB.ν1) := add_mem (to54 hB (kah5 hB)) (to4 hB (fin6 hB hB.i.2.2.2.1))
  have K2 := pow_mem (K rhF) 2
  have mu1 := (uu4 hB).1.1
  have mu2 := (uu4 hB).2.1
  have E0 := ce_eps H
  have c34 : (starRingEnd ℂ) (3 / 4) = 3 / 4 := by
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  have c14 : (starRingEnd ℂ) (1 / 4) = 1 / 4 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨cj sbh.VVb, bS_conj hB hw h0 hμ hz⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨im (sw_of fun k => (sY k).2.2.2.2.2.2), im sbh,
    im (sw_uu (sw_of fun k => (hB.sym k).2.2.2.2)), im ska, im (sw_of fun k => (hB.sym k).2.1), im (sw_of fun k => (sY k).2.2.2.2.2.1)⟩,
    H.add mv (bS4 hB)⟩
  · rw [p1, p2, map_add, map_add, map_add, map_mul, map_pow, hc', cj (sw_hz w), hs_conj hB hw h0 hμ hz, c34, c14]
  · rw [q1, q2, map_add, map_add, map_sub, map_mul, map_mul, map_sub, map_pow, map_one, hc', cj ((Sw.K SwF.ze).mul (sw_hz w)).DzDn,
      bS_conj hB hw h0 hμ hz, c34, c14]
  · rw [p1, p2]
    linear_combination (-1 : ℂ) * I1 + (1 / 4 * (z⁻¹ - z) - z * ce μ z z⁻¹ w.hs) * zn
  · rw [q1, q2]
    linear_combination (-1 : ℂ) * I2 + (-(1 / 4) * (z⁻¹ - z) - ce μ z z⁻¹ w.bS * (z⁻¹ - z)) * zn
  · rw [St.bb, H.add (add_mem (mem_be1 _) mb) mbs, H.add (mem_be1 _) mb, bs0, be1, H.sub (mul_mem (c _) (K _)) (mul_mem (c _) K2),
      H.mul (c _) (K _), H.mul (c _) K2, H.pow (K _), rh, H.cF, H.cF]
    push_cast; ring
  · have m1 := mul_mem (c (3 / 4)) (K rhF)
    have m2 := mul_mem (c (1 / 2)) K2
    rw [St.bb, mV_add, mV_add, mV_be1, H.add (add_mem (sub_mem m1 m2) mv) (bs4 hB).2.1, H.add (sub_mem m1 m2) mv, H.sub m1 m2,
      H.mul (c _) (K _), H.mul (c _) K2, H.pow (K _), rh, H.cF, H.cF, St.bS]
    push_cast; ring
  · have e : w.kk = be1 + w.ba.ka := add_assoc _ _ _
    rw [e, H.add (mem_be1 _) mka, be1, H.sub (mul_mem (c _) (K _)) (mul_mem (c _) K2),
      H.mul (c _) (K _), H.mul (c _) K2, H.pow (K _), rh, H.cF, H.cF]
    push_cast; ring
  · have m1 := mul_mem (c (9 / 10)) (K rhF)
    have m2 := mul_mem (c (9 / 20)) K2
    rw [H.add (mem_U1 _) (mul_mem (mem_eps _) mu1), H.mul (mem_eps _) mu1, E0, U1F, H.sub (sub_mem m1 m2) (c _), H.sub m1 m2,
      H.mul (c _) (K _), H.mul (c _) K2, H.pow (K _), rh, H.cF, H.cF]
    push_cast; ring
  · have m1 := mul_mem (c (9 / 10)) (K rhF)
    have m2 := mul_mem (c (9 / 10)) K2
    rw [mV_add, mV_eps, mV_U1, H.add (sub_mem m1 m2) (mul_mem (mem_eps _) mu2), H.mul (mem_eps _) mu2, E0, H.sub m1 m2,
      H.mul (c _) (K _), H.mul (c _) K2, H.pow (K _), rh, H.cF]
    push_cast; ring
  · exact ce_S_zero _ (by norm_num) h0 hμ hz (ch4 hB).1.1 fun k => (hw (k + 1)).chS k (Nat.lt_succ_self k)
  · have mX := to4 hB (fin6 hB hB.b.1)
    have m1 := mul_mem (mul_mem (c (1 / 2)) (mem_mu (ra4 hB.ν0 hB.ν1))) mX
    have := ce_S_zero _ (by norm_num) h0 hμ hz (sub_mem (ch4 hB).2.1 m1) fun k => (hw (k + 1)).bch k (Nat.lt_succ_self k)
    rw [H.sub (ch4 hB).2.1 m1, H.mul (mul_mem (c _) (mem_mu _)) mX, H.mul (c _) (mem_mu _), H.cF, ce_mu] at this
    rw [sub_eq_zero.1 this]; push_cast; ring

end

end

end RV

end ExA

end KerrPerfectFluid
