import KerrSource.Core.Real.FieldBounds

/-! # The conformal map on `S` at a real `μ` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.deprecated false

noncomputable section

open Ids

namespace RealRaw

theorem rS_smul (c : ℝ) (F : Fld) (d : ℤ) : rS (algebraMap ℝ Fld c * F).1 d = c * rS F.1 d := by
  rw [rS_eq, rS_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← Algebra.smul_def]
  show cf (c • F.1) _ _ = _
  rw [cf_smul]
theorem rS_alg (c : ℝ) (d : ℤ) : rS (algebraMap ℝ Fld c).1 d = if d = 0 then c else 0 := by
  rw [rS_eq, tsum_eq_single 0]
  · show cf (algebraMap ℝ FR c) _ _ = _
    rw [cf_alg]; congr 1; rw [eq_iff_iff]; omega
  · intro m hm
    show cf (algebraMap ℝ FR c) _ _ = _
    rw [cf_alg, if_neg (by omega)]
theorem rS_et (F : Fld) (d : ℤ) : rS (et * F).1 d = rS F.1 (d - 1) := by
  rw [rS_eq, rS_eq]
  show ∑' m : ℕ, cf (etR * F.1) _ _ = _
  by_cases hd : 1 ≤ d
  · refine tsum_congr fun m => ?_
    rw [show m + d.toNat = m + (d - 1).toNat + 1 by omega, cf_et_succ, show (-d).toNat = (-(d - 1)).toNat by omega]
  · have hs := rS_sm (et * F).2 d
    have hs' : Summable fun m : ℕ => cf (etR * F.1) (m + (-d).toNat) (m + d.toNat) := hs.congr fun m => by
      show (if 0 ≤ d then cf (etR * F.1) _ _ else cf (etR * F.1) _ _) = _
      split
      · rw [show (-d).toNat = 0 by omega, add_zero]
      · rw [show d.toNat = 0 by omega, add_zero]
    rw [hs'.tsum_eq_zero_add, show 0 + d.toNat = 0 by omega, cf_et_zero, zero_add]
    refine tsum_congr fun m => ?_
    rw [show m + 1 + d.toNat = m + (d - 1).toNat + 1 by omega, cf_et_succ, show m + 1 + (-d).toNat = m + (-(d - 1)).toNat by omega]
theorem rS_et2 (F : Fld) (d : ℤ) : rS (et ^ 2 * F).1 d = rS F.1 (d - 2) := by
  rw [sq, mul_assoc, rS_et, rS_et]; congr 1; ring
theorem rS_z (p : ℝ[X]) (d : ℤ) : rS (Dz (ze * aeval (ze ^ 2) p)).1 d = (1 - d) * rS (aeval (ze ^ 2) p : Fld).1 d := by
  rw [rS_eq, rS_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  show cf (DzR (zeR * _)) _ _ = _
  rw [DzR, cf_mkF, cf_ze_succ, cf_z]
  split
  · next h =>
    have e : ((m + (-d).toNat : ℕ) : ℤ) = -d := by omega
    have e' : ((m + (-d).toNat : ℕ) : ℝ) = -d := by exact_mod_cast e
    rw [e']; ring
  · rw [mul_zero, mul_zero]
/-- `f' = (z f)'` on `S`, coefficient by coefficient. -/
theorem rS_bd (w : St) (h : Sy w.bs) (k : ℕ) (d : ℤ) :
    rS (PowerSeries.coeff k w.ba.q1').1 d = (1 - d) * rS (PowerSeries.coeff k w.ba.p1').1 d := by
  have eC : ∀ a : Fld, PowerSeries.coeff k (K0 a) = if k = 0 then a else 0 := fun a => PowerSeries.coeff_C _ _
  have hp : PowerSeries.coeff k w.ba.p1' = PowerSeries.coeff k (K0 (algebraMap ℝ Fld (3 / 4) + algebraMap ℝ Fld (1 / 4) * et ^ 2)) +
      aeval (ze ^ 2) (PowerSeries.coeff k w.hh) + hsL (PowerSeries.coeff k w.bS) := by
    show PowerSeries.coeff k (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w.hz + w.hs) = _
    rw [map_add, map_add, St.hz, St.hs, coeff_mc, coeff_mc, cF, cF, ← map_mul, ← map_add]
  have hq : PowerSeries.coeff k w.ba.q1' = PowerSeries.coeff k (K0 (algebraMap ℝ Fld (3 / 4) - algebraMap ℝ Fld (1 / 4) * et ^ 2)) +
      Dz (ze * aeval (ze ^ 2) (PowerSeries.coeff k w.hh)) + (PowerSeries.coeff k w.bS - et ^ 2 * PowerSeries.coeff k w.bS) := by
    show PowerSeries.coeff k (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * w.hz) + (1 - K0 (et ^ 2)) * w.bS) = _
    rw [map_add, map_add, sub_mul, one_mul, map_sub _ w.bS, coeff_K0, coeff_mc, coeff_K0, St.hz, coeff_mc, cF, cF, ← map_mul, ← map_sub]
  have hb : ∀ d : ℤ, ¬ Even d → rS (PowerSeries.coeff k w.bS).1 d = 0 := fun d hd => by
    rw [rS_eq]
    refine (tsum_congr fun m => ?_).trans tsum_zero
    rw [St.bS, coeff_mc]
    show cf (VR _) _ _ = 0
    rw [VR, cf_mkF, (h k).2, mul_zero]
    rw [Int.not_even_iff_odd] at hd
    obtain ⟨n, hn⟩ := hd
    exact ⟨m + n.natAbs - (if n < 0 then 1 else 0), by split <;> omega⟩
  rw [hp, hq, rS_add, rS_add, rS_add, rS_add, rS_sub, rS_et2, rS_z]
  have e1 : rS (PowerSeries.coeff k (K0 (algebraMap ℝ Fld (3 / 4) - algebraMap ℝ Fld (1 / 4) * et ^ 2))).1 d =
      (1 - d) * rS (PowerSeries.coeff k (K0 (algebraMap ℝ Fld (3 / 4) + algebraMap ℝ Fld (1 / 4) * et ^ 2))).1 d := by
    rw [eC, eC]
    split
    · have e2 : (et ^ 2 : Fld) = et ^ 2 * algebraMap ℝ Fld 1 := by rw [map_one, mul_one]
      rw [rS_sub, rS_add, rS_smul, rS_alg, e2, rS_et2, rS_alg]
      by_cases h0 : d = 0
      · subst h0; norm_num
      · by_cases h2 : d = 2
        · subst h2; norm_num
        · rw [if_neg h0, if_neg (by omega)]; ring
    · have := rS_alg 0 d
      rw [map_zero] at this; rw [this]; simp
  have e3 : rS (PowerSeries.coeff k w.bS).1 d - rS (PowerSeries.coeff k w.bS).1 (d - 2) = (1 - d) * rS (hsL (PowerSeries.coeff k w.bS)).1 d := by
    show _ = (1 - (d:ℝ)) * rS (hsR _) d
    rw [rS_hs]
    split
    · next hd =>
      have : (1 - (d:ℝ)) ≠ 0 := by
        have : (1 - d) ≠ 0 := by obtain ⟨n, hn⟩ := hd; omega
        exact_mod_cast this
      field_simp
    · next hd => rw [hb d hd, hb (d - 2) (by rwa [Int.even_sub, iff_true_right (by decide)])]; ring
  rw [e1, e3]; ring

/-! ## Membership -/

/-- The part of `Bds` that is used here. -/
structure Bd1 (w : St) (Z ν : ℝ) (B0 : ℝ≥0) : Prop where
  hZ : 6 ≤ Z
  ν0 : 0 < ν
  ν1 : ν ≤ 1
  i : Nq 6 Z ν w.ch ≤ B0 ∧ Nq 6 Z ν w.al ≤ B0 ∧ Nq 6 Z ν w.bs ≤ B0 ∧ Nq 6 Z ν w.ks ≤ B0 ∧ Nq 6 Z ν w.vs ≤ B0
  h : Nq 6 Z ν w.hz ≤ B0 ∧ Nq 6 Z ν w.hn ≤ B0
  sym : ∀ k, Sym (PowerSeries.coeff k w.ch) ∧ Sym (PowerSeries.coeff k w.al) ∧ Sym (PowerSeries.coeff k w.bs) ∧
    Sym (PowerSeries.coeff k w.ks) ∧ Sym (PowerSeries.coeff k w.vs)
theorem Ra43 {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1) : Ra 4 3 ν := ⟨by norm_num, by norm_num, by norm_num, h0, h1⟩
theorem Ra13 {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1) : Ra 1 3 ν := ⟨by norm_num, by norm_num, by norm_num, h0, h1⟩

section mem

variable {w : St} {Z ν : ℝ} {B0 : ℝ≥0} (hB : Bd1 w Z ν B0)
include hB

theorem m43 {F : Mu Fld} (hF : Nq 6 Z ν F ≤ B0) : F ∈ SA (Ra43 hB.ν0 hB.ν1) :=
  ((Nq_mono (by norm_num) (by norm_num) (by norm_num) (by linarith [hB.hZ]) hB.ν0.le F).trans hF).trans_lt ENNReal.coe_lt_top
theorem m43D {F : Mu Fld} (hF : Nq 6 Z ν F < ⊤) (D : Fld →ₗ[ℝ] Fld) (hD : D = V ∨ D = Vb ∨ D = Dz ∨ D = Dn ∨ D = dv) :
    mc D F ∈ SA (Ra43 hB.ν0 hB.ν1) := by
  obtain ⟨C, hC⟩ := Nq_ops (q := 6) (Z := Z) (q' := 4) (Z' := 3) (by norm_num) (by norm_num) (by norm_num) (by linarith [hB.hZ]) (by norm_num)
  refine (hC ν hB.ν0.le F D ?_).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hF)
  tauto
theorem Ra6 : Ra 6 Z ν := ⟨by norm_num, by nlinarith [hB.hZ], by linarith [hB.hZ], hB.ν0, hB.ν1⟩
theorem mFh : w.Fh ∈ SA (Ra43 hB.ν0 hB.ν1) := add_mem (m43 hB hB.h.1) (m43 hB hB.h.2)
theorem m_uu : w.uu ∈ SA (Ra43 hB.ν0 hB.ν1) := add_mem (mul_mem (m_cF _ _) (mul_mem (m_K0 _ _) (mFh hB))) (m43 hB hB.i.2.2.2.2)
theorem m_z6 : K0 ze * w.hz ∈ SA (Ra6 hB) := mul_mem (m_K0 _ _) (hB.h.1.trans_lt ENNReal.coe_lt_top)
theorem m_n6 : K0 et * w.hn ∈ SA (Ra6 hB) := mul_mem (m_K0 _ _) (hB.h.2.trans_lt ENNReal.coe_lt_top)
omit hB in
theorem m_be1 {q Z ν : ℝ} (h : Ra q Z ν) : be1 ∈ SA h := sub_mem (mul_mem (m_cF _ _) (m_K0 _ _)) (mul_mem (m_cF _ _) (pow_mem (m_K0 _ _) 2))
theorem m_bb : w.bb ∈ SA (Ra43 hB.ν0 hB.ν1) := by
  have h1 : w.bhh ∈ SA (Ra43 hB.ν0 hB.ν1) := m43D hB (sub_mem (m_n6 hB) (m_z6 hB) : K0 et * w.hn - K0 ze * w.hz ∈ SA (Ra6 hB)) dv (by tauto)
  exact add_mem (add_mem (m_be1 _) h1) (m43 hB hB.i.2.2.1)
theorem m_kk : w.kk ∈ SA (Ra43 hB.ν0 hB.ν1) := by
  have h1 : w.kah ∈ SA (Ra43 hB.ν0 hB.ν1) := mul_mem (m_cF _ _) (add_mem (m43D hB (m_z6 hB) Dz (by tauto)) (m43D hB (m_n6 hB) Dn (by tauto)))
  exact add_mem (add_mem (m_be1 _) h1) (m43 hB hB.i.2.2.2.1)
theorem m_u2 : U1F + eps * w.uu ∈ SA (Ra43 hB.ν0 hB.ν1) :=
  add_mem (sub_mem (sub_mem (mul_mem (m_cF _ _) (m_K0 _ _)) (mul_mem (m_cF _ _) (pow_mem (m_K0 _ _) 2))) (m_cF _ _))
    (mul_mem (m_eps _) (m_uu hB))
theorem m13 {F : Mu Fld} (hF : F ∈ SA (Ra43 hB.ν0 hB.ν1)) : F ∈ SA (Ra13 hB.ν0 hB.ν1) :=
  (Nq_mono (by norm_num) (by norm_num) (by norm_num) le_rfl hB.ν0.le F).trans_lt hF
theorem m_bS : w.bS ∈ SA (Ra13 hB.ν0 hB.ν1) := m13 hB (m43D hB (hB.i.2.2.1.trans_lt ENNReal.coe_lt_top) V (by tauto))
theorem m_hs : w.hs ∈ SA (Ra13 hB.ν0 hB.ν1) :=
  (Nq_hs ν hB.ν0.le w.bS).trans_lt (ENNReal.mul_lt_top (by norm_num) (m_bS hB))
theorem m_p1 : w.ba.p1' ∈ SA (Ra13 hB.ν0 hB.ν1) :=
  add_mem (add_mem (add_mem (m_cF _ _) (mul_mem (m_cF _ _) (m_K0 _ _))) (m13 hB (m43 hB hB.h.1))) (m_hs hB)
theorem m_q1 : w.ba.q1' ∈ SA (Ra13 hB.ν0 hB.ν1) :=
  add_mem (add_mem (sub_mem (m_cF _ _) (mul_mem (m_cF _ _) (m_K0 _ _))) (m13 hB (m43D hB (m_z6 hB) Dz (by tauto))))
    (mul_mem (sub_mem (one_mem _) (m_K0 _ _)) (m_bS hB))

end mem

/-- **The conformal map.** -/
theorem conf {w : St} {Z ν : ℝ} {B0 : ℝ≥0} (hB : Bd1 w Z ν B0) : ∃ C : ℝ, ∀ μ, 0 < μ → μ ≤ ν → ∃ A A' : ℕ → ℝ,
    (ExB.WS1 3 A ∧ ExB.wn1 3 A ≤ C) ∧ (ExB.WS1 3 A' ∧ ExB.wn1 3 A' ≤ C) ∧
    ∀ z : ℂ, ‖z‖ = 1 → (∑' k : ℕ, (A k : ℂ) * z ^ k) + (∑' k : ℕ, (A' k : ℂ) * z⁻¹ ^ k) = z * ce μ z z⁻¹ w.ba.p1' ∧
      (∑' k : ℕ, (k * A k : ℂ) * z ^ k) - (∑' k : ℕ, (k * A' k : ℂ) * z⁻¹ ^ k) = z * ce μ z z⁻¹ w.ba.q1' := by
  refine ⟨3 * (Nq 1 3 ν w.ba.p1').toReal, fun μ h0 hμ => ?_⟩
  obtain ⟨p1, p2, p3⟩ := lc_laws (Z := 3) (by norm_num) h0.le hμ _ (m_p1 hB)
  obtain ⟨q1, q2, q3⟩ := lc_laws (Z := 3) (by norm_num) h0.le hμ _ (m_q1 hB)
  have hq : ∀ d, lc μ w.ba.q1' d = (1 - d) * lc μ w.ba.p1' d := fun d => by
    rw [lc, lc, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [rS_bd w (fun k => (hB.sym k).2.2.1) k d]; ring
  let c : ℤ → ℝ := fun j => lc μ w.ba.p1' (1 - j)
  let c' : ℤ → ℝ := fun j => lc μ w.ba.q1' (1 - j)
  have w3 : ∀ j : ℤ, (3:ℝ) ^ j.natAbs ≤ 3 * 3 ^ (1 - j).natAbs := fun j => by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have tr : ∀ f : ℤ → ℝ, Summable (fun d : ℤ => |f d| * 3 ^ d.natAbs) → Summable (fun j : ℤ => |f (1 - j)| * 3 ^ j.natAbs) ∧
      ∑' j : ℤ, |f (1 - j)| * 3 ^ j.natAbs ≤ 3 * ∑' d : ℤ, |f d| * 3 ^ d.natAbs := fun f hf => by
    have s1 : Summable fun j : ℤ => 3 * (|f (1 - j)| * 3 ^ (1 - j).natAbs) := ((Equiv.subLeft (1:ℤ)).summable_iff.2 hf).mul_left 3
    have le : ∀ j : ℤ, |f (1 - j)| * 3 ^ j.natAbs ≤ 3 * (|f (1 - j)| * 3 ^ (1 - j).natAbs) := fun j => by
      have := mul_le_mul_of_nonneg_left (w3 j) (abs_nonneg (f (1 - j))); linarith
    have s2 := Summable.of_nonneg_of_le (fun j => by positivity) le s1
    refine ⟨s2, (s2.tsum_le_tsum le s1).trans_eq ?_⟩
    rw [tsum_mul_left]; congr 1
    exact (Equiv.subLeft (1:ℤ)).tsum_eq (fun d : ℤ => |f d| * 3 ^ d.natAbs)
  obtain ⟨s1, t1⟩ := tr _ p1
  obtain ⟨s2, t2⟩ := tr _ q1
  have ab : ∀ f : ℤ → ℝ, Summable (fun j : ℤ => |f j| * 3 ^ j.natAbs) → Summable fun j : ℤ => |f j| := fun f hf =>
    Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num))) hf
  obtain ⟨n1, n2⟩ := split_norm c s1
  have t3 : ∑' j : ℤ, |c j| * 3 ^ j.natAbs ≤ 3 * (Nq 1 3 ν w.ba.p1').toReal := t1.trans (by linarith)
  have val : ∀ (F : Mu Fld) (z : ℂ), ‖z‖ = 1 → HasSum (fun d : ℤ => (lc μ F d : ℂ) * z ^ (-d)) (ce μ z z⁻¹ F) →
      ∑' j : ℤ, (lc μ F (1 - j) : ℂ) * z ^ j = z * ce μ z z⁻¹ F := fun F z hz H => by
    have z0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
    rw [← H.tsum_eq, ← tsum_mul_left, ← (Equiv.subLeft (1:ℤ)).tsum_eq (fun d : ℤ => z * ((lc μ F d : ℂ) * z ^ (-d)))]
    refine tsum_congr fun j => ?_
    show _ = z * ((lc μ F (1 - j) : ℂ) * z ^ (-(1 - j)))
    rw [show -(1 - j) = j - 1 by ring, zpow_sub_one₀ z0]; field_simp
  refine ⟨cp c, cn c, ⟨n1.1, n1.2.trans t3⟩, ⟨n2.1, n2.2.trans t3⟩, fun z hz => ⟨?_, ?_⟩⟩
  · rw [split_sum c (ab _ s1) z hz]; exact val _ z hz (p3 z hz)
  · have e := split_sum c' (ab _ s2) z hz
    rw [show ∑' j : ℤ, (c' j : ℂ) * z ^ j = z * ce μ z z⁻¹ w.ba.q1' from val _ z hz (q3 z hz)] at e
    rw [← e, sub_eq_add_neg, ← tsum_neg]
    have hc : ∀ j : ℤ, c' j = j * c j := fun j => by
      show lc μ w.ba.q1' (1 - j) = j * lc μ w.ba.p1' (1 - j)
      rw [hq]; push_cast; ring
    congr 1
    · refine tsum_congr fun n => ?_
      rw [cp, cp, hc]; push_cast; ring
    · refine tsum_congr fun n => ?_
      rw [cn, cn]
      split
      · simp
      · rw [hc]; push_cast; ring

end RealRaw

end

end ExA

end KerrPerfectFluid
