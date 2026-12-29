import KerrSource.Core.Real.EntryBounds
import KerrSource.Core.Formal.FieldModes

/-! # Values of the fields on `S` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

open ModeAlg (rL rL_def rL_et rL_ze rS_nat rS_neg)

/-! ## Evaluation on the unit circle -/

section S

variable {q Z ν μ : ℝ} (h : Ra q Z ν) (hZ : 1 ≤ Z) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z : ℂ} (hz : ‖z‖ = 1) {F G : Mu Fld}
include h hZ h0 hμ hz

theorem ce_S3 (hF : F ∈ SA h) :
    ce μ z z⁻¹ F = ∑' k : ℕ, (μ:ℂ) ^ k * ∑' d : ℤ, (rL d (PowerSeries.coeff k F) : ℂ) * z ^ (-d) := by
  have hn : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have hs := (RealEv.ce_sm (zero_le_one.trans h.q1) h0 hμ (hz.trans_le hZ) (hn.trans_le hZ)
    (by rw [norm_mul, hz, hn, one_mul]; exact h.q1) hF).of_norm
  rw [RealEv.ce_eq, hs.tsum_prod]
  refine tsum_congr fun k => ?_
  rw [show (∑' d : ℤ, (rL d (PowerSeries.coeff k F) : ℂ) * z ^ (-d)) = _ from (RealEv.ev_S (PowerSeries.coeff k F) hz).symm, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [RealEv.cc, RealEv.mo]; ring

theorem ce_S_zero (hF : F ∈ SA h) (e : ∀ k, VS (PowerSeries.coeff k F)) : ce μ z z⁻¹ F = 0 := by
  rw [ce_S3 h hZ h0 hμ hz hF]
  have : ∀ k d, rL d (PowerSeries.coeff k F) = 0 := fun k d => e k d
  simp [this]
theorem ce_S_conj (hF : F ∈ SA h) (hG : G ∈ SA h) (e : ∀ k d, rL (-d) (PowerSeries.coeff k F) = rL d (PowerSeries.coeff k G)) :
    (starRingEnd ℂ) (ce μ z z⁻¹ F) = ce μ z z⁻¹ G := by
  rw [ce_S3 h hZ h0 hμ hz hF, ce_S3 h hZ h0 hμ hz hG, Complex.conj_tsum]
  refine tsum_congr fun k => ?_
  rw [map_mul, map_pow, Complex.conj_ofReal, Complex.conj_tsum, ← (Equiv.neg ℤ).tsum_eq]
  congr 1
  refine tsum_congr fun d => ?_
  rw [Equiv.neg_apply, e, map_mul, Complex.conj_ofReal, map_zpow₀, ← Complex.inv_eq_conj hz, neg_neg, zpow_neg, inv_zpow]

end S

theorem rL_ze2 (d : ℤ) (F : Fld) : rL d (ze ^ 2 * F) = rL (d + 2) F := by
  rw [pow_two, mul_assoc, rL_ze, rL_ze]; congr 1; ring
theorem rL_hs (F : Fld) (d : ℤ) : rL d (hsL F) = if Even d then (rL d F - rL (d - 2) F) / (1 - d) else 0 := by
  have h : ∀ a b, cf (hsL F).1 a b = if a = 0 ∧ Even b then (rS F.1 b - rS F.1 (b - 2)) / (1 - b)
    else if b = 0 ∧ Even a then (rS F.1 (-a) - rS F.1 (-a - 2)) / (1 + a) else 0 := fun a b => by
    show cf (hsR F.1) a b = _; rw [hsR, cf_mkF]
  simp only [rL_def]
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [rS_nat, tsum_eq_single 0 fun a ha => by rw [h, if_neg (by omega), if_neg (by omega)], h, zero_add]
    by_cases hn : Even n
    · rw [if_pos ⟨rfl, hn⟩, if_pos (by exact_mod_cast hn)]; push_cast; ring
    · have h2 : ¬ (n = 0 ∧ Even 0) := fun h1 => hn (by rw [h1.1]; exact Even.zero)
      have h3 : ¬ Even (n:ℤ) := by exact_mod_cast hn
      have h4 : ¬ (0 = 0 ∧ Even n) := fun h => hn h.2
      rw [if_neg h4, if_neg h2, if_neg h3]
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [rS_neg, tsum_eq_single 0 fun a ha => by rw [h, if_neg (by omega), if_neg (by omega)], h]
      simp
    · rw [rS_neg, tsum_eq_single 0 fun a ha => by rw [h, if_neg (by omega), if_neg (by omega)], h, zero_add, if_neg (by omega)]
      by_cases hn : Even n
      · rw [if_pos ⟨rfl, hn⟩, if_pos (by rw [even_neg]; exact_mod_cast hn)]; push_cast; ring
      · rw [if_neg (fun h => hn h.2), if_neg (show ¬ Even (-(n:ℤ)) by rw [even_neg]; exact_mod_cast hn)]

/-! ## The operator `h_*` -/

theorem cf_hs3 (F : Fld) (a b : ℕ) : cf (hsL F).1 a b = if a = 0 ∧ Even b then (rS F.1 b - rS F.1 (b - 2)) / (1 - b)
    else if b = 0 ∧ Even a then (rS F.1 (-a) - rS F.1 (-a - 2)) / (1 + a) else 0 := by
  show cf (hsR F.1) a b = _; rw [hsR, cf_mkF]
theorem rS_le {q Z ν : ℝ} (h : Ra q Z ν) (F : Fld) (k : ℕ) : ∑' d : ℤ, ENNReal.ofReal (ν ^ k * |rS F.1 d| * Z ^ d.natAbs) ≤
    ∑' x : ℕ × ℕ, ENNReal.ofReal (ν ^ k * |cf F.1 x.1 x.2| * q ^ min x.1 x.2 * Z ^ ((x.1 - x.2) + (x.2 - x.1))) := by
  have hν := h.ν0
  have hZ := h.Z0
  rw [← RealEv.eS.tsum_eq (fun x : ℕ × ℕ => ENNReal.ofReal (ν ^ k * |cf F.1 x.1 x.2| * q ^ min x.1 x.2 * Z ^ ((x.1 - x.2) + (x.2 - x.1)))),
    ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun d => ?_
  calc ENNReal.ofReal (ν ^ k * |rS F.1 d| * Z ^ d.natAbs) = ENNReal.ofReal (ν ^ k * Z ^ d.natAbs) * ‖rS F.1 d‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (ν ^ k * Z ^ d.natAbs) * ∑' a : ℕ, ‖cf F.1 (RealEv.eS (d, a)).1 (RealEv.eS (d, a)).2‖ₑ := by
        rw [RealEv.rS_eq]; exact mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm
    _ ≤ _ := by
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : (RealEv.eS (d, a)).1 - (RealEv.eS (d, a)).2 + ((RealEv.eS (d, a)).2 - (RealEv.eS (d, a)).1) = d.natAbs := by
          simp only [RealEv.eS, Equiv.coe_fn_mk]; omega
        rw [e1]
        have h1 : 1 ≤ q ^ min (RealEv.eS (d, a)).1 (RealEv.eS (d, a)).2 := one_le_pow₀ h.q1
        calc ν ^ k * Z ^ d.natAbs * |cf F.1 (RealEv.eS (d, a)).1 (RealEv.eS (d, a)).2|
            = ν ^ k * |cf F.1 (RealEv.eS (d, a)).1 (RealEv.eS (d, a)).2| * 1 * Z ^ d.natAbs := by ring
          _ ≤ _ := by gcongr
theorem hs_term {q Z ν : ℝ} (h : Ra q Z ν) (hZ : 1 ≤ Z) (F : Fld) (k a b : ℕ) :
    ENNReal.ofReal (ν ^ k * |cf (hsL F).1 a b| * q ^ min a b * Z ^ ((a - b) + (b - a))) ≤
      (if a = 0 then ENNReal.ofReal (ν ^ k * |rS F.1 b| * Z ^ (b:ℤ).natAbs) +
        ENNReal.ofReal (Z ^ 2) * ENNReal.ofReal (ν ^ k * |rS F.1 (b - 2)| * Z ^ ((b:ℤ) - 2).natAbs) else 0) +
      (if b = 0 then ENNReal.ofReal (ν ^ k * |rS F.1 (-a)| * Z ^ (-(a:ℤ)).natAbs) +
        ENNReal.ofReal (Z ^ 2) * ENNReal.ofReal (ν ^ k * |rS F.1 (-a - 2)| * Z ^ (-(a:ℤ) - 2).natAbs) else 0) := by
  have hν := h.ν0
  have hZ0 := h.Z0
  have key : ∀ (x y c : ℝ) (m n l : ℕ), 1 ≤ |c| → m = n → m ≤ 2 + l →
      ENNReal.ofReal (ν ^ k * |(x - y) / c| * 1 * Z ^ m) ≤ ENNReal.ofReal (ν ^ k * |x| * Z ^ n) +
        ENNReal.ofReal (Z ^ 2) * ENNReal.ofReal (ν ^ k * |y| * Z ^ l) := by
    rintro x y c m _ l hc rfl hl
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |(x - y) / c| ≤ |x| + |y| := by
      rw [abs_div]; exact (div_le_self (abs_nonneg _) hc).trans (abs_sub _ _)
    have h2 : Z ^ m ≤ Z ^ 2 * Z ^ l := by rw [← pow_add]; exact pow_le_pow_right₀ hZ hl
    calc ν ^ k * |(x - y) / c| * 1 * Z ^ m ≤ ν ^ k * (|x| + |y|) * 1 * Z ^ m := by gcongr
      _ = ν ^ k * |x| * Z ^ m + ν ^ k * |y| * Z ^ m := by ring
      _ ≤ ν ^ k * |x| * Z ^ m + ν ^ k * |y| * (Z ^ 2 * Z ^ l) := by gcongr
      _ = _ := by ring
  rw [cf_hs3]
  by_cases h1 : a = 0 ∧ Even b
  · obtain ⟨rfl, hb⟩ := h1
    rw [if_pos ⟨rfl, hb⟩, if_pos rfl]
    refine le_trans ?_ (self_le_add_right _ _)
    rw [Nat.zero_min, pow_zero]
    refine key _ _ _ _ _ _ ?_ (by simp) (by omega)
    obtain ⟨m, rfl⟩ := hb
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have : (1:ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith
  · rw [if_neg h1]
    by_cases h2 : b = 0 ∧ Even a
    · obtain ⟨rfl, ha⟩ := h2
      rw [if_pos ⟨rfl, ha⟩, if_pos (rfl : 0 = 0)]
      refine le_trans ?_ (self_le_add_left _ _)
      rw [Nat.min_zero, pow_zero]
      refine key _ _ _ _ _ _ ?_ (by simp) (by omega)
      rw [abs_of_nonneg (by positivity)]; linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]
    · rw [if_neg h2]; simp
theorem hs_mem3 {q Z ν : ℝ} (h : Ra q Z ν) (hZ : 1 ≤ Z) {F : Mu Fld} (hF : F ∈ SA h) : mc hsL F ∈ SA h := by
  refine lt_of_le_of_lt (b := (2 * (1 + ENNReal.ofReal (Z ^ 2))) * Nq q Z ν F) ?_
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨by simp, ENNReal.ofReal_lt_top⟩)) hF)
  rw [Nq, Nq, ENNReal.tsum_prod', ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  dsimp only
  rw [coeff_mc]
  set G := PowerSeries.coeff k F
  set R : ℤ → ℝ≥0∞ := fun d => ENNReal.ofReal (ν ^ k * |rS G.1 d| * Z ^ d.natAbs) with hR
  have i : ∀ f : ℕ → ℤ, Function.Injective f → ∑' b, R (f b) ≤ ∑' d, R d := fun f hf => ENNReal.tsum_comp_le_tsum_of_injective hf R
  refine le_trans ?_ (mul_le_mul' le_rfl (rS_le h G k))
  calc _ ≤ ∑' x : ℕ × ℕ, ((if x.1 = 0 then R x.2 + ENNReal.ofReal (Z ^ 2) * R (x.2 - 2) else 0) +
        (if x.2 = 0 then R (-x.1) + ENNReal.ofReal (Z ^ 2) * R (-x.1 - 2) else 0)) := ENNReal.tsum_le_tsum fun x => hs_term h hZ G k x.1 x.2
    _ = (∑' b : ℕ, (R b + ENNReal.ofReal (Z ^ 2) * R (b - 2))) + ∑' a : ℕ, (R (-a) + ENNReal.ofReal (Z ^ 2) * R (-a - 2)) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_prod', ENNReal.tsum_prod']
        congr 1
        · rw [tsum_eq_single 0 fun a ha => by simp [ha]]; simp
        · exact tsum_congr fun a => by rw [tsum_eq_single 0 fun b hb => by simp [hb]]; simp
    _ ≤ (∑' d, R d + ENNReal.ofReal (Z ^ 2) * ∑' d, R d) + (∑' d, R d + ENNReal.ofReal (Z ^ 2) * ∑' d, R d) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        exact add_le_add (add_le_add (i _ fun a b h => by simpa using h) (mul_le_mul' le_rfl (i (fun b => (b:ℤ) - 2) fun a b h => by simpa using h)))
          (add_le_add (i (fun b => -(b:ℤ)) fun a b h => by simpa using h) (mul_le_mul' le_rfl (i (fun b => -(b:ℤ) - 2) fun a b h => by simpa using h)))
    _ = _ := by ring

end

end RV

end ExA

end KerrPerfectFluid
