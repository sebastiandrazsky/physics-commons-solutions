import KerrSource.Core.Real.Evaluation
import KerrSource.Core.Estimate.Identities

/-! # Laurent coefficients on `S` and the laws as sums at a real `μ` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.deprecated false

noncomputable section

namespace RealRaw

/-! ## Double sums -/

theorem dsum {ι κ : Type} (g : ι × κ → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 < w i) (H : Summable fun x : ι × κ => |g x| * w x.1) :
    (∀ i, Summable fun k => g (i, k)) ∧ (Summable fun i => |∑' k, g (i, k)| * w i) ∧
    ∑' i, |∑' k, g (i, k)| * w i ≤ ∑' x : ι × κ, |g x| * w x.1 := by
  have h1 : ∀ i, Summable fun k => |g (i, k)| := fun i => by
    have := H.prod_factor i
    exact (summable_mul_right_iff (hw i).ne').1 this
  have h2 : ∀ i, |∑' k, g (i, k)| * w i ≤ ∑' k, |g (i, k)| * w i := fun i => by
    rw [tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (hw i).le
    have := norm_tsum_le_tsum_norm (f := fun k => g (i, k)) (by simpa only [Real.norm_eq_abs] using h1 i)
    simpa only [Real.norm_eq_abs] using this
  have h3 : Summable fun i => ∑' k, |g (i, k)| * w i := H.prod
  have h4 : Summable fun i => |∑' k, g (i, k)| * w i := Summable.of_nonneg_of_le (fun i => mul_nonneg (abs_nonneg _) (hw i).le) h2 h3
  refine ⟨fun i => (h1 i).of_abs, h4, ?_⟩
  rw [H.tsum_prod]
  exact h4.tsum_le_tsum h2 h3
theorem sm_of_top {ι : Type} {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (h : ∑' i, ENNReal.ofReal (f i) < ⊤) :
    Summable f ∧ ∑' i, f i = (∑' i, ENNReal.ofReal (f i)).toReal := by
  have h1 : Summable f := by
    have := ENNReal.summable_toReal h.ne
    exact this.congr fun i => ENNReal.toReal_ofReal (h0 i)
  exact ⟨h1, by rw [← ENNReal.ofReal_tsum_of_nonneg h0 h1, ENNReal.toReal_ofReal (tsum_nonneg h0)]⟩

/-! ## Laws -/

/-- Coefficient `n` of the law at `μ`. -/
def en (μ : ℝ) (E : Mu ℝ[X]) (n : ℕ) : ℝ := ∑' k : ℕ, μ ^ k * (PowerSeries.coeff k E).coeff n
theorem en_laws {r ν μ : ℝ} (hr : 0 < r) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) (E : Mu ℝ[X]) (hE : Nl r ν E < ⊤) :
    ExB.WS1 r (en μ E) ∧ ExB.wn1 r (en μ E) ≤ (Nl r ν E).toReal ∧ (∀ n, Summable fun k : ℕ => μ ^ k * (PowerSeries.coeff k E).coeff n) ∧
    ∀ x : ℝ, |x| ≤ r → HasSum (fun n => en μ E n * x ^ n) (le_ μ E x) ∧
      Summable fun k : ℕ => μ ^ k * (PowerSeries.coeff k E).eval x := by
  have hν : 0 ≤ ν := h0.trans hμ
  obtain ⟨s1, t1⟩ := sm_of_top (f := fun x : ℕ × ℕ => ν ^ x.1 * r ^ x.2 * |(PowerSeries.coeff x.1 E).coeff x.2|)
    (fun x => by positivity) hE
  let g : ℕ × ℕ → ℝ := fun x => μ ^ x.2 * (PowerSeries.coeff x.2 E).coeff x.1
  have s2 : Summable fun x : ℕ × ℕ => ν ^ x.2 * r ^ x.1 * |(PowerSeries.coeff x.2 E).coeff x.1| := s1.prod_symm
  have t2 : ∑' x : ℕ × ℕ, ν ^ x.2 * r ^ x.1 * |(PowerSeries.coeff x.2 E).coeff x.1| = (Nl r ν E).toReal := by
    rw [Nl, ← t1]; exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun x : ℕ × ℕ => ν ^ x.1 * r ^ x.2 * |(PowerSeries.coeff x.1 E).coeff x.2|)
  have le : ∀ x : ℕ × ℕ, |g x| * r ^ x.1 ≤ ν ^ x.2 * r ^ x.1 * |(PowerSeries.coeff x.2 E).coeff x.1| := fun x => by
    show |μ ^ x.2 * (PowerSeries.coeff x.2 E).coeff x.1| * r ^ x.1 ≤ _
    rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
    have := pow_le_pow_left₀ h0 hμ x.2
    calc _ = μ ^ x.2 * (r ^ x.1 * |(PowerSeries.coeff x.2 E).coeff x.1|) := by ring
      _ ≤ ν ^ x.2 * (r ^ x.1 * |(PowerSeries.coeff x.2 E).coeff x.1|) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have H : Summable fun x : ℕ × ℕ => |g x| * r ^ x.1 := Summable.of_nonneg_of_le (fun x => by positivity) le s2
  obtain ⟨d1, d2, d3⟩ := dsum g (fun n => r ^ n) (fun n => pow_pos hr n) H
  refine ⟨d2, d3.trans ((H.tsum_le_tsum le s2).trans_eq t2), d1, fun x hx => ?_⟩
  have G1 : Summable fun y : ℕ × ℕ => g y * x ^ y.1 := by
    refine Summable.of_norm_bounded H fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
  have e1 : ∀ k, HasSum (fun n => g (n, k) * x ^ n) (μ ^ k * (PowerSeries.coeff k E).eval x) := fun k => by
    rw [eval_eq_sum_range]
    have : HasSum (fun n => (PowerSeries.coeff k E).coeff n * x ^ n) (∑ n ∈ Finset.range ((PowerSeries.coeff k E).natDegree + 1), (PowerSeries.coeff k E).coeff n * x ^ n) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by
        rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn), zero_mul]
    exact (this.mul_left (μ ^ k)).congr_fun fun n => by show μ ^ k * _ * x ^ n = _; ring
  have G2 : Summable fun y : ℕ × ℕ => g (y.2, y.1) * x ^ y.2 := G1.prod_symm
  have G3 := G2.hasSum.prod_fiberwise e1
  have G4 := G1.hasSum.prod_fiberwise fun n => (d1 n).hasSum.mul_right (x ^ n)
  refine ⟨?_, G3.summable⟩
  have : le_ μ E x = ∑' y : ℕ × ℕ, g y * x ^ y.1 := by
    rw [le_, G3.tsum_eq]; exact (Equiv.prodComm ℕ ℕ).tsum_eq (fun y : ℕ × ℕ => g y * x ^ y.1)
  rw [this]; exact G4
theorem Nl_add (r ν : ℝ) (hr : 0 ≤ r) (hν : 0 ≤ ν) (E F : Mu ℝ[X]) : Nl r ν (E + F) ≤ Nl r ν E + Nl r ν F := by
  rw [Nl, Nl, Nl, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, map_add, coeff_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
theorem Nl_C (r ν c : ℝ) : Nl r ν (K0 (C c)) < ⊤ := by
  rw [Nl, tsum_eq_single (0, 0)]
  · exact ENNReal.ofReal_lt_top
  · rintro ⟨k, n⟩ h
    rw [PowerSeries.coeff_C]
    split
    · next hk =>
      have hn : n ≠ 0 := fun hn => h (Prod.ext hk hn)
      simp [coeff_C, hn]
    · simp
theorem coeff_scl (c : ℕ → ℝ) (p : ℝ[X]) (n : ℕ) : (scl c p).coeff n = c n * p.coeff n := by
  rw [scl, Polynomial.sum, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' p.support n]
  split
  · rfl
  · next h => rw [notMem_support_iff.1 h, mul_zero]
theorem Nl_Q {r ν : ℝ} (hr : 0 < r) (hν : 0 ≤ ν) (E : Mu ℝ[X]) :
    Nl r ν (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) E) ≤ ENNReal.ofReal r * Nl r ν E := by
  rw [Nl, Nl, ENNReal.tsum_prod', ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  simp only [coeff_mc, coeff_X_mul_zero, abs_zero, mul_zero, ENNReal.ofReal_zero, zero_add, coeff_X_mul, coeff_scl]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul hr.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : |(1 / ((n:ℝ) + 1))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  rw [abs_mul]
  calc ν ^ k * r ^ (n + 1) * (|(1 / ((n:ℝ) + 1))| * |(PowerSeries.coeff k E).coeff n|) ≤
        ν ^ k * r ^ (n + 1) * (1 * |(PowerSeries.coeff k E).coeff n|) := by gcongr
    _ = _ := by ring

/-! ## Laurent coefficients on `S` -/

def eZ : ℤ × ℕ × ℕ ≃ ℕ × ℕ × ℕ where
  toFun x := (x.2.1, x.2.2 + (-x.1).toNat, x.2.2 + x.1.toNat)
  invFun x := ((x.2.2 : ℤ) - x.2.1, x.1, min x.2.1 x.2.2)
  left_inv x := by
    rcases x with ⟨d, k, m⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show ((m + d.toNat : ℕ) : ℤ) - ((m + (-d).toNat : ℕ) : ℤ) = d
      omega
    · show min (m + (-d).toNat) (m + d.toNat) = m
      omega
  right_inv x := by
    rcases x with ⟨k, a, b⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show min a b + (-((b:ℤ) - a)).toNat = a
      omega
    · show min a b + ((b:ℤ) - a).toNat = b
      omega
theorem rS_eq (F : FR) (d : ℤ) : rS F d = ∑' m : ℕ, cf F (m + (-d).toNat) (m + d.toNat) := by
  rw [rS]
  refine tsum_congr fun m => ?_
  split
  · next h => rw [show (-d).toNat = 0 by omega, add_zero]
  · next h => rw [show d.toNat = 0 by omega, add_zero]
theorem Nq_eq (q Z ν : ℝ) (F : Mu Fld) : Nq q Z ν F = ∑' x : ℤ × ℕ × ℕ, ENNReal.ofReal (ν ^ x.2.1 *
    |cf (PowerSeries.coeff x.2.1 F).1 (x.2.2 + (-x.1).toNat) (x.2.2 + x.1.toNat)| * q ^ x.2.2 * Z ^ x.1.natAbs) := by
  rw [Nq, ← eZ.tsum_eq]
  refine tsum_congr fun x => ?_
  obtain ⟨d, k, m⟩ := x
  show ENNReal.ofReal (ν ^ k * |cf (PowerSeries.coeff k F).1 (m + (-d).toNat) (m + d.toNat)| * q ^ min (m + (-d).toNat) (m + d.toNat) *
    Z ^ ((m + (-d).toNat - (m + d.toNat)) + (m + d.toNat - (m + (-d).toNat)))) = _
  rw [show min (m + (-d).toNat) (m + d.toNat) = m by omega,
    show (m + (-d).toNat - (m + d.toNat)) + (m + d.toNat - (m + (-d).toNat)) = d.natAbs by omega]

/-- Laurent coefficient of the boundary values at `μ`: factor of `η^d`. -/
def lc (μ : ℝ) (F : Mu Fld) (d : ℤ) : ℝ := ∑' k : ℕ, μ ^ k * rS (PowerSeries.coeff k F).1 d
theorem lc_laws {Z ν μ : ℝ} (hZ : 1 ≤ Z) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) (F : Mu Fld) (hF : Nq 1 Z ν F < ⊤) :
    (Summable fun d : ℤ => |lc μ F d| * Z ^ d.natAbs) ∧ ∑' d : ℤ, |lc μ F d| * Z ^ d.natAbs ≤ (Nq 1 Z ν F).toReal ∧
    ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun d : ℤ => (lc μ F d : ℂ) * z ^ (-d)) (ce μ z z⁻¹ F) := by
  have hν : 0 ≤ ν := h0.trans hμ
  have Z0 : 0 < Z := zero_lt_one.trans_le hZ
  rw [Nq_eq] at hF
  obtain ⟨s1, t1⟩ := sm_of_top (f := fun x : ℤ × ℕ × ℕ => ν ^ x.2.1 *
    |cf (PowerSeries.coeff x.2.1 F).1 (x.2.2 + (-x.1).toNat) (x.2.2 + x.1.toNat)| * 1 ^ x.2.2 * Z ^ x.1.natAbs) (fun x => by positivity) hF
  rw [← Nq_eq] at t1
  let g : ℤ × ℕ × ℕ → ℝ := fun x => μ ^ x.2.1 * cf (PowerSeries.coeff x.2.1 F).1 (x.2.2 + (-x.1).toNat) (x.2.2 + x.1.toNat)
  have le : ∀ x : ℤ × ℕ × ℕ, |g x| * Z ^ x.1.natAbs ≤ ν ^ x.2.1 *
      |cf (PowerSeries.coeff x.2.1 F).1 (x.2.2 + (-x.1).toNat) (x.2.2 + x.1.toNat)| * 1 ^ x.2.2 * Z ^ x.1.natAbs := fun x => by
    show |μ ^ x.2.1 * _| * _ ≤ _
    rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _), one_pow, mul_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hμ _) (abs_nonneg _)) (by positivity)
  have H : Summable fun x : ℤ × ℕ × ℕ => |g x| * Z ^ x.1.natAbs := Summable.of_nonneg_of_le (fun x => by positivity) le s1
  obtain ⟨d1, d2, d3⟩ := dsum g (fun d : ℤ => Z ^ d.natAbs) (fun d => pow_pos Z0 _) H
  have e0 : ∀ d, ∑' y : ℕ × ℕ, g (d, y) = lc μ F d := fun d => by
    rw [(d1 d).tsum_prod, lc]
    refine tsum_congr fun k => ?_
    rw [rS_eq, ← tsum_mul_left]
  simp only [e0] at d2 d3
  refine ⟨d2, d3.trans ((H.tsum_le_tsum le s1).trans_eq t1), fun z hz => ?_⟩
  have z0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  have G1 : Summable fun y : ℤ × ℕ × ℕ => (g y : ℂ) * z ^ (-y.1) := by
    refine Summable.of_norm_bounded H fun y => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow, hz, one_zpow]
    exact mul_le_mul_of_nonneg_left (one_le_pow₀ hZ) (abs_nonneg _)
  have G4 := G1.hasSum.prod_fiberwise fun d => ((Complex.hasSum_ofReal.2 (d1 d).hasSum).mul_right (z ^ (-d)))
  simp only [e0] at G4
  have : ce μ z z⁻¹ F = ∑' y : ℤ × ℕ × ℕ, (g y : ℂ) * z ^ (-y.1) := by
    rw [ce, ← eZ.tsum_eq]
    refine tsum_congr fun y => ?_
    obtain ⟨d, k, m⟩ := y
    show ((μ ^ k * cf (PowerSeries.coeff k F).1 (m + (-d).toNat) (m + d.toNat) : ℝ) : ℂ) * (z ^ (m + (-d).toNat) * z⁻¹ ^ (m + d.toNat)) = _
    congr 1
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ z0]
    congr 1; push_cast; omega
  rw [this]; exact G4

/-! ## Power series with positive and negative powers -/

def cp (c : ℤ → ℝ) (n : ℕ) : ℝ := c n
def cn (c : ℤ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else c (-n)
theorem split_sum (c : ℤ → ℝ) (H : Summable fun j : ℤ => |c j|) (z : ℂ) (hz : ‖z‖ = 1) :
    (∑' k : ℕ, (cp c k : ℂ) * z ^ k) + (∑' k : ℕ, (cn c k : ℂ) * z⁻¹ ^ k) = ∑' j : ℤ, (c j : ℂ) * z ^ j := by
  have hS : Summable fun j : ℤ => (c j : ℂ) * z ^ j := by
    refine Summable.of_norm_bounded H fun j => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zpow, hz, one_zpow, mul_one]
  have hz' : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have h2 : Summable fun k : ℕ => (cn c k : ℂ) * z⁻¹ ^ k := by
    refine Summable.of_norm_bounded (H.comp_injective (i := fun n : ℕ => (-n : ℤ)) fun a b h => by simpa using h) fun j => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz', one_pow, mul_one, cn]
    split
    · rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl
  have h3 : Summable fun n : ℕ => (c n : ℂ) * z ^ (n : ℤ) := hS.comp_injective Nat.cast_injective
  have h4 : Summable fun n : ℕ => (c (-(n + 1 : ℤ)) : ℂ) * z ^ (-(n + 1 : ℤ)) :=
    hS.comp_injective (i := fun n : ℕ => (-(n + 1 : ℤ))) fun a b h => by simpa using h
  have e1 : ∑' k : ℕ, (cp c k : ℂ) * z ^ k = ∑' n : ℕ, (c n : ℂ) * z ^ (n : ℤ) := tsum_congr fun n => by rw [cp, zpow_natCast]
  have e2 : ∑' k : ℕ, (cn c k : ℂ) * z⁻¹ ^ k = ∑' n : ℕ, (c (-(n + 1 : ℤ)) : ℂ) * z ^ (-(n + 1 : ℤ)) := by
    rw [h2.tsum_eq_zero_add, cn, if_pos rfl, Complex.ofReal_zero, zero_mul, zero_add]
    refine tsum_congr fun n => ?_
    have h5 : z⁻¹ ^ (n + 1) = z ^ (-(n + 1 : ℤ)) := by
      have := zpow_natCast z (n + 1)
      rw [inv_pow, zpow_neg, ← this]; push_cast; ring
    have h6 : cn c (n + 1) = c (-(n + 1 : ℤ)) := by
      rw [cn, if_neg (Nat.succ_ne_zero n)]; push_cast; ring
    rw [h5, h6]
  rw [e1, e2]
  exact (tsum_of_nat_of_neg_add_one (f := fun j : ℤ => (c j : ℂ) * z ^ j) h3 h4).symm
theorem split_norm (c : ℤ → ℝ) (H : Summable fun j : ℤ => |c j| * 3 ^ j.natAbs) :
    (ExB.WS1 3 (cp c) ∧ ExB.wn1 3 (cp c) ≤ ∑' j : ℤ, |c j| * 3 ^ j.natAbs) ∧
    (ExB.WS1 3 (cn c) ∧ ExB.wn1 3 (cn c) ≤ ∑' j : ℤ, |c j| * 3 ^ j.natAbs) := by
  have i1 : Function.Injective fun n : ℕ => (n : ℤ) := Nat.cast_injective
  have i2 : Function.Injective fun n : ℕ => (-n : ℤ) := fun a b h => by simpa using h
  have a1 : Summable fun n : ℕ => |cp c n| * 3 ^ n := (H.comp_injective i1).congr fun n => by
    show |c n| * 3 ^ (n : ℤ).natAbs = _; rw [Int.natAbs_natCast, cp]
  have b2 : ∀ n : ℕ, |cn c n| * 3 ^ n ≤ |c (-n)| * 3 ^ (-n : ℤ).natAbs := fun n => by
    rw [Int.natAbs_neg, Int.natAbs_natCast, cn]
    split
    · rw [abs_zero, zero_mul]; positivity
    · exact le_rfl
  have c2 := H.comp_injective i2
  have a2 : Summable fun n : ℕ => |cn c n| * 3 ^ n := Summable.of_nonneg_of_le (fun n => by positivity) b2 c2
  refine ⟨⟨a1, ?_⟩, a2, ?_⟩
  · refine a1.tsum_le_tsum_of_inj (fun n : ℕ => (n : ℤ)) i1 (fun j _ => by positivity) (fun n => ?_) H
    rw [Int.natAbs_natCast, cp]
  · exact a2.tsum_le_tsum_of_inj (fun n : ℕ => (-n : ℤ)) i2 (fun j _ => by positivity) b2 H

end RealRaw

end

end ExA

end KerrPerfectFluid
