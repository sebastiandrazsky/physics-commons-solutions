import KerrSource.Core.Setup.State

/-! # Exact identities of the formal state -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.deprecated false

noncomputable section

/-! ## Coefficients of products, the exchange of `ζ` and `η` -/

namespace Ids

theorem cf_mul (F G : FR) (a b : ℕ) : cf (F * G) a b = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal b,
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal a, cf F q.1 p.1 * cf G q.2 p.2 := by
  simp only [cf, PowerSeries.coeff_mul, map_sum]
theorem cf_sub (F G : FR) (a b : ℕ) : cf (F - G) a b = cf F a b - cf G a b := by simp [cf]
theorem cf_neg (F : FR) (a b : ℕ) : cf (-F) a b = -cf F a b := by simp [cf]
theorem cf_zero (a b : ℕ) : cf 0 a b = 0 := by simp [cf]
theorem ze_eq : zeR = PowerSeries.C PowerSeries.X := FR.ext fun a b => by
  simp only [zeR, cf_mkF]
  simp only [cf, PowerSeries.coeff_C]
  by_cases hb : b = 0 <;> simp [hb, PowerSeries.coeff_X]
theorem et_eq : etR = PowerSeries.X := FR.ext fun a b => by
  simp only [etR, cf_mkF]
  simp only [cf, PowerSeries.coeff_X]
  by_cases hb : b = 1 <;> simp [hb, PowerSeries.coeff_one]
theorem cf_ze_succ (F : FR) (a b : ℕ) : cf (zeR * F) (a + 1) b = cf F a b := by
  rw [ze_eq]; simp only [cf, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
theorem cf_ze_zero (F : FR) (b : ℕ) : cf (zeR * F) 0 b = 0 := by
  rw [ze_eq]; simp only [cf, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
theorem cf_et_succ (F : FR) (a b : ℕ) : cf (etR * F) a (b + 1) = cf F a b := by
  rw [et_eq]; simp only [cf, PowerSeries.coeff_succ_X_mul]
theorem cf_et_zero (F : FR) (a : ℕ) : cf (etR * F) a 0 = 0 := by
  rw [et_eq]; simp only [cf, PowerSeries.coeff_zero_X_mul, map_zero]
theorem cf_alg (c : ℝ) (a b : ℕ) : cf (algebraMap ℝ FR c) a b = if a = 0 ∧ b = 0 then c else 0 := by
  rw [show (algebraMap ℝ FR c) = PowerSeries.C (PowerSeries.C c) from by rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_eq]]
  simp only [cf, PowerSeries.coeff_C]
  by_cases hb : b = 0 <;> simp [hb, PowerSeries.coeff_C]

/-- Exchange of `ζ` and `η`. -/
def sw : FR →+* FR where
  toFun F := mkF fun a b => cf F b a
  map_one' := FR.ext fun a b => by
    rw [cf_mkF, show (1 : FR) = algebraMap ℝ FR 1 from (map_one _).symm, cf_alg, cf_alg]; simp only [and_comm]
  map_mul' F G := FR.ext fun a b => by
    simp only [cf_mkF, cf_mul]; exact Finset.sum_comm
  map_zero' := FR.ext fun a b => by simp [cf_zero]
  map_add' F G := FR.ext fun a b => by simp [cf_add]
@[simp] theorem cf_sw (F : FR) (a b : ℕ) : cf (sw F) a b = cf F b a := by
  show cf (mkF fun a b => cf F b a) a b = _
  rw [cf_mkF]
theorem sw_sw (F : FR) : sw (sw F) = F := FR.ext fun a b => by simp
theorem sw_ze : sw zeR = etR := FR.ext fun a b => by simp [zeR, etR, and_comm]
theorem sw_et : sw etR = zeR := by rw [← sw_ze, sw_sw]
theorem sw_alg (c : ℝ) : sw (algebraMap ℝ FR c) = algebraMap ℝ FR c := FR.ext fun a b => by
  rw [cf_sw, cf_alg, cf_alg]; simp only [and_comm]
theorem sw_Dn (F : FR) : sw (DnR F) = DzR (sw F) := FR.ext fun a b => by simp [DnR, DzR]
theorem sw_Dz (F : FR) : sw (DzR F) = DnR (sw F) := FR.ext fun a b => by simp [DnR, DzR]

/-! ## Derivatives -/

theorem DnR_eq (F : FR) : DnR F = PowerSeries.derivative (R := PowerSeries ℝ) F := FR.ext fun a b => by
  rw [DnR, cf_mkF]
  simp only [cf, PowerSeries.coeff_derivative]
  rw [show ((b : PowerSeries ℝ) + 1) = PowerSeries.C ((b : ℝ) + 1) by simp, PowerSeries.coeff_mul_C, mul_comm]
theorem DnR_mul (F G : FR) : DnR (F * G) = DnR F * G + F * DnR G := by
  simp only [DnR_eq, Derivation.leibniz, smul_eq_mul]; ring
theorem DzR_mul (F G : FR) : DzR (F * G) = DzR F * G + F * DzR G := by
  have h := congrArg sw (DnR_mul (sw F) (sw G))
  rw [← map_mul, sw_Dn, sw_sw, map_add, map_mul, map_mul, sw_Dn, sw_Dn, sw_sw, sw_sw] at h
  exact h
theorem Dn_mul (F G : Fld) : Dn (F * G) = Dn F * G + F * Dn G := Subtype.ext (DnR_mul F.1 G.1)
theorem Dz_mul (F G : Fld) : Dz (F * G) = Dz F * G + F * Dz G := Subtype.ext (DzR_mul F.1 G.1)
theorem Dz_ze : Dz ze = 1 := Subtype.ext <| FR.ext fun a b => by
  show cf (DzR zeR) a b = cf (1 : FR) a b
  rw [show (1 : FR) = algebraMap ℝ FR 1 from (map_one _).symm, cf_alg, DzR, cf_mkF, zeR, cf_mkF]
  by_cases h : a = 0 ∧ b = 0
  · simp [h]
  · rw [if_neg h, if_neg (by omega), mul_zero]
theorem Dn_ze : Dn ze = 0 := Subtype.ext <| FR.ext fun a b => by
  show cf (DnR zeR) a b = cf (0 : FR) a b
  rw [cf_zero, DnR, cf_mkF, zeR, cf_mkF, if_neg (by omega), mul_zero]
theorem Dz_et : Dz et = 0 := Subtype.ext <| FR.ext fun a b => by
  show cf (DzR etR) a b = cf (0 : FR) a b
  rw [cf_zero, DzR, cf_mkF, etR, cf_mkF, if_neg (by omega), mul_zero]
theorem Dn_et : Dn et = 1 := Subtype.ext <| FR.ext fun a b => by
  show cf (DnR etR) a b = cf (1 : FR) a b
  rw [show (1 : FR) = algebraMap ℝ FR 1 from (map_one _).symm, cf_alg, DnR, cf_mkF, etR, cf_mkF]
  by_cases h : a = 0 ∧ b = 0
  · simp [h]
  · rw [if_neg h, if_neg (by omega), mul_zero]
theorem Dz_alg (c : ℝ) : Dz (algebraMap ℝ Fld c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  have h := Dz_mul 1 1
  simp only [mul_one, one_mul] at h
  rw [show Dz (1 : Fld) = 0 by simpa using h, smul_zero]
theorem Dn_alg (c : ℝ) : Dn (algebraMap ℝ Fld c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  have h := Dn_mul 1 1
  simp only [mul_one, one_mul] at h
  rw [show Dn (1 : Fld) = 0 by simpa using h, smul_zero]
theorem Dz_Dn (F : Fld) : Dz (Dn F) = Dn (Dz F) := Subtype.ext <| FR.ext fun a b => by
  show cf (DzR (DnR F.1)) a b = cf (DnR (DzR F.1)) a b
  simp only [DzR, DnR, cf_mkF]; ring
theorem V_eq (F : Fld) : V F = ze * Dz F := Subtype.ext <| FR.ext fun a b => by
  show cf (VR F.1) a b = cf (zeR * DzR F.1) a b
  cases a with
  | zero => rw [cf_ze_zero, VR, cf_mkF]; simp
  | succ a => rw [cf_ze_succ, VR, DzR, cf_mkF, cf_mkF]; push_cast; ring
theorem Vb_eq (F : Fld) : Vb F = et * Dn F := Subtype.ext <| FR.ext fun a b => by
  show cf (VbR F.1) a b = cf (etR * DnR F.1) a b
  cases b with
  | zero => rw [cf_et_zero, VbR, cf_mkF]; simp
  | succ b => rw [cf_et_succ, VbR, DnR, cf_mkF, cf_mkF]; push_cast; ring

/-! ## Division by `η - ζ` -/

theorem et_ne : et - ze ≠ 0 := fun h => by
  have h1 : cf (etR - zeR) 1 0 = 0 := by rw [show etR - zeR = ((et - ze : Fld) : FR) from rfl, h]; exact cf_zero 1 0
  rw [cf_sub] at h1; simp [etR, zeR] at h1
theorem dv_mul (G : Fld) (hG : sw G.1 = -G.1) : (et - ze) * dv G = G := Subtype.ext <| FR.ext fun a b => by
  have h : ∀ a b, cf G.1 b a = -cf G.1 a b := fun a b => by rw [← cf_sw, hG, cf_neg]
  have e : ∀ a b, cf (dvR G.1) a b = -∑ i ∈ Finset.range (b + 1), cf G.1 (a + 1 + i) (b - i) := fun a b => by
    rw [dvR, cf_mkF, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [h (a + 1 + i) (b - i)]; ring
  show cf ((etR - zeR) * dvR G.1) a b = cf G.1 a b
  rw [sub_mul, cf_sub]
  have e0 : ∀ a b, cf (etR * dvR G.1) a b = -∑ i ∈ Finset.range b, cf G.1 (a + 1 + i) (b - 1 - i) := fun a b => by
    cases b with
    | zero => rw [cf_et_zero]; simp
    | succ b => rw [cf_et_succ, e]; rfl
  rw [e0]
  cases a with
  | zero =>
    rw [cf_ze_zero, sub_zero]
    have h2 : ∑ i ∈ Finset.range (b + 1), cf G.1 i (b - i) = 0 := by
      have h3 := Finset.sum_range_reflect (fun i => cf G.1 i (b - i)) (b + 1)
      have h4 : ∑ j ∈ Finset.range (b + 1), cf G.1 (b + 1 - 1 - j) (b - (b + 1 - 1 - j)) = -∑ i ∈ Finset.range (b + 1), cf G.1 i (b - i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have : i ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [show b + 1 - 1 - i = b - i by omega, show b - (b - i) = i by omega, h]
      linarith
    rw [Finset.sum_range_succ', Nat.sub_zero] at h2
    have h5 : ∑ i ∈ Finset.range b, cf G.1 (0 + 1 + i) (b - 1 - i) = ∑ i ∈ Finset.range b, cf G.1 (i + 1) (b - (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [show 0 + 1 + i = i + 1 by omega, show b - 1 - i = b - (i + 1) by omega]
    rw [h5]; linarith
  | succ a =>
    rw [cf_ze_succ, e, Finset.sum_range_succ', Nat.sub_zero]
    have h5 : ∑ i ∈ Finset.range b, cf G.1 (a + 1 + 1 + i) (b - 1 - i) = ∑ i ∈ Finset.range b, cf G.1 (a + 1 + (i + 1)) (b - (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [show a + 1 + 1 + i = a + 1 + (i + 1) by omega, show b - 1 - i = b - (i + 1) by omega]
    rw [h5, add_zero]; ring
theorem dv_uniq {G H : Fld} (hH : sw H.1 = H.1) (h : (et - ze) * H = G) : dv G = H := by
  refine mul_left_cancel₀ et_ne ?_
  rw [h]; refine dv_mul G ?_
  rw [← h]
  show sw ((etR - zeR) * H.1) = -((etR - zeR) * H.1)
  rw [map_mul, map_sub, sw_ze, sw_et, hH]; ring

/-! ## Laws applied to `ζ²`, `η²` -/

theorem cf_ze_pow (n a b : ℕ) : cf (zeR ^ n) a b = if a = n ∧ b = 0 then 1 else 0 := by
  induction n generalizing a with
  | zero => rw [pow_zero, show (1 : FR) = algebraMap ℝ FR 1 from (map_one _).symm, cf_alg]
  | succ n ih =>
    rw [pow_succ']
    cases a with
    | zero => rw [cf_ze_zero, if_neg (by omega)]
    | succ a => rw [cf_ze_succ, ih]; simp only [Nat.add_right_cancel_iff]
theorem cf_z (p : ℝ[X]) (a b : ℕ) : cf (aeval (ze ^ 2) p : Fld).1 a b = if b = 0 ∧ Even a then p.coeff (a / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    show cf ((aeval (ze ^ 2) p : Fld).1 + (aeval (ze ^ 2) q : Fld).1) a b = _
    rw [cf_add, hp, hq, coeff_add]; split <;> simp
  | monomial n c =>
    rw [aeval_monomial, ← Algebra.smul_def, ← pow_mul]
    show cf (c • zeR ^ (2 * n)) a b = _
    rw [cf_smul, cf_ze_pow, coeff_monomial]
    by_cases hb : b = 0
    · by_cases ha : Even a
      · obtain ⟨m, rfl⟩ := ha
        rw [if_pos (show b = 0 ∧ Even (m + m) from ⟨hb, ⟨m, rfl⟩⟩), show (m + m) / 2 = m by omega]
        by_cases hm : n = m
        · rw [if_pos hm, if_pos ⟨by omega, hb⟩, mul_one]
        · rw [if_neg hm, if_neg (by omega), mul_zero]
      · rw [if_neg (fun h => ha ⟨n, by omega⟩), if_neg (fun h => ha h.2), mul_zero]
    · rw [if_neg (fun h => hb h.2), if_neg (fun h => hb h.1), mul_zero]
theorem sw_z (p : ℝ[X]) : sw (aeval (ze ^ 2) p : Fld).1 = (aeval (et ^ 2) p : Fld).1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    show sw ((aeval (ze ^ 2) p : Fld).1 + (aeval (ze ^ 2) q : Fld).1) = _
    rw [map_add, hp, hq]; rfl
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial]
    show sw (algebraMap ℝ FR c * (zeR ^ 2) ^ n) = algebraMap ℝ FR c * (etR ^ 2) ^ n
    rw [map_mul, sw_alg, map_pow, map_pow, sw_ze]
theorem sw_n (p : ℝ[X]) : sw (aeval (et ^ 2) p : Fld).1 = (aeval (ze ^ 2) p : Fld).1 := by rw [← sw_z, sw_sw]
theorem cf_n (p : ℝ[X]) (a b : ℕ) : cf (aeval (et ^ 2) p : Fld).1 a b = if a = 0 ∧ Even b then p.coeff (b / 2) else 0 := by
  rw [← sw_z, cf_sw, cf_z]
theorem Dn_z (p : ℝ[X]) : Dn (aeval (ze ^ 2) p) = 0 := Subtype.ext <| FR.ext fun a b => by
  show cf (DnR _) a b = cf (0 : FR) a b
  rw [cf_zero, DnR, cf_mkF, cf_z, if_neg (by omega), mul_zero]
theorem Dz_n (p : ℝ[X]) : Dz (aeval (et ^ 2) p) = 0 := Subtype.ext <| FR.ext fun a b => by
  show cf (DzR _) a b = cf (0 : FR) a b
  rw [cf_zero, DzR, cf_mkF, cf_n, if_neg (by omega), mul_zero]

/-! ## `Lap` -/

theorem dY_mul (F : Fld) (h : sw F.1 = F.1) : (et - ze) * dY F = Dz F - Dn F := by
  refine dv_mul _ ?_
  show sw (DzR F.1 - DnR F.1) = -(DzR F.1 - DnR F.1)
  rw [map_sub, sw_Dz, sw_Dn, h]; ring
theorem La_mul (n : ℕ) (F : Fld) (h : sw F.1 = F.1) :
    (et - ze) * La n F = algebraMap ℝ Fld 4 * ((et - ze) * Dz (Dn F)) + algebraMap ℝ Fld (2 * ((n:ℝ) - 2)) * (Dz F - Dn F) := by
  rw [← dY_mul F h, ← Algebra.smul_def, ← Algebra.smul_def, La]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, mul_add, mul_smul_comm]

/-! ## Series in `μ` -/

theorem mcK (D : Fld →ₗ[ℝ] Fld) (a : Fld) : mc D (K0 a) = K0 (D a) := by
  ext k : 1
  rw [coeff_mc, PowerSeries.coeff_C, PowerSeries.coeff_C]; split <;> simp

theorem cF_eq (c : ℝ) : cF c = algebraMap ℝ (Mu Fld) c := by rw [cF, PowerSeries.algebraMap_apply]

/-! ## `ρ` -/

theorem sw_rh : sw rhF.1 = rhF.1 := by
  show sw (zeR * etR) = zeR * etR
  rw [map_mul, sw_ze, sw_et, mul_comm]
theorem sw_mul {F G : Fld} (hF : sw F.1 = F.1) (hG : sw G.1 = G.1) : sw (F * G).1 = (F * G).1 := by
  show sw (F.1 * G.1) = F.1 * G.1
  rw [map_mul, hF, hG]
theorem Dz_rh : Dz rhF = et := by rw [rhF, Dz_mul, Dz_ze, Dz_et]; ring
theorem Dn_rh : Dn rhF = ze := by rw [rhF, Dn_mul, Dn_ze, Dn_et]; ring
theorem dY_rh : dY rhF = 1 := mul_left_cancel₀ et_ne (by rw [dY_mul _ sw_rh, Dz_rh, Dn_rh]; ring)
theorem dY_rh2 : dY (rhF ^ 2) = 2 * rhF := mul_left_cancel₀ et_ne (by
  rw [sq, dY_mul _ (sw_mul sw_rh sw_rh), Dz_mul, Dn_mul, Dz_rh, Dn_rh]; ring)
theorem La_rh (n : ℕ) : La n rhF = algebraMap ℝ Fld (2 * n) := by
  rw [La]; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [dY_rh, Dn_rh, Dz_ze]; algebra
theorem La_rh2 (n : ℕ) : La n (rhF ^ 2) = algebraMap ℝ Fld (4 * n + 8) * rhF := by
  rw [La]; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [dY_rh2, sq, Dn_mul, Dn_rh, map_add, Dz_mul, Dz_mul, Dz_rh, Dz_ze, rhF]; algebra
theorem La_alg (n : ℕ) (c : ℝ) : La n (algebraMap ℝ Fld c) = 0 := by
  have h : dY (algebraMap ℝ Fld c) = 0 := by
    show dv (Dz _ - Dn _) = 0
    rw [Dz_alg, Dn_alg, sub_zero, map_zero]
  rw [La]; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rw [h, Dn_alg, map_zero]; simp

end Ids

open Ids

theorem C_alg (c : ℝ) : (PowerSeries.C (algebraMap ℝ Fld c) : Mu Fld) = algebraMap ℝ (Mu Fld) c := by rw [PowerSeries.algebraMap_apply]
theorem D_alg (D : Fld →ₗ[ℝ] Fld) (c : ℝ) (F : Fld) : D (algebraMap ℝ Fld c * F) = algebraMap ℝ Fld c * D F := by
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

/-- Identities between constants (in `μ`) and scalars. -/

local macro "kk" : tactic => `(tactic| (simp only [K0, cF, map_sub, map_add, map_mul, map_pow, map_one, map_zero, map_ofNat, C_alg]; algebra))

local macro "kk0" : tactic => `(tactic| (simp only [U0F, U1F, K0, cF, map_sub, map_add, map_mul, map_pow, C_alg]))

/-- The entries that belong to the explicit part of the metric. -/
theorem ia_std (t : ℝ) (w : St) : (w.ia t).Std (K0 rhF) := by
  have u0 : U0F = K0 (algebraMap ℝ Fld (1 / 2) * rhF - algebraMap ℝ Fld (3 / 2)) := by kk0
  have u1 : U1F = K0 (algebraMap ℝ Fld (9 / 10) * rhF - algebraMap ℝ Fld (9 / 20) * rhF ^ 2 - algebraMap ℝ Fld (9 / 20)) := by kk0
  have z0 : Dz (algebraMap ℝ Fld (1 / 2) * rhF - algebraMap ℝ Fld (3 / 2)) = algebraMap ℝ Fld (1 / 2) * et := by
    rw [map_sub, D_alg, Dz_rh, Dz_alg, sub_zero]
  have n0 : Dn (algebraMap ℝ Fld (1 / 2) * rhF - algebraMap ℝ Fld (3 / 2)) = algebraMap ℝ Fld (1 / 2) * ze := by
    rw [map_sub, D_alg, Dn_rh, Dn_alg, sub_zero]
  have z1 : Dz (algebraMap ℝ Fld (9 / 10) * rhF - algebraMap ℝ Fld (9 / 20) * rhF ^ 2 - algebraMap ℝ Fld (9 / 20)) =
      algebraMap ℝ Fld (9 / 10) * (et * (1 - rhF)) := by
    rw [map_sub, map_sub, D_alg, D_alg, sq, Dz_mul, Dz_rh, Dz_alg]; algebra
  have n1 : Dn (algebraMap ℝ Fld (9 / 10) * rhF - algebraMap ℝ Fld (9 / 20) * rhF ^ 2 - algebraMap ℝ Fld (9 / 20)) =
      algebraMap ℝ Fld (9 / 10) * (ze * (1 - rhF)) := by
    rw [map_sub, map_sub, D_alg, D_alg, sq, Dn_mul, Dn_rh, Dn_alg]; algebra
  constructor
  · show 2 * U0F = _
    rw [U0F]; kk
  · show 20 * U1F = _
    rw [U1F]; kk
  · show mc (La 3) U0F = 3
    rw [u0, mcK, map_sub, D_alg, La_rh, La_alg]; kk
  · show 5 * mc (La 3) U1F = 27 - 45 * K0 rhF
    rw [u1, mcK, map_sub, map_sub, D_alg, D_alg, La_rh, La_rh2, La_alg]; kk
  · show gM U0F U0F = K0 rhF
    rw [u0, gM, mcK, mcK, z0, n0, rhF]; kk
  · show 5 * gM U0F U1F = 9 * K0 rhF * (1 - K0 rhF)
    rw [u0, u1, gM, mcK, mcK, mcK, mcK, z0, n0, z1, n1, rhF]; kk

/-! ## The harmonic parts -/

namespace Ids

/-- Everything about one coefficient `p` of `hh`. -/
theorem hK (p : ℝ[X]) : let z : Fld := aeval (ze ^ 2) p; let n : Fld := aeval (et ^ 2) p; let b := dv (et * n - ze * z)
    sw b.1 = b.1 ∧ (et - ze) * b = et * n - ze * z ∧ La 2 (z + n) = 0 ∧ La 4 b = 0 ∧
    La 2 (algebraMap ℝ Fld (1 / 2) * (Dz (ze * z) + Dn (et * n))) = 0 ∧
    La 3 (algebraMap ℝ Fld (1 / 2) * (rhF * (z + n))) = algebraMap ℝ Fld 6 * (algebraMap ℝ Fld (1 / 2) * (Dz (ze * z) + Dn (et * n))) - ra b ∧
    Dz (ze * z) = z + V (z + n) ∧ Dn (et * n) = n + Vb (z + n) ∧ po (z + n) = n + algebraMap ℝ Fld (p.coeff 0) := by
  intro z n b
  have sz : sw z.1 = n.1 := sw_z p
  have sn : sw n.1 = z.1 := sw_n p
  have z0 : Dn z = 0 := Dn_z p
  have n0 : Dz n = 0 := Dz_n p
  have hb : (et - ze) * b = et * n - ze * z := by
    refine dv_mul _ ?_
    show sw (etR * n.1 - zeR * z.1) = -(etR * n.1 - zeR * z.1)
    rw [map_sub, map_mul, map_mul, sw_et, sw_ze, sz, sn]; ring
  have sb : sw b.1 = b.1 := by
    have h := congrArg sw (congrArg Subtype.val hb)
    change sw ((etR - zeR) * b.1) = sw (etR * n.1 - zeR * z.1) at h
    rw [map_mul, map_sub, map_sub, map_mul, map_mul, sw_et, sw_ze, sz, sn] at h
    have h2 : (etR - zeR) * b.1 = etR * n.1 - zeR * z.1 := congrArg Subtype.val hb
    have h3 : etR - zeR ≠ 0 := fun h => et_ne (Subtype.ext h)
    refine mul_left_cancel₀ h3 ?_
    rw [h2]; linear_combination -h
  have cz : ∀ a b, cf z.1 a b = if b = 0 ∧ Even a then p.coeff (a / 2) else 0 := cf_z p
  have cn : ∀ a b, cf n.1 a b = if a = 0 ∧ Even b then p.coeff (b / 2) else 0 := cf_n p
  clear_value b
  clear_value z n
  have sF : sw (z + n).1 = (z + n).1 := by
    show sw (z.1 + n.1) = z.1 + n.1
    rw [map_add, sz, sn, add_comm]
  have n1 : Dn (z + n) = Dn n := by rw [map_add, z0, zero_add]
  have z1 : Dz (z + n) = Dz z := by rw [map_add, n0, add_zero]
  have zn : Dz (Dn n) = 0 := by rw [Dz_Dn, n0, map_zero]
  have nz : Dn (Dz z) = 0 := by rw [← Dz_Dn, z0, map_zero]
  have a1 : Dz (ze * z) = z + ze * Dz z := by rw [Dz_mul, Dz_ze, one_mul]
  have a2 : Dn (et * n) = n + et * Dn n := by rw [Dn_mul, Dn_et, one_mul]
  have a3 : Dn (ze * z) = 0 := by rw [Dn_mul, Dn_ze, z0]; ring
  have a4 : Dz (et * n) = 0 := by rw [Dz_mul, Dz_et, n0]; ring
  have l2 : ∀ F : Fld, La 2 F = algebraMap ℝ Fld 4 * Dz (Dn F) := fun F => by
    rw [La]; simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [Algebra.smul_def]; norm_num
  have b1 : -b + (et - ze) * Dz b = -(z + ze * Dz z) := by
    have h := congrArg Dz hb
    rw [Dz_mul, map_sub, map_sub, Dz_et, Dz_ze, a4, a1] at h; linear_combination h
  have b2 : b + (et - ze) * Dn b = n + et * Dn n := by
    have h := congrArg Dn hb
    rw [Dn_mul, map_sub, map_sub, Dn_et, Dn_ze, a3, a2] at h; linear_combination h
  have b3 : Dz b - Dn b + (et - ze) * Dz (Dn b) = 0 := by
    have h := congrArg Dz b2
    rw [map_add, map_add, Dz_mul, Dz_mul, map_sub, Dz_et, Dz_ze, zn, n0] at h; linear_combination h
  refine ⟨sb, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [l2, n1, zn, mul_zero]
  · refine mul_left_cancel₀ et_ne ?_
    rw [La_mul 4 b sb, mul_zero]
    have h : algebraMap ℝ Fld (2 * (((4:ℕ):ℝ) - 2)) = algebraMap ℝ Fld 4 := by norm_num
    rw [h]; linear_combination algebraMap ℝ Fld 4 * b3
  · rw [l2, D_alg, map_add, a1, a2, map_add, map_add, Dn_mul, z0, Dn_ze, nz]
    rw [show 0 + (0 * Dz z + ze * 0) + (Dn n + Dn (et * Dn n)) = Dn n + Dn (et * Dn n) by ring, D_alg, map_add, zn, Dz_Dn, Dz_mul, Dz_et, zn]
    simp
  · refine mul_left_cancel₀ et_ne ?_
    have su : sw (algebraMap ℝ Fld (1 / 2) * (rhF * (z + n))).1 = (algebraMap ℝ Fld (1 / 2) * (rhF * (z + n))).1 :=
      sw_mul (sw_alg _) (sw_mul sw_rh sF)
    have r : ra b = ze * Dz b + et * Dn b := by show V b + Vb b = _; rw [V_eq, Vb_eq]
    have e1 : Dn (rhF * (z + n)) = ze * (z + n) + rhF * Dn n := by rw [Dn_mul, Dn_rh, n1]
    have e2 : Dz (rhF * (z + n)) = et * (z + n) + rhF * Dz z := by rw [Dz_mul, Dz_rh, z1]
    have e3 : Dz (Dn (rhF * (z + n))) = z + n + ze * Dz z + et * Dn n := by
      rw [e1, map_add, Dz_mul, Dz_mul, Dz_ze, Dz_rh, z1, zn]; ring
    rw [La_mul 3 _ su, D_alg, D_alg, D_alg, e3, e1, e2, a1, a2, r]
    clear su b3 e1 e2 e3 sF sb l2
    generalize Dz b = bz at *
    generalize Dn b = bn at *
    generalize Dz z = z' at *
    generalize Dn n = n' at *
    have hr : rhF = ze * et := rfl
    rw [hr]
    have h : algebraMap ℝ Fld (2 * (((3:ℕ):ℝ) - 2)) = algebraMap ℝ Fld 2 := by norm_num
    rw [h]
    linear_combination (norm := algebra) ze * b1 + et * b2 - hb
  · rw [a1, V_eq, z1]
  · rw [a2, Vb_eq, n1]
  · refine Subtype.ext <| FR.ext fun a b => ?_
    show cf (poR (z.1 + n.1)) a b = cf (n.1 + algebraMap ℝ FR (p.coeff 0)) a b
    rw [poR, cf_mkF, cf_add, cf_add, cz, cn, cf_alg]
    by_cases h0 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h0; simp
    · rw [if_neg h0]
      by_cases h : a ≤ b
      · rw [if_pos h, if_neg (show ¬ (b = 0 ∧ Even a) by omega)]; ring
      · rw [if_neg h, if_neg (show ¬ (a = 0 ∧ Even b) by omega)]; ring

end Ids

namespace Ids

theorem coeff_cF (c : ℝ) (F : Mu Fld) (k : ℕ) : PowerSeries.coeff k (cF c * F) = algebraMap ℝ Fld c * PowerSeries.coeff k F := by
  rw [cF, K0, PowerSeries.coeff_C_mul]
theorem coeff_K0 (a : Fld) (F : Mu Fld) (k : ℕ) : PowerSeries.coeff k (K0 a * F) = a * PowerSeries.coeff k F := PowerSeries.coeff_C_mul _ _ _

end Ids

/-- The harmonic parts: `b_h`, `κ_h`, `u_h` and `ĥ(ζ²)`, `ĥ(η²)` in terms of `F_h`. Exact formal identities. -/
theorem harm_id (w : St) : w.kah = cF (1 / 2) * (w.Fh + mc V w.Fh + mc Vb w.Fh) ∧ mc (La 2) w.Fh = 0 ∧ mc (La 4) w.bhh = 0 ∧
    mc (La 2) w.kah = 0 ∧ mc (La 3) w.uh = cF 6 * w.kah - mc ra w.bhh ∧
    (K0 ze - K0 et) * w.bhh = K0 ze * w.hz - K0 et * w.hn ∧
    mc Dz (K0 ze * w.hz) = w.hz + mc V w.Fh ∧ mc Dn (K0 et * w.hn) = w.hn + mc Vb w.Fh ∧
    mc po w.Fh = w.hn + mc (algebraMap ℝ Fld) (mc (fun q : ℝ[X] => q.coeff 0) w.hh) := by
  have H := fun k => hK (PowerSeries.coeff k w.hh)
  simp only at H
  have e7 : mc Dz (K0 ze * w.hz) = w.hz + mc V w.Fh := by
    ext k : 1
    simp only [St.Fh, St.hz, St.hn, coeff_mc, map_add, coeff_K0]
    rw [(H k).2.2.2.2.2.2.1, map_add]
  have e8 : mc Dn (K0 et * w.hn) = w.hn + mc Vb w.Fh := by
    ext k : 1
    simp only [St.Fh, St.hz, St.hn, coeff_mc, map_add, coeff_K0]
    rw [(H k).2.2.2.2.2.2.2.1, map_add]
  have cb : ∀ k, PowerSeries.coeff k w.bhh = dv (et * aeval (et ^ 2) (PowerSeries.coeff k w.hh) - ze * aeval (ze ^ 2) (PowerSeries.coeff k w.hh)) :=
    fun k => by rw [St.bhh, coeff_mc, map_sub, coeff_K0, coeff_K0, St.hn, St.hz, coeff_mc, coeff_mc]
  have cF' : ∀ k, PowerSeries.coeff k w.Fh = aeval (ze ^ 2) (PowerSeries.coeff k w.hh) + aeval (et ^ 2) (PowerSeries.coeff k w.hh) :=
    fun k => by rw [St.Fh, map_add, St.hn, St.hz, coeff_mc, coeff_mc]
  have ck : ∀ k, PowerSeries.coeff k w.kah = algebraMap ℝ Fld (1 / 2) * (Dz (ze * aeval (ze ^ 2) (PowerSeries.coeff k w.hh)) +
      Dn (et * aeval (et ^ 2) (PowerSeries.coeff k w.hh))) :=
    fun k => by rw [St.kah, coeff_cF, map_add, coeff_mc, coeff_mc, coeff_K0, coeff_K0, St.hn, St.hz, coeff_mc, coeff_mc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, e7, e8, ?_⟩
  · rw [St.kah, e7, e8, St.Fh]; ring
  · ext k : 1
    rw [coeff_mc, cF', (H k).2.2.1, map_zero]
  · ext k : 1
    rw [coeff_mc, cb, (H k).2.2.2.1, map_zero]
  · ext k : 1
    rw [coeff_mc, ck, (H k).2.2.2.2.1, map_zero]
  · ext k : 1
    rw [coeff_mc, map_sub, coeff_cF, coeff_mc, ck, cb, St.uh, coeff_cF, coeff_K0, cF', (H k).2.2.2.2.2.1]
  · ext k : 1
    rw [sub_mul, map_sub, map_sub, coeff_K0, coeff_K0, coeff_K0, coeff_K0, cb, St.hn, St.hz, coeff_mc, coeff_mc]
    linear_combination -(H k).2.1
  · ext k : 1
    rw [coeff_mc, cF', (H k).2.2.2.2.2.2.2.2, map_add, coeff_mc, coeff_mc, St.hn, coeff_mc]

/-! ## Values on `S` -/

namespace Ids

theorem rS_sm {F : FR} (h : FinE F) (d : ℤ) : Summable fun a : ℕ => if 0 ≤ d then cf F a (a + d.toNat) else cf F (a + (-d).toNat) a := by
  have h1 : Summable fun q : ℕ × ℕ => cf F q.1 q.2 := by
    have := h.2 1; simp only [one_pow, mul_one] at this; exact this.of_abs
  by_cases hd : 0 ≤ d
  · simp only [hd, if_true]
    exact h1.comp_injective (i := fun a : ℕ => (a, a + d.toNat)) fun a b h => (Prod.mk.inj h).1
  · simp only [hd, if_false]
    exact h1.comp_injective (i := fun a : ℕ => (a + (-d).toNat, a)) fun a b h => (Prod.mk.inj h).2
theorem rS_add (F G : Fld) (d : ℤ) : rS (F + G).1 d = rS F.1 d + rS G.1 d := by
  rw [rS, rS, rS, ← (rS_sm F.2 d).tsum_add (rS_sm G.2 d)]
  exact tsum_congr fun a => by
    show (if 0 ≤ d then cf (F.1 + G.1) _ _ else cf (F.1 + G.1) _ _) = _
    split <;> rw [cf_add]
theorem rS_sub (F G : Fld) (d : ℤ) : rS (F - G).1 d = rS F.1 d - rS G.1 d := by
  rw [rS, rS, rS, ← (rS_sm F.2 d).tsum_sub (rS_sm G.2 d)]
  exact tsum_congr fun a => by
    show (if 0 ≤ d then cf (F.1 - G.1) _ _ else cf (F.1 - G.1) _ _) = _
    split <;> rw [cf_sub]
theorem rS_rh (F : Fld) (d : ℤ) : rS (rhF * F).1 d = rS F.1 d := by
  rw [rS, (rS_sm (rhF * F).2 d).tsum_eq_zero_add, rS]
  have h0 : ∀ a b, cf (rhF * F).1 (a + 1) (b + 1) = cf F.1 a b := fun a b => by
    show cf (zeR * etR * F.1) _ _ = _
    rw [mul_assoc, cf_ze_succ, cf_et_succ]
  have h1 : ∀ b, cf (rhF * F).1 0 b = 0 := fun b => by
    show cf (zeR * etR * F.1) _ _ = _
    rw [mul_assoc, cf_ze_zero]
  have h2 : ∀ a, cf (rhF * F).1 a 0 = 0 := fun a => by
    show cf (zeR * etR * F.1) _ _ = _
    rw [mul_comm zeR, mul_assoc, cf_et_zero]
  rw [h1, h2, ite_self, zero_add]
  exact tsum_congr fun a => by rw [show a + 1 + d.toNat = a + d.toNat + 1 by ring, show a + 1 + (-d).toNat = a + (-d).toNat + 1 by ring, h0, h0]
theorem VS_rh {E : Mu Fld} (G : Mu Fld) (h : E = (K0 rhF - 1) * G) (k : ℕ) : VS (PowerSeries.coeff k E) := fun d => by
  rw [h, sub_mul, one_mul, map_sub, coeff_K0, rS_sub, rS_rh, sub_self]
theorem V_rh (F : Mu Fld) : mc V (K0 rhF * F) = K0 rhF * (F + mc V F) := by
  ext k : 1
  simp only [coeff_mc, coeff_K0, map_add]
  rw [V_eq, V_eq, Dz_mul, Dz_rh, rhF]; ring
theorem lead0 {B : Type*} [CommRing B] [Algebra ℝ B] (x : BA B) : x.lead 0 = 2 * x.rr - x.p1' - x.p2'
  + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 4) * (2 - x.T - x.Ti)) := rfl
theorem lead3 {B : Type*} [CommRing B] [Algebra ℝ B] (x : BA B) : x.lead 3 = 2 * x.u - 2 * x.rr - algebraMap ℝ B (1 / 3)
  - algebraMap ℝ B (1 / 2) * (x.T + x.Ti) - algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.T + x.Ti + 2)) := rfl
theorem lead4 {B : Type*} [CommRing B] [Algebra ℝ B] (x : BA B) : x.lead 4 = 2 * x.Vu + 4 * x.u - x.rr - x.p2' - x.q1' - algebraMap ℝ B (1 / 6)
  + algebraMap ℝ B (1 / 4) * x.T - algebraMap ℝ B (3 / 4) * x.Ti
  + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.T - 2 * x.Ti - 1)) := rfl
theorem lead5 {B : Type*} [CommRing B] [Algebra ℝ B] (x : BA B) : x.lead 5 = 2 * x.ka - x.q1' - x.q2' + algebraMap ℝ B (3 / 2)
  - algebraMap ℝ B (1 / 4) * (x.T + x.Ti) := rfl

end Ids

theorem Ids.alg2 {B : Type*} [CommRing B] [Algebra ℝ B] (T Ti r z n h v rr : B) :
    2 * (algebraMap ℝ B (1 / 2) * (r * (z + n)) + v) - 2 * rr - algebraMap ℝ B (1 / 3) - algebraMap ℝ B (1 / 2) * (T + Ti)
      - algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (T + Ti + 2))
      + (2 * rr - (algebraMap ℝ B (3 / 4) + algebraMap ℝ B (1 / 4) * T + z + h) - (algebraMap ℝ B (3 / 4) + algebraMap ℝ B (1 / 4) * Ti + n + Ti * h)
      + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 4) * (2 - T - Ti)))
      - (algebraMap ℝ B 2 * v - (1 + Ti) * h - algebraMap ℝ B (4 / 3 + Spin.j ^ 2 / 2) - algebraMap ℝ B (3 / 4 * Spin.j ^ 2) * (T + Ti)) =
    (r - 1) * (z + n) := by
  have e1 : (2:B) * algebraMap ℝ B (1 / 2) = 1 := by rw [← map_ofNat (algebraMap ℝ B) 2, ← map_mul]; norm_num
  algebra

theorem Ids.alg3 (T Ti r z n h b a v v' rr : Mu Fld) :
    cF 2 * (2 * (cF (1 / 2) * (r * (z + n + a)) + v') + 4 * (cF (1 / 2) * (r * (z + n)) + v) - rr -
      (cF (3 / 4) + cF (1 / 4) * Ti + n + Ti * h) - (cF (3 / 4) - cF (1 / 4) * T + (z + a) + (1 - T) * b) - algebraMap ℝ (Mu Fld) (1 / 6) +
      algebraMap ℝ (Mu Fld) (1 / 4) * T - algebraMap ℝ (Mu Fld) (3 / 4) * Ti +
      algebraMap ℝ (Mu Fld) (Spin.j ^ 2 - 1) * (algebraMap ℝ (Mu Fld) (1 / 2) * (T - 2 * Ti - 1))) +
      (2 * rr - (cF (3 / 4) + cF (1 / 4) * T + z + h) - (cF (3 / 4) + cF (1 / 4) * Ti + n + Ti * h) +
      algebraMap ℝ (Mu Fld) (Spin.j ^ 2 - 1) * (algebraMap ℝ (Mu Fld) (1 / 4) * (2 - T - Ti))) -
      (cF 3 * (z + n) + cF 4 * v' + cF 8 * v - (1 + cF 3 * Ti) * h - cF 2 * (1 - T) * b + cF (-13 / 3 - Spin.j ^ 2 / 2) - cF (9 / 4 * Spin.j ^ 2) * Ti + cF (3 / 4 * Spin.j ^ 2) * T) =
    (r - 1) * (6 * (z + n) + 2 * a) := by
  simp only [cF_eq]; algebra

set_option maxHeartbeats 1000000 in
/-- The leading rows on `S`, in the unknowns `b_*, k, v, F_h`. Exact. `T = η²`, `T⁻¹ = ζ²`. -/
theorem lead_id (w : St) (k : ℕ) :
    VS (PowerSeries.coeff k (w.ba.lead 5 - (cF 2 * w.ks - (cF 2 - K0 (et ^ 2) - K0 (ze ^ 2)) * w.bS))) ∧
    VS (PowerSeries.coeff k (w.ba.lead 3 + w.ba.lead 0 - (cF 2 * w.vs - (1 + K0 (ze ^ 2)) * w.hs - cF (4 / 3 + Spin.j ^ 2 / 2)
      - cF (3 / 4 * Spin.j ^ 2) * (K0 (et ^ 2) + K0 (ze ^ 2))))) ∧
    VS (PowerSeries.coeff k (cF 2 * w.ba.lead 4 + w.ba.lead 0 - (cF 3 * w.Fh + cF 4 * mc V w.vs + cF 8 * w.vs
      - (1 + cF 3 * K0 (ze ^ 2)) * w.hs - cF 2 * (1 - K0 (et ^ 2)) * w.bS + cF (-13 / 3 - Spin.j ^ 2 / 2) - cF (9 / 4 * Spin.j ^ 2) * K0 (ze ^ 2)
      + cF (3 / 4 * Spin.j ^ 2) * K0 (et ^ 2)))) := by
  obtain ⟨_, _, _, _, _, _, e7, e8, _⟩ := harm_id w
  have eu : mc V w.uu = cF (1 / 2) * (K0 rhF * (w.Fh + mc V w.Fh)) + mc V w.vs := by
    rw [← V_rh]; ext k : 1
    simp only [St.uu, St.uh, coeff_mc, map_add, coeff_cF, D_alg]
  have eF : w.Fh = w.hz + w.hn := rfl
  refine ⟨VS_rh 0 ?_ k, VS_rh w.Fh ?_ k, VS_rh (6 * w.Fh + 2 * mc V w.Fh) ?_ k⟩
  · rw [lead5]; simp only [St.ba, St.kah, cF_eq]
    generalize w.hs = hs, w.bS = bS, mc Dz _ = a, mc Dn _ = b
    algebra
  · rw [lead3, lead0]; simp only [St.ba, St.uu, St.uh, cF_eq]
    rw [eF]
    exact alg2 _ _ _ _ _ _ _ _
  · rw [lead4, lead0]; simp only [St.ba, eu, e7]
    exact alg3 _ _ _ _ _ _ _ _ _ _ _

end

end ExA

end KerrPerfectFluid
