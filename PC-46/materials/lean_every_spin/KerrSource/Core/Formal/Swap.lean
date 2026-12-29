import KerrSource.Core.Estimate.Identities
import KerrSource.Core.Formal.FieldModes

/-! # The formal solution: symmetry of the entries -/

open Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace Formal1

open ModeAlg

/-! ### The swap `ζ ↔ η`, the derivations `V`, `V̄` -/

def swR (F : FR) : FR := mkF fun a b => cf F b a
theorem FinE_sw {F : FR} (h : FinE F) : FinE (swR F) := by
  obtain ⟨⟨m, hm⟩, hs⟩ := h
  refine ⟨⟨m, fun a b hab => by rw [swR, cf_mkF]; exact hm b a hab.symm⟩, fun Z => ?_⟩
  have := (Equiv.prodComm ℕ ℕ).summable_iff.2 (hs Z)
  refine this.congr fun q => ?_
  simp only [Function.comp, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, swR, cf_mkF]
  rw [add_comm]
def sw : Fld →ₐ[ℝ] Fld where
  toFun F := ⟨swR F.1, FinE_sw F.2⟩
  map_one' := Subtype.ext <| FR.ext fun a b => by
    show cf (swR 1) a b = cf 1 a b
    have := cf_alg 1; rw [map_one] at this
    rw [swR, cf_mkF, this, this]; simp only [and_comm]
  map_mul' F G := Subtype.ext <| FR.ext fun a b => by
    show cf (swR (F.1 * G.1)) a b = cf (swR F.1 * swR G.1) a b
    rw [swR, cf_mkF, cf_mul, cf_mul, Finset.sum_comm]; simp only [swR, cf_mkF]
  map_zero' := Subtype.ext <| FR.ext fun a b => by
    show cf (swR 0) a b = cf 0 a b
    rw [swR, cf_mkF, cf_zero, cf_zero]
  map_add' F G := Subtype.ext <| FR.ext fun a b => by
    show cf (swR (F.1 + G.1)) a b = cf (swR F.1 + swR G.1) a b
    rw [cf_add]; simp only [swR, cf_mkF, cf_add]
  commutes' c := Subtype.ext <| FR.ext fun a b => by
    show cf (swR (algebraMap ℝ FR c)) a b = cf (algebraMap ℝ FR c) a b
    rw [swR, cf_mkF, cf_alg, cf_alg]; simp only [and_comm]
@[simp] theorem cf_sw (F : Fld) (a b : ℕ) : cf (sw F).1 a b = cf F.1 b a := by show cf (swR F.1) a b = _; rw [swR, cf_mkF]
theorem Fld_ext {F G : Fld} (h : ∀ a b, cf F.1 a b = cf G.1 a b) : F = G := Subtype.ext (FR.ext h)
theorem sw_ze : sw ze = et := Fld_ext fun a b => by rw [cf_sw, cf_ze, cf_et]; simp only [and_comm]
theorem sw_et : sw et = ze := Fld_ext fun a b => by rw [cf_sw, cf_ze, cf_et]; simp only [and_comm]
theorem sw_V (F : Fld) : sw (V F) = Vb (sw F) := Fld_ext fun a b => by rw [cf_sw, cf_V, cf_Vb, cf_sw]
theorem sw_Vb (F : Fld) : sw (Vb F) = V (sw F) := Fld_ext fun a b => by rw [cf_sw, cf_V, cf_Vb, cf_sw]
theorem sw_Dz (F : Fld) : sw (Dz F) = Dn (sw F) := Fld_ext fun a b => by rw [cf_sw, cf_Dz, cf_Dn, cf_sw]
theorem sw_Dn (F : Fld) : sw (Dn F) = Dz (sw F) := Fld_ext fun a b => by rw [cf_sw, cf_Dz, cf_Dn, cf_sw]
theorem sw_dv (F : Fld) : sw (dv F) = dv F := Fld_ext fun a b => by rw [cf_sw]; exact dv_symm F.1 b a
theorem sw_sym {F : Fld} (h : Sym F) : sw F = F := Fld_ext fun a b => by rw [cf_sw]; exact h.1 b a
theorem sw_z (p : ℝ[X]) : sw (aeval (ze ^ 2) p) = aeval (et ^ 2) p := by
  rw [← Polynomial.aeval_algHom_apply, map_pow, sw_ze]
theorem sw_n (p : ℝ[X]) : sw (aeval (et ^ 2) p) = aeval (ze ^ 2) p := by
  rw [← Polynomial.aeval_algHom_apply, map_pow, sw_et]

theorem V_leib (F G : Fld) : V (F * G) = V F * G + F * V G := Fld_ext fun a b => by
  rw [cf_V]
  show a * cf (F.1 * G.1) a b = cf ((V F).1 * G.1 + F.1 * (V G).1) a b
  rw [cf_add, cf_mul, cf_mul, cf_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  rw [cf_V, cf_V, ← this]; push_cast; ring
theorem Vb_leib (F G : Fld) : Vb (F * G) = Vb F * G + F * Vb G := by
  have h := congrArg sw (V_leib (sw F) (sw G))
  have hh : ∀ F : Fld, sw (sw F) = F := fun F => Fld_ext fun a b => by rw [cf_sw, cf_sw]
  rw [sw_V, map_mul sw, map_add sw, map_mul sw, map_mul sw, sw_V, sw_V, hh, hh] at h
  exact h
/-- `-2T∂_T`. -/
def dl : Fld →ₗ[ℝ] Fld := V - Vb
theorem dl_leib (F G : Fld) : dl (F * G) = dl F * G + F * dl G := by
  simp only [dl, LinearMap.sub_apply, V_leib, Vb_leib]; ring
theorem cf_dl (F : Fld) (a b : ℕ) : cf (dl F).1 a b = ((a:ℝ) - b) * cf F.1 a b := by
  show cf ((V F).1 - (Vb F).1) a b = _; rw [cf_sub, cf_V, cf_Vb]; ring
theorem sw_dl (F : Fld) : sw (dl F) = -dl (sw F) := by
  simp only [dl, LinearMap.sub_apply, map_sub, sw_V, sw_Vb]; ring
theorem V_et : V et = 0 := Fld_ext fun a b => by
  rw [cf_V, cf_et]; show _ = cf 0 a b; rw [cf_zero]; split_ifs with h
  · rw [h.1]; simp
  · simp

/-- `V` kills functions of `η`, `V̄` functions of `ζ`. -/
theorem V_n (p : ℝ[X]) : V (aeval (et ^ 2) p) = 0 := by
  let δ : Derivation ℝ Fld Fld := Derivation.mk' V fun a b => by rw [V_leib]; simp only [smul_eq_mul]; ring
  have h : δ (aeval (et ^ 2) p) = 0 := by
    rw [Derivation.map_aeval]
    have : δ (et ^ 2) = 0 := by show V (et ^ 2) = 0; rw [pow_two, V_leib, V_et]; ring
    rw [this, smul_zero]
  exact h
theorem Vb_z (p : ℝ[X]) : Vb (aeval (ze ^ 2) p) = 0 := by
  have := congrArg sw (V_n p)
  rwa [sw_V, sw_n, map_zero] at this
theorem Dz_ze_mul (F : Fld) : Dz (ze * F) = F + V F := Fld_ext fun a b => by
  rw [cf_Dz, cf_ze_mul', ite_eq_right (Nat.succ_ne_zero a), Nat.add_sub_cancel]
  show _ = cf (F.1 + (V F).1) a b; rw [cf_add, cf_V]; ring

/-! ### Restriction to `S` -/

theorem rS_dl (F : Fld) (d : ℤ) : rS (dl F).1 d = -d * rS F.1 d := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [rS_nat, rS_nat, ← tsum_mul_left]
    exact tsum_congr fun a => by rw [cf_dl]; push_cast; ring
  · rw [rS_neg, rS_neg, ← tsum_mul_left]
    exact tsum_congr fun a => by rw [cf_dl]; push_cast; ring
theorem rS_sw (F : Fld) (d : ℤ) : rS (sw F).1 d = rS F.1 (-d) := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [rS_nat, rS_neg]; exact tsum_congr fun a => cf_sw _ _ _
  · rw [neg_neg, rS_nat, rS_neg]; exact tsum_congr fun a => cf_sw _ _ _

theorem rS_fiber (F : Fld) (x : ℝ) (hx : 0 < x) (d : ℤ) :
    ∑' q : (fun q : ℕ × ℕ => (q.2:ℤ) - q.1) ⁻¹' {d}, cf F.1 q.1.1 q.1.2 • (x⁻¹ ^ q.1.1 * x ^ q.1.2) = rS F.1 d * x ^ d := by
  have hx' := hx.ne'
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · let e : ℕ ≃ (fun q : ℕ × ℕ => (q.2:ℤ) - q.1) ⁻¹' {(n:ℤ)} :=
      { toFun := fun a => ⟨(a, a + n), by simp⟩
        invFun := fun q => q.1.1
        left_inv := fun a => rfl
        right_inv := fun q => by
          have : ((q.1.2:ℤ) - q.1.1) = n := q.2
          exact Subtype.ext (Prod.ext rfl (by show q.1.1 + n = q.1.2; omega)) }
    rw [← e.tsum_eq, rS_nat, ← tsum_mul_right]
    refine tsum_congr fun a => ?_
    show cf F.1 a (a + n) • (x⁻¹ ^ a * x ^ (a + n)) = _
    rw [smul_eq_mul, zpow_natCast, pow_add, ← mul_assoc (x⁻¹ ^ a), ← mul_pow, inv_mul_cancel₀ hx', one_pow, one_mul]
  · let e : ℕ ≃ (fun q : ℕ × ℕ => (q.2:ℤ) - q.1) ⁻¹' {-(n:ℤ)} :=
      { toFun := fun a => ⟨(a + n, a), by simp⟩
        invFun := fun q => q.1.2
        left_inv := fun a => rfl
        right_inv := fun q => by
          have : ((q.1.2:ℤ) - q.1.1) = -n := q.2
          exact Subtype.ext (Prod.ext (by show q.1.2 + n = q.1.1; omega) rfl) }
    rw [← e.tsum_eq, rS_neg, ← tsum_mul_right]
    refine tsum_congr fun a => ?_
    show cf F.1 (a + n) a • (x⁻¹ ^ (a + n) * x ^ a) = _
    rw [smul_eq_mul, zpow_neg, zpow_natCast, pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hx', one_pow, one_mul, inv_pow]
theorem ev_S (F : Fld) (x : ℝ) (hx : 0 < x) : HasSum (fun d : ℤ => rS F.1 d * x ^ d) (evF x⁻¹ x F) := by
  have h1 : Summable fun q : ℕ × ℕ => cf F.1 q.1 q.2 • (x⁻¹ ^ q.1 * x ^ q.2) := ((evR_laws x⁻¹ x).2.2.2 F.1 F.2).of_norm
  have h2 := h1.hasSum.tsum_fiberwise fun q : ℕ × ℕ => (q.2:ℤ) - q.1
  refine h2.congr_fun ?_ |> id
  intro d; exact (rS_fiber F x hx d).symm
/-- The kernel of the restriction, by values. -/
theorem VS_ev (F : Fld) : VS F ↔ ∀ x : ℝ, 0 < x → evF x⁻¹ x F = 0 := by
  constructor
  · intro h x hx
    have := ev_S F x hx
    simp only [h _, zero_mul] at this
    exact this.unique hasSum_zero
  · intro h
    obtain ⟨M, hM⟩ := rL_bd F
    let p : ℝ[X] := ∑ i ∈ Finset.range (4 * M + 1), C (rS F.1 ((i:ℤ) - 2 * M)) * X ^ i
    have hp : p = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot p (Set.Infinite.mono (s := Set.Ioi 0) (fun x hx => ?_) (Set.Ioi_infinite 0))
      have hx : (0:ℝ) < x := hx
      have h1 := ev_S F x hx
      rw [h x hx] at h1
      have h2 : HasSum (fun d : ℤ => rS F.1 d * x ^ d) (∑ d ∈ (Finset.range (4 * M + 1)).image (fun i : ℕ => (i:ℤ) - 2 * M), rS F.1 d * x ^ d) := by
        refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
        have : 2 * (M:ℤ) < |d| := by
          by_contra hc
          refine hd (Finset.mem_image.2 ⟨(d + 2 * M).toNat, ?_, ?_⟩)
          · rw [not_lt, abs_le] at hc; rw [Finset.mem_range]; omega
          · rw [not_lt, abs_le] at hc; omega
        have := hM d this
        rw [rL_def] at this; rw [this, zero_mul]
      have h3 := h2.unique h1
      rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab)] at h3
      show p.eval x = 0
      have h4 : p.eval x = x ^ (2 * M) * ∑ i ∈ Finset.range (4 * M + 1), rS F.1 ((i:ℤ) - 2 * M) * x ^ ((i:ℤ) - 2 * M) := by
        rw [eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eval_mul, eval_C, eval_pow, eval_X, zpow_sub₀ hx.ne', zpow_natCast, show (2 * (M:ℤ)) = ((2 * M : ℕ):ℤ) by push_cast; rfl, zpow_natCast]
        field_simp
      rw [h4, h3, mul_zero]
    intro d
    by_cases hd : 2 * (M:ℤ) < |d|
    · exact hM d hd
    · rw [not_lt, abs_le] at hd
      have h1 : p.coeff (d + 2 * M).toNat = 0 := by rw [hp, coeff_zero]
      rw [finsetSum_coeff, Finset.sum_eq_single (d + 2 * M).toNat] at h1
      · rw [coeff_C_mul_X_pow, ite_eq_left rfl] at h1
        rwa [show (((d + 2 * M).toNat : ℕ) : ℤ) - 2 * M = d by omega] at h1
      · intro i _ hi; rw [coeff_C_mul_X_pow, ite_eq_right hi.symm]
      · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn
/-- Fields that vanish on `S`. -/
def IS : Ideal Fld where
  carrier := {F | VS F}
  add_mem' {F G} hF hG := (VS_ev _).2 fun x hx => by rw [map_add, (VS_ev _).1 hF x hx, (VS_ev _).1 hG x hx, add_zero]
  zero_mem' := (VS_ev _).2 fun x hx => map_zero _
  smul_mem' c {F} hF := (VS_ev _).2 fun x hx => by rw [smul_eq_mul, map_mul, (VS_ev _).1 hF x hx, mul_zero]

theorem rL_et2 (d : ℤ) (F : Fld) : rL d (et ^ 2 * F) = rL (d - 2) F := by
  rw [pow_two, mul_assoc, rL_et, rL_et]; congr 1; ring
theorem rL_ze2 (d : ℤ) (F : Fld) : rL d (ze ^ 2 * F) = rL (d + 2) F := by
  rw [pow_two, mul_assoc, rL_ze, rL_ze]; congr 1; ring
theorem rL_hs (F : Fld) (d : ℤ) : rL d (hsL F) = if Even d then (rL d F - rL (d - 2) F) / (1 - d) else 0 := by
  have h : ∀ a b, cf (hsL F).1 a b = if a = 0 ∧ Even b then (rS F.1 b - rS F.1 (b - 2)) / (1 - b)
    else if b = 0 ∧ Even a then (rS F.1 (-a) - rS F.1 (-a - 2)) / (1 + a) else 0 := fun a b => by
    show cf (hsR F.1) a b = _; rw [hsR, cf_mkF]
  simp only [rL_def]
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [rS_nat, tsum_eq_single 0 fun a ha => by rw [h, ite_eq_right (by omega), ite_eq_right (by omega)], h, zero_add]
    by_cases hn : Even n
    · rw [ite_eq_left ⟨rfl, hn⟩, ite_eq_left (by exact_mod_cast hn)]; push_cast; ring
    · have h2 : ¬ (n = 0 ∧ Even 0) := fun h1 => hn (by rw [h1.1]; exact Even.zero)
      have h3 : ¬ Even (n:ℤ) := by exact_mod_cast hn
      have h4 : ¬ (0 = 0 ∧ Even n) := fun h => hn h.2
      rw [ite_eq_right h4, ite_eq_right h2, ite_eq_right h3]
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [rS_neg, tsum_eq_single 0 fun a ha => by rw [h, ite_eq_right (by omega), ite_eq_right (by omega)], h]
      simp
    · rw [rS_neg, tsum_eq_single 0 fun a ha => by rw [h, ite_eq_right (by omega), ite_eq_right (by omega)], h, zero_add, ite_eq_right (by omega)]
      by_cases hn : Even n
      · rw [ite_eq_left ⟨rfl, hn⟩, ite_eq_left (by rw [even_neg]; exact_mod_cast hn)]; push_cast; ring
      · rw [ite_eq_right (fun h => hn h.2), ite_eq_right (show ¬ Even (-(n:ℤ)) by rw [even_neg]; exact_mod_cast hn)]

section bs

variable {F : Fld} (hF : Sym F) (hS : VS F)
include hF hS

/-- `V b_*` is symmetric on `S`, because `b_* = 0` there. -/
theorem bS_symm (d : ℤ) : rL (-d) (V F) = rL d (V F) := by
  have h1 := rS_dl F d
  rw [hS d, mul_zero] at h1
  have h2 : rL d (V F) = rL d (Vb F) := by
    have : rL d (dl F) = rL d (V F) - rL d (Vb F) := map_sub (rL d) _ _
    rw [rL_def, h1] at this; linarith
  rw [h2, rL_def, rL_def, ← rS_sw, sw_V, sw_sym hF]
theorem bS_odd {d : ℤ} (hd : Odd d) : rL d (V F) = 0 := (rL_odd hF hd).2
theorem r_bS : sw (V F) - V F ∈ IS := fun d => by
  show rL d _ = 0; rw [map_sub, rL_def, rS_sw, ← rL_def, bS_symm hF hS, sub_self]
theorem r_hs : sw (hsL (V F)) - ze ^ 2 * hsL (V F) ∈ IS := fun d => by
  show rL d _ = 0
  rw [map_sub, rL_def, rS_sw, ← rL_def, rL_ze2, rL_hs, rL_hs]
  by_cases h : Even d
  · rw [ite_eq_left (by rwa [even_neg]), ite_eq_left (by rw [Int.even_add]; simp [h]), show -d - 2 = -(d + 2) by ring, bS_symm hF hS,
      bS_symm hF hS, show d + 2 - 2 = d by ring]
    have h1 : (1:ℝ) + d ≠ 0 := by
      have : (1:ℤ) + d ≠ 0 := by intro h2; rw [Int.even_iff] at h; omega
      exact_mod_cast this
    push_cast
    have h2 : (1:ℝ) - (d + 2) ≠ 0 := by intro h3; exact h1 (by linarith)
    have h3 : (1:ℝ) - -d ≠ 0 := by intro h3; exact h1 (by linarith)
    field_simp; ring
  · rw [ite_eq_right (by rwa [even_neg]), ite_eq_right (by rw [Int.even_add]; simp [h]), sub_self]
theorem r_dhs : dl (hsL (V F)) - ((1 - et ^ 2) * V F - hsL (V F)) ∈ IS := fun d => by
  show rL d _ = 0
  rw [sub_mul, one_mul, map_sub, map_sub, map_sub, rL_et2, rL_def d (dl _), rS_dl, ← rL_def, rL_hs]
  by_cases h : Even d
  · rw [ite_eq_left h]
    have h1 : (1:ℝ) - d ≠ 0 := by
      have : (1:ℤ) - d ≠ 0 := by intro h2; rw [Int.even_iff] at h; omega
      exact_mod_cast this
    field_simp; ring
  · rw [Int.not_even_iff_odd] at h
    rw [ite_eq_right (Int.not_even_iff_odd.2 h), bS_odd hF hS h, bS_odd hF hS (by rw [Int.odd_iff] at h ⊢; omega)]; ring

end bs

end Formal1

end

end ExA

end KerrPerfectFluid
