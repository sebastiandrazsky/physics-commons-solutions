import KerrSource.Core.Equation.SurfaceModesPath

/-! # Values on `S`: the estimate of one harmonic -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

variable {fx : Fx}

def ab : Sn ℝ := ⟨fun x => |x|, abs_nonneg, abs_add_le, fun r a => by rw [smul_eq_mul, abs_mul], fun a => (Real.norm_eq_abs a).ge⟩
theorem km_pow_eq {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] (N : ℕ) (ν : ℝ) (k : ℕ) :
    (Tr.km N ν : Tr N D) ^ k = Tr.sgl (0, 0, k) (algebraMap ℝ D (ν ^ k)) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, map_one]; rfl
  | succ k ih => rw [pow_succ, ih, Tr.km, Tr.sgl_mul, ← map_mul, ← pow_succ]; rfl

section C5

variable (p : Par fx) (u : Pth p.toRd)

def wR (j : ℤ) : ℝ := p.Ro ^ j
theorem wR_le (j : ℤ) : wR p j ≤ om p.Ro p.ri j := by
  unfold wR om; split
  · exact le_rfl
  · rename_i h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    obtain rfl : j = -(n:ℤ) := by omega
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos p.ri_pos n) (pow_le_pow_left₀ p.ri_pos.le p.ri_le n)
theorem wR0 (j : ℤ) : 0 ≤ wR p j := (zpow_pos p.Ro_pos j).le
theorem gd_wR : Gd p (wR p) ab :=
  ⟨wR0 p, fun i j => (zpow_add₀ p.Ro_pos.ne' i j).le, zpow_zero _, (abs_one).le, fun a b => (abs_mul a b).le,
    fun j => (wR_le p j).trans (le_mul_of_one_le_right (p.om_pos j).le ((pw_laws 5).1 j))⟩

/-- `1 + ω_g`. -/
def omg : p.PT 3 := iT (((Ub p u 5 le_rfl)⁻¹ : (p.PT 5)ˣ) : p.PT 5) * DT ((Ub p u 5 le_rfl : (p.PT 5)ˣ) : p.PT 5)
def g5 : p.PT 5 := Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (u.g k)
def gi5 : p.PT 5 := Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (u.gi k)
theorem g5_inv : (1 + g5 p u) * (1 + gi5 p u) = 1 := ser_inv _ _ (ginv (p.toPT 5 le_rfl) u)
theorem omg_eq : omg p u = 1 + iT (1 + gi5 p u) * DT (1 + g5 p u) := by
  set s : p.PT 5 := Tr.cst p.N (LA.sgl 1 1) * (1 + Tr.k2 p.N p.ϖ) with hs
  set s' : p.PT 5 := Tr.cst p.N (LA.sgl (-1) 1) * (1 - Tr.k2 p.N p.ϖ + Tr.k2 p.N p.ϖ ^ 2) with hs'
  have h1 : ((Ub p u 5 le_rfl : (p.PT 5)ˣ) : p.PT 5) = s * (1 + g5 p u) := by
    have h2 : Pr (p.toPT 5 le_rfl) u (1:ℝ) = 1 := by rw [← Pz_mul_Pn]; exact Pz_Pn_one p u 5 le_rfl
    have h3 : ((Ub p u 5 le_rfl : (p.PT 5)ˣ) : p.PT 5) = Pr (p.toPT 5 le_rfl) u (1:ℝ) * Tr.cst p.N (LA.sgl 1 1) * (1 + Tr.k2 p.N p.ϖ) * (1 + g5 p u) := rfl
    rw [h3, h2, one_mul]
  have h4 : (((Ub p u 5 le_rfl)⁻¹ : (p.PT 5)ˣ) : p.PT 5) = s' * (1 + gi5 p u) := rfl
  have h5 : iT s' * iT s = 1 := by
    rw [← map_mul, ← map_one iT]
    congr 1
    have h6 : (Tr.cst p.N (LA.sgl (-1) 1) : p.PT 5) * Tr.cst p.N (LA.sgl 1 1) = 1 := by rw [cst_mul, LA.sgl_mul, one_mul]; rfl
    calc s' * s = (Tr.cst p.N (LA.sgl (-1) 1) * Tr.cst p.N (LA.sgl 1 1)) * ((1 - Tr.k2 p.N p.ϖ + Tr.k2 p.N p.ϖ ^ 2) * (1 + Tr.k2 p.N p.ϖ)) := by
          rw [hs, hs']; ring
      _ = 1 := by rw [h6, k2_inv, one_mul]
  have h6 : iT (1 + gi5 p u) * iT (1 + g5 p u) = 1 := by rw [← map_mul, mul_comm, g5_inv, map_one]
  rw [omg, h1, h4, DT_mul, DT_s, map_mul]
  linear_combination (iT (1 + gi5 p u) * iT (1 + g5 p u) + iT (1 + gi5 p u) * DT (1 + g5 p u)) * h5 + h6
theorem norm_PT_le (a : ℕ) (f : p.PT a) : ‖f‖ₑ ≤ gN (wo p a) ab f := by
  rw [← ofReal_norm, show ‖f‖ = ∑ q ∈ liveS p.N, ‖f.co q‖ from rfl, ENNReal.ofReal_sum_of_nonneg fun q _ => norm_nonneg _, gN_eq]
  refine le_trans (Finset.sum_le_sum fun q _ => ?_) (ENNReal.sum_le_tsum (liveS p.N))
  rw [LA.norm_def, ENNReal.ofReal_tsum_of_nonneg (fun j => (Wpt _ _ _ _ a).nonneg j _) (f.co q).sm]; rfl
theorem gd_w5 : Gd p (wo p 5) ab := gd_wo p 5 le_rfl (abs_one).le fun a b => (abs_mul a b).le
theorem g5_le : gN (wo p 5) ab (g5 p u) ≤ p.pN u := (gN_serP (gd_w5 p) (cst_toPT p 5 le_rfl) _).trans (ser_le_pN u).2.1
theorem gN_iT (w : ℤ → ℝ) (f : p.PT 5) : gN w ab (iT f) = gN w ab f :=
  tsum_congr fun q => tsum_congr fun j => by rw [iT_co]
theorem omg_L (h : p.pN u < 1) (q : Ix) : coL q 0 (omg p u) = if q = (0, 0, 0) then 1 else 0 := by
  have h1 : ‖iT (g5 p u)‖ < 1 := by
    have h2 := ((norm_PT_le p 5 (g5 p u)).trans (g5_le p u)).trans_lt h
    rw [← ofReal_norm, ENNReal.ofReal_lt_one] at h2
    exact (iT_norm _).trans_lt h2
  rw [omg_eq, map_add, res_zero iT DT DT_mul (coL q 0) (fun f => DT_L f q) _ _ (g5_inv p u) h1, add_zero, coL_apply]
  show ((if q = (0, 0, 0) ∧ live p.N q then (1 : LA (W3 p)) else 0) : LA (W3 p)).co 0 = _
  by_cases h3 : q = (0, 0, 0)
  · have h4 : live p.N (0, 0, 0) := ⟨by norm_num, p.Npos⟩
    rw [if_pos h3, h3, if_pos ⟨rfl, h4⟩, show (1 : LA (W3 p)) = LA.sgl 0 1 from rfl]; simp [LA.sgl]
  · rw [if_neg h3, if_neg fun h5 => h3 h5.1]; rfl
/-- One harmonic of a field. -/
theorem extr0 (h : p.pN u < 1) (F : Fld) (d : ℕ) (q : Ix) :
    coL q 0 (iT (evF (((Ub p u 5 le_rfl)⁻¹ : (p.PT 5)ˣ) : p.PT 5) (Ub p u 5 le_rfl : p.PT 5) F) *
      (iT (((Ub p u 5 le_rfl)⁻¹ : (p.PT 5)ˣ) : p.PT 5) ^ d * omg p u)) = if q = (0, 0, 0) then rS F.1 d else 0 := by
  set U := Ub p u 5 le_rfl with hU
  have hc : Continuous (iT : p.PT 5 →ₐ[ℝ] p.PT 3) := AddMonoidHomClass.continuous_of_bound iT 1 fun f => by rw [one_mul]; exact iT_norm f
  have h1 := (((evF_S U F).map (iT : p.PT 5 →ₐ[ℝ] p.PT 3) hc).mul_right (iT ((U⁻¹ : (p.PT 5)ˣ) : p.PT 5) ^ d * omg p u)).mapL (coL q 0)
  have h2 : ∀ e : ℤ, coL q 0 (iT (rS F.1 e • ((U ^ e : (p.PT 5)ˣ) : p.PT 5)) * (iT ((U⁻¹ : (p.PT 5)ˣ) : p.PT 5) ^ d * omg p u)) =
      if e = d then (if q = (0, 0, 0) then rS F.1 d else 0) else 0 := fun e => by
    have h3 : iT ((U ^ e : (p.PT 5)ˣ) : p.PT 5) * iT ((U⁻¹ : (p.PT 5)ˣ) : p.PT 5) ^ d = iT ((U ^ (e - d) : (p.PT 5)ˣ) : p.PT 5) := by
      rw [← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_sub, zpow_natCast, inv_pow]
    rw [map_smul iT]
    refine (congrArg (coL q 0) (Tr.smul_mul _ _ _)).trans ?_
    refine ((coL q 0).map_smul _ _).trans ?_
    rw [← mul_assoc, h3, smul_eq_mul]
    split
    · rename_i h4
      rw [h4, sub_self, zpow_zero, Units.val_one, map_one, one_mul, omg_L p u h]
      split <;> simp
    · rename_i h4
      rw [omg, res_pow iT DT DT_mul (coL q 0) (fun f => DT_L f q) U _ (sub_ne_zero.2 h4), mul_zero]
  have h3 := h1.unique (hasSum_single (d:ℤ) fun e he => by
    rw [Function.comp_apply, h2, if_neg he])
  rw [h3, Function.comp_apply, h2, if_pos rfl]
theorem iT_km (k : ℕ) : iT ((Tr.km p.N p.ν : p.PT 5) ^ k) = Tr.sgl (0, 0, k) (algebraMap ℝ _ (p.ν ^ k)) := by
  rw [km_pow_eq]
  refine Tr.ext' fun q _ => LA.ext' fun j => ?_
  rw [iT_co]
  simp only [Tr.sgl]
  split
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]; rfl
  · rfl
/-- **The residue formula.** -/
theorem extr (h : p.pN u < 1) (F : Mu Fld) (d : ℕ) (k0 : ℕ) (hk : k0 < p.N) :
    coL (0, 0, k0) 0 (iT (p.bd u 5 le_rfl F) * (iT (((Ub p u 5 le_rfl)⁻¹ : (p.PT 5)ˣ) : p.PT 5) ^ d * omg p u)) =
      p.ν ^ k0 * rS (PowerSeries.coeff k0 F).1 d := by
  rw [bd_eq, evN_apply, map_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single k0]
  · rw [map_mul iT, mul_assoc, iT_km, coL_apply, sgl_mul_co _ _ ⟨by norm_num, hk⟩, if_pos le_rfl, tsub_self, Algebra.algebraMap_eq_smul_one,
      Algebra.smul_mul_assoc, one_mul, LA.co_smul, ← coL_apply, extr0 p u h, if_pos (show (0:Ix) = (0, 0, 0) from rfl), smul_eq_mul]
  · intro k _ hne
    rw [map_mul iT, mul_assoc, iT_km, coL_apply, sgl_mul_co _ _ ⟨by norm_num, hk⟩]
    split
    · rename_i h1
      have h2 : k ≤ k0 := h1.2.2
      rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul, LA.co_smul, ← coL_apply, extr0 p u h, if_neg, smul_zero]
      intro h3
      have h4 : k0 - k = 0 := congrArg (fun q : Ix => q.2.2) h3
      omega
    · rfl
  · intro h1; exact absurd (Finset.mem_range.2 hk) h1

end C5

end RestrAux

end

end ExA

end KerrPerfectFluid
