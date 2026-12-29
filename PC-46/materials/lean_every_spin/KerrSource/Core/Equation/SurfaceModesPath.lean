import KerrSource.Core.Equation.SurfaceModes

/-! # Values on `S` and the end of the path -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

variable {fx : Fx}

section bdry

variable (p : Par fx) (u : Pth p.toRd)

theorem cst_zero {D : Type} [NormedCommRing D] (N : ℕ) : Tr.cst N (0 : D) = 0 := Tr.ext' fun q _ => by simp [Tr.cst, Tr.sgl]
theorem Pz_Pn_one (a : ℕ) (ha : a ≤ 5) : Pz (p.toPT a ha) u * Pn (p.toPT a ha) u (1:ℝ) = 1 := by
  rw [Pz_mul_Pn, Pr, rP_eq, show (LA.sgl 0 1 : LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a)) = 1 from rfl, sub_self, cst_zero, zero_mul, add_zero, mul_one, cst_one]
/-- `η̂ = ζ̂⁻¹` on `S`. -/
def Ub (a : ℕ) (ha : a ≤ 5) : (p.PT a)ˣ :=
  ⟨Pn (p.toPT a ha) u (1:ℝ), Pz (p.toPT a ha) u, by rw [mul_comm]; exact Pz_Pn_one p u a ha, Pz_Pn_one p u a ha⟩
theorem bd_eq (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) : p.bd u a ha F =
    evN (evF (((Ub p u a ha)⁻¹ : (p.PT a)ˣ) : p.PT a) (Ub p u a ha : p.PT a)) p.N (Tr.km p.N p.ν) (Tr.km_pow _ _) F := by
  unfold Par.bd Par.at_
  rw [map_one]; rfl
theorem bd_VS' (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) (h : ∀ k < p.N, VS (PowerSeries.coeff k F)) : p.bd u a ha F = 0 := by
  rw [bd_eq, evN_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have h1 := evF_S (Ub p u a ha) (PowerSeries.coeff k F)
  simp only [h k (Finset.mem_range.1 hk) _, zero_smul] at h1
  rw [h1.unique hasSum_zero, mul_zero]

/-! ## `ς ∂_ς` -/

abbrev W5 := Wpt p.Ro p.ri p.ri_pos p.ri_le 5
abbrev W3 := Wpt p.Ro p.ri p.ri_pos p.ri_le 3

variable {p}

theorem dT_le (f : LA (W5 p)) (j : ℤ) : (W3 p).n j ((j:ℝ) * f.co j) ≤ (W5 p).n j (f.co j) := by
  show om p.Ro p.ri j * pw 3 j * |(j:ℝ) * f.co j| ≤ om p.Ro p.ri j * pw 5 j * |f.co j|
  have h2 : pw 5 j = pw 3 j * (1 + |(j:ℝ)|) := by
    unfold pw; rw [show 5 = 3 + 2 by norm_num, pow_add, Real.sq_sqrt (by positivity)]
  have h3 := p.w_nonneg 3 j
  rw [h2, abs_mul]
  calc om p.Ro p.ri j * pw 3 j * (|(j:ℝ)| * |f.co j|) ≤ om p.Ro p.ri j * pw 3 j * ((1 + |(j:ℝ)|) * |f.co j|) :=
        mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg (f.co j)]) h3
    _ = _ := by ring
def dT : LA (W5 p) →+ LA (W3 p) where
  toFun f := ⟨fun j => (j:ℝ) * f.co j, Summable.of_nonneg_of_le (fun j => (W3 p).nonneg j _) (dT_le f) f.sm⟩
  map_zero' := LA.ext' fun j => mul_zero _
  map_add' f g := LA.ext' fun j => mul_add _ _ _
theorem dT_co (f : LA (W5 p)) (j : ℤ) : (dT f).co j = (j:ℝ) * f.co j := rfl
theorem dT_mul (f g : LA (W5 p)) : dT (f * g) = dT f * p.toPT 3 (by norm_num) g + p.toPT 3 (by norm_num) f * dT g := by
  have hc := cst_toPT p 3 (by norm_num)
  refine LA.ext' fun j => ?_
  have h1 := (LA.conv (dT f) (p.toPT 3 (by norm_num) g)).1 j
  have h2 := (LA.conv (p.toPT 3 (by norm_num) f) (dT g)).1 j
  rw [LA.co_add, LA.co_mul, LA.co_mul, ← h1.tsum_add h2, dT_co, LA.co_mul, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [dT_co, dT_co, hc, hc]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  push_cast; ring
/-- The change of the weight from `5` to `3`. -/
theorem iT_ex : ∃ Φ : p.PT 5 →ₐ[ℝ] p.PT 3, (∀ f q, (Φ f).co q = p.toPT 3 (by norm_num) (f.co q)) ∧ ∀ f, ‖Φ f‖ ≤ 1 * ‖f‖ :=
  Tr.map_laws (p.toPT 3 (by norm_num)) 1 (LA.map_laws (AlgHom.id ℝ ℝ) 1 (p.toPT_le 3 (by norm_num))).choose_spec.2
def iT : p.PT 5 →ₐ[ℝ] p.PT 3 := iT_ex.choose
theorem iT_co (f : p.PT 5) (q : Ix) (j : ℤ) : ((iT f).co q).co j = (f.co q).co j := by
  rw [iT, iT_ex.choose_spec.1]; exact cst_toPT p 3 (by norm_num) _ _
theorem iT_norm (f : p.PT 5) : ‖iT f‖ ≤ ‖f‖ := (iT_ex.choose_spec.2 f).trans_eq (one_mul _)
def DT : p.PT 5 →+ p.PT 3 where
  toFun f := ⟨fun q => dT (f.co q), fun q hq => by rw [f.van q hq, map_zero]⟩
  map_zero' := Tr.ext' fun q _ => map_zero dT
  map_add' f g := Tr.ext' fun q _ => map_add dT _ _
theorem DT_co (f : p.PT 5) (q : Ix) (j : ℤ) : ((DT f).co q).co j = (j:ℝ) * (f.co q).co j := rfl
theorem DT_mul (f g : p.PT 5) : DT (f * g) = DT f * iT g + iT f * DT g := by
  have hi : ∀ (f : p.PT 5) q, (iT f).co q = p.toPT 3 (by norm_num) (f.co q) := iT_ex.choose_spec.1
  refine Tr.ext' fun q hq => ?_
  rw [Tr.co_add, Tr.co_mul _ _ _ hq, Tr.co_mul _ _ _ hq]
  show dT ((f * g).co q) = _
  rw [Tr.co_mul _ _ _ hq, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dT_mul, hi, hi]; rfl
theorem DT_L (f : p.PT 5) (q : Ix) : coL q 0 (DT f) = 0 := by rw [coL_apply, DT_co]; simp
/-- `δ ς = ς`, `δ κ₂ = 0`. -/
theorem DT_s : DT (Tr.cst p.N (LA.sgl 1 1) * (1 + Tr.k2 p.N p.ϖ) : p.PT 5) = iT (Tr.cst p.N (LA.sgl 1 1) * (1 + Tr.k2 p.N p.ϖ)) := by
  have h1 : DT (Tr.cst p.N (LA.sgl 1 1) : p.PT 5) = iT (Tr.cst p.N (LA.sgl 1 1)) := by
    refine Tr.ext' fun q _ => LA.ext' fun j => ?_
    rw [DT_co, iT_co]
    simp only [Tr.cst, Tr.sgl]
    split
    · simp only [LA.sgl]; split
      · rename_i h; rw [h]; simp
      · simp
    · simp
  have h2 : DT (Tr.k2 p.N p.ϖ : p.PT 5) = 0 := by
    refine Tr.ext' fun q _ => LA.ext' fun j => ?_
    rw [DT_co]
    simp only [Tr.k2, Tr.sgl]
    split
    · rw [Algebra.algebraMap_eq_smul_one, LA.co_smul, show (1 : LA (W5 p)) = LA.sgl 0 1 from rfl]
      simp only [LA.sgl]; split
      · rename_i h; rw [h]; simp
      · simp
    · simp
  rw [DT_mul, h1, map_add DT, D_one iT DT DT_mul, h2]; simp

end bdry

end RestrAux

end

end ExA

end KerrPerfectFluid
