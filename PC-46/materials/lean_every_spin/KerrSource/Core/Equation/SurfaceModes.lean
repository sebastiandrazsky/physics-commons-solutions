import KerrSource.Core.Equation.ErrorCoefficients

/-! # Values on `S`, mode by mode -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

variable {fx : Fx}

/-! ## Restriction to `ζ η = 1` -/

/-- `(d, m) ↦` the monomial with `b - a = d`, `min(a,b) = m`. -/
def dEq : ℤ × ℕ ≃ ℕ × ℕ where
  toFun q := if 0 ≤ q.1 then (q.2, q.2 + q.1.toNat) else (q.2 + (-q.1).toNat, q.2)
  invFun q := ((q.2 : ℤ) - q.1, min q.1 q.2)
  left_inv := by
    rintro ⟨d, m⟩
    dsimp only
    split <;> refine Prod.ext ?_ ?_ <;> simp only <;> omega
  right_inv := by
    rintro ⟨a, b⟩
    dsimp only
    split <;> refine Prod.ext ?_ ?_ <;> simp only <;> omega

section S

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

theorem dEq_term (U : Bˣ) (F : FR) (d : ℤ) (m : ℕ) :
    cf F (dEq (d, m)).1 (dEq (d, m)).2 • (((U⁻¹ : Bˣ) : B) ^ (dEq (d, m)).1 * (U : B) ^ (dEq (d, m)).2) =
      (if 0 ≤ d then cf F m (m + d.toNat) else cf F (m + (-d).toNat) m) • ((U ^ d : Bˣ) : B) := by
  have h0 : ∀ k : ℕ, ((U⁻¹ : Bˣ) : B) ^ k * (U : B) ^ k = 1 := fun k => by rw [← mul_pow, Units.inv_mul, one_pow]
  by_cases h : 0 ≤ d
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp only [dEq, Equiv.coe_fn_mk, h, ite_true, Int.toNat_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    rw [pow_add, ← mul_assoc, h0, one_mul]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -d by omega)
    obtain rfl : d = -(n:ℤ) := by omega
    simp only [dEq, Equiv.coe_fn_mk, h, ite_false, neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast]
    rw [pow_add, mul_right_comm, h0, one_mul, ← inv_pow, Units.val_pow_eq_pow_val]
/-- On `ζ η = 1` a field is `Σ_d (rS F d) η^d`. -/
theorem evF_S (U : Bˣ) (F : Fld) : HasSum (fun d : ℤ => rS F.1 d • ((U ^ d : Bˣ) : B)) (evF ((U⁻¹ : Bˣ) : B) (U : B) F) := by
  have h1 : Summable fun q : ℕ × ℕ => cf F.1 q.1 q.2 • (((U⁻¹ : Bˣ) : B) ^ q.1 * (U : B) ^ q.2) :=
    ((evR_laws ((U⁻¹ : Bˣ) : B) (U : B)).2.2.2 _ F.2).of_norm
  have h2 : Summable fun q : ℕ × ℕ => cf F.1 q.1 q.2 := by
    have h3 := F.2.2 1
    simp only [one_pow, mul_one] at h3
    exact h3.of_abs
  have h3 := (dEq.hasSum_iff (f := fun q : ℕ × ℕ => cf F.1 q.1 q.2 • (((U⁻¹ : Bˣ) : B) ^ q.1 * (U : B) ^ q.2))).2 h1.hasSum
  refine (h3.prod_fiberwise fun d => ?_)
  have h4 : Summable fun m : ℕ => cf F.1 (dEq (d, m)).1 (dEq (d, m)).2 :=
    (dEq.summable_iff.2 h2).comp_injective (Prod.mk_right_injective d)
  have h5 : (fun m : ℕ => cf F.1 (dEq (d, m)).1 (dEq (d, m)).2) = fun m => if 0 ≤ d then cf F.1 m (m + d.toNat) else cf F.1 (m + (-d).toNat) m := by
    funext m; simp only [dEq, Equiv.coe_fn_mk]; split <;> rfl
  rw [h5] at h4
  have h6 := h4.hasSum.smul_const ((U ^ d : Bˣ) : B)
  have h7 := funext fun m => dEq_term U F.1 d m
  rw [← h7] at h6
  exact h6

end S

/-! ## The residue formula, abstractly -/

section res

variable {B5 B3 : Type} [NormedCommRing B5] [NormedAlgebra ℝ B5] [NormedCommRing B3] [NormedAlgebra ℝ B3] [CompleteSpace B3]
  (ι : B5 →ₐ[ℝ] B3) (D : B5 →+ B3) (hD : ∀ f g, D (f * g) = D f * ι g + ι f * D g) (L : B3 →L[ℝ] ℝ) (hL : ∀ f, L (D f) = 0)
include hD

theorem D_one : D 1 = 0 := by
  have h := hD 1 1
  rw [mul_one, map_one ι, mul_one, one_mul] at h
  exact left_eq_add.1 h
theorem D_pow (f : B5) (m : ℕ) : D (f ^ (m + 1)) = ((m + 1 : ℕ) : ℝ) • (ι f ^ m * D f) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, hD, ih, map_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, succ_nsmul _ (m + 1), smul_mul_assoc]
    ring
theorem D_inv (U : B5ˣ) : D ((U⁻¹ : B5ˣ) : B5) = -(ι ((U⁻¹ : B5ˣ) : B5) * (ι ((U⁻¹ : B5ˣ) : B5) * D U)) := by
  have h1 := hD ((U⁻¹ : B5ˣ) : B5) U
  have h2 : ι ((U⁻¹ : B5ˣ) : B5) * ι U = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  rw [Units.inv_mul, D_one ι D hD] at h1
  linear_combination (-ι ((U⁻¹ : B5ˣ) : B5)) * h1 - D ((U⁻¹ : B5ˣ) : B5) * h2

include hL

theorem res_pow (U : B5ˣ) (d : ℤ) (hd : d ≠ 0) : L (ι ((U ^ d : B5ˣ) : B5) * (ι ((U⁻¹ : B5ˣ) : B5) * D U)) = 0 := by
  have h2 : ι ((U⁻¹ : B5ˣ) : B5) * ι U = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  rcases d with m | m
  · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at hd; omega⟩
    have h1 := hL ((U : B5) ^ (m + 1))
    rw [D_pow ι D hD, map_smul, smul_eq_mul, mul_eq_zero] at h1
    have h3 := h1.resolve_left (by positivity)
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, ← h3]
    congr 1
    linear_combination (ι U ^ m * D U) * h2
  · have h1 := hL (((U⁻¹ : B5ˣ) : B5) ^ (m + 1))
    rw [D_pow ι D hD, map_smul, smul_eq_mul, mul_eq_zero, D_inv ι D hD] at h1
    have h3 := h1.resolve_left (by positivity)
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow]
    rw [← neg_eq_zero, ← map_neg, ← h3]
    congr 1
    ring
theorem res_zero (g G' : B5) (hG : (1 + g) * G' = 1) (hg : ‖ι g‖ < 1) : L (ι G' * D (1 + g)) = 0 := by
  have h1 : ι G' = ∑' i : ℕ, (-ι g) ^ i := by
    have h2 := mul_neg_geom_series (-ι g) (by rwa [norm_neg])
    rw [sub_neg_eq_add] at h2
    have h3 : ι G' * (1 + ι g) = 1 := by rw [← map_one ι, ← map_add, ← map_mul, mul_comm, hG]
    calc ι G' = ι G' * ((1 + ι g) * ∑' i : ℕ, (-ι g) ^ i) := by rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h3, one_mul]
  have hs : Summable fun i : ℕ => (-ι g) ^ i := summable_geometric_of_norm_lt_one (by rwa [norm_neg])
  rw [map_add, D_one ι D hD, zero_add, h1, ← hs.tsum_mul_right, L.map_tsum (hs.mul_right _)]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  have h2 := hL (g ^ (i + 1))
  rw [D_pow ι D hD, map_smul, smul_eq_mul, mul_eq_zero] at h2
  have h3 := h2.resolve_left (by positivity)
  have h4 : (-ι g) ^ i * D g = ((-1 : ℝ) ^ i) • (ι g ^ i * D g) := by
    rw [neg_pow, Algebra.smul_def, map_pow, map_neg, map_one]; ring
  rw [h4, map_smul, h3, smul_zero]

end res

end RestrAux

end

end ExA

end KerrPerfectFluid
