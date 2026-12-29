import KerrSource.Core.Setup.NormLemmas

/-! # Tools for the adapted path: homomorphisms, Taylor formula, `ς∂_ς` -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

/-! ## `V`, `V̄` are derivations -/

theorem cf_mul (F G : FR) (a b : ℕ) : cf (F * G) a b = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal b,
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal a, cf F q.1 p.1 * cf G q.2 p.2 := by
  simp only [cf, PowerSeries.coeff_mul, map_sum]

theorem V_mul (F G : Fld) : V (F * G) = V F * G + F * V G := by
  refine Subtype.ext (FR.ext fun a b => ?_)
  show cf (VR (F.1 * G.1)) a b = cf (VR F.1 * G.1 + F.1 * VR G.1) a b
  rw [cf_add, cf_mul, cf_mul, VR, cf_mkF, cf_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  have h : ((q.1 : ℝ) + q.2) = a := by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  simp only [VR, cf_mkF]; rw [← h]; ring

theorem Vb_mul (F G : Fld) : Vb (F * G) = Vb F * G + F * Vb G := by
  refine Subtype.ext (FR.ext fun a b => ?_)
  show cf (VbR (F.1 * G.1)) a b = cf (VbR F.1 * G.1 + F.1 * VbR G.1) a b
  rw [cf_add, cf_mul, cf_mul, VbR, cf_mkF, cf_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h : ((p.1 : ℝ) + p.2) = b := by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  simp only [VbR, cf_mkF]; rw [← h]; ring

theorem V_ze : V ze = ze ∧ V et = 0 ∧ Vb ze = 0 ∧ Vb et = et := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Subtype.ext (FR.ext fun a b => ?_)
  · show cf (VR zeR) a b = cf zeR a b
    simp only [VR, zeR, cf_mkF]; split_ifs with h <;> simp [h]
  · show cf (VR etR) a b = cf 0 a b
    simp only [VR, etR, cf_mkF]; split_ifs with h <;> simp [h, cf]
  · show cf (VbR zeR) a b = cf 0 a b
    simp only [VbR, zeR, cf_mkF]; split_ifs with h <;> simp [h, cf]
  · show cf (VbR etR) a b = cf etR a b
    simp only [VbR, etR, cf_mkF]; split_ifs with h <;> simp [h]

theorem Vb_eq (F : Fld) : Vb F = et * Dn F := by
  refine Subtype.ext (FR.ext fun a b => ?_)
  show cf (VbR F.1) a b = cf (etR * DnR F.1) a b
  rw [cf_mul]
  rcases b with _ | b
  · simp [VbR, etR]
  · rw [Finset.sum_eq_single (1, b)]
    · rw [Finset.sum_eq_single (0, a)]
      · simp [VbR, etR, DnR]
      · rintro ⟨q1, q2⟩ hq hne
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
        have h1 : q1 ≠ 0 := by rintro rfl; apply hne; simp at this; rw [this]
        simp [etR, h1]
      · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
    · rintro ⟨p1, p2⟩ hp hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have h1 : p1 ≠ 1 := by rintro rfl; apply hne; simp at this ⊢; omega
      exact Finset.sum_eq_zero fun q _ => by simp [etR, h1]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp; omega)) h

/-- Radial fields. -/
def Rad (F : Fld) : Prop := ∀ a b, a ≠ b → cf F.1 a b = 0
theorem Rad.V {F : Fld} (h : Rad F) : V F = Vb F := by
  refine Subtype.ext (FR.ext fun a b => ?_)
  show cf (VR F.1) a b = cf (VbR F.1) a b
  simp only [VR, VbR, cf_mkF]
  by_cases hab : a = b
  · rw [hab]
  · rw [h a b hab]; ring
theorem Rad.Vb {F : Fld} (h : Rad F) : Rad (Vb F) := fun a b hab => by
  show cf (VbR F.1) a b = 0
  rw [VbR, cf_mkF, h a b hab, mul_zero]

/-! ## Evaluation -/

section ev

variable {B B' : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormedCommRing B'] [NormedAlgebra ℝ B'] [CompleteSpace B']

theorem ev_hasSum (z n : B) (F : Fld) : HasSum (fun q : ℕ × ℕ => cf F.1 q.1 q.2 • (z ^ q.1 * n ^ q.2)) (evF z n F) :=
  ((evR_laws z n).2.2.2 F.1 F.2).of_norm.hasSum

theorem ev_map (ψ : B →ₐ[ℝ] B') (K : ℝ) (h : ∀ b, ‖ψ b‖ ≤ K * ‖b‖) (z n : B) (F : Fld) : ψ (evF z n F) = evF (ψ z) (ψ n) F := by
  have h1 := (ψ.toLinearMap.mkContinuous K h).hasSum (ev_hasSum z n F)
  refine h1.unique ((ev_hasSum (ψ z) (ψ n) F).congr_fun fun q => ?_)
  show ψ _ = _
  rw [map_smul, map_mul, map_pow, map_pow]

theorem evN_map (ψ : B →ₐ[ℝ] B') (K : ℝ) (h : ∀ b, ‖ψ b‖ ≤ K * ‖b‖) (z n : B) {N N' : ℕ} (hN : N' ≤ N) (m : B) (hm : m ^ N = 0)
    (m' : B') (hm' : m' ^ N' = 0) (e : ψ m = m') (F : Mu Fld) :
    ψ (evN (evF z n) N m hm F) = evN (evF (ψ z) (ψ n)) N' m' hm' F := by
  rw [evN_apply, evN_apply, map_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hN) (fun k hk => ?_) fun k hk => ?_
  · have : N' ≤ k := by simp at hk; omega
    rw [map_mul, map_pow, e, pow_eq_zero_of_le this hm', zero_mul]
  · rw [map_mul, map_pow, e, ev_map ψ K h]

theorem one_add_pow (α : B) (h : α ^ 3 = 0) (a : ℕ) : (1 + α) ^ a = 1 + (a:ℝ) • α + ((a:ℝ) * (a - 1) / 2) • α ^ 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, ih]
    have h' : α ^ 2 * α = 0 := by rw [← pow_succ]; exact h
    push_cast
    simp only [Algebra.smul_def, map_add, map_mul, map_sub, map_div₀, map_one, map_natCast, map_ofNat]
    have h2 : (algebraMap ℝ B 2⁻¹) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℝ B) 2, ← map_mul]; norm_num
    simp only [div_eq_mul_inv, map_mul, map_add, map_sub, map_one, map_natCast]
    linear_combination ((a:B) * (a - 1) * algebraMap ℝ B 2⁻¹) * h' - (a : B) * α ^ 2 * h2

/-- **Taylor formula** for increments whose products of three factors vanish. -/
theorem tay (z n α β : B) (h1 : α ^ 3 = 0) (h2 : α ^ 2 * β = 0) (h3 : α * β ^ 2 = 0) (h4 : β ^ 3 = 0) (F : Fld) :
    evF (z * (1 + α)) (n * (1 + β)) F = evF z n F + α * evF z n (V F) + β * evF z n (Vb F)
      + (1 / 2 : ℝ) • (α ^ 2 * evF z n (V (V F) - V F)) + α * β * evF z n (V (Vb F))
      + (1 / 2 : ℝ) • (β ^ 2 * evF z n (Vb (Vb F) - Vb F)) := by
  refine (ev_hasSum _ _ F).unique ?_
  have s0 := ev_hasSum z n F
  have s1 := (ev_hasSum z n (V F)).mul_left α
  have s2 := (ev_hasSum z n (Vb F)).mul_left β
  have s3 := ((ev_hasSum z n (V (V F) - V F)).mul_left (α ^ 2)).const_smul (1 / 2 : ℝ)
  have s4 := (ev_hasSum z n (V (Vb F))).mul_left (α * β)
  have s5 := ((ev_hasSum z n (Vb (Vb F) - Vb F)).mul_left (β ^ 2)).const_smul (1 / 2 : ℝ)
  refine ((((s0.add s1).add s2).add s3).add s4).add s5 |>.congr_fun fun q => ?_
  obtain ⟨a, b⟩ := q
  have e1 : cf (V F).1 a b = a * cf F.1 a b := by show cf (VR F.1) a b = _; rw [VR, cf_mkF]
  have e2 : cf (Vb F).1 a b = b * cf F.1 a b := by show cf (VbR F.1) a b = _; rw [VbR, cf_mkF]
  have e3 : cf (V (V F) - V F).1 a b = (a * a - a) * cf F.1 a b := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (V F)]
    show cf (VR (VR F.1) + (-1 : ℝ) • VR F.1) a b = _
    rw [cf_add, cf_smul]; simp only [VR, cf_mkF]; ring
  have e4 : cf (V (Vb F)).1 a b = a * b * cf F.1 a b := by
    show cf (VR (VbR F.1)) a b = _; simp only [VR, VbR, cf_mkF]; ring
  have e5 : cf (Vb (Vb F) - Vb F).1 a b = (b * b - b) * cf F.1 a b := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (Vb F)]
    show cf (VbR (VbR F.1) + (-1 : ℝ) • VbR F.1) a b = _
    rw [cf_add, cf_smul]; simp only [VbR, cf_mkF]; ring
  show cf F.1 a b • ((z * (1 + α)) ^ a * (n * (1 + β)) ^ b) = cf F.1 a b • (z ^ a * n ^ b)
    + α * (cf (V F).1 a b • (z ^ a * n ^ b)) + β * (cf (Vb F).1 a b • (z ^ a * n ^ b))
    + (1 / 2 : ℝ) • (α ^ 2 * (cf (V (V F) - V F).1 a b • (z ^ a * n ^ b))) + α * β * (cf (V (Vb F)).1 a b • (z ^ a * n ^ b))
    + (1 / 2 : ℝ) • (β ^ 2 * (cf (Vb (Vb F) - Vb F).1 a b • (z ^ a * n ^ b)))
  rw [e1, e2, e3, e4, e5, mul_pow, mul_pow, one_add_pow α h1, one_add_pow β h4]
  generalize z ^ a = za
  generalize n ^ b = nb
  generalize cf F.1 a b = c
  simp only [Algebra.smul_def, div_eq_mul_inv, map_mul, map_sub, map_one, map_natCast, one_mul]
  have q1 : α ^ 2 * β ^ 2 = 0 := by linear_combination β * h2
  generalize algebraMap ℝ B 2⁻¹ = h
  generalize algebraMap ℝ B c = c
  linear_combination (c * za * nb * (a * (a - 1)) * h * b) * h2 + (c * za * nb * a * (b * (b - 1)) * h) * h3
    + (c * za * nb * (a * (a - 1)) * h * (b * (b - 1)) * h) * q1

end ev

end FoldT

end

end ExA

end KerrPerfectFluid
