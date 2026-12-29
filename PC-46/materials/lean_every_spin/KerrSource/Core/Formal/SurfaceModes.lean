import KerrSource.Core.Formal.Dirichlet

/-! # Values on `S`: shifts, `hsL`, the harmonic polynomial, division by `2 - T - T⁻¹` -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace ModeAlg

noncomputable section

theorem rL_c (d : ℤ) (c : ℝ) (F : Fld) : rL d (algebraMap ℝ Fld c * F) = c * rL d F := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
theorem rL_et2 (d : ℤ) (F : Fld) : rL d (et ^ 2 * F) = rL (d - 2) F := by
  rw [pow_two, mul_assoc, rL_et, rL_et]; congr 2; ring
theorem rL_ze2 (d : ℤ) (F : Fld) : rL d (ze ^ 2 * F) = rL (d + 2) F := by
  rw [pow_two, mul_assoc, rL_ze, rL_ze]; congr 2; ring
theorem rL_rh (d : ℤ) (F : Fld) : rL d (rhF * F) = rL d F := by
  unfold rhF; rw [mul_assoc, rL_ze, rL_et]; congr 2; ring
theorem rL_etn (n : ℕ) (d : ℤ) : rL d (et ^ n) = if d = n then 1 else 0 := by
  induction n generalizing d with
  | zero => rw [pow_zero, ← map_one (algebraMap ℝ Fld), rL_alg]; simp
  | succ n ih =>
    rw [pow_succ', rL_et, ih]
    congr 1; push_cast; exact propext ⟨fun h => by omega, fun h => by omega⟩
theorem rL_zen (n : ℕ) (d : ℤ) : rL d (ze ^ n) = if d = -n then 1 else 0 := by
  induction n generalizing d with
  | zero => rw [pow_zero, ← map_one (algebraMap ℝ Fld), rL_alg]; simp
  | succ n ih =>
    rw [pow_succ', rL_ze, ih]
    congr 1; push_cast; exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- `V F` on `S`. -/
theorem V_pair {F : Fld} (h : Sym F) (d : ℤ) : rL d (V F) - rL (-d) (V F) = -d * rL d F := by
  rcases Int.even_or_odd d with hd | hd
  · obtain ⟨r, rfl⟩ := hd
    obtain ⟨n, rfl | rfl⟩ := r.eq_nat_or_neg
    · rw [← two_mul, rL_V h, rL_V', rL_md h]; push_cast; ring
    · rw [show -(n:ℤ) + -n = -(2 * n) by ring, neg_neg, rL_V h, rL_V', rL_md']; push_cast; ring
  · rw [(rL_odd h hd).1, (rL_odd h hd).2, (rL_odd h hd.neg).2]; ring

/-- `hsL` on `S`. -/
theorem rL_hs (d : ℤ) (F : Fld) : rL d (hsL F) = if Even d then (rL d F - rL (d - 2) F) / (1 - d) else 0 := by
  have h : ∀ a b, cf (hsL F).1 a b = if a = 0 ∧ Even b then (rL b F - rL (b - 2) F) / (1 - b)
      else if b = 0 ∧ Even a then (rL (-a) F - rL (-a - 2) F) / (1 + a) else 0 := fun a b => by
    show cf (hsR F.1) a b = _
    rw [hsR, cf_mkF]; rfl
  rw [rL_def d (hsL F)]
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [rS_nat, tsum_eq_single 0 fun a ha => by rw [h, ite_eq_right (by omega), ite_eq_right (by omega)], h, zero_add]
    by_cases hn : Even n
    · rw [ite_eq_left ⟨rfl, hn⟩, ite_eq_left (by exact_mod_cast hn)]; push_cast; rfl
    · rw [ite_eq_right (by tauto), ite_eq_right (by rintro ⟨rfl, _⟩; simp at hn), ite_eq_right (by exact_mod_cast hn)]
  · rw [rS_neg, tsum_eq_single 0 fun a ha => by rw [h, ite_eq_right (by omega), ite_eq_right (by omega)], h, zero_add]
    by_cases hn : Even n
    · have hE : Even (-(n:ℤ)) := by rw [even_neg]; exact_mod_cast hn
      rw [ite_eq_left hE]
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [ite_eq_right (by tauto : ¬ (n = 0 ∧ Even 0)), ite_eq_left ⟨rfl, hn⟩]; push_cast; congr 1; ring
    · have hE : ¬ Even (-(n:ℤ)) := by rw [even_neg]; exact_mod_cast hn
      rw [ite_eq_right hE, ite_eq_right (by rintro ⟨rfl, _⟩; simp at hn), ite_eq_right (by tauto)]

/-- The harmonic polynomial with given values of `h(ζ²) + h(η²)`. -/
theorem exists_hh (x : ℤ → ℝ) (hx : Ev x) (M : ℕ) (hM : ∀ m : ℕ, M < m → x (2 * m) = 0) :
    ∃ p : ℝ[X], ∀ d, rL d (aeval (ze ^ 2) p + aeval (et ^ 2) p) = x d := by
  set e : ℕ → ℝ := fun k => if k = 0 then x 0 / 2 else x (2 * k) with he
  refine ⟨∑ k ∈ Finset.range (M + 1), monomial k (e k), ?_⟩
  have h1 : ∀ d, rL d (aeval (ze ^ 2) (∑ k ∈ Finset.range (M + 1), monomial k (e k))) = ∑ k ∈ Finset.range (M + 1), if d = -(2 * k) then e k else 0 :=
    fun d => by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [aeval_monomial, rL_c, ← pow_mul, rL_zen]; push_cast; split <;> simp
  have h2 : ∀ d, rL d (aeval (et ^ 2) (∑ k ∈ Finset.range (M + 1), monomial k (e k))) = ∑ k ∈ Finset.range (M + 1), if d = 2 * k then e k else 0 :=
    fun d => by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [aeval_monomial, rL_c, ← pow_mul, rL_etn]; push_cast; split <;> simp
  refine ev_eq ⟨fun d => ?_, fun d hd => ?_⟩ hx fun m => ?_
  · simp only [map_add, h1, h2]
    rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> congr 1 <;> exact propext ⟨fun h => by omega, fun h => by omega⟩
  · simp only [map_add, h1, h2]
    rw [Int.odd_iff] at hd
    rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), add_zero]
  · simp only [map_add, h1, h2]
    have h3 : ∑ k ∈ Finset.range (M + 1), (if (2 * (m:ℤ)) = 2 * k then e k else 0) = if m ≤ M then e m else 0 := by
      have : ∀ k ∈ Finset.range (M + 1), (if (2 * (m:ℤ)) = 2 * k then e k else 0) = if m = k then e k else 0 := fun k _ => by
        congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
      congr 1; rw [Finset.mem_range]; exact propext ⟨fun h => by omega, fun h => by omega⟩
    have h4 : ∑ k ∈ Finset.range (M + 1), (if (2 * (m:ℤ)) = -(2 * k) then e k else 0) = if m = 0 then e 0 else 0 := by
      have : ∀ k ∈ Finset.range (M + 1), (if (2 * (m:ℤ)) = -(2 * k) then e k else 0) = if 0 = k then (if m = 0 then e 0 else 0) else 0 := fun k _ => by
        by_cases hk : 0 = k
        · subst hk; by_cases h0 : m = 0 <;> simp [h0]
        · rw [ite_eq_right (by omega), ite_eq_right hk]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (by omega))]
    rw [h3, h4]
    by_cases h0 : m = 0
    · subst h0; simp [he]
    · by_cases h5 : m ≤ M
      · simp [he, h0, h5]
      · simp [h0, h5]; exact (hM m (by omega)).symm

/-- Division by `2 - T - T⁻¹` after subtraction of a constant. -/
theorem exists_X (x : ℤ → ℝ) (hx : Ev x) (M : ℕ) (hM : ∀ m : ℕ, M < m → x (2 * m) = 0) :
    ∃ (c : ℝ) (F : Fld), Sym F ∧ ∀ d, (if d = 0 then c else 0) + x d = 2 * rL d F - rL (d - 2) F - rL (d + 2) F := by
  set φ : ℕ → ℝ := fun k => -∑ j ∈ Finset.range (M + 1), (if k ≤ j then (j:ℝ) - k else 0) * x (2 * j) with hφ
  obtain ⟨F, sF, hF⟩ := exists_vals (fun d => if Even d then φ (d.natAbs / 2) else 0)
    ⟨fun d => by simp only [Int.natAbs_neg, even_neg], fun d hd => ite_eq_right (by rwa [Int.not_even_iff_odd])⟩ M
    (fun m hm => by
      rw [ite_eq_left ⟨(m:ℤ), by ring⟩, show (2 * (m:ℤ)).natAbs / 2 = m by omega]
      simp only [hφ]
      rw [Finset.sum_eq_zero fun j hj => by rw [ite_eq_right (by have := Finset.mem_range.1 hj; omega), zero_mul], neg_zero])
  have hF2 : ∀ m : ℕ, rL (2 * m) F = φ m := fun m => by
    rw [hF, ite_eq_left ⟨(m:ℤ), by ring⟩, show (2 * (m:ℤ)).natAbs / 2 = m by omega]
  have eF := ev_sym sF
  refine ⟨2 * φ 0 - 2 * φ 1 - x 0, F, sF, ev_eq ⟨fun d => ?_, fun d hd => ?_⟩ ⟨fun d => ?_, fun d hd => ?_⟩ fun m => ?_⟩
  · simp only [neg_eq_zero]; rw [hx.1 d]
  · beta_reduce
    rw [ite_eq_right (by rintro rfl; simp at hd), hx.2 d hd, add_zero]
  · have h1 := eF.1 d
    have h2 := eF.1 (d - 2)
    have h3 := eF.1 (d + 2)
    simp only at h1 h2 h3
    beta_reduce
    rw [h1, h2, h3, show -(d - 2) = -d + 2 by ring, show -(d + 2) = -d - 2 by ring]; ring
  · beta_reduce
    rw [Int.odd_iff] at hd
    rw [(rL_odd sF (d := d) (by rw [Int.odd_iff]; omega)).1, (rL_odd sF (d := d - 2) (by rw [Int.odd_iff]; omega)).1,
      (rL_odd sF (d := d + 2) (by rw [Int.odd_iff]; omega)).1]; ring
  · cases m with
    | zero =>
      have h1 := eF.1 (-2)
      simp only [neg_neg] at h1
      have h2 := hF2 0
      have h3 := hF2 1
      simp only [Nat.cast_zero, mul_zero, Nat.cast_one, mul_one] at h2 h3
      simp only [Nat.cast_zero, mul_zero, ite_true, zero_sub, zero_add]
      rw [h1, h2, h3]; ring
    | succ k =>
      rw [ite_eq_right (by push_cast; omega), zero_add, show 2 * ((k + 1 : ℕ):ℤ) - 2 = 2 * (k:ℕ) by push_cast; ring,
        show 2 * ((k + 1 : ℕ):ℤ) + 2 = 2 * ((k + 2 : ℕ):ℤ) by push_cast; ring, hF2, hF2, hF2]
      simp only [hφ]
      have h1 : 2 * -∑ j ∈ Finset.range (M + 1), (if k + 1 ≤ j then (j:ℝ) - (k + 1 : ℕ) else 0) * x (2 * j)
          - -∑ j ∈ Finset.range (M + 1), (if k ≤ j then (j:ℝ) - k else 0) * x (2 * j)
          - -∑ j ∈ Finset.range (M + 1), (if k + 2 ≤ j then (j:ℝ) - (k + 2 : ℕ) else 0) * x (2 * j)
          = ∑ j ∈ Finset.range (M + 1), if k + 1 = j then x (2 * j) else 0 := by
        rw [mul_neg, Finset.mul_sum, sub_neg_eq_add, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy (k + 1) j with h | h | h
        · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; ring
        · subst h
          rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl]; push_cast; ring
        · rw [ite_eq_right (by omega : ¬ k + 1 ≤ j), ite_eq_right (by omega : ¬ k + 1 = j), ite_eq_right (by omega : ¬ k + 2 ≤ j)]
          by_cases h2 : k ≤ j
          · obtain rfl : j = k := by omega
            rw [ite_eq_left h2]; ring
          · rw [ite_eq_right h2]; ring
      rw [h1, Finset.sum_ite_eq]
      by_cases h2 : k + 1 ∈ Finset.range (M + 1)
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]; exact hM (k + 1) (by simpa using h2)

end

end ModeAlg

end ExA

end KerrPerfectFluid
