import KerrSource.Core.Laws.Sums

/-! # The coefficients of the laws are bounded by the composition on an adapted path -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace LawP

open Laws2P Laws1

/-- The sum over `n` with an explicit range. -/
theorem series (p : Par fx) (u : Pth p.toRd) (w : St) (E : Mu ℝ[X]) :
    p.ph u 3 le_rfl (cpl E w.s) = ∑ n ∈ Finset.range (degB p.N E), Tr.cst p.N (LA.sgl (2 * (n:ℤ)) 1) *
      Tr.ser p.N (fun k => algebraMap ℝ _ (p.ν ^ k * (-fx.Λ) ^ n * (PowerSeries.coeff k E).coeff n)) * p.mh u w ^ n := by
  have h : p.ph u 3 le_rfl (cpl E w.s) =
      ∑ k ∈ Finset.range p.N, Tr.km p.N p.ν ^ k * aeval (p.ph u 3 le_rfl w.s) (PowerSeries.coeff k E) := evN_cpl _ _ _ _ _ _
  have h1 : ∀ n : ℕ, Tr.cst p.N (LA.sgl (2 * (n:ℤ)) 1) * p.mh u w ^ n = (-1 / fx.Λ) ^ n • p.ph u 3 le_rfl w.s ^ n := fun n => by
    refine mh_alg _ _ _ _ n ?_
    rw [Core.cst_pow, Core.sgl_pow, Core.cst_mul, LA.sgl_mul, one_mul, show 2 * (n:ℤ) + n • (-2 : ℤ) = 0 by rw [nsmul_eq_mul]; ring]
    rfl
  rw [h, Finset.sum_congr rfl fun n _ => ser_alg _ _ _ p.ν fx.Λ (Lpos fx).ne' n (fun k => (PowerSeries.coeff k E).coeff n) (h1 n),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [aeval_degB hk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => mul_smul_comm _ _ _

theorem coeff_big {N : ℕ} {E : Mu ℝ[X]} {k n : ℕ} (hk : k < N) (hn : degB N E ≤ n) : (PowerSeries.coeff k E).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (Nat.lt_succ_of_le
    (Finset.le_sup (f := fun k => (PowerSeries.coeff k E).natDegree) (Finset.mem_range.2 hk))) hn)

/-! ## The leading part -/

theorem smul_sgl {N : ℕ} {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] (r : ℝ) (i : Ix) (c : D) :
    r • (Tr.sgl i c : Tr N D) = Tr.sgl i (r • c) := Tr.ext' fun q _ => by
  show r • (if q = i ∧ live N q then c else 0) = if q = i ∧ live N q then r • c else 0
  split_ifs <;> simp

theorem k2_pw {N : ℕ} {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] (ϖ : ℝ) (b : ℕ) :
    (Tr.k2 N ϖ : Tr N D) ^ b = Tr.sgl (0, b, 0) (algebraMap ℝ D (ϖ ^ b)) := by
  induction b with
  | zero => rw [pow_zero, pow_zero, map_one]; rfl
  | succ b ih => rw [pow_succ, ih, Tr.k2, Tr.sgl_mul, ← map_mul, ← pow_succ]; rfl

theorem one_k2 {N : ℕ} {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] (ϖ : ℝ) (m : ℕ) :
    (1 + Tr.k2 N ϖ : Tr N D) ^ m = ∑ b ∈ Finset.range 3, Tr.sgl (0, b, 0) (algebraMap ℝ D ((m.choose b : ℝ) * ϖ ^ b)) := by
  have h3 : (Tr.k2 N ϖ : Tr N D) ^ 3 = 0 := by
    rw [k2_pw]
    refine Tr.ext' fun q hq => ?_
    show (if q = (0, 3, 0) ∧ live N q then _ else (0:D)) = 0
    refine ite_eq_right ?_
    rintro ⟨rfl, h⟩
    exact absurd h.1 (by norm_num)
  have e : ∀ b, (Tr.sgl (0, b, 0) (algebraMap ℝ D ((m.choose b : ℝ) * ϖ ^ b)) : Tr N D) = (m.choose b : Tr N D) * Tr.k2 N ϖ ^ b := fun b => by
    rw [k2_pw, map_mul, ← Algebra.smul_def, ← smul_sgl, Algebra.smul_def, map_natCast]
  rw [add_pow3 _ _ h3, Finset.sum_congr rfl fun b _ => e b]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, one_pow, one_mul, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, zero_add]

theorem algMap_mul_sgl {W : Wgt ℤ CI} (c : ℝ) (i : ℤ) (f : CI) : (algebraMap ℝ (LA W) c) * LA.sgl i f = LA.sgl i (c • f) := by
  rw [← Algebra.smul_def]
  refine LA.ext' fun j => ?_
  rw [LA.co_smul]
  by_cases h : j = i <;> simp [LA.sgl, h]

/-- One power of the law in the leading part. -/
theorem term (p : Par fx) (n : ℕ) (e : ℕ → ℝ) (f : CI) :
    Tr.cst p.N (LA.sgl (2 * (n:ℤ)) 1) * Tr.ser p.N (fun k => algebraMap ℝ _ (e k)) * (1 + Tr.k2 p.N p.ϖ) ^ (2 * n) * p.fn 3 le_rfl f =
      ∑ k ∈ Finset.range p.N, ∑ b ∈ Finset.range 3, (Tr.sgl (0, b, k) (LA.sgl (2 * (n:ℤ)) ((((2 * n).choose b : ℝ) * p.ϖ ^ b * e k) • f)) : P3 p) := by
  have h : ∀ (D S K F : P3 p), D * S * K * F = S * (K * (D * F)) := fun D S K F => by ring
  rw [h, one_k2, ser_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  show Tr.sgl _ _ * (Tr.sgl _ _ * (Tr.sgl _ _ * Tr.sgl _ _)) = _
  rw [Tr.sgl_mul, Tr.sgl_mul, Tr.sgl_mul, LA.sgl_mul, one_mul, algMap_mul_sgl, algMap_mul_sgl, smul_smul, add_zero]
  congr 1
  · simp
  · congr 2; ring

/-- Coefficients are additive. -/
def rawH (p : Par fx) (q : Ix) (j : ℤ) : P3 p →+ CI where
  toFun f := p.raw f q j
  map_zero' := rfl
  map_add' _ _ := rfl
theorem rawH_sgl (p : Par fx) (q : Ix) (j : ℤ) (q0 : Ix) (i : ℤ) (c : CI) :
    rawH p q j (Tr.sgl q0 (LA.sgl i c) : P3 p) = if q = q0 ∧ live p.N q ∧ j = i then c else 0 := raw_sgl p q0 i c q j

theorem mainL_eq (p : Par fx) (E : Mu ℝ[X]) : p.mainL E = p.raw (∑ n ∈ Finset.range (degB p.N E),
    Tr.cst p.N (LA.sgl (2 * (n:ℤ)) 1) * Tr.ser p.N (fun k => algebraMap ℝ _ (p.ν ^ k * (-fx.Λ) ^ n * (PowerSeries.coeff k E).coeff n)) *
      (1 + Tr.k2 p.N p.ϖ) ^ (2 * n) * p.fn 3 le_rfl (Par.mf fx ^ n)) := by
  funext q j
  refine Eq.trans ?_ (show rawH p q j _ = _ from rfl)
  simp only [term, map_sum, rawH_sgl]
  obtain ⟨a, b, k⟩ := q
  by_cases hc : a = 0 ∧ b < 3 ∧ k < p.N ∧ 0 ≤ j ∧ Even j
  · rw [Par.mainL, ite_eq_left hc]
    obtain ⟨rfl, hb, hk, hj, he⟩ := hc
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = 2 * (m:ℤ) := by
      obtain ⟨r, hr⟩ := he
      exact ⟨r.toNat, by omega⟩
    have hl : live p.N (0, b, k) := ⟨by simpa using hb, hk⟩
    have t1 : (2 * (m:ℤ)).toNat = 2 * m := by omega
    have t2 : 2 * m / 2 = m := by omega
    simp only [t1, t2]
    by_cases hm : m < degB p.N E
    · rw [Finset.sum_eq_single m, Finset.sum_eq_single k, Finset.sum_eq_single b, ite_eq_left ⟨rfl, hl, rfl⟩]
      · congr 1; ring
      · intro b' _ hb'; exact ite_eq_right fun h => hb' (by have := h.1; simp only [Prod.mk.injEq] at this; exact this.2.1.symm)
      · intro h; exact absurd (Finset.mem_range.2 hb) h
      · intro k' _ hk'; exact Finset.sum_eq_zero fun b' _ => ite_eq_right fun h => hk' (by have := h.1; simp only [Prod.mk.injEq] at this; exact this.2.2.symm)
      · intro h; exact absurd (Finset.mem_range.2 hk) h
      · intro n _ hn; exact Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun b' _ => ite_eq_right fun h => hn (by have := h.2.2; omega)
      · intro h; exact absurd (Finset.mem_range.2 hm) h
    · rw [coeff_big hk (not_lt.1 hm), mul_zero, zero_smul]
      refine (Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun b' _ => ite_eq_right fun h => ?_).symm
      have h1 := h.2.2
      have h2 := Finset.mem_range.1 hn
      omega
  · rw [Par.mainL, ite_eq_right hc]
    refine (Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun k' hk' => Finset.sum_eq_zero fun b' hb' => ite_eq_right fun h => hc ?_).symm
    obtain ⟨h1, -, h3⟩ := h
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, rfl⟩ := h1
    exact ⟨rfl, Finset.mem_range.1 hb', Finset.mem_range.1 hk', by omega, ⟨n, by omega⟩⟩

/-- The weights in the bound of the powers are the terms of `lN`. -/
theorem weight (p : Par fx) (E : Mu ℝ[X]) (a d : ℕ) (c : ℝ≥0∞) : ∑ n ∈ Finset.range d, c * ENNReal.ofReal (pw a n) *
    ENNReal.ofReal (p.Ro ^ (2 * n) * (1 + n * p.ϖ) ^ 2 * ∑ k ∈ Finset.range p.N, |p.ν ^ k * (-fx.Λ) ^ n * (PowerSeries.coeff k E).coeff n|) ≤
      c * p.lN a E := by
  simp only [mul_assoc c]
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ((Finset.sum_le_sum fun n _ => le_of_eq ?_).trans (ENNReal.sum_le_tsum (Finset.range d))) _
  rw [← ENNReal.ofReal_mul (Par.pw_pos a _).le]
  congr 1
  have h : ∀ k, |p.ν ^ k * (-fx.Λ) ^ n * (PowerSeries.coeff k E).coeff n| = fx.Λ ^ n * (p.ν ^ k * |(PowerSeries.coeff k E).coeff n|) := fun k => by
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_of_pos (Lpos fx), abs_of_nonneg p.νnn]; ring
  simp only [h]
  rw [← Finset.mul_sum, mul_pow, ← pow_mul]; ring

/-- **Composition without loss**: bounds of `E(s)` along the path, and its leading part `mainL`. -/
theorem law_path (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ u → p.Adp u w → p.eta u w ≤ δ → ∀ E,
    (∀ a ≤ 3, p.sN a (p.h u (cpl E w.s)) ≤ C * p.lN a E) ∧ (∀ a ≤ 2, p.iN (a + 1) (p.h u (cpl E w.s)) ≤ C * p.lN a E) ∧
    ∀ a ≤ 2, p.iN (a + 1) (p.h u (cpl E w.s) - p.mainL E) ≤ C * (p.eta u w + ENNReal.ofReal (Real.sqrt p.ϖ)) * p.lN a E := by
  obtain ⟨C1, d1, hd1, H1⟩ := fold_decomp fx
  obtain ⟨C, d2, hd2, H2⟩ := fold_pow fx C1
  refine ⟨C, min d1 d2, lt_min hd1 hd2, ?_⟩
  intro p u w hS hA hη E
  obtain ⟨q0, q1, q2, hm, j1, j2, h0, h1, h2⟩ := H1 p u w (hS.mono (min_le_left _ _)) hA (hη.trans (by exact_mod_cast min_le_left _ _))
  have hϖ : ENNReal.ofReal p.ϖ ≤ p.eta u w := by
    unfold Par.eta
    exact (le_add_self.trans le_self_add).trans le_self_add
  obtain ⟨η, he⟩ : ∃ η : ℝ≥0, p.eta u w = η :=
    ⟨(p.eta u w).toNNReal, (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hη)).symm⟩
  rw [he] at h0 h2 hη hϖ ⊢
  have hη2 : η ≤ d2 := (by exact_mod_cast hη : η ≤ min d1 d2).trans (min_le_right _ _)
  have hϖ' : p.ϖ ≤ η := by
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff η.coe_nonneg] at hϖ
    exact hϖ
  have H := fun n => H2 p q0 q1 q2 η hη2 hϖ' j1 j2 h0 h1 h2 n fun k => p.ν ^ k * (-fx.Λ) ^ n * (PowerSeries.coeff k E).coeff n
  clear H1 H2
  set M := p.fn 3 le_rfl (Par.mf fx) + p.fn 3 le_rfl (Par.tf fx ^ 2) * q0 + p.fn 3 le_rfl (Par.tf fx) * q1 + q2 with hM
  have e1 : p.h u (cpl E w.s) = p.raw (∑ n ∈ Finset.range (degB p.N E), Tr.cst p.N (LA.sgl (2 * (n:ℤ)) 1) *
      Tr.ser p.N (fun k => algebraMap ℝ _ (p.ν ^ k * (-fx.Λ) ^ n * (PowerSeries.coeff k E).coeff n)) * (1 + Tr.k2 p.N p.ϖ) ^ (2 * n) * M ^ n) := by
    unfold Par.h
    rw [series]
    refine congrArg p.raw (Finset.sum_congr rfl fun n _ => ?_)
    rw [hm, mul_pow, ← pow_mul, mul_assoc _ _ (M ^ n)]
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [e1]
    exact ((sN_sum p a _ _).trans (Finset.sum_le_sum fun n _ => (H n).1 a ha)).trans (weight p E a _ _)
  · rw [e1]
    exact ((iN_sum p (a + 1) _ _).trans (Finset.sum_le_sum fun n _ => (H n).2.1 a ha)).trans (weight p E a _ _)
  · rw [e1, mainL_eq, ← Par.raw_sub, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
    exact ((iN_sum p (a + 1) _ _).trans (Finset.sum_le_sum fun n _ => (H n).2.2 a ha)).trans (weight p E a _ _)

end LawP

end

end ExA

end KerrPerfectFluid
