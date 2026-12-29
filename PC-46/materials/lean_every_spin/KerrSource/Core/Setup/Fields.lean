import Mathlib

/-! # Formal fields

A real field is a power series in `ζ = z + i ϖ`, `η = z - i ϖ`; `ρ = ζη`, `y = ϖ² = -(ζ-η)²/4`. `Fld`: finitely many harmonics,
entire in `ρ`. `Mu α`: formal power series in `μ`. On `S = {ζη = 1}` we write `T = η² = ζ⁻²`. -/

open Polynomial

namespace KerrPerfectFluid

namespace ExA

set_option linter.unusedVariables false

noncomputable section

/-- Power series in `ζ` (inner) and `η` (outer). -/
abbrev FR := PowerSeries (PowerSeries ℝ)
abbrev Mu (α : Type) [Semiring α] := PowerSeries α

/-- Coefficient of `ζ^a η^b`. -/
def cf (F : FR) (a b : ℕ) : ℝ := PowerSeries.coeff a (PowerSeries.coeff b F)
def mkF (c : ℕ → ℕ → ℝ) : FR := PowerSeries.mk fun b => PowerSeries.mk fun a => c a b
@[simp] theorem cf_mkF (c : ℕ → ℕ → ℝ) (a b : ℕ) : cf (mkF c) a b = c a b := by simp [cf, mkF]
theorem FR.ext {F G : FR} (h : ∀ a b, cf F a b = cf G a b) : F = G :=
  PowerSeries.ext fun b => PowerSeries.ext fun a => h a b
theorem cf_add (F G : FR) (a b : ℕ) : cf (F + G) a b = cf F a b + cf G a b := by simp [cf]
theorem cf_smul (c : ℝ) (F : FR) (a b : ℕ) : cf (c • F) a b = c * cf F a b := by simp [cf]

/-- Finitely many harmonics, entire in `ρ`. -/
def FinE (F : FR) : Prop := (∃ m : ℕ, ∀ a b, a + 2 * m < b ∨ b + 2 * m < a → cf F a b = 0) ∧
  ∀ Z : ℝ, Summable fun q : ℕ × ℕ => |cf F q.1 q.2| * Z ^ (q.1 + q.2)

namespace Fields

theorem cf_sub (F G : FR) (a b : ℕ) : cf (F - G) a b = cf F a b - cf G a b := by simp [cf]
theorem cf_mul (F G : FR) (a b : ℕ) : cf (F * G) a b =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ((a, b) : ℕ × ℕ), cf F p.1.1 p.1.2 * cf G p.2.1 p.2.2 := by
  simp only [cf, PowerSeries.coeff_mul, map_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((x.2.1, x.1.1), (x.2.2, x.1.2))) (fun p => ((p.1.2, p.2.2), (p.1.1, p.2.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · rintro ⟨⟨i, j⟩, ⟨k, l⟩⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl
theorem cf_const (c : ℝ) (a b : ℕ) : cf (algebraMap ℝ FR c) a b = if a = 0 ∧ b = 0 then c else 0 := by
  rw [cf, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  by_cases hb : b = 0
  · rw [if_pos hb, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]; simp [hb]
  · simp [hb]

/-- Finitely many harmonics, with the constant `m`. -/
def Hm (m : ℕ) (F : FR) : Prop := ∀ a b, a + 2 * m < b ∨ b + 2 * m < a → cf F a b = 0
/-- Entire, in terms of bounds. -/
def Bd (F : FR) : Prop := ∀ Z : ℝ, 1 ≤ Z → ∃ C : ℝ, ∀ a b, |cf F a b| * Z ^ (a + b) ≤ C

theorem half_sum : Summable fun q : ℕ × ℕ => (1 / 2 : ℝ) ^ (q.1 + q.2) := by
  have h : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa only [pow_add] using h.mul_of_nonneg h (fun _ => by positivity) (fun _ => by positivity)
theorem Bd.sum {F : FR} (h : Bd F) (Z : ℝ) : Summable fun q : ℕ × ℕ => |cf F q.1 q.2| * Z ^ (q.1 + q.2) := by
  set Y : ℝ := max 1 |Z| with hY
  have hY1 : 1 ≤ Y := le_max_left _ _
  obtain ⟨C, hC⟩ := h (2 * Y) (by linarith)
  refine Summable.of_norm_bounded (half_sum.mul_left C) fun q => ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  have h1 : |Z| ^ (q.1 + q.2) ≤ Y ^ (q.1 + q.2) := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  calc |cf F q.1 q.2| * |Z| ^ (q.1 + q.2) ≤ |cf F q.1 q.2| * Y ^ (q.1 + q.2) := by gcongr
    _ = (|cf F q.1 q.2| * (2 * Y) ^ (q.1 + q.2)) * (1 / 2) ^ (q.1 + q.2) := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring
    _ ≤ C * (1 / 2) ^ (q.1 + q.2) := by gcongr; exact hC _ _
theorem mk {F : FR} {m : ℕ} (h1 : Hm m F) (h2 : Bd F) : FinE F := ⟨⟨m, h1⟩, h2.sum⟩
theorem bd {F : FR} (h : FinE F) : Bd F := fun Z hZ =>
  ⟨_, fun a b => (h.2 Z).le_tsum (a, b) fun q _ => by positivity⟩
theorem fin {F : FR} (M : ℕ) (h : ∀ a b, M < a + b → cf F a b = 0) : FinE F := by
  refine mk (m := M) (fun a b hab => h a b (by omega)) fun Z hZ => ?_
  refine ⟨∑ q ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), |cf F q.1 q.2| * Z ^ (q.1 + q.2), fun a b => ?_⟩
  by_cases hab : M < a + b
  · rw [h a b hab, abs_zero, zero_mul]; exact Finset.sum_nonneg fun q _ => by positivity
  · exact Finset.single_le_sum (f := fun q : ℕ × ℕ => |cf F q.1 q.2| * Z ^ (q.1 + q.2)) (fun q _ => by positivity)
      (Finset.mem_product.2 ⟨Finset.mem_range.2 (by dsimp only; omega), Finset.mem_range.2 (by dsimp only; omega)⟩ : (a, b) ∈ _)

theorem add {F G : FR} (hF : FinE F) (hG : FinE G) : FinE (F + G) := by
  obtain ⟨m, hm⟩ := hF.1
  obtain ⟨k, hk⟩ := hG.1
  refine mk (m := m + k) (fun a b hab => ?_) fun Z hZ => ?_
  · rw [cf_add, hm a b (by omega), hk a b (by omega), add_zero]
  · obtain ⟨C, hC⟩ := bd hF Z hZ
    obtain ⟨D, hD⟩ := bd hG Z hZ
    refine ⟨C + D, fun a b => ?_⟩
    rw [cf_add]
    calc _ ≤ (|cf F a b| + |cf G a b|) * Z ^ (a + b) := by gcongr; exact abs_add_le _ _
      _ = |cf F a b| * Z ^ (a + b) + |cf G a b| * Z ^ (a + b) := by ring
      _ ≤ C + D := add_le_add (hC _ _) (hD _ _)
theorem mul {F G : FR} (hF : FinE F) (hG : FinE G) : FinE (F * G) := by
  obtain ⟨m, hm⟩ := hF.1
  obtain ⟨k, hk⟩ := hG.1
  refine mk (m := m + k) (fun a b hab => ?_) fun Z hZ => ?_
  · rw [cf_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨⟨i, j⟩, ⟨i', j'⟩⟩ h
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk_add_mk, Prod.mk.injEq] at h
    by_cases h1 : i + 2 * m < j ∨ j + 2 * m < i
    · dsimp only; rw [hm i j h1, zero_mul]
    · dsimp only; rw [hk i' j' (by omega), mul_zero]
  · have hs := summable_sum_mul_antidiagonal_of_summable_mul (f := fun q : ℕ × ℕ => |cf F q.1 q.2| * Z ^ (q.1 + q.2))
      (g := fun q : ℕ × ℕ => |cf G q.1 q.2| * Z ^ (q.1 + q.2))
      ((hF.2 Z).mul_of_nonneg (hG.2 Z) (fun q => by positivity) (fun q => by positivity))
    refine ⟨_, fun a b => le_trans ?_ (hs.le_tsum (a, b) fun q _ => Finset.sum_nonneg fun p _ => by positivity)⟩
    rw [cf_mul]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨⟨i, j⟩, ⟨i', j'⟩⟩ h
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk_add_mk, Prod.mk.injEq] at h
    dsimp only
    rw [← h.1, ← h.2, abs_mul]; ring

end Fields

theorem FinE_alg : (∀ F G, FinE F → FinE G → FinE (F * G)) ∧ (∀ F G, FinE F → FinE G → FinE (F + G)) ∧
    ∀ c : ℝ, FinE (algebraMap ℝ FR c) :=
  ⟨fun _ _ => Fields.mul, fun _ _ => Fields.add, fun c => Fields.fin 0 fun a b h => by
    rw [Fields.cf_const, if_neg (by omega)]⟩

def Fld : Subalgebra ℝ FR where
  carrier := {F | FinE F}
  mul_mem' := FinE_alg.1 _ _
  add_mem' := FinE_alg.2.1 _ _
  algebraMap_mem' := FinE_alg.2.2

/-! ## Operators -/

def zeR : FR := mkF fun a b => if a = 1 ∧ b = 0 then 1 else 0
def etR : FR := mkF fun a b => if a = 0 ∧ b = 1 then 1 else 0
/-- `ζ ∂_ζ`, `η ∂_η`, `∂_ζ`, `∂_η`. -/
def VR (F : FR) : FR := mkF fun a b => a * cf F a b
def VbR (F : FR) : FR := mkF fun a b => b * cf F a b
def DzR (F : FR) : FR := mkF fun a b => (a + 1) * cf F (a + 1) b
def DnR (F : FR) : FR := mkF fun a b => (b + 1) * cf F a (b + 1)
/-- `G/(η - ζ)` for antisymmetric `G`; in general the antisymmetric part is divided. -/
def dvR (G : FR) : FR := mkF fun a b => -(1 / 2) * ∑ i ∈ Finset.range (b + 1), (cf G (a + 1 + i) (b - i) - cf G (b - i) (a + 1 + i))
/-- The part with `b ≥ a` (nonnegative powers of `T` at fixed `ρ`). -/
def poR (F : FR) : FR := mkF fun a b => if a ≤ b then cf F a b else 0
/-- Restriction to `S`: coefficient of `T^{d/2} = η^d = ζ^{-d}`. -/
def rS (F : FR) (d : ℤ) : ℝ := ∑' a : ℕ, if 0 ≤ d then cf F a (a + d.toNat) else cf F (a + (-d).toNat) a
/-- The solution on `S` of `f - 2 T ∂_T f = (1 - T) φ` for even `φ`, as a field without mixed terms. -/
def hsR (F : FR) : FR := mkF fun a b =>
  if a = 0 ∧ Even b then (rS F b - rS F (b - 2)) / (1 - b)
  else if b = 0 ∧ Even a then (rS F (-a) - rS F (-a - 2)) / (1 + a) else 0

namespace Fields

theorem le_two (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
theorem vR {F : FR} (hF : FinE F) : FinE (VR F) := by
  obtain ⟨m, hm⟩ := hF.1
  refine mk (m := m) (fun a b hab => by simp [VR, hm a b hab]) fun Z hZ => ?_
  obtain ⟨C, hC⟩ := bd hF (2 * Z) (by linarith)
  refine ⟨C, fun a b => le_trans ?_ (hC a b)⟩
  have h : (a : ℝ) ≤ 2 ^ (a + b) := by
    have h1 := le_two a
    have h2 : (2:ℝ) ^ a ≤ 2 ^ (a + b) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [VR, cf_mkF, abs_mul, Nat.abs_cast, mul_pow]
  calc (a : ℝ) * |cf F a b| * Z ^ (a + b) = |cf F a b| * (a * Z ^ (a + b)) := by ring
    _ ≤ _ := by gcongr
theorem swap {F : FR} (hF : FinE F) : FinE (mkF fun a b => cf F b a) := by
  obtain ⟨m, hm⟩ := hF.1
  refine mk (m := m) (fun a b hab => by rw [cf_mkF]; exact hm b a hab.symm) fun Z hZ => ?_
  obtain ⟨C, hC⟩ := bd hF Z hZ
  exact ⟨C, fun a b => by rw [cf_mkF, add_comm a b]; exact hC b a⟩
theorem vbR {F : FR} (hF : FinE F) : FinE (VbR F) := by
  have h := swap (vR (swap hF))
  simpa [VR, VbR] using h
theorem dzR {F : FR} (hF : FinE F) : FinE (DzR F) := by
  obtain ⟨m, hm⟩ := hF.1
  refine mk (m := m + 1) (fun a b hab => by rw [DzR, cf_mkF, hm (a + 1) b (by omega), mul_zero]) fun Z hZ => ?_
  obtain ⟨C, hC⟩ := bd hF (2 * Z) (by linarith)
  refine ⟨C, fun a b => le_trans ?_ (hC (a + 1) b)⟩
  have h : (a : ℝ) + 1 ≤ 2 ^ (a + 1 + b) := (le_two a).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h3 : Z ^ (a + b) ≤ Z ^ (a + 1 + b) := pow_le_pow_right₀ hZ (by omega)
  rw [DzR, cf_mkF, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ a + 1), mul_pow]
  calc ((a : ℝ) + 1) * |cf F (a + 1) b| * Z ^ (a + b) = |cf F (a + 1) b| * ((a + 1) * Z ^ (a + b)) := by ring
    _ ≤ _ := by gcongr
theorem dnR {F : FR} (hF : FinE F) : FinE (DnR F) := by
  have h := swap (dzR (swap hF))
  simpa [DzR, DnR] using h
theorem smul {F : FR} (c : ℝ) (hF : FinE F) : FinE (c • F) := by
  obtain ⟨m, hm⟩ := hF.1
  refine mk (m := m) (fun a b hab => by rw [cf_smul, hm a b hab, mul_zero]) fun Z hZ => ?_
  obtain ⟨C, hC⟩ := bd hF Z hZ
  refine ⟨|c| * C, fun a b => ?_⟩
  rw [cf_smul, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC a b) (abs_nonneg c)
theorem sub {F G : FR} (hF : FinE F) (hG : FinE G) : FinE (F - G) := by
  have h := add hF (smul (-1) hG)
  rwa [neg_one_smul, ← sub_eq_add_neg] at h
/-- Pairs of terms cancel. -/
theorem dv_cancel (G : FR) {m a b : ℕ} (hm : Hm m G) (hab : a + 2 * m < b ∨ b + 2 * m < a) : cf (dvR G) a b = 0 := by
  rw [dvR, cf_mkF]
  refine mul_eq_zero_of_right _ ?_
  rcases hab with hab | hab
  · -- `a < b`: the reflection `i ↦ b - a - 1 - i`
    rw [← Finset.sum_subset (s₁ := Finset.range (b - a)) (fun i hi => by simp only [Finset.mem_range] at hi ⊢; omega)]
    · rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      congr 1 <;> omega
    · intro i hi hi'
      simp only [Finset.mem_range] at hi hi'
      rw [hm _ _ (by omega), hm _ _ (by omega), sub_zero]
  · refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [hm _ _ (by omega), hm _ _ (by omega), sub_zero]
theorem dvR' {G : FR} (hG : FinE G) : FinE (dvR G) := by
  obtain ⟨m, hm⟩ := hG.1
  refine mk (m := m) (fun a b hab => dv_cancel G hm hab) fun Z hZ => ?_
  obtain ⟨C, hC⟩ := bd hG (2 * Z) (by linarith)
  have hC0 : 0 ≤ C := (by positivity : (0:ℝ) ≤ |cf G 0 0| * (2 * Z) ^ (0 + 0)).trans (hC 0 0)
  refine ⟨C, fun a b => ?_⟩
  have h1 : |cf (dvR G) a b| * (2 * Z) ^ (a + b + 1) ≤ (b + 1) * C := by
    have h2 : |cf (dvR G) a b| ≤ 1 / 2 * ∑ i ∈ Finset.range (b + 1), (|cf G (a + 1 + i) (b - i)| + |cf G (b - i) (a + 1 + i)|) := by
      rw [dvR, cf_mkF, abs_mul, show |(-(1 / 2) : ℝ)| = 1 / 2 by norm_num]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_sub _ _)) (by norm_num)
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    have h3 : ∑ i ∈ Finset.range (b + 1), (|cf G (a + 1 + i) (b - i)| + |cf G (b - i) (a + 1 + i)|) * (2 * Z) ^ (a + b + 1) ≤
        ∑ i ∈ Finset.range (b + 1), (2 * C) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_range] at hi
      have h4 := hC (a + 1 + i) (b - i)
      have h5 := hC (b - i) (a + 1 + i)
      rw [show a + 1 + i + (b - i) = a + b + 1 by omega] at h4
      rw [show b - i + (a + 1 + i) = a + b + 1 by omega] at h5
      rw [add_mul]; linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  have h2 : ((b : ℝ) + 1) * C ≤ 2 ^ (a + b + 1) * C :=
    mul_le_mul_of_nonneg_right ((le_two b).trans (pow_le_pow_right₀ (by norm_num) (by omega))) hC0
  have h3 : |cf (dvR G) a b| * Z ^ (a + b + 1) ≤ C := by
    have h4 := h1.trans h2
    rw [mul_pow] at h4
    have h5 : (0:ℝ) < 2 ^ (a + b + 1) := by positivity
    refine le_of_mul_le_mul_left ?_ h5
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) h3
  exact pow_le_pow_right₀ hZ (by omega)
theorem ite' {F : FR} (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] (hF : FinE F) : FinE (mkF fun a b => if P a b then cf F a b else 0) := by
  obtain ⟨m, hm⟩ := hF.1
  refine mk (m := m) (fun a b hab => by rw [cf_mkF, hm a b hab, ite_self]) fun Z hZ => ?_
  obtain ⟨C, hC⟩ := bd hF Z hZ
  refine ⟨C, fun a b => le_trans ?_ (hC a b)⟩
  rw [cf_mkF]
  split_ifs
  · exact le_rfl
  · rw [abs_zero, zero_mul]; positivity
theorem rS_zero {F : FR} {m : ℕ} (hm : Hm m F) (d : ℤ) (hd : 2 * m < d.natAbs) : rS F d = 0 := by
  unfold rS
  have h : ∀ a : ℕ, (if 0 ≤ d then cf F a (a + d.toNat) else cf F (a + (-d).toNat) a) = 0 := fun a => by
    split_ifs with h
    · exact hm _ _ (by omega)
    · exact hm _ _ (by omega)
  simp only [h, tsum_zero]
theorem hsR' {F : FR} (hF : FinE F) : FinE (hsR F) := by
  obtain ⟨m, hm⟩ := hF.1
  refine fin (2 * m + 2) fun a b hab => ?_
  rw [hsR, cf_mkF]
  split_ifs with h1 h2
  · rw [rS_zero hm _ (by omega), rS_zero hm _ (by omega)]; simp
  · rw [rS_zero hm _ (by omega), rS_zero hm _ (by omega)]; simp
  · rfl
/-- The terms of `rS` are summable. -/
theorem rS_sum {F : FR} (hF : FinE F) (d : ℤ) :
    Summable fun a : ℕ => if 0 ≤ d then cf F a (a + d.toNat) else cf F (a + (-d).toNat) a := by
  have h1 : Summable fun q : ℕ × ℕ => cf F q.1 q.2 := by
    have h := hF.2 1
    simp only [one_pow, mul_one] at h
    exact h.of_abs
  split_ifs
  · exact h1.comp_injective (i := fun a : ℕ => (a, a + d.toNat)) fun a b h => (Prod.mk.inj h).1
  · exact h1.comp_injective (i := fun a : ℕ => (a + (-d).toNat, a)) fun a b h => (Prod.mk.inj h).2
theorem rS_add {F G : FR} (hF : FinE F) (hG : FinE G) (d : ℤ) : rS (F + G) d = rS F d + rS G d := by
  unfold rS
  rw [← (rS_sum hF d).tsum_add (rS_sum hG d)]
  refine tsum_congr fun a => ?_
  split_ifs <;> rw [cf_add]
theorem rS_smul (c : ℝ) (F : FR) (d : ℤ) : rS (c • F) d = c * rS F d := by
  unfold rS
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  split_ifs <;> rw [cf_smul]
theorem dvR_add (F G : FR) : dvR (F + G) = dvR F + dvR G := FR.ext fun a b => by
  rw [cf_add]; simp only [dvR, cf_mkF, cf_add]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ => by ring
theorem dvR_smul (c : ℝ) (F : FR) : dvR (c • F) = c • dvR F := FR.ext fun a b => by
  rw [cf_smul]; simp only [dvR, cf_mkF, cf_smul]
  simp only [← mul_sub, ← Finset.mul_sum]; ring

end Fields

/-- All operators preserve finiteness. -/
theorem FinE_ops : FinE zeR ∧ FinE etR ∧ ∀ F, FinE F → FinE (VR F) ∧ FinE (VbR F) ∧ FinE (DzR F) ∧ FinE (DnR F) ∧
    FinE (dvR F) ∧ FinE (poR F) ∧ FinE (hsR F) :=
  ⟨Fields.fin 1 fun a b h => by rw [zeR, cf_mkF, if_neg (by omega)], Fields.fin 1 fun a b h => by rw [etR, cf_mkF, if_neg (by omega)],
    fun _ h => ⟨Fields.vR h, Fields.vbR h, Fields.dzR h, Fields.dnR h, Fields.dvR' h, Fields.ite' (fun a b => a ≤ b) h, Fields.hsR' h⟩⟩

def ze : Fld := ⟨zeR, FinE_ops.1⟩
def et : Fld := ⟨etR, FinE_ops.2.1⟩
def V : Fld →ₗ[ℝ] Fld where
  toFun F := ⟨VR F, (FinE_ops.2.2 F F.2).1⟩
  map_add' F G := Subtype.ext (FR.ext fun a b => by simp [VR, cf_add]; ring)
  map_smul' c F := Subtype.ext (FR.ext fun a b => by simp [VR, cf_smul]; ring)
def Vb : Fld →ₗ[ℝ] Fld where
  toFun F := ⟨VbR F, (FinE_ops.2.2 F F.2).2.1⟩
  map_add' F G := Subtype.ext (FR.ext fun a b => by simp [VbR, cf_add]; ring)
  map_smul' c F := Subtype.ext (FR.ext fun a b => by simp [VbR, cf_smul]; ring)
def Dz : Fld →ₗ[ℝ] Fld where
  toFun F := ⟨DzR F, (FinE_ops.2.2 F F.2).2.2.1⟩
  map_add' F G := Subtype.ext (FR.ext fun a b => by simp [DzR, cf_add]; ring)
  map_smul' c F := Subtype.ext (FR.ext fun a b => by simp [DzR, cf_smul]; ring)
def Dn : Fld →ₗ[ℝ] Fld where
  toFun F := ⟨DnR F, (FinE_ops.2.2 F F.2).2.2.2.1⟩
  map_add' F G := Subtype.ext (FR.ext fun a b => by simp [DnR, cf_add]; ring)
  map_smul' c F := Subtype.ext (FR.ext fun a b => by simp [DnR, cf_smul]; ring)
/-- `(F(η,ζ)` antisymmetrised`)/(η-ζ)`. -/
theorem dv_lin : (∀ F G, dvR (F + G) = dvR F + dvR G) ∧ (∀ (c : ℝ) F, dvR (c • F) = c • dvR F) ∧
    (∀ F G, FinE F → FinE G → hsR (F + G) = hsR F + hsR G) ∧ ∀ (c : ℝ) F, hsR (c • F) = c • hsR F :=
  ⟨Fields.dvR_add, Fields.dvR_smul, fun F G hF hG => FR.ext fun a b => by
    rw [cf_add]; simp only [hsR, cf_mkF, Fields.rS_add hF hG]
    split_ifs <;> ring, fun c F => FR.ext fun a b => by
    rw [cf_smul]; simp only [hsR, cf_mkF, Fields.rS_smul]
    split_ifs <;> ring⟩
def dv : Fld →ₗ[ℝ] Fld where
  toFun F := ⟨dvR F, (FinE_ops.2.2 F F.2).2.2.2.2.1⟩
  map_add' F G := Subtype.ext (dv_lin.1 F G)
  map_smul' c F := Subtype.ext (dv_lin.2.1 c F)
def po : Fld →ₗ[ℝ] Fld where
  toFun F := ⟨poR F, (FinE_ops.2.2 F F.2).2.2.2.2.2.1⟩
  map_add' F G := Subtype.ext (FR.ext fun a b => by simp only [poR, cf_mkF, cf_add, Subalgebra.coe_add]; split <;> simp)
  map_smul' c F := Subtype.ext (FR.ext fun a b => by simp only [poR, cf_mkF, cf_smul, Subalgebra.coe_smul, RingHom.id_apply]; split <;> simp)
def hsL : Fld →ₗ[ℝ] Fld where
  toFun F := ⟨hsR F, (FinE_ops.2.2 F F.2).2.2.2.2.2.2⟩
  map_add' F G := Subtype.ext (dv_lin.2.2.1 F G F.2 G.2)
  map_smul' c F := Subtype.ext (dv_lin.2.2.2 c F)

/-- `𝖯F = (∂_y F)^≥ - ρ⁻¹ V_{F^≥}`. -/
def PPR (F : FR) : FR := mkF fun a b => if a ≤ b then cf (dvR (DzR F - DnR F)) a b - (a + 1) * cf F (a + 1) (b + 1) else 0
theorem PP_lin : (∀ F, FinE F → FinE (PPR F)) ∧ (∀ F G, PPR (F + G) = PPR F + PPR G) ∧ ∀ (c : ℝ) F, PPR (c • F) = c • PPR F := by
  have e : ∀ F, PPR F = poR (dvR (DzR F - DnR F)) - poR (DzR (mkF fun a b => cf F a (b + 1))) := fun F => FR.ext fun a b => by
    rw [Fields.cf_sub]; simp only [PPR, poR, DzR, cf_mkF]
    split_ifs <;> simp
  have hz : ∀ F G, DzR (F + G) = DzR F + DzR G := fun F G => FR.ext fun a b => by
    rw [cf_add]; simp only [DzR, cf_mkF, cf_add]; ring
  have hn : ∀ F G, DnR (F + G) = DnR F + DnR G := fun F G => FR.ext fun a b => by
    rw [cf_add]; simp only [DnR, cf_mkF, cf_add]; ring
  have hz' : ∀ (c : ℝ) F, DzR (c • F) = c • DzR F := fun c F => FR.ext fun a b => by
    rw [cf_smul]; simp only [DzR, cf_mkF, cf_smul]; ring
  have hn' : ∀ (c : ℝ) F, DnR (c • F) = c • DnR F := fun c F => FR.ext fun a b => by
    rw [cf_smul]; simp only [DnR, cf_mkF, cf_smul]; ring
  refine ⟨fun F hF => ?_, fun F G => ?_, fun c F => ?_⟩
  · rw [e]
    have h1 := FinE_ops.2.2
    have h2 := (h1 _ (h1 _ (Fields.sub (h1 F hF).2.2.1 (h1 F hF).2.2.2.1)).2.2.2.2.1).2.2.2.2.2.1
    have h3 : FinE (mkF fun a b => cf F a (b + 1)) := by
      obtain ⟨m, hm⟩ := hF.1
      refine Fields.mk (m := m + 1) (fun a b hab => by rw [cf_mkF, hm a (b + 1) (by omega)]) fun Z hZ => ?_
      obtain ⟨C, hC⟩ := Fields.bd hF Z hZ
      refine ⟨C, fun a b => le_trans ?_ (hC a (b + 1))⟩
      rw [cf_mkF]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hZ (by omega)) (abs_nonneg _)
    exact Fields.sub h2 (h1 _ (h1 _ h3).2.2.1).2.2.2.2.2.1
  · have h : DzR (F + G) - DnR (F + G) = (DzR F - DnR F) + (DzR G - DnR G) := by rw [hz, hn]; ring
    refine FR.ext fun a b => ?_
    rw [cf_add]; simp only [PPR, cf_mkF, h, Fields.dvR_add, cf_add]
    split_ifs <;> ring
  · have h : DzR (c • F) - DnR (c • F) = c • (DzR F - DnR F) := by rw [hz', hn', smul_sub]
    refine FR.ext fun a b => ?_
    rw [cf_smul]; simp only [PPR, cf_mkF, h, Fields.dvR_smul, cf_smul]
    split_ifs <;> ring
def PP : Fld →ₗ[ℝ] Fld where
  toFun F := ⟨PPR F, PP_lin.1 F F.2⟩
  map_add' F G := Subtype.ext (PP_lin.2.1 F G)
  map_smul' c F := Subtype.ext (PP_lin.2.2 c F)

/-- `∂_y` at fixed `z`; `Lap_n`; `y`; `ρ`; `rad = r ∂_r`. -/
def dY : Fld →ₗ[ℝ] Fld := dv ∘ₗ (Dz - Dn)
def La (n : ℕ) : Fld →ₗ[ℝ] Fld := (4 : ℝ) • Dz ∘ₗ Dn + (2 * ((n:ℝ) - 2)) • dY
def yF : Fld := (-1 / 4 : ℝ) • (ze - et) ^ 2
def rhF : Fld := ze * et
def ra : Fld →ₗ[ℝ] Fld := V + Vb

/-- Symmetric and even: a function of `y`, `z²`. -/
def Sym (F : Fld) : Prop := (∀ a b, cf F.1 a b = cf F.1 b a) ∧ ∀ a b, Odd (a + b) → cf F.1 a b = 0
/-- Vanishing on `S`. -/
def VS (F : Fld) : Prop := ∀ d, rS F.1 d = 0

/-! ## Evaluation in a Banach algebra -/

section ev

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Value at `ζ = z`, `η = n`. -/
def evR (z n : B) (F : FR) : B := ∑' q : ℕ × ℕ, cf F q.1 q.2 • (z ^ q.1 * n ^ q.2)

theorem evR_laws (z n : B) : (∀ F G, FinE F → FinE G → evR z n (F * G) = evR z n F * evR z n G) ∧
    (∀ F G, FinE F → FinE G → evR z n (F + G) = evR z n F + evR z n G) ∧
    (∀ c : ℝ, evR z n (algebraMap ℝ FR c) = algebraMap ℝ B c) ∧
    ∀ F, FinE F → Summable fun q : ℕ × ℕ => ‖cf F q.1 q.2 • (z ^ q.1 * n ^ q.2)‖ := by
  have hs : ∀ F, FinE F → Summable fun q : ℕ × ℕ => ‖cf F q.1 q.2 • (z ^ q.1 * n ^ q.2)‖ := fun F hF => by
    set Y : ℝ := max 1 (max ‖z‖ ‖n‖)
    have hY : 1 ≤ Y := le_max_left _ _
    have hp : ∀ (w : B), ‖w‖ ≤ Y → ∀ k : ℕ, ‖w ^ k‖ ≤ (‖(1:B)‖ + 1) * Y ^ k := fun w hw k => by
      rcases k with _ | k
      · simp
      · have h1 : ‖w ^ (k + 1)‖ ≤ Y ^ (k + 1) := (norm_pow_le' w k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hw _)
        have h2 : (0:ℝ) ≤ ‖(1:B)‖ * Y ^ (k + 1) := by positivity
        linarith
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) ((hF.2 Y).mul_left ((‖(1:B)‖ + 1) * (‖(1:B)‖ + 1)))
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |cf F q.1 q.2| * (((‖(1:B)‖ + 1) * Y ^ q.1) * ((‖(1:B)‖ + 1) * Y ^ q.2)) := by
          refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (abs_nonneg _)
          exact mul_le_mul (hp z ((le_max_left _ _).trans (le_max_right _ _)) _) (hp n ((le_max_right _ _).trans (le_max_right _ _)) _)
            (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring
  refine ⟨fun F G hF hG => ?_, fun F G hF hG => ?_, fun c => ?_, hs⟩
  · unfold evR
    have h1 := summable_mul_of_summable_norm (hs F hF) (hs G hG)
    rw [(hs F hF).of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal (hs G hG).of_norm h1]
    refine tsum_congr ?_
    rintro ⟨a, b⟩
    rw [Fields.cf_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl ?_
    rintro ⟨⟨i, j⟩, ⟨i', j'⟩⟩ h
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk_add_mk, Prod.mk.injEq] at h
    dsimp only
    rw [← h.1, ← h.2, smul_mul_smul_comm, pow_add, pow_add]; congr 1; ring
  · unfold evR
    rw [← (hs F hF).of_norm.tsum_add (hs G hG).of_norm]
    exact tsum_congr fun q => by rw [cf_add, add_smul]
  · unfold evR
    rw [tsum_eq_single (0, 0)]
    · rw [Fields.cf_const, if_pos ⟨rfl, rfl⟩, pow_zero, pow_zero, one_mul, Algebra.algebraMap_eq_smul_one]
    · rintro ⟨a, b⟩ h
      rw [Fields.cf_const, if_neg (fun h' => h (Prod.ext h'.1 h'.2)), zero_smul]

def evF (z n : B) : Fld →ₐ[ℝ] B where
  toFun F := evR z n F
  map_one' := by have h := (evR_laws z n).2.2.1 1; simpa using h
  map_mul' F G := (evR_laws z n).1 F G F.2 G.2
  map_zero' := by have h := (evR_laws z n).2.2.1 0; simpa using h
  map_add' F G := (evR_laws z n).2.1 F G F.2 G.2
  commutes' c := (evR_laws z n).2.2.1 c

/-- The two orders of summation, where `m ^ N = 0`. -/
theorem Fields.sum_swap {B : Type} [CommRing B] (N : ℕ) (m : B) (hm : m ^ N = 0) (g : ℕ → ℕ → B) :
    ∑ k ∈ Finset.range N, m ^ k * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, g p.1 p.2 =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, m ^ i * (m ^ j * g i j) := by
  have h1 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, m ^ i * (m ^ j * g i j) =
      ∑ q ∈ (Finset.range N ×ˢ Finset.range N).filter (fun q => q.1 + q.2 < N), m ^ (q.1 + q.2) * g q.1 q.2 := by
    rw [← Finset.sum_product', Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · rw [pow_add, mul_assoc]
    · rw [← mul_assoc, ← pow_add, pow_eq_zero_of_le (not_lt.1 h) hm, zero_mul]
  rw [h1]
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => x.2) (fun q => ⟨q.1 + q.2, q⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product] at h ⊢
    omega
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨k, i, j⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨_, rfl⟩ := h; rfl
  · intro _ _; rfl
  · rintro ⟨k, i, j⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨_, rfl⟩ := h; rfl

/-- A formal series in `μ` with coefficients in an algebra is evaluated at a nilpotent element. -/
theorem evN_laws {α : Type} [CommRing α] [Algebra ℝ α] (φ : α →ₐ[ℝ] B) (N : ℕ) (m : B) (hm : m ^ N = 0) :
    ∃ Φ : Mu α →ₐ[ℝ] B, ∀ F, Φ F = ∑ k ∈ Finset.range N, m ^ k * φ (PowerSeries.coeff k F) := by
  have hc : ∀ c : ℝ, ∑ k ∈ Finset.range N, m ^ k * φ (PowerSeries.coeff k (algebraMap ℝ (Mu α) c)) = algebraMap ℝ B c := fun c => by
    rcases N with _ | n
    · have h0 : (1 : B) = 0 := by simpa using hm
      rw [← mul_one (algebraMap ℝ B c), h0]; simp
    · rw [Finset.sum_eq_single 0]
      · rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, if_pos rfl, pow_zero, one_mul, AlgHom.commutes]
      · intro k _ hk; rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, if_neg hk, map_zero, mul_zero]
      · intro h; simp at h
  refine ⟨{ toFun := fun F => ∑ k ∈ Finset.range N, m ^ k * φ (PowerSeries.coeff k F)
            map_one' := by simpa using hc 1
            map_mul' := fun F G => ?_
            map_zero' := by simp
            map_add' := fun F G => by simp only [map_add, mul_add, Finset.sum_add_distrib]
            commutes' := hc }, fun F => rfl⟩
  have h := Fields.sum_swap N m hm fun i j => φ (PowerSeries.coeff i F) * φ (PowerSeries.coeff j G)
  simp only [PowerSeries.coeff_mul, map_sum, map_mul]
  rw [h, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def evN {α : Type} [CommRing α] [Algebra ℝ α] (φ : α →ₐ[ℝ] B) (N : ℕ) (m : B) (hm : m ^ N = 0) : Mu α →ₐ[ℝ] B :=
  (evN_laws φ N m hm).choose
theorem evN_apply {α : Type} [CommRing α] [Algebra ℝ α] (φ : α →ₐ[ℝ] B) (N : ℕ) (m : B) (hm : m ^ N = 0) (F : Mu α) :
    evN φ N m hm F = ∑ k ∈ Finset.range N, m ^ k * φ (PowerSeries.coeff k F) := (evN_laws φ N m hm).choose_spec F

end ev

/-! ## Formal series in `μ` -/

/-- Apply a map to every coefficient. -/
def mc {α β : Type} [Semiring α] [Semiring β] (φ : α → β) (x : Mu α) : Mu β := PowerSeries.mk fun k => φ (PowerSeries.coeff k x)
@[simp] theorem coeff_mc {α β : Type} [Semiring α] [Semiring β] (φ : α → β) (x : Mu α) (k : ℕ) :
    PowerSeries.coeff k (mc φ x) = φ (PowerSeries.coeff k x) := by simp [mc]
/-- A constant. -/
abbrev K0 {α : Type} [Semiring α] (a : α) : Mu α := PowerSeries.C a
def mu {α : Type} [Semiring α] : Mu α := PowerSeries.X
/-- `e = μ² ε'`, `1 - 16 e/5 = (1 - μ²)²`. -/
def epr {α : Type} [CommRing α] [Algebra ℝ α] : Mu α := K0 (algebraMap ℝ α (5 / 8)) - K0 (algebraMap ℝ α (5 / 16)) * mu ^ 2
def eps {α : Type} [CommRing α] [Algebra ℝ α] : Mu α := mu ^ 2 * epr
def csM {α : Type} [CommRing α] : Mu α := 1 - mu ^ 2
/-- Composition of a law (a polynomial in every order of `μ`) with a field. -/
def cpl {α : Type} [CommRing α] [Algebra ℝ α] (E : Mu ℝ[X]) (s : Mu α) : Mu α :=
  PowerSeries.mk fun k => ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff (k - i) (aeval s (PowerSeries.coeff i E))
/-- `Σ a_n x^n ↦ Σ c_n a_n x^n`. -/
def scl (c : ℕ → ℝ) (p : ℝ[X]) : ℝ[X] := p.sum fun n a => monomial n (c n * a)
/-- `cpl` is what it should be: it commutes with evaluation at a nilpotent element. -/
theorem evN_cpl {α B : Type} [CommRing α] [Algebra ℝ α] [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (φ : α →ₐ[ℝ] B) (N : ℕ) (m : B) (hm : m ^ N = 0) (E : Mu ℝ[X]) (s : Mu α) :
    evN φ N m hm (cpl E s) = ∑ k ∈ Finset.range N, m ^ k * aeval (evN φ N m hm s) (PowerSeries.coeff k E) := by
  have h := Fields.sum_swap N m hm fun i j => φ (PowerSeries.coeff j (aeval s (PowerSeries.coeff i E)))
  rw [evN_apply]
  simp only [cpl, PowerSeries.coeff_mk, map_sum]
  simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => φ (PowerSeries.coeff j (aeval s (PowerSeries.coeff i E))))] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_algHom_apply, evN_apply, Finset.mul_sum]

end

end ExA

end KerrPerfectFluid
