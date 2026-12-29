import KerrSource.Core.Formal.Modes

/-! # Fields and their modes: `Fld`, `Sym`, `rS`, `La` -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace ModeAlg

noncomputable section

theorem cf_zero (a b : ℕ) : cf 0 a b = 0 := by simp [cf]
theorem cf_neg (F : FR) (a b : ℕ) : cf (-F) a b = -cf F a b := by simp [cf]
theorem cf_sub (F G : FR) (a b : ℕ) : cf (F - G) a b = cf F a b - cf G a b := by simp [cf]

theorem cf_mul (F G : FR) (a b : ℕ) : cf (F * G) a b =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal b, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal a, cf F q.1 p.1 * cf G q.2 p.2 := by
  simp [cf, PowerSeries.coeff_mul]
theorem cf_alg (c : ℝ) (a b : ℕ) : cf (algebraMap ℝ FR c) a b = if a = 0 ∧ b = 0 then c else 0 := by
  have : algebraMap ℝ FR c = PowerSeries.C (PowerSeries.C c) := by
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]; rfl
  rw [this, cf, PowerSeries.coeff_C]
  by_cases hb : b = 0
  · by_cases ha : a = 0 <;> simp [ha, hb, PowerSeries.coeff_C]
  · simp [hb]
theorem cf_ze (a b : ℕ) : cf ze.1 a b = if a = 1 ∧ b = 0 then 1 else 0 := by
  show cf zeR a b = _; rw [zeR, cf_mkF]
theorem cf_et (a b : ℕ) : cf et.1 a b = if a = 0 ∧ b = 1 then 1 else 0 := by
  show cf etR a b = _; rw [etR, cf_mkF]
theorem cf_ze_mul (F : FR) (a b : ℕ) : cf (ze.1 * F) a b = if a = 0 then 0 else cf F (a - 1) b := by
  have h : ze.1 = PowerSeries.C PowerSeries.X := FR.ext fun a b => by
    rw [cf_ze, cf, PowerSeries.coeff_C]
    by_cases hb : b = 0
    · simp [hb, PowerSeries.coeff_X]
    · simp [hb]
  rw [h, cf, PowerSeries.coeff_C_mul]
  cases a with
  | zero => simp
  | succ a => rw [PowerSeries.coeff_succ_X_mul]; simp [cf]
theorem cf_et_mul (F : FR) (a b : ℕ) : cf (et.1 * F) a b = if b = 0 then 0 else cf F a (b - 1) := by
  have h : et.1 = PowerSeries.X := FR.ext fun a b => by
    rw [cf_et, cf, PowerSeries.coeff_X]
    by_cases hb : b = 1
    · simp [hb, PowerSeries.coeff_one]
    · simp [hb]
  rw [h, cf]
  cases b with
  | zero => simp
  | succ b => rw [PowerSeries.coeff_succ_X_mul]; simp [cf]

/-! ## Symmetric fields -/

/-- The symmetric fields form a subalgebra. -/
def symA : Subalgebra ℝ Fld where
  carrier := {F | Sym F}
  mul_mem' := by
    intro F G hF hG
    refine ⟨fun a b => ?_, fun a b h => ?_⟩
    · show cf (F.1 * G.1) a b = cf (F.1 * G.1) b a
      rw [cf_mul, cf_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hF.1, hG.1]
    · show cf (F.1 * G.1) a b = 0
      rw [cf_mul]
      refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rcases Nat.even_or_odd (q.1 + p.1) with h3 | h3
      · have : Odd (q.2 + p.2) := by
          rw [← h1, ← h2] at h
          rw [Nat.odd_iff] at h ⊢; rw [Nat.even_iff] at h3; omega
        rw [hG.2 _ _ this, mul_zero]
      · rw [hF.2 _ _ h3, zero_mul]
  add_mem' := by
    intro F G hF hG
    refine ⟨fun a b => ?_, fun a b h => ?_⟩
    · show cf (F.1 + G.1) a b = cf (F.1 + G.1) b a
      rw [cf_add, cf_add, hF.1, hG.1]
    · show cf (F.1 + G.1) a b = 0
      rw [cf_add, hF.2 _ _ h, hG.2 _ _ h, add_zero]
  algebraMap_mem' := by
    intro c
    refine ⟨fun a b => ?_, fun a b h => ?_⟩
    · show cf (algebraMap ℝ FR c) a b = cf (algebraMap ℝ FR c) b a
      rw [cf_alg, cf_alg]; simp only [and_comm]
    · show cf (algebraMap ℝ FR c) a b = 0
      rw [cf_alg, ite_eq_right]
      rintro ⟨rfl, rfl⟩; simp at h

theorem mem_symA {F : Fld} : F ∈ symA ↔ Sym F := Iff.rfl

/-- The mode `m ≥ 0`: coefficients of `ρ^i ζ^{2m}`. -/
def md (F : FR) (m i : ℕ) : ℝ := cf F (i + 2 * m) i

theorem md_swap {F : Fld} (h : Sym F) (m i : ℕ) : cf F.1 i (i + 2 * m) = md F.1 m i := h.1 _ _

theorem sym_ext {F G : Fld} (hF : Sym F) (hG : Sym G) (h : ∀ m i, md F.1 m i = md G.1 m i) : F = G := by
  refine Subtype.ext (FR.ext fun a b => ?_)
  rcases Nat.even_or_odd (a + b) with h1 | h1
  · rcases le_total a b with h2 | h2
    · obtain ⟨m, rfl⟩ : ∃ m, b = a + 2 * m := ⟨(b - a) / 2, by rw [Nat.even_iff] at h1; omega⟩
      rw [md_swap hF, md_swap hG, h]
    · obtain ⟨m, rfl⟩ : ∃ m, a = b + 2 * m := ⟨(a - b) / 2, by rw [Nat.even_iff] at h1; omega⟩
      exact h m b
  · rw [hF.2 _ _ h1, hG.2 _ _ h1]

theorem ent_md {F : FR} (h : FinE F) (m : ℕ) : Ent (md F m) := Ent.of_one fun q hq => by
  have hi : Function.Injective fun i : ℕ => (i + 2 * m, i) := fun i j h => (Prod.ext_iff.1 h).2
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) ((h.2 q).comp_injective hi)
  simp only [Function.comp_apply, md]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (abs_nonneg _)

theorem fin_md {F : FR} (h : FinE F) : ∃ M : ℕ, ∀ a b, a + 2 * M < b ∨ b + 2 * M < a → cf F a b = 0 := h.1

/-! ## A symmetric field from its modes -/

def mkS (g : ℕ → ℕ → ℝ) : FR := mkF fun a b => if Even (a + b) then g ((a - b + (b - a)) / 2) (min a b) else 0

theorem md_mkS (g : ℕ → ℕ → ℝ) (m i : ℕ) : md (mkS g) m i = g m i := by
  unfold md mkS
  rw [cf_mkF, ite_eq_left (by rw [Nat.even_iff]; omega)]
  congr 1 <;> omega

theorem mkS_fin {g : ℕ → ℕ → ℝ} {M : ℕ} (h0 : ∀ m, M < m → ∀ i, g m i = 0) (hE : ∀ m, Ent (g m)) : FinE (mkS g) := by
  refine ⟨⟨M, fun a b h => ?_⟩, fun Z => ?_⟩
  · rw [mkS, cf_mkF]
    by_cases he : Even (a + b)
    · rw [ite_eq_left he]; rw [Nat.even_iff] at he; exact h0 _ (by omega) _
    · rw [ite_eq_right he]
  · let u1 : ℕ → ℕ × ℕ → ℝ := fun m q => if q.1 = q.2 + 2 * m then |g m q.2| * |Z| ^ (q.1 + q.2) else 0
    let u2 : ℕ → ℕ × ℕ → ℝ := fun m q => if q.2 = q.1 + 2 * m then |g m q.1| * |Z| ^ (q.1 + q.2) else 0
    have n1 : ∀ m q, 0 ≤ u1 m q := fun m q => by simp only [u1]; split <;> positivity
    have n2 : ∀ m q, 0 ≤ u2 m q := fun m q => by simp only [u2]; split <;> positivity
    have key : ∀ m, Summable fun i => |g m i| * |Z| ^ (i + 2 * m + i) := fun m => by
      refine ((hE m (|Z| ^ 2)).mul_right (|Z| ^ (2 * m))).congr fun i => ?_
      rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
    have s1 : ∀ m, Summable (u1 m) := fun m => by
      have hi : Function.Injective fun i : ℕ => (i + 2 * m, i) := fun i j h => (Prod.ext_iff.1 h).2
      refine (hi.summable_iff fun q hq => ?_).1 ((key m).congr fun i => ?_)
      · simp only [u1]; rw [ite_eq_right]; intro h; exact hq ⟨q.2, Prod.ext h.symm rfl⟩
      · simp [u1]
    have s2 : ∀ m, Summable (u2 m) := fun m => by
      have hi : Function.Injective fun i : ℕ => (i, i + 2 * m) := fun i j h => (Prod.ext_iff.1 h).1
      refine (hi.summable_iff fun q hq => ?_).1 ((key m).congr fun i => ?_)
      · simp only [u2]; rw [ite_eq_right]; intro h; exact hq ⟨q.1, Prod.ext rfl h.symm⟩
      · simp only [u2, Function.comp_apply, ite_true]; congr 2; ring
    refine Summable.of_norm_bounded (summable_sum (s := Finset.range (M + 1)) fun m _ => (s1 m).add (s2 m)) fun q => ?_
    obtain ⟨a, b⟩ := q
    have hs : ∀ m ∈ Finset.range (M + 1), u1 m (a, b) + u2 m (a, b) ≤ ∑ m ∈ Finset.range (M + 1), (u1 m (a, b) + u2 m (a, b)) :=
      fun m hm => Finset.single_le_sum (f := fun m => u1 m (a, b) + u2 m (a, b)) (fun m _ => add_nonneg (n1 m _) (n2 m _)) hm
    have hn : 0 ≤ ∑ m ∈ Finset.range (M + 1), (u1 m (a, b) + u2 m (a, b)) :=
      Finset.sum_nonneg fun m _ => add_nonneg (n1 m _) (n2 m _)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_pow]
    show |cf (mkS g) a b| * |Z| ^ (a + b) ≤ _
    by_cases he : Even (a + b)
    · by_cases hM : M < (a - b + (b - a)) / 2
      · rw [mkS, cf_mkF, ite_eq_left he, h0 _ hM]; simpa using hn
      · refine le_trans ?_ (hs ((a - b + (b - a)) / 2) (Finset.mem_range.2 (by omega)))
        rw [mkS, cf_mkF, ite_eq_left he]
        rw [Nat.even_iff] at he
        rcases le_total a b with h | h
        · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (n1 _ _))
          simp only [u2]; rw [ite_eq_left (by omega), min_eq_left h]
        · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (n2 _ _))
          simp only [u1]; rw [ite_eq_left (by omega), min_eq_right h]
    · rw [mkS, cf_mkF, ite_eq_right he]; simpa using hn

theorem mkS_sym {g : ℕ → ℕ → ℝ} (h : FinE (mkS g)) : Sym ⟨mkS g, h⟩ := by
  refine ⟨fun a b => ?_, fun a b h => ?_⟩
  · show cf (mkS g) a b = cf (mkS g) b a
    simp only [mkS, cf_mkF]
    rw [add_comm b a, min_comm b a, add_comm (b - a)]
  · show cf (mkS g) a b = 0
    simp only [mkS, cf_mkF]
    rw [ite_eq_right]; rwa [Nat.not_even_iff_odd]

/-! ## The operators -/

theorem dv_symm (G : FR) (a b : ℕ) : cf (dvR G) a b = cf (dvR G) b a := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (by omega)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  simp only [dvR, cf_mkF]
  congr 1
  set f : ℕ → ℝ := fun k => cf G k (2 * a + c + 1 - k) - cf G (2 * a + c + 1 - k) k with hf
  have e1 : ∑ i ∈ Finset.range (a + c + 1), (cf G (a + 1 + i) (a + c - i) - cf G (a + c - i) (a + 1 + i)) =
      ∑ i ∈ Finset.range (c + (a + 1)), f (a + 1 + i) := by
    rw [show a + c + 1 = c + (a + 1) by omega]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    simp only [hf]
    rw [show 2 * a + c + 1 - (a + 1 + i) = a + c - i by omega]
  have e2 : ∑ i ∈ Finset.range (a + 1), (cf G (a + c + 1 + i) (a - i) - cf G (a - i) (a + c + 1 + i)) =
      ∑ i ∈ Finset.range (a + 1), f (a + 1 + (c + i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    simp only [hf]
    rw [show 2 * a + c + 1 - (a + 1 + (c + i)) = a - i by omega, show a + 1 + (c + i) = a + c + 1 + i by omega]
  rw [e1, e2, Finset.sum_range_add]
  have e3 : ∑ i ∈ Finset.range c, f (a + 1 + i) = 0 := by
    have h1 := Finset.sum_range_reflect (fun i => f (a + 1 + i)) c
    have h2 : ∑ i ∈ Finset.range c, f (a + 1 + (c - 1 - i)) = -∑ i ∈ Finset.range c, f (a + 1 + i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      simp only [hf]
      rw [show 2 * a + c + 1 - (a + 1 + (c - 1 - i)) = a + 1 + i by omega, show 2 * a + c + 1 - (a + 1 + i) = a + 1 + (c - 1 - i) by omega]
      ring
    linarith
  rw [e3, zero_add]

theorem cf_Dz (F : Fld) (a b : ℕ) : cf (Dz F).1 a b = (a + 1) * cf F.1 (a + 1) b := by show cf (DzR F.1) a b = _; rw [DzR, cf_mkF]
theorem cf_Dn (F : Fld) (a b : ℕ) : cf (Dn F).1 a b = (b + 1) * cf F.1 a (b + 1) := by show cf (DnR F.1) a b = _; rw [DnR, cf_mkF]
theorem cf_V (F : Fld) (a b : ℕ) : cf (V F).1 a b = a * cf F.1 a b := by show cf (VR F.1) a b = _; rw [VR, cf_mkF]
theorem cf_Vb (F : Fld) (a b : ℕ) : cf (Vb F).1 a b = b * cf F.1 a b := by show cf (VbR F.1) a b = _; rw [VbR, cf_mkF]
theorem cf_La (n : ℕ) (F : Fld) (a b : ℕ) : cf (La n F).1 a b = 4 * (((a:ℝ) + 1) * (((b:ℝ) + 1) * cf F.1 (a + 1) (b + 1)))
    + 2 * ((n:ℝ) - 2) * cf (dvR ((Dz F).1 - (Dn F).1)) a b := by
  show cf ((4:ℝ) • (Dz (Dn F)).1 + (2 * ((n:ℝ) - 2)) • dvR ((Dz F).1 - (Dn F).1)) a b = _
  rw [cf_add, cf_smul, cf_smul, cf_Dz, cf_Dn]

theorem La_sym (n : ℕ) {F : Fld} (h : Sym F) : Sym (La n F) := by
  refine ⟨fun a b => ?_, fun a b hab => ?_⟩
  · rw [cf_La, cf_La, dv_symm _ a b, h.1 (a + 1)]; ring
  · rw [cf_La, h.2 _ _ (by rw [Nat.odd_iff] at hab ⊢; omega), dvR, cf_mkF, Finset.sum_eq_zero]
    · ring
    · intro i hi
      have := Finset.mem_range.1 hi
      rw [Nat.odd_iff] at hab
      rw [cf_sub, cf_sub, cf_Dz, cf_Dn, cf_Dz, cf_Dn, h.2 _ _ (by rw [Nat.odd_iff]; omega), h.2 _ _ (by rw [Nat.odd_iff]; omega),
        h.2 _ _ (by rw [Nat.odd_iff]; omega), h.2 _ _ (by rw [Nat.odd_iff]; omega)]
      ring

theorem La_md (n : ℕ) {F : Fld} (h : Sym F) (m i : ℕ) : md (La n F).1 m i = 4 * ((i:ℝ) + 1) * (i + 2 * m + n / 2) * md F.1 m (i + 1)
    - 4 * ((n:ℝ) - 2) * ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * md F.1 (m + 1 + j) (i - j) := by
  set w : ℕ → ℝ := fun j => ((i:ℝ) + 1 - j) * cf F.1 (i + 2 * m + 1 + j) (i + 1 - j) with hw
  have h1 : cf (dvR ((Dz F).1 - (Dn F).1)) (i + 2 * m) i = ∑ j ∈ Finset.range (i + 1), (w j - (((i:ℝ) + 2 * m + 2 + j) *
      cf F.1 (i + 2 * m + 2 + j) (i - j))) := by
    rw [dvR, cf_mkF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ i := by have := Finset.mem_range.1 hj; omega
    simp only [hw]
    rw [cf_sub, cf_sub, cf_Dz, cf_Dn, cf_Dz, cf_Dn, h.1 (i - j) (i + 2 * m + 1 + j + 1), h.1 (i - j + 1), show i + 1 - j = i - j + 1 by omega,
      show i + 2 * m + 1 + j + 1 = i + 2 * m + 2 + j by omega, Nat.cast_sub hj']
    push_cast; ring
  have h2 : ∑ j ∈ Finset.range (i + 1), w j = ∑ j ∈ Finset.range (i + 1), w (j + 1) + w 0 := by
    have h3 := Finset.sum_range_succ w (i + 1)
    have h4 := Finset.sum_range_succ' w (i + 1)
    have h5 : w (i + 1) = 0 := by simp only [hw]; push_cast; ring
    linarith
  have h6 : ∑ j ∈ Finset.range (i + 1), w (j + 1) - ∑ j ∈ Finset.range (i + 1), (((i:ℝ) + 2 * m + 2 + j) * cf F.1 (i + 2 * m + 2 + j) (i - j))
      = -2 * ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * md F.1 (m + 1 + j) (i - j) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ i := by have := Finset.mem_range.1 hj; omega
    simp only [hw, md]
    rw [show i + 1 - (j + 1) = i - j by omega, show i + 2 * m + 1 + (j + 1) = i + 2 * m + 2 + j by omega,
      show i - j + 2 * (m + 1 + j) = i + 2 * m + 2 + j by omega]
    push_cast; ring
  have h7 : w 0 = ((i:ℝ) + 1) * md F.1 m (i + 1) := by
    simp only [hw, md]; rw [show i + 1 + 2 * m = i + 2 * m + 1 + 0 by omega]; simp
  have h8 : cf F.1 (i + 2 * m + 1) (i + 1) = md F.1 m (i + 1) := by unfold md; rw [show i + 1 + 2 * m = i + 2 * m + 1 by omega]
  have h9 : cf (dvR ((Dz F).1 - (Dn F).1)) (i + 2 * m) i = ((i:ℝ) + 1) * md F.1 m (i + 1)
      - 2 * ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * md F.1 (m + 1 + j) (i - j) := by
    rw [h1, Finset.sum_sub_distrib]; linarith
  show cf (La n F).1 (i + 2 * m) i = _
  rw [cf_La, h9, h8]; push_cast; ring

theorem cf_ra (F : Fld) (a b : ℕ) : cf (ra F).1 a b = ((a:ℝ) + b) * cf F.1 a b := by
  show cf ((V F).1 + (Vb F).1) a b = _
  rw [cf_add, cf_V, cf_Vb]; ring
theorem ra_sym {F : Fld} (h : Sym F) : Sym (ra F) :=
  ⟨fun a b => by rw [cf_ra, cf_ra, h.1 a b]; ring, fun a b hab => by rw [cf_ra, h.2 _ _ hab, mul_zero]⟩

/-! ## Restriction to `S` -/

theorem rS_nat (F : FR) (n : ℕ) : rS F n = ∑' a, cf F a (a + n) := by
  unfold rS; simp
theorem rS_neg (F : FR) (n : ℕ) : rS F (-(n:ℤ)) = ∑' a, cf F (a + n) a := by
  unfold rS
  cases n with
  | zero => simp
  | succ n =>
    have h : ¬ (0:ℤ) ≤ -((n + 1 : ℕ):ℤ) := by push_cast; omega
    simp only [h, ite_false, neg_neg, Int.toNat_natCast]

theorem sm_all (F : Fld) : Summable fun q : ℕ × ℕ => |cf F.1 q.1 q.2| := by
  have h0 : FinE F.1 := F.2
  have h1 := h0.2 1
  simpa using h1
theorem sm_nat (F : Fld) (n : ℕ) : Summable fun a => cf F.1 a (a + n) := by
  have hi : Function.Injective fun i : ℕ => (i, i + n) := fun i j h => (Prod.ext_iff.1 h).1
  have h1 := (sm_all F).comp_injective hi
  exact Summable.of_abs h1
theorem sm_neg (F : Fld) (n : ℕ) : Summable fun a => cf F.1 (a + n) a := by
  have hi : Function.Injective fun i : ℕ => (i + n, i) := fun i j h => (Prod.ext_iff.1 h).2
  have h1 := (sm_all F).comp_injective hi
  exact Summable.of_abs h1

def rL (d : ℤ) : Fld →ₗ[ℝ] ℝ where
  toFun F := rS F.1 d
  map_add' F G := by
    obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
    · rw [rS_nat, rS_nat, rS_nat, ← (sm_nat F n).tsum_add (sm_nat G n)]
      exact tsum_congr fun a => cf_add _ _ _ _
    · rw [rS_neg, rS_neg, rS_neg, ← (sm_neg F n).tsum_add (sm_neg G n)]
      exact tsum_congr fun a => cf_add _ _ _ _
  map_smul' c F := by
    obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
    · rw [rS_nat, rS_nat, RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun a => cf_smul _ _ _ _
    · rw [rS_neg, rS_neg, RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun a => cf_smul _ _ _ _

theorem rL_def (d : ℤ) (F : Fld) : rL d F = rS F.1 d := rfl

theorem cf_et_mul' (F : Fld) (a b : ℕ) : cf (et * F).1 a b = if b = 0 then 0 else cf F.1 a (b - 1) := cf_et_mul _ _ _
theorem cf_ze_mul' (F : Fld) (a b : ℕ) : cf (ze * F).1 a b = if a = 0 then 0 else cf F.1 (a - 1) b := cf_ze_mul _ _ _

theorem rL_et (d : ℤ) (F : Fld) : rL d (et * F) = rL (d - 1) F := by
  rw [rL_def, rL_def]
  rcases lt_or_ge 0 d with h | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = (n + 1 : ℕ) := ⟨(d - 1).toNat, by omega⟩
    rw [show ((n + 1 : ℕ):ℤ) - 1 = n by push_cast; ring, rS_nat, rS_nat]
    exact tsum_congr fun a => by rw [cf_et_mul', ite_eq_right (by omega)]; rfl
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = -(n:ℤ) := ⟨(-d).toNat, by omega⟩
    rw [show -(n:ℤ) - 1 = -((n + 1 : ℕ):ℤ) by push_cast; ring, rS_neg, rS_neg, (sm_neg (et * F) n).tsum_eq_zero_add]
    rw [cf_et_mul', ite_eq_left rfl, zero_add]
    exact tsum_congr fun a => by
      rw [cf_et_mul', ite_eq_right (by omega), Nat.add_sub_cancel, show a + 1 + n = a + (n + 1) by omega]
theorem rL_ze (d : ℤ) (F : Fld) : rL d (ze * F) = rL (d + 1) F := by
  rw [rL_def, rL_def]
  rcases lt_or_ge d 0 with h | h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = -((n + 1 : ℕ):ℤ) := ⟨(-d - 1).toNat, by omega⟩
    rw [show -((n + 1 : ℕ):ℤ) + 1 = -(n:ℤ) by push_cast; ring, rS_neg, rS_neg]
    exact tsum_congr fun a => by rw [cf_ze_mul', ite_eq_right (by omega)]; rfl
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = (n:ℤ) := ⟨d.toNat, by omega⟩
    rw [show (n:ℤ) + 1 = ((n + 1 : ℕ):ℤ) by push_cast; ring, rS_nat, rS_nat, (sm_nat (ze * F) n).tsum_eq_zero_add]
    rw [cf_ze_mul', ite_eq_left rfl, zero_add]
    exact tsum_congr fun a => by
      rw [cf_ze_mul', ite_eq_right (by omega), Nat.add_sub_cancel, show a + 1 + n = a + (n + 1) by omega]
theorem rL_alg (d : ℤ) (c : ℝ) : rL d (algebraMap ℝ Fld c) = if d = 0 then c else 0 := by
  have h : ∀ a b, cf (algebraMap ℝ Fld c).1 a b = if a = 0 ∧ b = 0 then c else 0 := cf_alg c
  rw [rL_def]
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [rS_nat, tsum_eq_single 0 fun a ha => by rw [h, ite_eq_right (by omega)], h]
    simp
  · rw [rS_neg, tsum_eq_single 0 fun a ha => by rw [h, ite_eq_right (by omega)], h]
    simp

theorem rL_md' {F : Fld} (m : ℕ) : rL (-(2 * m : ℤ)) F = ∑' i, md F.1 m i := by
  rw [rL_def, show -(2 * (m:ℤ)) = -((2 * m : ℕ):ℤ) by push_cast; ring, rS_neg]; rfl
theorem rL_md {F : Fld} (h : Sym F) (m : ℕ) : rL (2 * m : ℤ) F = ∑' i, md F.1 m i := by
  rw [rL_def, show 2 * (m:ℤ) = ((2 * m : ℕ):ℤ) by push_cast; ring, rS_nat]
  exact tsum_congr fun a => md_swap h m a
theorem rL_V {F : Fld} (h : Sym F) (m : ℕ) : rL (2 * m : ℤ) (V F) = ∑' i : ℕ, (i:ℝ) * md F.1 m i := by
  rw [rL_def, show 2 * (m:ℤ) = ((2 * m : ℕ):ℤ) by push_cast; ring, rS_nat]
  exact tsum_congr fun a => by rw [cf_V, md_swap h m a]
theorem rL_V' (F : Fld) (m : ℕ) : rL (-(2 * m : ℤ)) (V F) = ∑' i : ℕ, (i:ℝ) * md F.1 m i + 2 * m * ∑' i, md F.1 m i := by
  rw [rL_def, show -(2 * (m:ℤ)) = -((2 * m : ℕ):ℤ) by push_cast; ring, rS_neg, ← tsum_mul_left,
    ← (ent_md F.2 m).mul_id.sm.tsum_add ((ent_md F.2 m).sm.mul_left _)]
  exact tsum_congr fun a => by rw [cf_V]; unfold md; push_cast; ring
theorem rL_odd {F : Fld} (h : Sym F) {d : ℤ} (hd : Odd d) : rL d F = 0 ∧ rL d (V F) = 0 := by
  rw [rL_def, rL_def]
  rw [Int.odd_iff] at hd
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [rS_nat, rS_nat]
    have h1 : ∀ a, cf F.1 a (a + n) = 0 := fun a => h.2 _ _ (by rw [Nat.odd_iff]; omega)
    simp only [cf_V, h1]; simp
  · rw [rS_neg, rS_neg]
    have h1 : ∀ a, cf F.1 (a + n) a = 0 := fun a => h.2 _ _ (by rw [Nat.odd_iff]; omega)
    simp only [cf_V, h1]; simp
theorem rL_bd (F : Fld) : ∃ M : ℕ, ∀ d : ℤ, 2 * (M:ℤ) < |d| → rL d F = 0 := by
  obtain ⟨M, hM⟩ := F.2.1
  refine ⟨M, fun d hd => ?_⟩
  rw [rL_def]
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [rS_nat, tsum_congr fun a => hM a (a + n) (by simp at hd; omega), tsum_zero]
  · rw [rS_neg, tsum_congr fun a => hM (a + n) a (by simp at hd; omega), tsum_zero]

end

end ModeAlg

end ExA

end KerrPerfectFluid
