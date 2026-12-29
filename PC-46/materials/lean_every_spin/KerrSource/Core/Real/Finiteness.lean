import KerrSource.Core.Real.Coefficients
import KerrSource.Core.Estimate.Identities

/-! # Calculus of the norm `Nq` and of the values `ce` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

/-! ## Finiteness -/

theorem Nq_mono {q Z ν q' Z' ν' : ℝ} (h0 : 0 ≤ q') (h1 : q' ≤ q) (h2 : 0 ≤ Z') (h3 : Z' ≤ Z) (h4 : 0 ≤ ν') (h5 : ν' ≤ ν) (F : Mu Fld) :
    Nq q' Z' ν' F ≤ Nq q Z ν F :=
  ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (by
    have := h4.trans h5
    have := h0.trans h1
    gcongr)

theorem cF_eq (c : ℝ) : cF c = algebraMap ℝ (Mu Fld) c := by rw [PowerSeries.algebraMap_apply]; rfl
theorem am_coe (c : ℝ) : ((algebraMap ℝ Fld c : Fld) : FR) = PowerSeries.C (PowerSeries.C c) := by
  rw [Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]; rfl

section mem

variable {q Z ν : ℝ} (h : Ra q Z ν)

theorem mem_iff {F : Mu Fld} : F ∈ SA h ↔ Nq q Z ν F < ⊤ := Iff.rfl
theorem mem_cF (c : ℝ) : cF c ∈ SA h := cF_eq c ▸ (SA h).algebraMap_mem c
theorem mem_mu : (mu : Mu Fld) ∈ SA h := by
  rw [mem_iff, (Nq_alg h).2.2.2]; exact ENNReal.ofReal_lt_top
theorem mem_K0 (G : Fld) : K0 G ∈ SA h := by
  rw [mem_iff, Nq, ENNReal.tsum_prod', tsum_eq_single 0]
  · set M := max (max q Z) 1 with hM
    have hs := G.2.2 M
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal
      (q := |cf G.1 x.1 x.2| * M ^ (x.1 + x.2)) ?_) ?_
    · have h1 : q ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have h2 : Z ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have h3 : 1 ≤ M := le_max_right _ _
      have h4 := h.q1
      have h5 := h.Z0
      have e : (PowerSeries.coeff 0 (K0 G)) = G := by simp [K0]
      dsimp only
      rw [e, pow_zero, one_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc q ^ min x.1 x.2 * Z ^ ((x.1 - x.2) + (x.2 - x.1)) ≤ M ^ min x.1 x.2 * M ^ ((x.1 - x.2) + (x.2 - x.1)) := by gcongr
        _ = M ^ (min x.1 x.2 + ((x.1 - x.2) + (x.2 - x.1))) := (pow_add _ _ _).symm
        _ ≤ M ^ (x.1 + x.2) := pow_le_pow_right₀ h3 (by omega)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) hs]
      exact ENNReal.ofReal_lt_top
  · intro k hk
    have e : (PowerSeries.coeff k (K0 G)) = 0 := by simp [K0, PowerSeries.coeff_C, hk]
    simp [e, cf]
theorem mem_eps : (eps : Mu Fld) ∈ SA h :=
  mul_mem (pow_mem (mem_mu h) 2) (sub_mem (mem_cF h _) (mul_mem (mem_cF h _) (pow_mem (mem_mu h) 2)))
theorem mem_csM : (csM : Mu Fld) ∈ SA h := sub_mem (one_mem _) (pow_mem (mem_mu h) 2)
theorem mem_op {q' Z' : ℝ} (h' : Ra q' Z' ν) (h1 : q' < q) (h2 : Z' < Z) {F : Mu Fld} (hF : F ∈ SA h) (D : Fld →ₗ[ℝ] Fld)
    (hD : D = V ∨ D = Vb ∨ D = Dz ∨ D = Dn ∨ D = dv ∨ D = dY ∨ D = ra ∨ (∃ n : ℕ, n ≤ 5 ∧ D = La n)) : mc D F ∈ SA h' := by
  obtain ⟨C, hC⟩ := Nq_ops h'.q1 h1 h'.Z0 h2 h'.qZ
  exact (hC ν h'.ν0.le F D hD).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hF)
theorem mem_mono {q' Z' ν' : ℝ} (h' : Ra q' Z' ν') (h1 : q' ≤ q) (h2 : Z' ≤ Z) (h3 : ν' ≤ ν) {F : Mu Fld} (hF : F ∈ SA h) : F ∈ SA h' :=
  (Nq_mono (zero_le_one.trans h'.q1) h1 h'.Z0.le h2 h'.ν0.le h3 F).trans_lt hF
theorem mem_cM {x : Mu ℝ} (hx : ∑' k : ℕ, ENNReal.ofReal (ν ^ k * |PowerSeries.coeff k x|) < ⊤) : cM x ∈ SA h := by
  rw [mem_iff, Nq, ENNReal.tsum_prod']
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) hx
  have e : ∀ a b, cf (PowerSeries.coeff k (cM x)).1 a b = if a = 0 ∧ b = 0 then PowerSeries.coeff k x else 0 := fun a b => by
    have : (PowerSeries.coeff k (cM x)).1 = PowerSeries.C (PowerSeries.C (PowerSeries.coeff k x)) := by
      rw [cM, coeff_mc, am_coe]
    rw [this, cf]
    by_cases hb : b = 0 <;> by_cases ha : a = 0 <;> simp [PowerSeries.coeff_C, ha, hb]
  rw [tsum_eq_single (0, 0)]
  · dsimp only; rw [e]; simp
  · rintro ⟨a, b⟩ hab
    have : ¬ (a = 0 ∧ b = 0) := fun h => hab (by rw [h.1, h.2])
    simp [e, this]

end mem

/-! ## Coefficients of products; exchange of `ζ` and `η`; parity -/

theorem cf_mul (F G : FR) (a b : ℕ) : cf (F * G) a b = ∑ y ∈ Finset.HasAntidiagonal.antidiagonal b,
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal a, cf F x.1 y.1 * cf G x.2 y.2 := by
  simp only [cf, PowerSeries.coeff_mul, map_sum]
theorem zeR_eq : zeR = PowerSeries.C PowerSeries.X := by
  refine FR.ext fun a b => ?_
  rw [zeR, cf_mkF, cf, PowerSeries.coeff_C]
  by_cases hb : b = 0 <;> simp [hb, PowerSeries.coeff_X]
theorem etR_eq : etR = PowerSeries.X := by
  refine FR.ext fun a b => ?_
  rw [etR, cf_mkF, cf, PowerSeries.coeff_X]
  by_cases hb : b = 1 <;> simp [hb, PowerSeries.coeff_one]
theorem cf_ze_succ (H : FR) (a b : ℕ) : cf (zeR * H) (a + 1) b = cf H a b := by
  rw [cf, zeR_eq, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]; rfl
theorem cf_ze_zero (H : FR) (b : ℕ) : cf (zeR * H) 0 b = 0 := by
  rw [cf, zeR_eq, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
theorem cf_et_succ (H : FR) (a b : ℕ) : cf (etR * H) a (b + 1) = cf H a b := by
  rw [cf, etR_eq, PowerSeries.coeff_succ_X_mul]; rfl
theorem cf_et_zero (H : FR) (a : ℕ) : cf (etR * H) a 0 = 0 := by
  rw [cf, etR_eq, PowerSeries.coeff_zero_X_mul, map_zero]

/-- `G` is `F` with `ζ`, `η` exchanged. -/
def Sw (F G : Mu Fld) : Prop := ∀ k a b, cf (PowerSeries.coeff k F).1 a b = cf (PowerSeries.coeff k G).1 b a
def SwF (F G : Fld) : Prop := ∀ a b, cf F.1 a b = cf G.1 b a

theorem SwF.mul {F G F' G' : Fld} (h : SwF F G) (h' : SwF F' G') : SwF (F * F') (G * G') := fun a b => by
  show cf (F.1 * F'.1) a b = cf (G.1 * G'.1) b a
  rw [cf_mul, cf_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [h, h']
theorem SwF.add {F G F' G' : Fld} (h : SwF F G) (h' : SwF F' G') : SwF (F + F') (G + G') := fun a b => by
  show cf (F.1 + F'.1) a b = cf (G.1 + G'.1) b a
  rw [cf_add, cf_add, h, h']
theorem SwF.smul {F G : Fld} (h : SwF F G) (c : ℝ) : SwF (c • F) (c • G) := fun a b => by
  show cf (c • F.1) a b = cf (c • G.1) b a
  rw [cf_smul, cf_smul, h]
theorem SwF.zero : SwF 0 0 := fun a b => by simp [cf]
theorem SwF.const (c : ℝ) : SwF (algebraMap ℝ Fld c) (algebraMap ℝ Fld c) := fun a b => by
  rw [am_coe, cf, cf, PowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, PowerSeries.coeff_C]
theorem SwF.sum {ι : Type*} (s : Finset ι) {f g : ι → Fld} (h : ∀ i ∈ s, SwF (f i) (g i)) : SwF (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SwF.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem SwF.ze : SwF ze et := fun a b => by
  show cf zeR a b = cf etR b a
  rw [zeR, etR, cf_mkF, cf_mkF]; simp [and_comm]
theorem SwF.symm {F G : Fld} (h : SwF F G) : SwF G F := fun a b => (h b a).symm
theorem SwF.pow {F G : Fld} (h : SwF F G) (n : ℕ) : SwF (F ^ n) (G ^ n) := by
  induction n with
  | zero => simpa using SwF.const 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem SwF.aeval {F G : Fld} (h : SwF F G) (P : ℝ[X]) : SwF (Polynomial.aeval F P) (Polynomial.aeval G P) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
  exact SwF.sum _ fun i _ => (h.pow i).smul _

namespace Sw

variable {F G F' G' : Mu Fld}

theorem mul (h : Sw F G) (h' : Sw F' G') : Sw (F * F') (G * G') := fun k => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact SwF.sum _ fun x _ => SwF.mul (h x.1) (h' x.2)
theorem add (h : Sw F G) (h' : Sw F' G') : Sw (F + F') (G + G') := fun k => by
  rw [map_add, map_add]; exact SwF.add (h k) (h' k)
theorem K {A B : Fld} (h : SwF A B) : Sw (K0 A) (K0 B) := fun k => by
  rw [K0, K0, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split
  · exact h
  · exact SwF.zero
theorem const (c : ℝ) : Sw (cF c) (cF c) := K (SwF.const c)
theorem smul (h : Sw F G) (c : ℝ) : Sw (c • F) (c • G) := fun k => by
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_smul]; exact SwF.smul (h k) c
theorem neg (h : Sw F G) : Sw (-F) (-G) := by simpa using h.smul (-1)
theorem sub (h : Sw F G) (h' : Sw F' G') : Sw (F - F') (G - G') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg
theorem symm (h : Sw F G) : Sw G F := fun k a b => (h k b a).symm
theorem pow (h : Sw F G) (n : ℕ) : Sw (F ^ n) (G ^ n) := by
  induction n with
  | zero =>
    have h1 := const 1
    rw [cF_eq, map_one] at h1
    simpa only [pow_zero] using h1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem DzDn (h : Sw F G) : Sw (mc Dz F) (mc Dn G) := fun k a b => by
  rw [coeff_mc, coeff_mc]
  show cf (DzR _) a b = cf (DnR _) b a
  rw [DzR, DnR, cf_mkF, cf_mkF, h k]
theorem VVb (h : Sw F G) : Sw (mc V F) (mc Vb G) := fun k a b => by
  rw [coeff_mc, coeff_mc]
  show cf (VR _) a b = cf (VbR _) b a
  rw [VR, VbR, cf_mkF, cf_mkF, h k]
theorem rh : Sw (K0 rhF) (K0 rhF) := K (by
  have := SwF.ze.mul SwF.ze.symm
  rwa [mul_comm et ze] at this)

end Sw

/-- `dv` gives symmetric fields. -/
theorem anti_sum (A : ℕ → ℕ → ℝ) (hA : ∀ i j, A i j = -A j i) (a b : ℕ) :
    ∑ i ∈ Finset.range (b + 1), A (a + 1 + i) (b - i) = -∑ i ∈ Finset.range (a + 1), A (a - i) (b + 1 + i) := by
  have h0 : ∑ j ∈ Finset.range (a + 1 + (b + 1)), A j (a + b + 1 - j) = 0 := by
    have h1 : ∑ j ∈ Finset.range (a + 1 + (b + 1)), A j (a + b + 1 - j) = -∑ j ∈ Finset.range (a + 1 + (b + 1)), A j (a + b + 1 - j) := by
      conv_lhs => rw [← Finset.sum_range_reflect]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hA]
      congr 2 <;> omega
    linarith
  rw [Finset.sum_range_add, ← Finset.sum_range_reflect (fun j => A j (a + b + 1 - j)) (a + 1)] at h0
  have e1 : ∑ j ∈ Finset.range (a + 1), A (a + 1 - 1 - j) (a + b + 1 - (a + 1 - 1 - j)) = ∑ i ∈ Finset.range (a + 1), A (a - i) (b + 1 + i) :=
    Finset.sum_congr rfl fun j hj => by
      rw [Finset.mem_range] at hj
      congr 1 <;> omega
  have e2 : ∑ x ∈ Finset.range (b + 1), A (a + 1 + x) (a + b + 1 - (a + 1 + x)) = ∑ i ∈ Finset.range (b + 1), A (a + 1 + i) (b - i) :=
    Finset.sum_congr rfl fun j hj => by
      rw [Finset.mem_range] at hj
      congr 1; omega
  rw [e1, e2] at h0
  linarith
theorem Sw.dv_ (F : Mu Fld) : Sw (mc dv F) (mc dv F) := fun k a b => by
  rw [coeff_mc]
  show cf (dvR _) a b = cf (dvR _) b a
  rw [dvR, cf_mkF, cf_mkF]
  set G := (PowerSeries.coeff k F).1
  congr 1
  have h1 := anti_sum (fun i j => cf G i j - cf G j i) (fun i j => by ring) a b
  rw [h1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- `(η - ζ) ∂_y F = D_ζ F - D_η F` for symmetric fields. -/
theorem dv_div {G : FR} (hG : ∀ a b, cf G a b = -cf G b a) (a b : ℕ) : cf (etR * dvR G) a b - cf (zeR * dvR G) a b = cf G a b := by
  have h1 : ∀ a b, cf (dvR G) a b = -∑ i ∈ Finset.range (b + 1), cf G (a + 1 + i) (b - i) := fun a b => by
    rw [dvR, cf_mkF, neg_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hG (b - i)]; ring
  have h2 : ∀ a b, cf (dvR G) a b = ∑ i ∈ Finset.range (a + 1), cf G (a - i) (b + 1 + i) := fun a b => by
    rw [h1, anti_sum _ hG, neg_neg]
  rcases a with _ | a
  · rw [cf_ze_zero, sub_zero]
    rcases b with _ | b
    · rw [cf_et_zero]; linarith [hG 0 0]
    · rw [cf_et_succ, h2]; simp
  · rw [cf_ze_succ]
    rcases b with _ | b
    · rw [cf_et_zero, h1]; simp
    · rw [cf_et_succ, h1, h1, Finset.sum_range_succ' _ (b + 1)]
      have : ∑ k ∈ Finset.range (b + 1), cf G (a + 1 + (k + 1)) (b + 1 - (k + 1)) = ∑ i ∈ Finset.range (b + 1), cf G (a + 1 + 1 + i) (b - i) :=
        Finset.sum_congr rfl fun j _ => by congr 1 <;> omega
      rw [this]; simp
theorem dY_id {F : Mu Fld} (h : Sw F F) : mc Dz F - mc Dn F = (K0 et - K0 ze) * mc dY F := by
  ext k : 1
  refine Subtype.ext (FR.ext fun a b => ?_)
  rw [sub_mul, map_sub, map_sub, K0, K0, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, coeff_mc, coeff_mc, coeff_mc]
  set A := PowerSeries.coeff k F
  have e : ((dY A : Fld) : FR) = dvR ((Dz A - Dn A : Fld) : FR) := rfl
  have hG : ∀ a b, cf ((Dz A - Dn A : Fld) : FR) a b = -cf ((Dz A - Dn A : Fld) : FR) b a := fun a b => by
    have s1 : ∀ a b, cf ((Dz A - Dn A : Fld) : FR) a b = cf (DzR A) a b - cf (DnR A) a b := fun a b => by
      show cf (DzR A - DnR A) a b = _
      simp [cf]
    have h1 := h.DzDn k a b
    have h2 := h.DzDn k b a
    rw [coeff_mc, coeff_mc] at h1 h2
    rw [s1, s1]
    have h1' : cf (DzR A) a b = cf (DnR A) b a := h1
    have h2' : cf (DzR A) b a = cf (DnR A) a b := h2
    rw [h1', h2']; ring
  have h3 := dv_div hG a b
  have s2 : ∀ X Y : Fld, cf ((X - Y : Fld) : FR) a b = cf X.1 a b - cf Y.1 a b := fun X Y => by
    show cf (X.1 - Y.1) a b = _
    simp [cf]
  rw [s2 (et * dY A)]
  exact h3.symm

/-- Even fields. -/
def EvF (F : Mu Fld) : Prop := ∀ k a b, Odd (a + b) → cf (PowerSeries.coeff k F).1 a b = 0
theorem cf_sum {ι : Type*} (s : Finset ι) (f : ι → Fld) (a b : ℕ) : cf (∑ i ∈ s, f i : Fld).1 a b = ∑ i ∈ s, cf (f i).1 a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cf]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    exact cf_add _ _ _ _
theorem EvF.mul {F G : Mu Fld} (h : EvF F) (h' : EvF G) : EvF (F * G) := fun k a b hab => by
  rw [PowerSeries.coeff_mul, cf_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  show cf (_ * _) a b = 0
  rw [cf_mul]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hu hv
  rcases Nat.even_or_odd (v.1 + u.1) with h1 | h1
  · have h2 : Odd (v.2 + u.2) := by
      rw [← hu, ← hv, show v.1 + v.2 + (u.1 + u.2) = (v.1 + u.1) + (v.2 + u.2) by ring] at hab
      rcases Nat.even_or_odd (v.2 + u.2) with h3 | h3
      · exact absurd hab (Nat.not_odd_iff_even.2 (h1.add h3))
      · exact h3
    rw [h' _ _ _ h2, mul_zero]
  · rw [h _ _ _ h1, zero_mul]
theorem EvF.add {F G : Mu Fld} (h : EvF F) (h' : EvF G) : EvF (F + G) := fun k a b hab => by
  rw [map_add]
  show cf (_ + _) a b = 0
  rw [cf_add, h k a b hab, h' k a b hab, add_zero]
theorem EvF.K {G : Fld} (h : ∀ a b, Odd (a + b) → cf G.1 a b = 0) : EvF (K0 G) := fun k a b hab => by
  rw [K0, PowerSeries.coeff_C]
  split
  · exact h a b hab
  · simp [cf]
theorem EvF.const (c : ℝ) : EvF (cF c) := EvF.K fun a b hab => by
  rw [am_coe, cf, PowerSeries.coeff_C]
  by_cases hb : b = 0
  · by_cases ha : a = 0
    · simp [ha, hb] at hab
    · simp [hb, PowerSeries.coeff_C, ha]
  · simp [hb]
theorem EvF.rh : EvF (K0 rhF) := EvF.K fun a b hab => by
  show cf (zeR * etR) a b = 0
  rcases a with _ | a
  · exact cf_ze_zero _ _
  · rw [cf_ze_succ, etR, cf_mkF, if_neg]
    rintro ⟨rfl, rfl⟩
    exact absurd hab (by decide)
theorem sym_of {F : Mu Fld} (h : Sw F F) (h' : EvF F) (k : ℕ) : Sym (PowerSeries.coeff k F) := ⟨h k, h' k⟩

end

end RV

end ExA

end KerrPerfectFluid
