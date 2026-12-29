import KerrSource.Core.Formal.FirstCoefficients

/-! # The formal solution: series that agree below some order -/

open Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace Formal1

section cong

variable {A A' : Type} [CommRing A] [Algebra ℝ A] [CommRing A'] [Algebra ℝ A']

/-- Equal below order `k`. -/
def Cg {A : Type} [Semiring A] (k : ℕ) (a b : Mu A) : Prop := ∀ j < k, PowerSeries.coeff j a = PowerSeries.coeff j b
/-- Equal below order `k`; at order `k` the difference is `δ`. -/
def Inc {A : Type} [Semiring A] (k : ℕ) (a b : Mu A) (δ : A) : Prop := Cg k a b ∧ PowerSeries.coeff k b = PowerSeries.coeff k a + δ

theorem Cg.refl (k : ℕ) (a : Mu A) : Cg k a a := fun _ _ => rfl

theorem Cg.add {k : ℕ} {a b a' b' : Mu A} (h : Cg k a b) (h' : Cg k a' b') : Cg k (a + a') (b + b') := fun j hj => by
  rw [map_add, map_add, h j hj, h' j hj]
theorem Cg.sub {k : ℕ} {a b a' b' : Mu A} (h : Cg k a b) (h' : Cg k a' b') : Cg k (a - a') (b - b') := fun j hj => by
  rw [map_sub, map_sub, h j hj, h' j hj]
theorem Cg.mul {k : ℕ} {a b a' b' : Mu A} (h : Cg k a b) (h' : Cg k a' b') : Cg k (a * a') (b * b') := fun j hj => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [h p.1 (by omega), h' p.2 (by omega)]
theorem Cg.pow {k : ℕ} {a b : Mu A} (h : Cg k a b) (n : ℕ) : Cg k (a ^ n) (b ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Cg.refl k 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem Cg.mc {A B : Type} [Semiring A] [Semiring B] {k : ℕ} {a b : Mu A} (φ : A → B) (h : Cg k a b) :
    Cg k (ExA.mc φ a) (ExA.mc φ b) := fun j hj => by
  rw [coeff_mc, coeff_mc, h j hj]
theorem Cg.aeval {k : ℕ} {a b : Mu A} (h : Cg k a b) (p : ℝ[X]) : Cg k (aeval a p) (aeval b p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | monomial n c => rw [aeval_monomial, aeval_monomial]; exact (Cg.refl k _).mul (h.pow n)
theorem Cg.cpl {k : ℕ} {E E' : Mu ℝ[X]} {a b : Mu A} (hE : Cg k E E') (h : Cg k a b) :
    Cg k (cpl E a) (cpl E' b) := fun j hj => by
  simp only [ExA.cpl, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [hE i (by omega)]
  exact h.aeval _ _ (by omega)

theorem coeff_mul_low {k : ℕ} (a : Mu A) {c : Mu A} (h : ∀ j < k, PowerSeries.coeff j c = 0) :
    PowerSeries.coeff k (a * c) = PowerSeries.coeff 0 a * PowerSeries.coeff k c := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, k)]
  · intro p hp hne
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have : p.2 < k := by
      rcases p with ⟨i, j⟩
      simp only [ne_eq, Prod.mk.injEq, not_and] at hne h1 ⊢
      by_contra h2
      exact hne (by omega) (by omega)
    rw [h _ this, mul_zero]
  · intro hn; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add k)) hn

theorem Inc.congr {k : ℕ} {a b : Mu A} {δ δ' : A} (h : Inc k a b δ) (e : δ = δ') : Inc k a b δ' := e ▸ h
theorem Inc.refl (k : ℕ) (a : Mu A) : Inc k a a 0 := ⟨Cg.refl k a, (add_zero _).symm⟩
theorem Inc.add {k : ℕ} {a b a' b' : Mu A} {δ δ' : A} (h : Inc k a b δ) (h' : Inc k a' b' δ') : Inc k (a + a') (b + b') (δ + δ') :=
  ⟨h.1.add h'.1, by rw [map_add, map_add, h.2, h'.2]; ring⟩
theorem Inc.sub {k : ℕ} {a b a' b' : Mu A} {δ δ' : A} (h : Inc k a b δ) (h' : Inc k a' b' δ') : Inc k (a - a') (b - b') (δ - δ') :=
  ⟨h.1.sub h'.1, by rw [map_sub, map_sub, h.2, h'.2]; ring⟩
theorem Inc.mul {k : ℕ} (hk : 1 ≤ k) {a b a' b' : Mu A} {δ δ' : A} (h : Inc k a b δ) (h' : Inc k a' b' δ') :
    Inc k (a * a') (b * b') (PowerSeries.coeff 0 a * δ' + δ * PowerSeries.coeff 0 a') := by
  refine ⟨h.1.mul h'.1, ?_⟩
  have e : b * b' = a * a' + (b * (b' - a') + a' * (b - a)) := by ring
  rw [e, map_add, map_add, coeff_mul_low b (c := b' - a') (fun j hj => by rw [map_sub, h'.1 j hj, sub_self]),
    coeff_mul_low a' (c := b - a) (fun j hj => by rw [map_sub, h.1 j hj, sub_self]), map_sub, map_sub, h.2, h'.2, ← h.1 0 hk]
  ring
theorem Inc.mc {A B : Type} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B] {k : ℕ} {a b : Mu A} {δ : A} (φ : A → B)
    (hφ : ∀ x y, φ (x + y) = φ x + φ y) (h : Inc k a b δ) : Inc k (ExA.mc φ a) (ExA.mc φ b) (φ δ) :=
  ⟨Cg.mc φ h.1, by rw [coeff_mc, coeff_mc, h.2, hφ]⟩
theorem Inc.pow {k : ℕ} (hk : 1 ≤ k) {a b : Mu A} {δ : A} (h : Inc k a b δ) (n : ℕ) :
    Inc k (a ^ n) (b ^ n) (n * PowerSeries.coeff 0 a ^ (n - 1) * δ) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (Inc.refl k 1).congr (by simp)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (Inc.mul hk ih h).congr ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]; push_cast; ring
theorem coeff0_aeval (a : Mu A) (p : ℝ[X]) : PowerSeries.coeff 0 (aeval a p) = aeval (PowerSeries.coeff 0 a) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
theorem Inc.aeval {k : ℕ} (hk : 1 ≤ k) {a b : Mu A} {δ : A} (h : Inc k a b δ) (p : ℝ[X]) :
    Inc k (Polynomial.aeval a p) (Polynomial.aeval b p) (Polynomial.aeval (PowerSeries.coeff 0 a) (derivative p) * δ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact (hp.add hq).congr (by rw [derivative_add, map_add]; ring)
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial]
    refine (Inc.mul hk (Inc.refl k _) (h.pow hk n)).congr ?_
    rw [derivative_monomial, aeval_monomial, PowerSeries.algebraMap_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_C, map_mul, map_natCast]
    ring
/-- Change of a composition with a law. -/
theorem Inc.cpl {k : ℕ} (hk : 1 ≤ k) {E E' : Mu ℝ[X]} {ε : ℝ[X]} (hE : Inc k E E' ε) {a b : Mu A} {δ : A} (h : Inc k a b δ) :
    Inc k (ExA.cpl E a) (ExA.cpl E' b) (Polynomial.aeval (PowerSeries.coeff 0 a) (derivative (PowerSeries.coeff 0 E)) * δ +
      Polynomial.aeval (PowerSeries.coeff 0 a) ε) := by
  refine ⟨Cg.cpl hE.1 h.1, ?_⟩
  simp only [ExA.cpl, PowerSeries.coeff_mk]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ, Finset.sum_range_succ _ m]
  have h1 : ∀ i ∈ Finset.range m, PowerSeries.coeff (m + 1 - (i + 1)) (Polynomial.aeval b (PowerSeries.coeff (i + 1) E')) =
      PowerSeries.coeff (m + 1 - (i + 1)) (Polynomial.aeval a (PowerSeries.coeff (i + 1) E)) := fun i hi => by
    have := Finset.mem_range.1 hi
    rw [← hE.1 (i + 1) (by omega)]
    exact (h.1.aeval _ _ (by omega)).symm
  rw [Finset.sum_congr rfl h1, Nat.sub_self, coeff0_aeval, coeff0_aeval, ← h.1 0 (by omega), hE.2, ← hE.1 0 (by omega), Nat.sub_zero,
    (h.aeval hk _).2, map_add]
  ring

theorem Inc.pert (k : ℕ) (a : Mu A) (δ : A) : Inc k a (a + mu ^ k * K0 δ) δ := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [map_add, mu, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero]
  · rw [map_add, mu, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]; simp

/-! ### Pairs of states that agree below order `k` -/

/-- The fibre product. -/
def Pr (A : Type) [CommRing A] [Algebra ℝ A] (k : ℕ) : Subalgebra ℝ (Mu A × Mu A) where
  carrier := {p | Cg k p.1 p.2}
  mul_mem' h h' := Cg.mul h h'
  add_mem' h h' := Cg.add h h'
  algebraMap_mem' c := Cg.refl k _
def P1 (k : ℕ) : Pr A k →ₐ[ℝ] Mu A := (AlgHom.fst ℝ _ _).comp (Pr A k).val
def P2 (k : ℕ) : Pr A k →ₐ[ℝ] Mu A := (AlgHom.snd ℝ _ _).comp (Pr A k).val
theorem Pr_cg {k : ℕ} (a : Pr A k) : Cg k (P1 k a) (P2 k a) := a.2
theorem Pr_ext {k : ℕ} {a b : Pr A k} (h : P1 k a = P1 k b) (h' : P2 k a = P2 k b) : a = b := Subtype.ext (Prod.ext h h')

theorem eps_low {k : ℕ} {a b : Mu A} (h : Cg k a b) (c : Mu A) :
    PowerSeries.coeff k (mu ^ 2 * c * a) = PowerSeries.coeff k (mu ^ 2 * c * b) := by
  rw [mul_assoc, mul_assoc, mu, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with hk
  · exact ((Cg.refl k c).mul h) _ (by omega)
  · rfl
/-- Elements of an ideal that is generated by multiples of `μ²` have equal coefficients of order `k`. -/
theorem ideal_low {k : ℕ} (e g : Pr A k) (e0 g0 : Mu A) (h1 : P1 k e = mu ^ 2 * e0) (h2 : P2 k e = mu ^ 2 * e0)
    (h3 : P1 k g = mu ^ 2 * g0) (h4 : P2 k g = mu ^ 2 * g0) (y : Pr A k) (hy : y ∈ Ideal.span {e, g}) :
    PowerSeries.coeff k (P1 k y) = PowerSeries.coeff k (P2 k y) := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hy
  have e1 : P1 k (a * e + b * g) = mu ^ 2 * e0 * P1 k a + mu ^ 2 * g0 * P1 k b := by
    rw [map_add (P1 k), map_mul (P1 k), map_mul (P1 k), h1, h3]; ring
  have e2 : P2 k (a * e + b * g) = mu ^ 2 * e0 * P2 k a + mu ^ 2 * g0 * P2 k b := by
    rw [map_add (P2 k), map_mul (P2 k), map_mul (P2 k), h2, h4]; ring
  rw [e1, e2, map_add, map_add, eps_low (Pr_cg a), eps_low (Pr_cg b)]

theorem lead_map {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (x : IA B) (r : B) (i : Fin 5) :
    (x.map φ).lead (φ r) i = φ (x.lead r i) := by
  match i with
  | 0 => simp [IA.lead, IA.map, map_ofNat]
  | 1 => simp [IA.lead, IA.map, map_ofNat]
  | 2 => simp [IA.lead, IA.map, map_ofNat]
  | 3 => simp [IA.lead, IA.map, map_ofNat]
  | 4 => simp [IA.lead, IA.map, map_ofNat]
theorem blead_map {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (x : BA B) (i : Fin 7) :
    (x.map φ).lead i = φ (x.lead i) := by
  match i with
  | 0 => simp [BA.lead, BA.map, map_ofNat]
  | 1 => simp [BA.lead, BA.map, map_ofNat]
  | 2 => simp [BA.lead, BA.map, map_ofNat]
  | 3 => simp [BA.lead, BA.map, map_ofNat]
  | 4 => simp [BA.lead, BA.map, map_ofNat]
  | 5 => simp [BA.lead, BA.map, map_ofNat]
  | 6 => simp [BA.lead, BA.map, BA.y, map_ofNat]
theorem Std_map {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') {x : IA B} {r : B} (h : x.Std r) :
    (x.map φ).Std (φ r) := by
  constructor <;> simp only [IA.map]
  · simpa [map_ofNat] using congrArg φ h.U0
  · simpa [map_ofNat] using congrArg φ h.U1
  · simpa [map_ofNat] using congrArg φ h.LU0
  · simpa [map_ofNat] using congrArg φ h.LU1
  · simpa [map_ofNat] using congrArg φ h.g00
  · simpa [map_ofNat] using congrArg φ h.g01

theorem std_pair {k : ℕ} (Y : IA (Pr A k)) (r : Mu A) (hS : (Y.map (P1 k)).Std r) (hS' : (Y.map (P2 k)).Std r) :
    Y.Std ⟨(r, r), Cg.refl k r⟩ := by
  have R1 : (P1 k) ⟨(r, r), Cg.refl k r⟩ = r := rfl
  have R2 : (P2 k) ⟨(r, r), Cg.refl k r⟩ = r := rfl
  constructor <;> refine Pr_ext ?_ ?_ <;> simp only [map_mul, map_sub, map_pow, map_ofNat, map_one, R1, R2]
  · exact hS.U0
  · exact hS'.U0
  · exact hS.U1
  · exact hS'.U1
  · exact hS.LU0
  · exact hS'.LU0
  · exact hS.LU1
  · exact hS'.LU1
  · exact hS.g00
  · exact hS'.g00
  · exact hS.g01
  · exact hS'.g01
theorem ia_gen {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') {K : ℕ} (hK : 1 ≤ K) (Y : IA B) {R : B}
    (hR : Y.Std R) (h1 : φ Y.e = 0) (h2 : φ (Y.cs - 1) = 0) (i : Fin 5) : φ (Y.rows K i - Y.lead R i) = 0 := by
  have z2 : (Y.map φ).cs = 1 := by rw [map_sub, map_one, sub_eq_zero] at h2; exact h2
  have key := rows_zero (Std_map φ hR) h1 z2 hK i
  rw [IA.rows_map, lead_map] at key
  rw [map_sub, key, sub_self]
theorem ba_gen {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') {K : ℕ} (hK : 1 ≤ K) (Y : BA B) {E : B}
    (h1 : φ Y.e = 0) (h2 : φ (E - algebraMap ℝ _ (5 / 8)) = 0) (i : Fin 7) : φ (Y.rows K E i - Y.lead i) = 0 := by
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
  have key := brows_zero (x := Y.map φ) h1 hK i
  rw [← h2, BA.rows_map, blead_map] at key
  rw [map_sub, key, sub_self]
theorem mem_gen {B : Type} [CommRing B] [Algebra ℝ B] {a b F : B} (h : ∀ (B' : Type) [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B'), φ a = 0 → φ b = 0 → φ F = 0) :
    F ∈ Ideal.span {a, b} := by
  have m1 : a ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  have m2 : b ∈ Ideal.span {a, b} := Ideal.subset_span (by simp)
  exact Ideal.Quotient.eq_zero_iff_mem.1 (h _ (Ideal.Quotient.mkₐ ℝ _) (Ideal.Quotient.eq_zero_iff_mem.2 m1) (Ideal.Quotient.eq_zero_iff_mem.2 m2))
theorem ia_mp {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (K : ℕ) (Y : IA B) {x : IA B'} (hx : Y.map φ = x)
    {R : B} {r : B'} (hr : φ R = r) (i : Fin 5) : x.rows K i = φ (Y.rows K i) ∧ x.lead r i = φ (Y.lead R i) := by
  subst hx hr; exact ⟨IA.rows_map φ K Y i, lead_map φ Y R i⟩
theorem ba_mp {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (K : ℕ) (Y : BA B) {x : BA B'} (hx : Y.map φ = x)
    {R : B} {r : B'} (hr : φ R = r) (i : Fin 7) : x.rows K r i = φ (Y.rows K R i) ∧ x.lead i = φ (Y.lead i) := by
  subst hx hr; exact ⟨BA.rows_map φ K Y R i, blead_map φ Y i⟩
theorem low_fin {k : ℕ} {a b : Pr A k} (h : PowerSeries.coeff k (P1 k (a - b)) = PowerSeries.coeff k (P2 k (a - b))) :
    PowerSeries.coeff k (P2 k a) = PowerSeries.coeff k (P1 k a) + (PowerSeries.coeff k (P2 k b) - PowerSeries.coeff k (P1 k b)) := by
  rw [map_sub, map_sub, map_sub, map_sub] at h
  linear_combination -h
/-- **The remainder of the rows does not see a change of order `k` at order `k`.** -/
theorem ia_key {k K : ℕ} (hK : 1 ≤ K) (Y : IA (Pr A k)) {x x' : IA (Mu A)} (h1 : Y.map (P1 k) = x) (h2 : Y.map (P2 k) = x') (r : Mu A)
    (hS : x.Std r) (hS' : x'.Std r) (he : x.e = eps) (he' : x'.e = eps) (hc : x.cs = csM) (hc' : x'.cs = csM) :
    (∀ i, Cg k (x.rows K i) (x'.rows K i)) ∧ ∀ i, PowerSeries.coeff k (x'.rows K i) =
      PowerSeries.coeff k (x.rows K i) + (PowerSeries.coeff k (x'.lead r i) - PowerSeries.coeff k (x.lead r i)) := by
  obtain ⟨R, R1, R2, hR⟩ : ∃ R : Pr A k, (P1 k) R = r ∧ (P2 k) R = r ∧ Y.Std R := by
    subst h1 h2; exact ⟨_, rfl, rfl, std_pair Y r hS hS'⟩
  have r1 := fun i => ia_mp (P1 k) K Y h1 R1 i
  have r2 := fun i => ia_mp (P2 k) K Y h2 R2 i
  have c0 : P1 k Y.e = mu ^ 2 * epr := by rw [← h1] at he; exact he
  have c0' : P2 k Y.e = mu ^ 2 * epr := by rw [← h2] at he'; exact he'
  have c1 : P1 k Y.cs = csM := by rw [← h1] at hc; exact hc
  have c2 : P2 k Y.cs = csM := by rw [← h2] at hc'; exact hc'
  refine ⟨fun i => by rw [(r1 i).1, (r2 i).1]; exact Pr_cg _, fun i => ?_⟩
  have m : Y.rows K i - Y.lead R i ∈ Ideal.span {Y.e, Y.cs - 1} := mem_gen fun B' _ _ φ a b => ia_gen φ hK Y hR a b i
  have hm := ideal_low Y.e (Y.cs - 1) epr (-1) c0 c0' (by rw [map_sub, map_one, c1, csM]; ring) (by rw [map_sub, map_one, c2, csM]; ring) _ m
  rw [(r1 i).1, (r2 i).1, (r1 i).2, (r2 i).2]
  exact low_fin hm
theorem ba_key {k K : ℕ} (hK : 1 ≤ K) (Y : BA (Pr A k)) {x x' : BA (Mu A)} (h1 : Y.map (P1 k) = x) (h2 : Y.map (P2 k) = x')
    (he : x.e = eps) (he' : x'.e = eps) :
    (∀ i, Cg k (x.rows K epr i) (x'.rows K epr i)) ∧ ∀ i, PowerSeries.coeff k (x'.rows K epr i) =
      PowerSeries.coeff k (x.rows K epr i) + (PowerSeries.coeff k (x'.lead i) - PowerSeries.coeff k (x.lead i)) := by
  obtain ⟨E, E1, E2⟩ : ∃ E : Pr A k, P1 k E = epr ∧ P2 k E = epr := ⟨⟨(epr, epr), Cg.refl k _⟩, rfl, rfl⟩
  have r1 := fun i => ba_mp (P1 k) K Y h1 E1 i
  have r2 := fun i => ba_mp (P2 k) K Y h2 E2 i
  have c0 : P1 k Y.e = mu ^ 2 * epr := by rw [← h1] at he; exact he
  have c0' : P2 k Y.e = mu ^ 2 * epr := by rw [← h2] at he'; exact he'
  refine ⟨fun i => by rw [(r1 i).1, (r2 i).1]; exact Pr_cg _, fun i => ?_⟩
  have m : Y.rows K E i - Y.lead i ∈ Ideal.span {Y.e, E - algebraMap ℝ _ (5 / 8)} := mem_gen fun B' _ _ φ a b => ba_gen φ hK Y a b i
  have hc : (algebraMap ℝ (Mu A) (5 / 8)) = K0 (algebraMap ℝ A (5 / 8)) := by rw [PowerSeries.algebraMap_apply]
  have hm := ideal_low Y.e (E - algebraMap ℝ _ (5 / 8)) epr (-K0 (algebraMap ℝ A (5 / 16))) c0 c0'
    (by rw [map_sub, AlgHom.commutes, hc, E1, epr]; ring) (by rw [map_sub, AlgHom.commutes, hc, E2, epr]; ring) _ m
  rw [(r1 i).1, (r2 i).1, (r1 i).2, (r2 i).2]
  exact low_fin hm

end cong

end Formal1

end

end ExA

end KerrPerfectFluid
