import Mathlib
/-! Kernel-checkable proofs of polynomial identities in seven variables by Kronecker substitution. -/
namespace Ring5
open MvPolynomial

/-- Horner evaluation of a list of coefficients. -/
def hor {α R : Type*} [CommRing R] (f : α → R) (x : R) : List α → R
  | [] => 0
  | a :: l => f a + x * hor f x l
/-- Derivative of `hor` in `x`. -/
def horD {α R : Type*} [CommRing R] (f : α → R) (x : R) : List α → R
  | [] => 0
  | _ :: l => hor f x l + x * horD f x l
/-- Second derivative of `hor` in `x`. -/
def horDD {α R : Type*} [CommRing R] (f : α → R) (x : R) : List α → R
  | [] => 0
  | _ :: l => 2 * horD f x l + x * horDD f x l
/-- `n`-th derivative, `n = 0,1,2`. -/
def horN {α R : Type*} [CommRing R] : ℕ → (α → R) → R → List α → R
  | 0 => hor
  | 1 => horD
  | _ => horDD

/-- The polynomial in `x` whose coefficients are the base `2^96` digits of `n`. -/
def dg {R : Type*} [CommRing R] (x : R) (n : ℕ) : R := Nat.ofDigits x (Nat.digits (2 ^ 96) n)
/-- The polynomial in `x`, `y` whose coefficient at `x^i y^j` is the base `2^96` digit number `17 i + j` of `n` (`j < 17`). -/
def lf {R : Type*} [CommRing R] (x y : R) (n : ℕ) : R := hor (fun a => dg y a) x (Nat.digits (2 ^ 1632) n)
/-- Removes the lowest base `2^96` digit. That digit is only a serial number that makes all entries different,
which keeps the hash tables of the kernel fast. -/
def lo (n : ℕ) : ℕ := Nat.div n 79228162514264337593543950336

/-- Coefficient data. Nesting: `u`, `v`, `q`, `c`, `b`; an entry `(p,n)` is a polynomial in `w`, `m`, given by the
digits of `p` minus those of `n`. -/
abbrev Data := List (List (List (List (List (ℕ × ℕ)))))

/-- Variables: `u v w m q c b = x 0 .. x 6`. -/
def Data.ev {R : Type*} [CommRing R] (d : Data) (i j : ℕ) (x : Fin 7 → R) : R :=
  horN i (horN j (hor (hor (hor (fun t : ℕ × ℕ => lf (x 2) (x 3) (lo t.1) - lf (x 2) (x 3) (lo t.2)) (x 6)) (x 5)) (x 4)) (x 1)) (x 0) d

section hom
variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
theorem map_ofD (x : R) (l : List ℕ) : φ (Nat.ofDigits x l) = Nat.ofDigits (φ x) l := by
  induction l with
  | nil => exact map_zero φ
  | cons a l ih =>
    show φ ((a : R) + x * Nat.ofDigits x l) = (a : S) + φ x * Nat.ofDigits (φ x) l
    rw [map_add, map_mul, ih, map_natCast]
theorem map_dg (x : R) (n : ℕ) : φ (dg x n) = dg (φ x) n := map_ofD φ x _
theorem map_hor {α : Type*} (f : α → R) (x : R) (l : List α) : φ (hor f x l) = hor (fun a => φ (f a)) (φ x) l := by
  induction l with
  | nil => simp [hor]
  | cons a l ih => simp [hor, ih]
theorem map_horD {α : Type*} (f : α → R) (x : R) (l : List α) : φ (horD f x l) = horD (fun a => φ (f a)) (φ x) l := by
  induction l with
  | nil => simp [horD]
  | cons a l ih => simp [horD, ih, map_hor]
theorem map_horDD {α : Type*} (f : α → R) (x : R) (l : List α) : φ (horDD f x l) = horDD (fun a => φ (f a)) (φ x) l := by
  induction l with
  | nil => simp [horDD]
  | cons a l ih => simp only [horDD, map_add, map_mul, ih, map_horD, map_ofNat]
theorem map_horN {α : Type*} (n : ℕ) (f : α → R) (x : R) (l : List α) : φ (horN n f x l) = horN n (fun a => φ (f a)) (φ x) l := by
  match n with
  | 0 => exact map_hor φ f x l
  | 1 => exact map_horD φ f x l
  | (n+2) => exact map_horDD φ f x l
theorem map_lf (x y : R) (n : ℕ) : φ (lf x y n) = lf (φ x) (φ y) n := by
  simp only [lf, map_hor, map_dg]
theorem Data.map_ev (d : Data) (i j : ℕ) (x : Fin 7 → R) : φ (d.ev i j x) = d.ev i j (fun k => φ (x k)) := by
  simp only [Data.ev, map_horN, map_hor, map_sub, map_lf]
end hom

/-! ### Size bounds -/
/-- `ℓ¹` norm of the coefficients. -/
noncomputable def L1 (p : MvPolynomial (Fin 7) ℤ) : ℕ := ∑ e ∈ p.support, (p.coeff e).natAbs
theorem L1_eq (p : MvPolynomial (Fin 7) ℤ) (S : Finset (Fin 7 →₀ ℕ)) (h : p.support ⊆ S) :
    L1 p = ∑ e ∈ S, (p.coeff e).natAbs :=
  Finset.sum_subset h (by intro e _ he; simpa using he)
theorem L1_zero : L1 0 = 0 := by simp [L1]
theorem L1_add (p r : MvPolynomial (Fin 7) ℤ) : L1 (p + r) ≤ L1 p + L1 r := by
  classical
  have h1 : (p + r).support ⊆ p.support ∪ r.support := Finsupp.support_add
  rw [L1_eq _ _ h1, L1_eq p _ Finset.subset_union_left, L1_eq r _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact Int.natAbs_add_le _ _
theorem L1_neg (p : MvPolynomial (Fin 7) ℤ) : L1 (-p) = L1 p := by
  unfold L1; rw [show (-p).support = p.support from by ext e; simp [mem_support_iff]]
  exact Finset.sum_congr rfl fun e _ => by simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, Int.natAbs_neg]
theorem L1_sub (p r : MvPolynomial (Fin 7) ℤ) : L1 (p - r) ≤ L1 p + L1 r := by
  rw [sub_eq_add_neg, ← L1_neg r]; exact L1_add _ _
theorem L1_monomial (e : Fin 7 →₀ ℕ) (c : ℤ) : L1 (monomial e c) ≤ c.natAbs := by
  classical
  rw [L1_eq _ {e} (by exact support_monomial_subset)]; simp
theorem L1_sum {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin 7) ℤ) : L1 (∑ i ∈ S, f i) ≤ ∑ i ∈ S, L1 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [L1_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (L1_add _ _).trans (by omega)
theorem L1_mul (p r : MvPolynomial (Fin 7) ℤ) : L1 (p * r) ≤ L1 p * L1 r := by
  classical
  have h : p * r = ∑ e ∈ p.support, ∑ f ∈ r.support, monomial (e + f) (p.coeff e * r.coeff f) := by
    conv_lhs => rw [p.as_sum, r.as_sum]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by rw [monomial_mul_monomial]
  rw [h, show L1 p * L1 r = _ from Finset.sum_mul_sum _ _ _ _]
  refine (L1_sum _ _).trans (Finset.sum_le_sum fun e _ => (L1_sum _ _).trans (Finset.sum_le_sum fun f _ => ?_))
  exact (L1_monomial _ _).trans (by rw [Int.natAbs_mul])
theorem L1_C (z : ℤ) : L1 (C z) ≤ z.natAbs := L1_monomial 0 z
theorem L1_X (i : Fin 7) : L1 (X i) ≤ 1 := (L1_monomial _ _).trans (by simp)
theorem L1_nat (n : ℕ) : L1 (n : MvPolynomial (Fin 7) ℤ) ≤ n := by
  have := L1_C (n : ℤ); simpa using this

/-- Size bound: degrees `≤ d` and `ℓ¹` norm `≤ n`. -/
def Bd (d : Fin 7 → ℕ) (n : ℕ) (p : MvPolynomial (Fin 7) ℤ) : Prop := (∀ i, degreeOf i p ≤ d i) ∧ L1 p ≤ n
theorem Bd.mono {d d' n n' p} (h : Bd d n p) (hd : ∀ i, d i ≤ d' i) (hn : n ≤ n') : Bd d' n' p :=
  ⟨fun i => (h.1 i).trans (hd i), h.2.trans hn⟩
theorem Bd.add {d d' n n' p r} (h : Bd d n p) (h' : Bd d' n' r) : Bd (fun i => max (d i) (d' i)) (n + n') (p + r) :=
  ⟨fun i => (degreeOf_add_le i p r).trans (max_le_max (h.1 i) (h'.1 i)), (L1_add _ _).trans (Nat.add_le_add h.2 h'.2)⟩
theorem Bd.sub {d d' n n' p r} (h : Bd d n p) (h' : Bd d' n' r) : Bd (fun i => max (d i) (d' i)) (n + n') (p - r) :=
  ⟨fun i => (degreeOf_sub_le i p r).trans (max_le_max (h.1 i) (h'.1 i)), (L1_sub _ _).trans (Nat.add_le_add h.2 h'.2)⟩
theorem Bd.mul {d d' n n' p r} (h : Bd d n p) (h' : Bd d' n' r) : Bd (fun i => d i + d' i) (n * n') (p * r) :=
  ⟨fun i => (degreeOf_mul_le i p r).trans (Nat.add_le_add (h.1 i) (h'.1 i)), (L1_mul _ _).trans (Nat.mul_le_mul h.2 h'.2)⟩
theorem bdC (z : ℤ) : Bd 0 z.natAbs (C z) := ⟨fun i => by rw [degreeOf_C]; exact Nat.zero_le _, L1_C z⟩
theorem bdNat (z : ℕ) : Bd 0 z (z : MvPolynomial (Fin 7) ℤ) := by simpa using bdC (z : ℤ)
theorem bdX (i : Fin 7) : Bd (Pi.single i 1) 1 (X i) := by
  refine ⟨fun j => ?_, L1_X i⟩
  classical
  rw [degreeOf_X]; by_cases h : j = i
  · subst h; simp
  · simp [h]

/-! ### The Kronecker lemma -/
theorem kron_aux (B : ℤ) (S : Finset (Fin 7 →₀ ℕ)) (c : (Fin 7 →₀ ℕ) → ℤ) (pos : (Fin 7 →₀ ℕ) → ℕ)
    (hpos : Set.InjOn pos S) (hc : ∀ e ∈ S, |c e| < B) (h0 : ∑ e ∈ S, c e * B ^ pos e = 0) : ∀ e ∈ S, c e = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨e1, he1, hc1⟩ := hne
  let T := S.filter fun e => c e ≠ 0
  have hT : T.Nonempty := ⟨e1, by simp [T, he1, hc1]⟩
  obtain ⟨e0, he0, hmin⟩ := T.exists_min_image pos hT
  have he0S : e0 ∈ S := (Finset.mem_filter.1 he0).1
  have hce0 : c e0 ≠ 0 := (Finset.mem_filter.1 he0).2
  have hsum : ∑ e ∈ T, c e * B ^ pos e = 0 := by
    rw [← h0]; refine Finset.sum_subset (Finset.filter_subset _ _) fun e he h => ?_
    have : c e = 0 := by by_contra h'; exact h (Finset.mem_filter.2 ⟨he, h'⟩)
    simp [this]
  rw [← Finset.add_sum_erase _ _ he0] at hsum
  have hdvd : B ^ (pos e0 + 1) ∣ ∑ e ∈ T.erase e0, c e * B ^ pos e := by
    refine Finset.dvd_sum fun e he => Dvd.dvd.mul_left (pow_dvd_pow _ ?_) _
    have h1 := Finset.mem_erase.1 he
    have h2 := hmin e h1.2
    have h3 : pos e ≠ pos e0 := fun h => h1.1 (hpos (Finset.mem_filter.1 h1.2).1 he0S h)
    omega
  have hBpos : 0 < B := lt_of_le_of_lt (abs_nonneg _) (hc e0 he0S)
  have h4 : B ^ (pos e0 + 1) ∣ c e0 * B ^ pos e0 := by
    have : c e0 * B ^ pos e0 = -∑ e ∈ T.erase e0, c e * B ^ pos e := by linarith
    rw [this]; exact hdvd.neg_right
  have h5 : B ∣ c e0 := by
    rw [pow_succ', ] at h4
    exact (mul_dvd_mul_iff_right (pow_ne_zero _ hBpos.ne')).1 h4
  have h6 := Int.le_of_dvd (abs_pos.2 hce0) ((dvd_abs _ _).2 h5)
  exact absurd (hc e0 he0S) (not_lt.2 h6)

/-- Kronecker exponents (in units of 96 bits) for sizes `D`; order `m, w, b, c, q, v, u`. -/
def kap (D : Fin 7 → ℕ) : Fin 7 → ℕ :=
  ![D 3 * (D 2 * (D 6 * (D 5 * (D 4 * D 1)))), D 3 * (D 2 * (D 6 * (D 5 * D 4))), D 3, 1, D 3 * (D 2 * (D 6 * D 5)), D 3 * (D 2 * D 6), D 3 * D 2]
theorem split_eq {D a b a' b' : ℕ} (ha : a < D) (ha' : a' < D) (h : a + D * b = a' + D * b') : a = a' ∧ b = b' := by
  have h1 : a = a' := by
    have := congrArg (· % D) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this
  subst h1
  have h2 : D * b = D * b' := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) h2⟩
theorem kap_inj (D : Fin 7 → ℕ) (e e' : Fin 7 →₀ ℕ) (h : ∀ i, e i < D i) (h' : ∀ i, e' i < D i)
    (heq : ∑ i, kap D i * e i = ∑ i, kap D i * e' i) : e = e' := by
  simp only [Fin.sum_univ_seven, kap] at heq
  simp at heq
  have key : e 3 + D 3 * (e 2 + D 2 * (e 6 + D 6 * (e 5 + D 5 * (e 4 + D 4 * (e 1 + D 1 * e 0))))) =
      e' 3 + D 3 * (e' 2 + D 2 * (e' 6 + D 6 * (e' 5 + D 5 * (e' 4 + D 4 * (e' 1 + D 1 * e' 0))))) := by
    linear_combination heq
  obtain ⟨h3, k⟩ := split_eq (h 3) (h' 3) key
  obtain ⟨h2, k⟩ := split_eq (h 2) (h' 2) k
  obtain ⟨h6, k⟩ := split_eq (h 6) (h' 6) k
  obtain ⟨h5, k⟩ := split_eq (h 5) (h' 5) k
  obtain ⟨h4, k⟩ := split_eq (h 4) (h' 4) k
  obtain ⟨h1, h0⟩ := split_eq (h 1) (h' 1) k
  ext i; fin_cases i <;> assumption

/-- Kronecker point. -/
def pt (D : Fin 7 → ℕ) (i : Fin 7) : ℤ := 2 ^ (96 * kap D i)

theorem kron {p : MvPolynomial (Fin 7) ℤ} {d D : Fin 7 → ℕ} {n : ℕ} (hb : Bd d n p) (hd : ∀ i, d i < D i)
    (hn : n < 2 ^ 96) (h0 : eval (pt D) p = 0) : p = 0 := by
  classical
  have hcoef : ∀ e ∈ p.support, |p.coeff e| < (2 ^ 96 : ℤ) := fun e he => by
    have h1 : (p.coeff e).natAbs ≤ L1 p :=
      Finset.single_le_sum (f := fun e => (p.coeff e).natAbs) (fun _ _ => Nat.zero_le _) he
    have h2 : (p.coeff e).natAbs < 2 ^ 96 := by have := hb.2; omega
    rw [Int.abs_eq_natAbs]; exact_mod_cast h2
  have hbox : ∀ e ∈ p.support, ∀ i, e i < D i := fun e he i =>
    lt_of_le_of_lt ((monomial_le_degreeOf i he).trans (hb.1 i)) (hd i)
  have := kron_aux (2 ^ 96) p.support (fun e => p.coeff e) (fun e => ∑ i, kap D i * e i)
    (fun e he e' he' h => kap_inj D e e' (hbox e he) (hbox e' he') h) hcoef (by
      rw [eval_eq'] at h0; rw [← h0]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [pt]; rw [← pow_mul, ← pow_mul, mul_assoc])
  ext e
  by_cases he : e ∈ p.support
  · simpa using this e he
  · simpa using he

/-! ### Grid in the last three variables -/
/-- Weight: `ℓ¹` norm after the substitution of integers of absolute value `≤ A i`. -/
theorem L1_pow (p : MvPolynomial (Fin 7) ℤ) (n : ℕ) : L1 (p ^ n) ≤ L1 p ^ n := by
  induction n with
  | zero => simpa using L1_C 1
  | succ n ih => rw [pow_succ, pow_succ]; exact (L1_mul _ _).trans (Nat.mul_le_mul_right _ ih)
/-- Substitution of `y` for the last three variables. -/
noncomputable def sb (y : Fin 3 → ℤ) (i : Fin 7) : MvPolynomial (Fin 7) ℤ := ![X 0, X 1, X 2, X 3, C (y 0), C (y 1), C (y 2)] i
theorem sb_bd (y : Fin 3 → ℤ) (A : Fin 3 → ℕ) (hA : ∀ i, (y i).natAbs ≤ A i) (e : Fin 7 → ℕ) (c : ℤ) :
    Bd ![e 0, e 1, e 2, e 3, 0, 0, 0] (c.natAbs * (A 0 ^ e 4 * A 1 ^ e 5 * A 2 ^ e 6)) (C c * ∏ i, sb y i ^ e i) := by
  have hX : ∀ (k : Fin 7) (n : ℕ), Bd (Pi.single k n) 1 (X k ^ n) := fun k n => by
    induction n with
    | zero => simpa using bdC 1
    | succ n ih =>
      refine ((ih.mul (bdX k)).mono (fun i => ?_) (by simp))
      by_cases h : i = k
      · subst h; simp
      · simp [h]
  have hC : ∀ (k : Fin 3) (n : ℕ), Bd 0 (A k ^ n) (C (y k) ^ n) := fun k n => by
    rw [← C_pow]; refine (bdC _).mono (fun _ => le_rfl) ?_
    rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left (hA k) n
  have h := (((((((bdC c).mul (hX 0 (e 0))).mul (hX 1 (e 1))).mul (hX 2 (e 2))).mul (hX 3 (e 3))).mul (hC 0 (e 4))).mul (hC 1 (e 5))).mul (hC 2 (e 6))
  have e1 : C c * ∏ i, sb y i ^ e i = C c * X 0 ^ e 0 * X 1 ^ e 1 * X 2 ^ e 2 * X 3 ^ e 3 * C (y 0) ^ e 4 * C (y 1) ^ e 5 * C (y 2) ^ e 6 := by
    rw [Fin.prod_univ_seven]; simp only [sb]; simp; ring
  rw [e1]
  refine h.mono (fun i => ?_) (by rw [mul_one, mul_one, mul_one, mul_one, mul_assoc, mul_assoc, mul_assoc])
  fin_cases i <;> simp
theorem sb_bound {p : MvPolynomial (Fin 7) ℤ} {d : Fin 7 → ℕ} {n : ℕ} (hb : Bd d n p) (y : Fin 3 → ℤ) (A : Fin 3 → ℕ)
    (hA : ∀ i, (y i).natAbs ≤ A i) (hA1 : ∀ i, 1 ≤ A i) :
    Bd ![d 0, d 1, d 2, d 3, 0, 0, 0] (n * (A 0 ^ d 4 * A 1 ^ d 5 * A 2 ^ d 6)) (aeval (sb y) p) := by
  classical
  have h1 : aeval (sb y) p = ∑ e ∈ p.support, C (p.coeff e) * ∏ i, sb y i ^ e i := by
    rw [aeval_def, eval₂_eq']; exact Finset.sum_congr rfl fun e _ => by simp
  have hle : ∀ e ∈ p.support, ∀ i, e i ≤ d i := fun e he i => (monomial_le_degreeOf i he).trans (hb.1 i)
  have hs : ∀ S ⊆ p.support, Bd ![d 0, d 1, d 2, d 3, 0, 0, 0] (∑ e ∈ S, (p.coeff e).natAbs * (A 0 ^ d 4 * A 1 ^ d 5 * A 2 ^ d 6))
      (∑ e ∈ S, C (p.coeff e) * ∏ i, sb y i ^ e i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨fun i => by simp, by simp [L1_zero]⟩
    | insert a S ha ih =>
      intro hS
      have ha' := hS (Finset.mem_insert_self a S)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine Bd.mono ((sb_bd y A hA a _).add (ih fun x hx => hS (Finset.mem_insert_of_mem hx))) (fun i => ?_) (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
      · fin_cases i
        · exact max_le (hle a ha' 0) le_rfl
        · exact max_le (hle a ha' 1) le_rfl
        · exact max_le (hle a ha' 2) le_rfl
        · exact max_le (hle a ha' 3) le_rfl
        · exact max_le le_rfl le_rfl
        · exact max_le le_rfl le_rfl
        · exact max_le le_rfl le_rfl
      · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (hA1 0) (hle a ha' 4)) (Nat.pow_le_pow_right (hA1 1) (hle a ha' 5)))
          (Nat.pow_le_pow_right (hA1 2) (hle a ha' 6))
  rw [h1]
  refine (hs _ subset_rfl).mono (fun _ => le_rfl) ?_
  rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hb.2
/-- Evaluation point: Kronecker in `u v w m`, integers `y` for `q c b`. -/
def ptg (D : Fin 7 → ℕ) (y : Fin 3 → ℤ) (i : Fin 7) : ℤ := ![pt D 0, pt D 1, pt D 2, pt D 3, y 0, y 1, y 2] i
theorem kron_grid {p : MvPolynomial (Fin 7) ℤ} {d : Fin 7 → ℕ} {n : ℕ} (hb : Bd d n p) (D : Fin 7 → ℕ) (hd : ∀ i, d i < D i)
    (A : Fin 3 → ℕ) (hA1 : ∀ i, 1 ≤ A i) (N : Fin 3 → Finset ℤ) (hN : ∀ i, ∀ z ∈ N i, z.natAbs ≤ A i)
    (h4 : d 4 < (N 0).card) (h5 : d 5 < (N 1).card) (h6 : d 6 < (N 2).card)
    (hn : n * (A 0 ^ d 4 * A 1 ^ d 5 * A 2 ^ d 6) < 2 ^ 96)
    (h0 : ∀ y : Fin 3 → ℤ, (∀ i, y i ∈ N i) → eval (ptg ![D 0, D 1, D 2, D 3, 1, 1, 1] y) p = 0) : p = 0 := by
  classical
  let S : Fin 7 → Finset ℤ := ![(Finset.range (D 0)).image (Nat.cast : ℕ → ℤ), (Finset.range (D 1)).image (Nat.cast : ℕ → ℤ),
    (Finset.range (D 2)).image (Nat.cast : ℕ → ℤ), (Finset.range (D 3)).image (Nat.cast : ℕ → ℤ), N 0, N 1, N 2]
  have hc : ∀ k : ℕ, ((Finset.range k).image (Nat.cast : ℕ → ℤ)).card = k := fun k => by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  refine eq_zero_of_eval_zero_at_prod_finset p S (fun i => ?_) (fun x hx => ?_)
  · refine lt_of_le_of_lt (hb.1 i) ?_
    fin_cases i
    · exact (hd 0).trans_eq (hc _).symm
    · exact (hd 1).trans_eq (hc _).symm
    · exact (hd 2).trans_eq (hc _).symm
    · exact (hd 3).trans_eq (hc _).symm
    · exact h4
    · exact h5
    · exact h6
  · have hcomp : ∀ (z : Fin 7 → ℤ) (y : Fin 3 → ℤ), eval z (aeval (sb y) p) = eval (fun i => eval z (sb y i)) p := fun z y => by
      rw [aeval_def, ← coe_eval₂Hom, ← RingHom.comp_apply]
      refine RingHom.congr_fun ?_ p
      refine ringHom_ext (fun r => by simp) (fun i => by simp)
    let y : Fin 3 → ℤ := ![x 4, x 5, x 6]
    have hy : ∀ i, y i ∈ N i := by intro i; fin_cases i; exacts [hx 4, hx 5, hx 6]
    have hz : aeval (sb y) p = 0 := by
      refine kron (sb_bound hb y A (fun i => hN i _ (hy i)) hA1) (D := ![D 0, D 1, D 2, D 3, 1, 1, 1]) (fun i => ?_) hn ?_
      · fin_cases i
        exacts [hd 0, hd 1, hd 2, hd 3, Nat.one_pos, Nat.one_pos, Nat.one_pos]
      · rw [hcomp, ← h0 y hy]; congr 1; refine congrArg _ (funext fun i => ?_)
        fin_cases i <;> simp [sb, ptg]
    have hx' : eval x p = eval x (aeval (sb y) p) := by
      rw [hcomp]; congr 1; refine congrArg _ (funext fun i => ?_)
      fin_cases i <;> simp [sb, y]
    rw [hx', hz, map_zero]
end Ring5
