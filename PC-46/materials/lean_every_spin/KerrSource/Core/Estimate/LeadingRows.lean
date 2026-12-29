import KerrSource.Core.Setup.Rows

/-! # The rows are their leading parts up to `O(e)`, in every Banach algebra

Proof. All cases (algebra, `K`, entries) are treated at once as one family; `Be` = bounded family, `Bd` = all quotients
`X^{-k} P` have bounded values at `e`; both are closed under the operations, so no constant is computed. A row differs from the
coefficient `k` of its polynomial by `e` times a bounded family (`Bd.lead`), and that coefficient is the leading part (`cf`, `algebra`). -/

open Polynomial

namespace KerrPerfectFluid

namespace ExA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

variable [Spin]

namespace RowsNL

/-! ### Homomorphisms -/

section map

variable {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B')

theorem tE_map (K : ℕ) (x : B) : φ (tE K x) = tE K (φ x) := by
  simp only [tE, map_sum, map_smul, map_pow]
theorem tI_map (K : ℕ) (x : B) : φ (tI K x) = tI K (φ x) := by
  simp only [tI, map_sum, map_neg, map_pow]
/-- `φ` on the coefficients. -/
def pm : B[X] →ₐ[ℝ] B'[X] := Polynomial.mapAlgHom φ
theorem pm_co (P : B[X]) (n : ℕ) : (pm φ P).coeff n = φ (P.coeff n) := by
  simp [pm, Polynomial.coeff_map]
theorem pm_C (a : B) : pm φ (C a) = C (φ a) := by simp [pm]
theorem pm_X : pm φ X = X := by simp [pm]
theorem pm_divX (P : B[X]) : pm φ (divX P) = divX (pm φ P) := by
  ext n; simp only [pm_co, coeff_divX]
theorem pm_eval (P : B[X]) (e : B) : (pm φ P).eval (φ e) = φ (P.eval e) := by
  simp only [pm, Polynomial.coe_mapAlgHom]
  exact Polynomial.eval_map_apply (f := (φ : B →+* B')) e
theorem dval_map (k : ℕ) (P : B[X]) (e : B) : φ (dval k P e) = dval k (pm φ P) (φ e) := by
  unfold dval
  rw [← pm_eval]
  congr 1
  induction k generalizing P with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, pm_divX]
theorem xp_map (x : B[X]) (w : B) : pm φ (xp x w) = xp (pm φ x) (φ w) := by
  simp only [xp, map_add, map_mul, map_pow, map_one, map_smul, pm_C]

end map

/-! ### Values, division by powers of `X` -/

section dv

variable {B : Type*} [CommRing B]

theorem dval_zero (P : B[X]) (e : B) : dval 0 P e = P.eval e := rfl
theorem dval_succ (k : ℕ) (P : B[X]) (e : B) : dval (k + 1) P e = dval k (divX P) e := by
  unfold dval; rw [Function.iterate_succ_apply]
theorem dval_add (k : ℕ) (P Q : B[X]) (e : B) : dval k (P + Q) e = dval k P e + dval k Q e := by
  induction k generalizing P Q with
  | zero => simp [dval_zero]
  | succ k ih => simp only [dval_succ, divX_add, ih]
theorem divX_mul_X' (P : B[X]) : divX (P * X) = P := by
  ext n; rw [coeff_divX, coeff_mul_X]
theorem divX_mul' (P Q : B[X]) : divX (P * Q) = divX P * Q + C (P.coeff 0) * divX Q := by
  have h : P * Q = (divX P * Q + C (P.coeff 0) * divX Q) * X + C (P.coeff 0 * Q.coeff 0) := by
    rw [C_mul]
    linear_combination (-Q) * divX_mul_X_add P - C (P.coeff 0) * divX_mul_X_add Q
  conv_lhs => rw [h]
  rw [divX_add, divX_C, divX_mul_X', add_zero]
theorem divX_X1 : divX (X : B[X]) = 1 := by
  have := divX_mul_X' (1 : B[X]); rwa [one_mul] at this
theorem dval_eq (k : ℕ) (P : B[X]) (e : B) : dval k P e = P.coeff k + e * dval (k + 1) P e := by
  induction k generalizing P with
  | zero =>
    rw [dval_succ, dval_zero, dval_zero]
    conv_lhs => rw [← divX_mul_X_add P]
    simp; ring
  | succ k ih => rw [dval_succ, ih, dval_succ (k + 1), coeff_divX]
theorem dval_C (k : ℕ) (a e : B) : dval (k + 1) (C a) e = 0 := by
  rw [dval_succ, divX_C]
  induction k with
  | zero => simp [dval_zero]
  | succ k ih => rw [dval_succ, divX_zero, ih]
theorem dval_X1 (e : B) : dval 1 (X : B[X]) e = 1 := by
  rw [dval_succ, divX_X1, dval_zero, eval_one]
theorem dval_X2 (k : ℕ) (e : B) : dval (k + 2) (X : B[X]) e = 0 := by
  rw [dval_succ, divX_X1, ← C_1, dval_C]

end dv

/-! ### Bounded families -/

section fam

variable {ι : Type*} {B : ι → Type} [∀ i, NormedCommRing (B i)] [∀ i, NormedAlgebra ℝ (B i)]
/-- A bounded family. -/

def Be (f : ∀ i, B i) : Prop := ∃ M, ∀ i, ‖f i‖ ≤ M

/-- The family `e`: norm at most `1`; and the units are bounded. -/
class Cx (e : ∀ i, B i) : Prop where
  one : ∀ i, ‖(1 : B i)‖ ≤ 3
  le : ∀ i, ‖e i‖ ≤ 1
/-- All quotients `X^{-k} P` have bounded values at `e`. -/
def Bd (e : ∀ i, B i) (P : ∀ i, (B i)[X]) : Prop := ∀ k, Be fun i => dval k (P i) (e i)

/-- `O(e)`. -/

def Oe (e : ∀ i, B i) (f : ∀ i, B i) : Prop := ∃ M, ∀ i, ‖f i‖ ≤ M * ‖e i‖

theorem Be.add {f g : ∀ i, B i} (hf : Be f) (hg : Be g) : Be fun i => f i + g i := by
  obtain ⟨M, h⟩ := hf; obtain ⟨N, h'⟩ := hg
  exact ⟨M + N, fun i => (norm_add_le _ _).trans (add_le_add (h i) (h' i))⟩
theorem Be.neg {f : ∀ i, B i} (hf : Be f) : Be fun i => -f i := by
  obtain ⟨M, h⟩ := hf
  exact ⟨M, fun i => by rw [norm_neg]; exact h i⟩
theorem Be.sub {f g : ∀ i, B i} (hf : Be f) (hg : Be g) : Be fun i => f i - g i := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg
theorem Be.mul {f g : ∀ i, B i} (hf : Be f) (hg : Be g) : Be fun i => f i * g i := by
  obtain ⟨M, h⟩ := hf; obtain ⟨N, h'⟩ := hg
  exact ⟨M * N, fun i => (norm_mul_le _ _).trans
    (mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))⟩

section cx

variable (e : ∀ i, B i) [hc : Cx e]
include e hc

theorem Be.one : Be fun i => (1 : B i) := ⟨3, hc.one⟩
theorem Be.alg (c : ℝ) : Be fun i => algebraMap ℝ (B i) c :=
  ⟨‖c‖ * 3, fun i => by rw [norm_algebraMap]; exact mul_le_mul_of_nonneg_left (hc.one i) (norm_nonneg _)⟩
theorem Be.num (n : ℕ) [n.AtLeastTwo] : Be fun i => (OfNat.ofNat n : B i) := by
  have h := Be.alg e (OfNat.ofNat n : ℝ)
  simpa only [map_ofNat] using h
theorem Be.ie : Be e := ⟨1, hc.le⟩
theorem Be.pow {f : ∀ i, B i} (hf : Be f) (n : ℕ) : Be fun i => f i ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using Be.one e
  | succ n ih => simpa only [pow_succ] using ih.mul hf
theorem Be.smul {f : ∀ i, B i} (c : ℝ) (hf : Be f) : Be fun i => c • f i := by
  simpa only [Algebra.smul_def] using (Be.alg e c).mul hf

end cx

variable {e : ∀ i, B i}

theorem Bd.add {P Q : ∀ i, (B i)[X]} (hP : Bd e P) (hQ : Bd e Q) : Bd e fun i => P i + Q i := fun k => by
  simpa only [dval_add] using (hP k).add (hQ k)
theorem Bd.C [hc : Cx e] {a : ∀ i, B i} (ha : Be a) : Bd e fun i => C (a i)
  | 0 => by simpa only [dval_zero, eval_C] using ha
  | k + 1 => by simpa only [dval_C, map_zero] using Be.alg e 0
theorem Bd.X [hc : Cx e] : Bd e fun i => (X : (B i)[X])
  | 0 => by simpa only [dval_zero, eval_X] using Be.ie e
  | 1 => by simpa only [dval_X1] using Be.one e
  | k + 2 => by simpa only [dval_X2, map_zero] using Be.alg e 0
theorem Bd.divX {P : ∀ i, (B i)[X]} (hP : Bd e P) : Bd e fun i => divX (P i) := fun k => by
  simpa only [dval_succ] using hP (k + 1)
theorem Bd.co [hc : Cx e] {P : ∀ i, (B i)[X]} (hP : Bd e P) (k : ℕ) : Be fun i => (P i).coeff k := by
  have h := (hP k).sub ((Be.ie e).mul (hP (k + 1)))
  refine (congrArg Be (funext fun i => ?_)).mp h
  rw [dval_eq k]; ring
theorem Bd.mul [hc : Cx e] {P Q : ∀ i, (B i)[X]} (hP : Bd e P) (hQ : Bd e Q) : Bd e fun i => P i * Q i := fun k => by
  induction k generalizing P Q with
  | zero => simpa only [dval_zero, eval_mul] using (hP 0).mul (hQ 0)
  | succ k ih =>
    have h1 := ih hP.divX hQ
    have h2 : Be fun i => dval k (Polynomial.C ((P i).coeff 0) * Polynomial.divX (Q i)) (e i) := by
      have h3 : ∀ j, ∀ a : ∀ i, B i, Be a → ∀ R : ∀ i, (B i)[X], Bd e R → Be fun i => dval j (Polynomial.C (a i) * R i) (e i) := by
        intro j; induction j with
        | zero => intro a ha R hR; simpa only [dval_zero, eval_mul, eval_C] using ha.mul (hR 0)
        | succ j ih => intro a ha R hR; simpa only [dval_succ, divX_C_mul] using ih a ha _ hR.divX
      exact h3 k _ (hP.co 0) _ hQ.divX
    simpa only [dval_succ, divX_mul', dval_add] using h1.add h2
theorem Bd.one [hc : Cx e] : Bd e fun i => (1 : (B i)[X]) := by
  simpa only [C_1] using Bd.C (Be.one e)
theorem Bd.num [hc : Cx e] (n : ℕ) [n.AtLeastTwo] : Bd e fun i => (OfNat.ofNat n : (B i)[X]) := by
  simpa only [map_ofNat] using Bd.C (Be.num e n)
theorem Bd.neg [hc : Cx e] {P : ∀ i, (B i)[X]} (hP : Bd e P) : Bd e fun i => -P i := by
  have h := (Bd.C (Be.one e).neg).mul hP
  simpa only [C_neg, C_1, neg_mul, one_mul] using h
theorem Bd.sub [hc : Cx e] {P Q : ∀ i, (B i)[X]} (hP : Bd e P) (hQ : Bd e Q) : Bd e fun i => P i - Q i := by
  simp only [sub_eq_add_neg]; exact hP.add hQ.neg
theorem Bd.pow [hc : Cx e] {P : ∀ i, (B i)[X]} (hP : Bd e P) (n : ℕ) : Bd e fun i => P i ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using Bd.one
  | succ n ih => simpa only [pow_succ] using ih.mul hP
theorem Bd.smul [hc : Cx e] {P : ∀ i, (B i)[X]} (c : ℝ) (hP : Bd e P) : Bd e fun i => c • P i := by
  have h := (Bd.C (Be.alg e c)).mul hP
  refine (congrArg (Bd e) (funext fun i => ?_)).mp h
  ext n; simp [Algebra.smul_def]

theorem Oe.of_mul {f : ∀ i, B i} (hf : Be f) : Oe e fun i => e i * f i := by
  obtain ⟨M, h⟩ := hf
  exact ⟨M, fun i => (norm_mul_le _ _).trans (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))⟩
/-- The rows differ from their leading coefficient by `O(e)`. -/
theorem Bd.lead {P : ∀ i, (B i)[X]} (hP : Bd e P) (k : ℕ) : Oe e fun i => dval k (P i) (e i) - (P i).coeff k := by
  have h := Oe.of_mul (e := e) (hP (k + 1))
  refine (congrArg (Oe e) (funext fun i => ?_)).mp h
  rw [dval_eq k]; ring
theorem Oe.add {f g : ∀ i, B i} (hf : Oe e f) (hg : Oe e g) : Oe e fun i => f i + g i := by
  obtain ⟨M, h⟩ := hf; obtain ⟨N, h'⟩ := hg
  exact ⟨M + N, fun i => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h i) (h' i))⟩
theorem Oe.mul {f g : ∀ i, B i} (hf : Oe e f) (hg : Be g) : Oe e fun i => f i * g i := by
  obtain ⟨M, h⟩ := hf; obtain ⟨N, h'⟩ := hg
  exact ⟨M * N, fun i => (norm_mul_le _ _).trans (by
    rw [mul_right_comm]
    exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))⟩

theorem sum_bd (u : ℕ → ℕ) (hu : ∀ k, k ≤ u k) {w : ∀ i, B i} [hc : Cx e] (K : ι → ℕ) (hw : Be w) :
    Be fun i => ∑ k ∈ Finset.range (K i), (1 / (u k).factorial : ℝ) • w i ^ k := by
  obtain ⟨M, h⟩ := hw
  refine ⟨3 * Real.exp |M|, fun i => ?_⟩
  have hM : ‖w i‖ ≤ |M| := (h i).trans (le_abs_self _)
  have hp : ∀ k, ‖w i ^ k‖ ≤ 3 * |M| ^ k := by
    intro k
    induction k with
    | zero => simpa using hc.one i
    | succ k ih =>
      rw [pow_succ, pow_succ, ← mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hM (norm_nonneg _) (by positivity))
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun k => 3 * (|M| ^ k / k.factorial)) fun k _ => ?_).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (1 / (u k).factorial : ℝ) ≤ 1 / k.factorial :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le (hu k))
    calc _ ≤ (1 / k.factorial : ℝ) * (3 * |M| ^ k) := mul_le_mul h1 (hp k) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (abs_nonneg _) _) (by norm_num)
theorem Be.tE [hc : Cx e] (K : ι → ℕ) {w : ∀ i, B i} (hw : Be w) : Be fun i => tE (K i) (w i) :=
  sum_bd (e := e) (fun k => k + 3) (fun k => by omega) K hw
/-- `tE K (e v) = 1/6 + O(e)`. -/
theorem Oe.tE [hc : Cx e] (K : ι → ℕ) (hK : ∀ i, 4 ≤ K i) {v : ∀ i, B i} (hv : Be v) :
    Oe e fun i => ExA.tE (K i) (e i * v i) - algebraMap ℝ (B i) (1 / 6) := by
  have h := sum_bd (e := e) (fun k => k + 4) (fun k => by omega) (fun i => K i - 1) ((Be.ie e).mul hv)
  have h2 := Oe.of_mul (e := e) (hv.mul h)
  refine (congrArg (Oe e) (funext fun i => ?_)).mp h2
  obtain ⟨n, hn⟩ : ∃ n, K i = n + 1 := ⟨K i - 1, by have := hK i; omega⟩
  simp only [ExA.tE, hn, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ', Finset.mul_sum, Finset.mul_sum]
  have : (1 / ((0 + 3).factorial : ℝ)) • (e i * v i) ^ 0 = algebraMap ℝ (B i) (1 / 6) := by
    rw [pow_zero, Algebra.algebraMap_eq_smul_one]; norm_num [Nat.factorial]
  rw [this, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show k + 1 + 3 = k + 4 by ring, pow_succ, mul_smul_comm, mul_smul_comm]
  congr 1; ring
theorem Be.tI [hc : Cx e] (K : ι → ℕ) {w : ∀ i, B i} (hw : ∀ i, ‖w i‖ ≤ 1 / 2) : Be fun i => tI (K i) (w i) := by
  refine ⟨6, fun i => ?_⟩
  have hp : ∀ k, ‖(-w i) ^ k‖ ≤ 3 * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simpa using hc.one i
    | succ k ih =>
      rw [pow_succ, pow_succ, ← mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul ih (by rw [norm_neg]; exact hw i) (norm_nonneg _) (by positivity))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hp k).trans ?_)
  rw [← Finset.mul_sum]
  have := sum_geometric_two_le (K i)
  linarith
theorem Bd.xp [hc : Cx e] {P : ∀ i, (B i)[X]} {w : ∀ i, B i} (hP : Bd e P) (hw : Be w) : Bd e fun i => xp (P i) (w i) :=
  ((Bd.one.add hP).add ((hP.pow 2).smul _)).add ((Bd.C hw).mul (hP.pow 3))

end fam

end RowsNL

namespace RowsNL

/-! ### Coefficients 0 to 3 of a product -/

section cf

variable {B : Type*} [CommRing B]

theorem mul_c1 (P Q : B[X]) : (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := mul_coeff_one P Q
theorem mul_c2 (P Q : B[X]) : (P * Q).coeff 2 = P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]; ring
theorem mul_c3 (P Q : B[X]) : (P * Q).coeff 3 = P.coeff 0 * Q.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1
    + P.coeff 3 * Q.coeff 0 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]; ring
theorem sq_c0 (P : B[X]) : (P ^ 2).coeff 0 = P.coeff 0 ^ 2 := by rw [pow_two, mul_coeff_zero, pow_two]
theorem sq_c1 (P : B[X]) : (P ^ 2).coeff 1 = 2 * P.coeff 0 * P.coeff 1 := by rw [pow_two, mul_c1]; ring
theorem sq_c2 (P : B[X]) : (P ^ 2).coeff 2 = 2 * P.coeff 0 * P.coeff 2 + P.coeff 1 ^ 2 := by rw [pow_two, mul_c2]; ring
theorem sq_c3 (P : B[X]) : (P ^ 2).coeff 3 = 2 * P.coeff 0 * P.coeff 3 + 2 * P.coeff 1 * P.coeff 2 := by rw [pow_two, mul_c3]; ring
theorem C_c1 (a : B) : (C a).coeff 1 = 0 := by rw [coeff_C]; rfl
theorem C_c2 (a : B) : (C a).coeff 2 = 0 := by rw [coeff_C]; rfl
theorem C_c3 (a : B) : (C a).coeff 3 = 0 := by rw [coeff_C]; rfl
theorem n_c0 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : B[X]).coeff 0 = OfNat.ofNat n := by
  rw [← map_ofNat C n, coeff_C_zero]
theorem n_c1 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : B[X]).coeff 1 = 0 := by rw [← map_ofNat C n, C_c1]
theorem n_c2 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : B[X]).coeff 2 = 0 := by rw [← map_ofNat C n, C_c2]
theorem n_c3 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : B[X]).coeff 3 = 0 := by rw [← map_ofNat C n, C_c3]
theorem cu_c (P : B[X]) (n : ℕ) : (P ^ 3).coeff n = (P ^ 2 * P).coeff n := by rw [← pow_succ]
theorem qu_c (P : B[X]) (n : ℕ) : (P ^ 4).coeff n = (P ^ 2 * P ^ 2).coeff n := by rw [← pow_add]

end cf

/-- Expands the coefficients 0 to 3. -/

scoped macro "cf" "[" t:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [mul_coeff_zero, mul_c1, mul_c2, mul_c3, sq_c0, sq_c1, sq_c2, sq_c3, C_c1, C_c2, C_c3, n_c0, n_c1, n_c2, n_c3, coeff_X, coeff_one,
    coeff_X_pow, cu_c, qu_c, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff, $t,*])

namespace IA

variable {B : Type*} [CommRing B] [Algebra ℝ B] (K : ℕ) (x : IA B)

theorem sg_c0 : (IA.sg : B[X]).coeff 0 = 1 := by cf [IA.sg]
theorem sg_c1 : (IA.sg : B[X]).coeff 1 = -algebraMap ℝ B (16 / 5) := by cf [IA.sg]
theorem sg_c2 : (IA.sg : B[X]).coeff 2 = 0 := by cf [IA.sg]
theorem sg_c3 : (IA.sg : B[X]).coeff 3 = 0 := by cf [IA.sg]
theorem q_c0 : (x.q K).coeff 0 = 1 := by cf [IA.q, IA.q0, xp]
theorem q_c1 : (x.q K).coeff 1 = -1 := by cf [IA.q, IA.q0, xp]
theorem q_c2 : (x.q K).coeff 2 = algebraMap ℝ B (1 / 2) + x.Q := by cf [IA.q, IA.q0, xp, Algebra.smul_def]
theorem Fi_c0 : (x.Fi K).coeff 0 = 1 := by cf [IA.Fi, IA.up, xp]
theorem Fi_c1 : (x.Fi K).coeff 1 = -2 * x.U0 := by cf [IA.Fi, IA.up, xp]
theorem Fi_c2 : (x.Fi K).coeff 2 = -2 * x.U1 + 2 * x.U0 ^ 2 := by cf [IA.Fi, IA.up, xp]; algebra
theorem k2_c0 : (x.k2 K).coeff 0 = 1 := by cf [IA.k2, xp]
theorem k2_c1 : (x.k2 K).coeff 1 = 0 := by cf [IA.k2, xp]
theorem k2_c2 : (x.k2 K).coeff 2 = 2 * x.kh := by cf [IA.k2, xp]
theorem D_c0 : x.D.coeff 0 = 1 := by cf [IA.D]
theorem D_c1 : x.D.coeff 1 = 0 := by cf [IA.D]
theorem Di_c0 : (x.Di K).coeff 0 = 1 := by cf [IA.Di]

theorem A1_c0 : (x.A1 K).coeff 0 = x.ch * x.L1 := by cf [IA.A1]
theorem St_c2 : (x.St K).coeff 2 = -algebraMap ℝ B (48 / 5) - 12 - 18 * x.U0 := by
  cf [IA.St, sg_c0, sg_c1, q_c0, q_c1, Fi_c0, Fi_c1, k2_c0, k2_c1]; algebra
theorem St_c3 : (x.St K).coeff 3 = 3 * (2 * x.kh + algebraMap ℝ B (16 / 5) * (4 + 6 * x.U0) + 4 * x.Q + 4 - 6 * x.U1 + 16 * x.U0 + 14 * x.U0 ^ 2) := by
  cf [IA.St, sg_c0, sg_c1, sg_c2, q_c0, q_c1, q_c2, Fi_c0, Fi_c1, Fi_c2, k2_c0, k2_c1, k2_c2]; algebra
theorem P1_c0 : (x.P1 K).coeff 0 = x.Lc + x.ch * x.L1 * x.Lp - x.Qp := by
  cf [IA.P1, sg_c0, q_c0, Fi_c0, k2_c0, D_c0, A1_c0]; algebra
theorem P2_c0 : (x.P2 K).coeff 0 = x.La - 12 * (x.cs * x.ch * x.L1) := by
  cf [IA.P2, sg_c0, q_c0, Fi_c0, k2_c0]; algebra
theorem P3_c2 {r : B} (h : x.Std r) : (x.P3 K).coeff 2 = x.Lb + 6 * r - 6 := by
  have hr : r = 2 * x.U0 + 3 := by rw [h.U0]; ring
  rw [hr]
  cf [IA.P3, sg_c0, sg_c1, q_c0, q_c1, Fi_c0, Fi_c1, k2_c0, k2_c1, D_c0, D_c1]; algebra
theorem P4_c2 {r : B} (h : x.Std r) : (x.P4 K).coeff 2 = 2 * x.Lk + 8 * r - 6 := by
  have hr : r = 2 * x.U0 + 3 := by rw [h.U0]; ring
  cf [IA.P4, St_c2, sg_c0, sg_c1, q_c0, q_c1, Fi_c0, Fi_c1, k2_c0, k2_c1, h.g00]
  rw [hr]; algebra
theorem P5_c3 {r : B} (h : x.Std r) : (x.P5 K).coeff 3 = x.Lu - 12 * x.Q + x.gbU0 - 6 * x.kh + algebraMap ℝ B (27 / 5)
    + algebraMap ℝ B (132 / 5) * r - algebraMap ℝ B (93 / 5) * r ^ 2 := by
  have hr : r = 2 * x.U0 + 3 := by rw [h.U0]; ring
  have h1 : x.U1 = algebraMap ℝ B (1 / 20) * (18 * r - 9 * r ^ 2 - 9) := by rw [← h.U1]; algebra
  cf [IA.P5, St_c3, Di_c0]
  rw [h1, hr]; algebra

end IA

namespace BA

variable {B : Type*} [CommRing B] [Algebra ℝ B] (K : ℕ) (x : BA B)

/-- The three arguments of `tE` on `S`. -/
def w0 : B := tE K (-x.e)
def w1 : B := tE K (-2 * x.e + 2 * x.e ^ 3 * x.u)
def w2 : B := tE K (2 * x.e - 2 * x.e ^ 3 * x.u)
theorem p1_c0 : x.p1.coeff 0 = 1 := by cf [BA.p1]
theorem p1_c1 : x.p1.coeff 1 = 0 := by cf [BA.p1]
theorem p1_c2 : x.p1.coeff 2 = x.p1' := by cf [BA.p1]

theorem p2_c0 : x.p2.coeff 0 = 1 := by cf [BA.p2]
theorem p2_c1 : x.p2.coeff 1 = 0 := by cf [BA.p2]
theorem p2_c2 : x.p2.coeff 2 = x.p2' := by cf [BA.p2]
theorem p2_c3 : x.p2.coeff 3 = 0 := by cf [BA.p2]
theorem q1_c0 : x.q1.coeff 0 = 1 := by cf [BA.q1]
theorem q1_c1 : x.q1.coeff 1 = 0 := by cf [BA.q1]
theorem q1_c2 : x.q1.coeff 2 = x.q1' := by cf [BA.q1]
theorem q1_c3 : x.q1.coeff 3 = 0 := by cf [BA.q1]
theorem q2_c0 : x.q2.coeff 0 = 1 := by cf [BA.q2]
theorem q2_c1 : x.q2.coeff 1 = 0 := by cf [BA.q2]
theorem q2_c2 : x.q2.coeff 2 = x.q2' := by cf [BA.q2]
theorem ro_c0 : x.ro.coeff 0 = 1 := by cf [BA.ro]
theorem ro_c1 : x.ro.coeff 1 = 0 := by cf [BA.ro]
theorem ro_c2 : x.ro.coeff 2 = x.rr := by cf [BA.ro]
theorem ro_c3 : x.ro.coeff 3 = 0 := by cf [BA.ro]
theorem Psq_c0 : x.Psq.coeff 0 = algebraMap ℝ B (1 / 4) * (x.Ti + 2 + x.T) := by cf [BA.Psq, BA.hf, p1_c0, p2_c0]
theorem Psq_c1 : x.Psq.coeff 1 = 0 := by cf [BA.Psq, BA.hf, p1_c0, p2_c0, p1_c1, p2_c1]

theorem Q_c0 : x.Q.coeff 0 = 1 := by cf [BA.Q, BA.hf]
theorem VQ_c0 : x.VQ.coeff 0 = 0 := by cf [BA.VQ, BA.hf]
theorem t_c0 : x.t.coeff 0 = 1 := by cf [BA.t, ro_c0]
theorem t_c1 : x.t.coeff 1 = 0 := by cf [BA.t, ro_c0, ro_c1]
theorem t_c2 : x.t.coeff 2 = 2 * x.rr := by cf [BA.t, ro_c0, ro_c1, ro_c2]
theorem t_c3 : x.t.coeff 3 = 0 := by cf [BA.t, ro_c0, ro_c1, ro_c2, ro_c3]
theorem hf_c0 (c : ℝ) : (BA.hf c : B[X]).coeff 0 = algebraMap ℝ B c := by rw [BA.hf, coeff_C_zero]
theorem hf_c1 (c : ℝ) : (BA.hf c : B[X]).coeff 1 = 0 := C_c1 _

theorem E_c0 : x.E.coeff 0 = 1 := by cf [BA.E, t_c0]
theorem Z_c0 : x.Z.coeff 0 = 1 := by cf [BA.Z, t_c0, p1_c0, p2_c0]; algebra
theorem Z_c1 : x.Z.coeff 1 = 0 := by cf [BA.Z, t_c0, t_c1, p1_c0, p2_c0, p1_c1, p2_c1]
theorem Z_c2 : x.Z.coeff 2 = 4 * x.rr + algebraMap ℝ B (Spin.j ^ 2 - 1) - x.p1' - x.p2' := by
  cf [BA.Z, t_c0, t_c1, t_c2, p1_c0, p2_c0, p1_c1, p2_c1, p1_c2, p2_c2, hf_c0]; algebra
theorem VP_c0 : x.VP.coeff 0 = algebraMap ℝ B (1 / 2) * (x.Ti + 1) := by cf [BA.VP, hf_c0, p1_c0, p2_c0, q1_c0]
theorem VP_c1 : x.VP.coeff 1 = 0 := by cf [BA.VP, hf_c0, hf_c1, p1_c0, p2_c0, q1_c0, p1_c1, p2_c1, q1_c1]
theorem S1_c0 : x.S1.coeff 0 = 1 := by cf [BA.S1, t_c0, q1_c0, p2_c0]
theorem S1_c1 : x.S1.coeff 1 = 0 := by cf [BA.S1, t_c0, q1_c0, p2_c0, t_c1, q1_c1, p2_c1]
theorem S1_c2 : x.S1.coeff 2 = 2 * x.rr + x.q1' + x.p2' + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.Ti + 1)) := by
  cf [BA.S1, t_c0, q1_c0, p2_c0, t_c1, q1_c1, p2_c1, t_c2, q1_c2, p2_c2, hf_c0, VP_c0]; algebra
theorem S1_c3 : x.S1.coeff 3 = 0 := by
  cf [BA.S1, t_c0, q1_c0, p2_c0, t_c1, q1_c1, p2_c1, t_c2, q1_c2, p2_c2, t_c3, q1_c3, p2_c3, hf_c0, hf_c1, VP_c0, VP_c1]
theorem N_c0 : x.N.coeff 0 = 1 := by cf [BA.N, t_c0]
theorem N_c1 : x.N.coeff 1 = 0 := by cf [BA.N, t_c0, t_c1]
theorem N_c2 : x.N.coeff 2 = 4 * x.rr - 1 + algebraMap ℝ B (Spin.j ^ 2) * (algebraMap ℝ B (1 / 4) * (x.Ti + 2 + x.T)) := by
  cf [BA.N, t_c0, t_c1, t_c2, Psq_c0, hf_c0]; algebra
theorem N_c3 : x.N.coeff 3 = 0 := by cf [BA.N, t_c0, t_c1, t_c2, t_c3, Psq_c0, Psq_c1, hf_c0, hf_c1]
theorem N2_c0 : x.N2.coeff 0 = 1 := by cf [BA.N2, E_c0]
theorem D_c0 : x.D.coeff 0 = 1 := by cf [BA.D, t_c0, ro_c0]
theorem D_c1 : x.D.coeff 1 = 2 := by cf [BA.D, t_c0, t_c1, ro_c0, ro_c1]
theorem D_c2 : x.D.coeff 2 = 4 * x.rr + 1 + algebraMap ℝ B (Spin.j ^ 2) * (algebraMap ℝ B (1 / 4) * (x.Ti + 2 + x.T)) := by
  cf [BA.D, t_c0, t_c1, t_c2, ro_c0, ro_c1, ro_c2, Psq_c0, hf_c0]; algebra
theorem D_c3 : x.D.coeff 3 = 6 * x.rr := by
  cf [BA.D, t_c0, t_c1, t_c2, t_c3, ro_c0, ro_c1, ro_c2, ro_c3, Psq_c0, Psq_c1, hf_c0, hf_c1]; algebra
theorem VN_c3 : x.VN.coeff 3 = 0 := by
  cf [BA.VN, t_c0, t_c1, t_c2, t_c3, S1_c0, S1_c1, S1_c2, S1_c3, VP_c0, VP_c1, Z_c0, Z_c1, hf_c0, hf_c1]
theorem VD_c0 : x.VD.coeff 0 = 2 := by cf [BA.VD, t_c0, S1_c0]
theorem VD_c1 : x.VD.coeff 1 = 3 := by cf [BA.VD, t_c0, t_c1, S1_c0, S1_c1, ro_c0]
theorem VD_c2 : x.VD.coeff 2 = 4 * x.rr + 1 + 2 * (2 * x.rr + x.q1' + x.p2' + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.Ti + 1)))
    + algebraMap ℝ B (Spin.j ^ 2) * (algebraMap ℝ B (1 / 2) * (x.Ti + 1)) := by
  cf [BA.VD, t_c0, t_c1, t_c2, S1_c0, S1_c1, S1_c2, ro_c0, ro_c1, VP_c0, Z_c0, hf_c0]; algebra
theorem VD_c3 : x.VD.coeff 3 = 3 * x.rr + 3 * (2 * x.rr + x.q1' + x.p2' + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.Ti + 1))) := by
  cf [BA.VD, t_c0, t_c1, t_c2, t_c3, S1_c0, S1_c1, S1_c2, S1_c3, ro_c0, ro_c1, ro_c2, VP_c0, VP_c1, Z_c0, Z_c1, hf_c0, hf_c1]; algebra
theorem Fs_c0 : (x.Fs K).coeff 0 = 1 := by cf [BA.Fs, xp]
theorem Fs_c1 : (x.Fs K).coeff 1 = -2 := by cf [BA.Fs, xp]
theorem Fs_c2 : (x.Fs K).coeff 2 = 2 := by cf [BA.Fs, xp]; algebra
theorem Fs_c3 : (x.Fs K).coeff 3 = 2 * x.u - 8 * w1 K x := by rw [w1]; cf [BA.Fs, xp]; algebra
theorem Fsi_c0 : (x.Fsi K).coeff 0 = 1 := by cf [BA.Fsi, xp]
theorem Fsi_c1 : (x.Fsi K).coeff 1 = 2 := by cf [BA.Fsi, xp]
theorem Fsi_c2 : (x.Fsi K).coeff 2 = 2 := by cf [BA.Fsi, xp]; algebra
theorem Fsi_c3 : (x.Fsi K).coeff 3 = -2 * x.u + 8 * w2 K x := by rw [w2]; cf [BA.Fsi, xp]; algebra
theorem rowr_c0 : x.rowr.coeff 0 = 2 * x.rr - x.p1' - x.p2' + algebraMap ℝ B (Spin.j ^ 2 - 1) * x.y := by
  cf [BA.rowr, BA.y, t_c0, Psq_c0, hf_c0]; algebra
theorem rowα_c0 : x.rowα.coeff 0 = x.al + 2 * algebraMap ℝ B Spin.j := by cf [BA.rowα, N2_c0, ro_c0, Q_c0, hf_c0]
theorem rowVα_c0 : x.rowVα.coeff 0 = x.Va + 2 * x.al + algebraMap ℝ B Spin.j := by
  cf [BA.rowVα, N2_c0, ro_c0, Q_c0, VQ_c0, Z_c0, E_c0, S1_c0, hf_c0]; algebra
theorem rowF_c3 : (x.rowF K).coeff 3 = 2 * x.u - 2 * x.rr - algebraMap ℝ B (1 / 3) - algebraMap ℝ B (1 / 2) * (x.T + x.Ti)
    - algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.T + x.Ti + 2)) + (w1 K x - algebraMap ℝ B (1 / 6)) * (-8) := by
  cf [BA.rowF, Fs_c0, Fs_c1, Fs_c2, Fs_c3, D_c0, D_c1, D_c2, D_c3, N_c3]; algebra
theorem rowVF_c3 : (x.rowVF K).coeff 3 = 2 * x.Vu + 4 * x.u - x.rr - x.p2' - x.q1' - algebraMap ℝ B (1 / 6)
    + algebraMap ℝ B (1 / 4) * x.T - algebraMap ℝ B (3 / 4) * x.Ti
    + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.T - 2 * x.Ti - 1)) + (w1 K x - algebraMap ℝ B (1 / 6)) * (-16) := by
  cf [BA.rowVF, BA.y, Fs_c0, Fs_c1, Fs_c2, Fs_c3, D_c0, D_c1, D_c2, D_c3, VD_c0, VD_c1, VD_c2, VD_c3, VN_c3, Z_c0, Z_c1, Z_c2, rowr_c0]; algebra
theorem rowκ_c2 : (x.rowκ K).coeff 2 = 2 * x.ka - x.q1' - x.q2' + algebraMap ℝ B (3 / 2) - algebraMap ℝ B (1 / 4) * (x.T + x.Ti) := by
  cf [BA.rowκ, xp, hf_c0, t_c0, t_c1, t_c2, Psq_c0, N_c0, N_c1, N_c2, q1_c0, q1_c1, q1_c2, q2_c0, q2_c1, q2_c2]; algebra
theorem rowp_c3 : (x.rowp K).coeff 3 = 2 * (x.th - x.u) + (w2 K x - algebraMap ℝ B (1 / 6)) * 8
    + (w0 K x - algebraMap ℝ B (1 / 6)) * (-2) := by
  rw [w0]
  cf [BA.rowp, xp, BA.hf, Fsi_c0, Fsi_c1, Fsi_c2, Fsi_c3, IA.sg_c0, IA.sg_c1, IA.sg_c2, IA.sg_c3]; algebra
/-- The factor `mRi` as a polynomial. -/
def Pm : B[X] := x.Fs K * xp (-2 * X ^ 2 * (BA.hf (1 / 2) + C x.ka)) (tE K (-2 * x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.ka)))
  * (1 - X ^ 2 * C ((algebraMap ℝ B (1 / 2) + x.bh) * tI K (x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.bh)))) ^ 2
theorem Pm_c0 : (Pm K x).coeff 0 = 1 := by cf [Pm, xp, BA.hf, Fs_c0]
theorem Pm_ev : dval 0 (Pm K x) x.e = x.mRi K := by
  rw [dval_zero, Pm, BA.mRi]
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C]; ring

end BA

end RowsNL

namespace RowsNL

/-! ### The rows commute with homomorphisms -/

/-- Moves `pm φ` and `φ` to the entries. -/

scoped macro "pmap" "[" t:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat, map_smul, pm_C, pm_X, xp_map, tE_map, tI_map, AlgHom.commutes, $t,*])

section

variable {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (K : ℕ)

section

variable (x : IA B)

theorem IA.map_pr : (x.map φ).e = φ x.e ∧ (x.map φ).cs = φ x.cs ∧ (x.map φ).y = φ x.y ∧ (x.map φ).U0 = φ x.U0 ∧ (x.map φ).U1 = φ x.U1 ∧ (x.map φ).u = φ x.u ∧ (x.map φ).bh = φ x.bh ∧ (x.map φ).kh = φ x.kh ∧ (x.map φ).al = φ x.al ∧ (x.map φ).ch = φ x.ch ∧ (x.map φ).L1 = φ x.L1 ∧ (x.map φ).Lp = φ x.Lp ∧ (x.map φ).Q = φ x.Q ∧ (x.map φ).Qp = φ x.Qp ∧ (x.map φ).J = φ x.J ∧ (x.map φ).I2 = φ x.I2 ∧ (x.map φ).th = φ x.th ∧ (x.map φ).gaU0 = φ x.gaU0 ∧ (x.map φ).gaU1 = φ x.gaU1 ∧ (x.map φ).gau = φ x.gau ∧ (x.map φ).gab = φ x.gab ∧ (x.map φ).gbU0 = φ x.gbU0 ∧ (x.map φ).gbU1 = φ x.gbU1 ∧ (x.map φ).gbu = φ x.gbu ∧ (x.map φ).gcb = φ x.gcb ∧ (x.map φ).g00 = φ x.g00 ∧ (x.map φ).g01 = φ x.g01 ∧ (x.map φ).g0u = φ x.g0u ∧ (x.map φ).g11 = φ x.g11 ∧ (x.map φ).g1u = φ x.g1u ∧ (x.map φ).guu = φ x.guu ∧ (x.map φ).Gya = φ x.Gya ∧ (x.map φ).Gyc = φ x.Gyc ∧ (x.map φ).yU0 = φ x.yU0 ∧ (x.map φ).yU1 = φ x.yU1 ∧ (x.map φ).yu = φ x.yu ∧ (x.map φ).yb = φ x.yb ∧ (x.map φ).LU0 = φ x.LU0 ∧ (x.map φ).LU1 = φ x.LU1 ∧ (x.map φ).Lu = φ x.Lu ∧ (x.map φ).Lb = φ x.Lb ∧ (x.map φ).Lk = φ x.Lk ∧ (x.map φ).La = φ x.La ∧ (x.map φ).Lc = φ x.Lc :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem IA.sg_map : pm φ IA.sg = IA.sg := by pmap [IA.sg]
theorem IA.upv_map : φ x.upv = (x.map φ).upv := by pmap [IA.upv, IA.map_pr]
theorem IA.up_map : pm φ x.up = (x.map φ).up := by pmap [IA.up, IA.map_pr]
theorem IA.q0_map : pm φ (x.q0 K) = (x.map φ).q0 K := by pmap [IA.q0, IA.map_pr]
theorem IA.q_map : pm φ (x.q K) = (x.map φ).q K := by pmap [IA.q, IA.q0_map, IA.map_pr]
theorem IA.I1_map : pm φ (x.I1 K) = (x.map φ).I1 K := by pmap [IA.I1, IA.q0_map, IA.map_pr]
theorem IA.Fi_map : pm φ (x.Fi K) = (x.map φ).Fi K := by pmap [IA.Fi, IA.up_map, IA.upv_map, IA.map_pr]
theorem IA.F_map : pm φ (x.F K) = (x.map φ).F K := by pmap [IA.F, IA.up_map, IA.upv_map, IA.map_pr]
theorem IA.k2_map : pm φ (x.k2 K) = (x.map φ).k2 K := by pmap [IA.k2, IA.map_pr]
theorem IA.D_map : pm φ x.D = (x.map φ).D := by pmap [IA.D, IA.map_pr]
theorem IA.Di_map : pm φ (x.Di K) = (x.map φ).Di K := by pmap [IA.Di, IA.map_pr]
theorem IA.A1_map : pm φ (x.A1 K) = (x.map φ).A1 K := by pmap [IA.A1, IA.q_map, IA.map_pr]
theorem IA.A2_map : pm φ (x.A2 K) = (x.map φ).A2 K := by pmap [IA.A2, IA.I1_map, IA.map_pr]
theorem IA.St_map : pm φ (x.St K) = (x.map φ).St K := by
  pmap [IA.St, IA.sg_map, IA.q_map, IA.I1_map, IA.Fi_map, IA.k2_map, IA.Di_map, IA.map_pr]
theorem IA.P1_map : pm φ (x.P1 K) = (x.map φ).P1 K := by
  pmap [IA.P1, IA.sg_map, IA.q_map, IA.I1_map, IA.Fi_map, IA.k2_map, IA.D_map, IA.Di_map, IA.A1_map, IA.A2_map, IA.map_pr]
theorem IA.P2_map : pm φ (x.P2 K) = (x.map φ).P2 K := by
  pmap [IA.P2, IA.sg_map, IA.q_map, IA.I1_map, IA.Fi_map, IA.k2_map, IA.D_map, IA.Di_map, IA.A1_map, IA.A2_map, IA.map_pr]
theorem IA.P3_map : pm φ (x.P3 K) = (x.map φ).P3 K := by
  pmap [IA.P3, IA.sg_map, IA.q_map, IA.I1_map, IA.Fi_map, IA.k2_map, IA.D_map, IA.Di_map, IA.A1_map, IA.A2_map, IA.map_pr]
theorem IA.P4_map : pm φ (x.P4 K) = (x.map φ).P4 K := by
  pmap [IA.P4, IA.St_map, IA.sg_map, IA.q_map, IA.I1_map, IA.F_map, IA.Fi_map, IA.k2_map, IA.D_map, IA.Di_map, IA.A1_map, IA.A2_map, IA.map_pr]
theorem IA.P5_map : pm φ (x.P5 K) = (x.map φ).P5 K := by
  pmap [IA.P5, IA.St_map, IA.F_map, IA.Di_map, IA.map_pr]

end

section

variable (x : BA B)

theorem BA.map_pr : (x.map φ).e = φ x.e ∧ (x.map φ).cs = φ x.cs ∧ (x.map φ).T = φ x.T ∧ (x.map φ).Ti = φ x.Ti ∧ (x.map φ).p1' = φ x.p1' ∧ (x.map φ).p2' = φ x.p2' ∧ (x.map φ).q1' = φ x.q1' ∧ (x.map φ).q2' = φ x.q2' ∧ (x.map φ).rr = φ x.rr ∧ (x.map φ).bh = φ x.bh ∧ (x.map φ).Vbh = φ x.Vbh ∧ (x.map φ).u = φ x.u ∧ (x.map φ).Vu = φ x.Vu ∧ (x.map φ).ka = φ x.ka ∧ (x.map φ).al = φ x.al ∧ (x.map φ).Va = φ x.Va ∧ (x.map φ).Xx = φ x.Xx ∧ (x.map φ).th = φ x.th :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem BA.hf_map (c : ℝ) : pm φ (BA.hf c) = BA.hf c := by pmap [BA.hf]
theorem BA.p1_map : pm φ x.p1 = (x.map φ).p1 := by pmap [BA.p1, BA.map_pr]
theorem BA.p2_map : pm φ x.p2 = (x.map φ).p2 := by pmap [BA.p2, BA.map_pr]
theorem BA.q1_map : pm φ x.q1 = (x.map φ).q1 := by pmap [BA.q1, BA.map_pr]
theorem BA.q2_map : pm φ x.q2 = (x.map φ).q2 := by pmap [BA.q2, BA.map_pr]
theorem BA.ro_map : pm φ x.ro = (x.map φ).ro := by pmap [BA.ro, BA.map_pr]
theorem BA.Psq_map : pm φ x.Psq = (x.map φ).Psq := by pmap [BA.Psq, BA.hf_map, BA.p1_map, BA.p2_map, BA.map_pr]
theorem BA.yQ2_map : pm φ x.yQ2 = (x.map φ).yQ2 := by pmap [BA.yQ2, BA.hf_map, BA.p1_map, BA.p2_map, BA.map_pr]
theorem BA.Q_map : pm φ x.Q = (x.map φ).Q := by pmap [BA.Q, BA.hf_map, BA.map_pr]
theorem BA.VQ_map : pm φ x.VQ = (x.map φ).VQ := by pmap [BA.VQ, BA.hf_map, BA.map_pr]
theorem BA.t_map : pm φ x.t = (x.map φ).t := by pmap [BA.t, BA.ro_map]
theorem BA.E_map : pm φ x.E = (x.map φ).E := by pmap [BA.E, BA.t_map, BA.hf_map]
theorem BA.Z_map : pm φ x.Z = (x.map φ).Z := by pmap [BA.Z, BA.t_map, BA.hf_map, BA.p1_map, BA.p2_map]
theorem BA.VP_map : pm φ x.VP = (x.map φ).VP := by pmap [BA.VP, BA.hf_map, BA.p1_map, BA.p2_map, BA.q1_map, BA.map_pr]
theorem BA.Vy_map : pm φ x.Vy = (x.map φ).Vy := by pmap [BA.Vy, BA.hf_map, BA.p1_map, BA.p2_map, BA.q1_map, BA.map_pr]
theorem BA.S1_map : pm φ x.S1 = (x.map φ).S1 := by pmap [BA.S1, BA.t_map, BA.hf_map, BA.p2_map, BA.q1_map, BA.VP_map]
theorem BA.N_map : pm φ x.N = (x.map φ).N := by pmap [BA.N, BA.t_map, BA.hf_map, BA.Psq_map]
theorem BA.D_map : pm φ x.D = (x.map φ).D := by pmap [BA.D, BA.t_map, BA.hf_map, BA.ro_map, BA.Psq_map]
theorem BA.VN_map : pm φ x.VN = (x.map φ).VN := by pmap [BA.VN, BA.t_map, BA.hf_map, BA.S1_map, BA.VP_map, BA.Z_map]
theorem BA.VD_map : pm φ x.VD = (x.map φ).VD := by pmap [BA.VD, BA.t_map, BA.hf_map, BA.ro_map, BA.S1_map, BA.VP_map, BA.Z_map]
theorem BA.N2_map : pm φ x.N2 = (x.map φ).N2 := by pmap [BA.N2, BA.E_map, BA.hf_map, BA.yQ2_map]
theorem BA.Fs_map : pm φ (x.Fs K) = (x.map φ).Fs K := by pmap [BA.Fs, BA.map_pr]
theorem BA.Fsi_map : pm φ (x.Fsi K) = (x.map φ).Fsi K := by pmap [BA.Fsi, BA.map_pr]
theorem BA.y_map : φ x.y = (x.map φ).y := by pmap [BA.y, BA.map_pr]
theorem BA.rowr_map : pm φ x.rowr = (x.map φ).rowr := by pmap [BA.rowr, BA.t_map, BA.hf_map, BA.Psq_map, BA.map_pr]
theorem BA.rowα_map : pm φ x.rowα = (x.map φ).rowα := by pmap [BA.rowα, BA.N2_map, BA.hf_map, BA.ro_map, BA.Q_map, BA.map_pr]
theorem BA.rowVα_map : pm φ x.rowVα = (x.map φ).rowVα := by
  pmap [BA.rowVα, BA.N2_map, BA.E_map, BA.S1_map, BA.Vy_map, BA.Z_map, BA.hf_map, BA.ro_map, BA.Q_map, BA.VQ_map, BA.map_pr]
theorem BA.rowF_map : pm φ (x.rowF K) = (x.map φ).rowF K := by pmap [BA.rowF, BA.N_map, BA.D_map, BA.Fs_map]
theorem BA.rowVF_map : pm φ (x.rowVF K) = (x.map φ).rowVF K := by
  pmap [BA.rowVF, BA.D_map, BA.VD_map, BA.VN_map, BA.Fs_map, BA.Z_map, BA.rowr_map, BA.map_pr]
theorem BA.rowκ_map : pm φ (x.rowκ K) = (x.map φ).rowκ K := by
  pmap [BA.rowκ, BA.N_map, BA.t_map, BA.Psq_map, BA.hf_map, BA.q1_map, BA.q2_map, BA.map_pr]
theorem BA.rowp_map : pm φ (x.rowp K) = (x.map φ).rowp K := by
  pmap [BA.rowp, IA.sg_map, BA.Fs_map, BA.Fsi_map, BA.y_map, BA.map_pr]
theorem BA.mRi_map : φ (x.mRi K) = (x.map φ).mRi K := by
  have h : φ x.e = (x.map φ).e := rfl
  unfold BA.mRi
  rw [map_mul, map_mul, ← pm_eval, ← pm_eval, BA.Fs_map, h]
  pmap [BA.hf_map, BA.map_pr]

end

end

theorem v5 {α : Type*} (a b c d f : α) : (![a, b, c, d, f] : Fin 5 → α) 0 = a ∧ (![a, b, c, d, f] : Fin 5 → α) 1 = b ∧
    (![a, b, c, d, f] : Fin 5 → α) 2 = c ∧ (![a, b, c, d, f] : Fin 5 → α) 3 = d ∧ (![a, b, c, d, f] : Fin 5 → α) 4 = f :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem v7 {α : Type*} (a b c d f g h : α) : (![a, b, c, d, f, g, h] : Fin 7 → α) 0 = a ∧ (![a, b, c, d, f, g, h] : Fin 7 → α) 1 = b ∧
    (![a, b, c, d, f, g, h] : Fin 7 → α) 2 = c ∧ (![a, b, c, d, f, g, h] : Fin 7 → α) 3 = d ∧
    (![a, b, c, d, f, g, h] : Fin 7 → α) 4 = f ∧ (![a, b, c, d, f, g, h] : Fin 7 → α) 5 = g ∧
    (![a, b, c, d, f, g, h] : Fin 7 → α) 6 = h := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem v5m {α β : Type*} (g : α → β) (a b c d f : α) (a' b' c' d' f' : β) (ha : g a = a') (hb : g b = b') (hc : g c = c')
    (hd : g d = d') (hf : g f = f') (i : Fin 5) : (![a', b', c', d', f'] : Fin 5 → β) i = g ((![a, b, c, d, f] : Fin 5 → α) i) := by
  subst ha hb hc hd hf; fin_cases i <;> rfl
theorem v7m {α β : Type*} (g : α → β) (a b c d f r s : α) (a' b' c' d' f' r' s' : β) (ha : g a = a') (hb : g b = b') (hc : g c = c')
    (hd : g d = d') (hf : g f = f') (hr : g r = r') (hs : g s = s') (i : Fin 7) :
    (![a', b', c', d', f', r', s'] : Fin 7 → β) i = g ((![a, b, c, d, f, r, s] : Fin 7 → α) i) := by
  subst ha hb hc hd hf hr hs; fin_cases i <;> rfl

end RowsNL

/-- The rows commute with homomorphisms. -/
theorem IA.rows_map {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (K : ℕ) (x : IA B)
    (i : Fin 5) : (x.map φ).rows K i = φ (x.rows K i) := by
  have he : (x.map φ).e = φ x.e := rfl
  delta IA.rows
  refine RowsNL.v5m φ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ i
  · rw [RowsNL.dval_map, RowsNL.IA.P1_map, he]
  · rw [RowsNL.dval_map, RowsNL.IA.P2_map, he]
  · rw [RowsNL.dval_map, RowsNL.IA.P3_map, he]
  · rw [RowsNL.dval_map, RowsNL.IA.P4_map, he]
  · rw [RowsNL.dval_map, RowsNL.IA.P5_map, he]
/-- The rows on `S` commute with homomorphisms. -/
theorem BA.rows_map {B B' : Type} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (K : ℕ) (x : BA B)
    (ep : B) (i : Fin 7) : (x.map φ).rows K (φ ep) i = φ (x.rows K ep i) := by
  have he : (x.map φ).e = φ x.e := rfl
  delta BA.rows
  refine RowsNL.v7m φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i
  · rw [RowsNL.dval_map, RowsNL.BA.rowr_map, he]
  · rw [RowsNL.dval_map, RowsNL.BA.rowα_map, he]
  · rw [RowsNL.dval_map, RowsNL.BA.rowVα_map, he]
  · rw [RowsNL.dval_map, RowsNL.BA.rowF_map, he]
  · rw [RowsNL.dval_map, RowsNL.BA.rowVF_map, he]
  · rw [RowsNL.dval_map, RowsNL.BA.rowκ_map, he]
  · rw [map_sub, map_mul, map_mul, map_mul, map_pow, RowsNL.dval_map, RowsNL.BA.rowp_map, RowsNL.BA.mRi_map, RowsNL.BA.y_map, he]
    rfl

namespace RowsNL

/-- Bounds of polynomial expressions from bounds of the factors (in the context); the argument is `e`. -/

scoped syntax "bdd" term:max : tactic

macro_rules | `(tactic| bdd $e) => `(tactic| repeat' (first
  | with_reducible assumption
  | with_reducible exact Bd.X | with_reducible exact Bd.one | with_reducible exact Bd.num _
  | with_reducible apply Bd.add | with_reducible apply Bd.sub | with_reducible apply Bd.mul | with_reducible apply Bd.neg
  | with_reducible apply Bd.pow | with_reducible apply Bd.smul | with_reducible apply Bd.xp | with_reducible apply Bd.C
  | with_reducible exact Be.one $e | with_reducible exact Be.num $e _ | with_reducible exact Be.alg $e _ | with_reducible exact Be.ie $e
  | with_reducible apply Be.tE (e := $e) | with_reducible apply Be.add | with_reducible apply Be.sub | with_reducible apply Be.mul
  | with_reducible apply Be.neg | with_reducible apply Be.pow $e | with_reducible apply Be.smul $e))

section

variable {ι : Type*} {B : ι → Type} [∀ i, NormedCommRing (B i)] [∀ i, NormedAlgebra ℝ (B i)]

theorem small {B : Type} [NormedCommRing B] {e b : B} {Q : ℝ} (hb : ‖b‖ ≤ Q) (he : ‖e‖ ≤ 1) (h : 2 * Q * ‖e‖ ≤ 1) : ‖e ^ 2 * b‖ ≤ 1 / 2 := by
  have h1 : ‖e ^ 2 * b‖ ≤ ‖e‖ * (‖e‖ * ‖b‖) := by
    rw [pow_two, mul_assoc]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
  have h2 : ‖e‖ * ‖b‖ ≤ Q * ‖e‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have h3 : ‖e‖ * (‖e‖ * ‖b‖) ≤ 1 * (‖e‖ * ‖b‖) := mul_le_mul_of_nonneg_right he (by positivity)
  linarith

section

variable (q : ℝ) (K : ι → ℕ) (x : ∀ i, IA (B i))

theorem IA.be (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q) :
    (Be fun i => (x i).y) ∧ (Be fun i => (x i).U0) ∧ (Be fun i => (x i).U1) ∧ (Be fun i => (x i).u) ∧ (Be fun i => (x i).bh) ∧ (Be fun i => (x i).kh) ∧ (Be fun i => (x i).al) ∧ (Be fun i => (x i).ch) ∧ (Be fun i => (x i).L1) ∧ (Be fun i => (x i).Q) ∧ (Be fun i => (x i).J) ∧ (Be fun i => (x i).I2) ∧ (Be fun i => (x i).th) ∧ (Be fun i => (x i).gaU0) ∧ (Be fun i => (x i).gaU1) ∧ (Be fun i => (x i).gau) ∧ (Be fun i => (x i).gab) ∧ (Be fun i => (x i).gbU0) ∧ (Be fun i => (x i).gbU1) ∧ (Be fun i => (x i).gbu) ∧ (Be fun i => (x i).g00) ∧ (Be fun i => (x i).g01) ∧ (Be fun i => (x i).g0u) ∧ (Be fun i => (x i).g11) ∧ (Be fun i => (x i).g1u) ∧ (Be fun i => (x i).guu) ∧ (Be fun i => (x i).Gya) ∧ (Be fun i => (x i).yU0) ∧ (Be fun i => (x i).yU1) ∧ (Be fun i => (x i).yu) ∧ (Be fun i => (x i).yb) := by
  simp only [IA.All', forall_and] at h
  obtain ⟨⟨hy, hU0, hU1, hu, hbh, hkh, hal, hch, hL1, hQ, hJ, hI2, hth⟩, ⟨hgaU0, hgaU1, hgau, hgab, hgbU0, hgbU1, hgbu, hg00, hg01, hg0u, hg11, hg1u, hguu, hGya, hyU0, hyU1, hyu, hyb⟩⟩ := h
  exact ⟨⟨q, hy⟩, ⟨q, hU0⟩, ⟨q, hU1⟩, ⟨q, hu⟩, ⟨q, hbh⟩, ⟨q, hkh⟩, ⟨q, hal⟩, ⟨q, hch⟩, ⟨q, hL1⟩, ⟨q, hQ⟩, ⟨q, hJ⟩, ⟨q, hI2⟩, ⟨q, hth⟩, ⟨q, hgaU0⟩, ⟨q, hgaU1⟩, ⟨q, hgau⟩, ⟨q, hgab⟩, ⟨q, hgbU0⟩, ⟨q, hgbU1⟩, ⟨q, hgbu⟩, ⟨q, hg00⟩, ⟨q, hg01⟩, ⟨q, hg0u⟩, ⟨q, hg11⟩, ⟨q, hg1u⟩, ⟨q, hguu⟩, ⟨q, hGya⟩, ⟨q, hyU0⟩, ⟨q, hyU1⟩, ⟨q, hyu⟩, ⟨q, hyb⟩⟩
theorem IA.fac [hc : Cx fun i => (x i).e] (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q) (hs : ∀ i, 2 * (|q| + 2) * ‖(x i).e‖ ≤ 1)
    (bcs : Be fun i => (x i).cs) : (Bd (fun i => (x i).e) fun _ => IA.sg) ∧ (Bd (fun i => (x i).e) fun i => (x i).q0 (K i)) ∧ (Bd (fun i => (x i).e) fun i => (x i).q (K i)) ∧ (Bd (fun i => (x i).e) fun i => (x i).I1 (K i)) ∧ (Bd (fun i => (x i).e) fun i => (x i).Fi (K i)) ∧ (Bd (fun i => (x i).e) fun i => (x i).F (K i)) ∧ (Bd (fun i => (x i).e) fun i => (x i).k2 (K i)) ∧ (Bd (fun i => (x i).e) fun i => (x i).D) ∧ (Bd (fun i => (x i).e) fun i => (x i).Di (K i)) ∧ (Bd (fun i => (x i).e) fun i => (x i).A1 (K i)) ∧ (Bd (fun i => (x i).e) fun i => (x i).A2 (K i)) ∧ (Bd (fun i => (x i).e) fun i => (x i).St (K i)) := by
  have bt : Be fun i => tI (K i) ((x i).e ^ 2 * (x i).bh) := Be.tI (e := fun i => (x i).e) K fun i =>
    small ((h i).1.2.2.2.2.1.trans ((le_abs_self q).trans (by linarith : |q| ≤ |q| + 2))) (hc.le i) (hs i)
  obtain ⟨vy, vU0, vU1, vu, vbh, vkh, val, vch, vL1, vQ, vJ, vI2, vth, vgaU0, vgaU1, vgau, vgab, vgbU0, vgbU1, vgbu, vg00, vg01, vg0u, vg11, vg1u, vguu, vGya, vyU0, vyU1, vyu, vyb⟩ := IA.be q x h
  have be : Be fun i => (x i).e := Be.ie fun i => (x i).e
  have bup : Bd (fun i => (x i).e) fun i => (x i).up := by unfold IA.up; bdd (fun i => (x i).e)
  have bupv : Be fun i => (x i).upv := by unfold IA.upv; bdd (fun i => (x i).e)
  have bsg : Bd (fun i => (x i).e) fun i => (IA.sg : (B i)[X]) := by unfold IA.sg; bdd (fun i => (x i).e)
  have vq0 : (Bd (fun i => (x i).e) fun i => (x i).q0 (K i)) := by unfold IA.q0; bdd (fun i => (x i).e)
  have vq : (Bd (fun i => (x i).e) fun i => (x i).q (K i)) := by unfold IA.q; bdd (fun i => (x i).e)
  have vI1 : (Bd (fun i => (x i).e) fun i => (x i).I1 (K i)) := by unfold IA.I1; bdd (fun i => (x i).e)
  have vFi : (Bd (fun i => (x i).e) fun i => (x i).Fi (K i)) := by unfold IA.Fi; bdd (fun i => (x i).e)
  have vF : (Bd (fun i => (x i).e) fun i => (x i).F (K i)) := by unfold IA.F; bdd (fun i => (x i).e)
  have vk2 : (Bd (fun i => (x i).e) fun i => (x i).k2 (K i)) := by unfold IA.k2; bdd (fun i => (x i).e)
  have vD : (Bd (fun i => (x i).e) fun i => (x i).D) := by unfold IA.D; bdd (fun i => (x i).e)
  have vDi : (Bd (fun i => (x i).e) fun i => (x i).Di (K i)) := by unfold IA.Di; bdd (fun i => (x i).e)
  have vA1 : (Bd (fun i => (x i).e) fun i => (x i).A1 (K i)) := by unfold IA.A1; bdd (fun i => (x i).e)
  have vA2 : (Bd (fun i => (x i).e) fun i => (x i).A2 (K i)) := by unfold IA.A2; bdd (fun i => (x i).e)
  have vSt : (Bd (fun i => (x i).e) fun i => (x i).St (K i)) := by unfold IA.St; bdd (fun i => (x i).e)
  exact ⟨bsg, vq0, vq, vI1, vFi, vF, vk2, vD, vDi, vA1, vA2, vSt⟩
/-- `P - T` is bounded; `T` contains the values of `Lap`. -/
def BdT (e : ∀ i, B i) (T P : ∀ i, (B i)[X]) : Prop := Bd e fun i => P i - T i
theorem BdT.refl {e : ∀ i, B i} [hc : Cx e] {T : ∀ i, (B i)[X]} : BdT e T T := by
  have h : Bd e fun i => (0 : (B i)[X]) := by simpa only [sub_self] using (Bd.one (e := e)).sub Bd.one
  simpa only [BdT, sub_self] using h
theorem BdT.add {e : ∀ i, B i} {T P Q : ∀ i, (B i)[X]} (h : BdT e T P) (hQ : Bd e Q) : BdT e T fun i => P i + Q i := by
  have := Bd.add h hQ
  simpa only [BdT, sub_add_eq_add_sub] using this
theorem BdT.sub {e : ∀ i, B i} [hc : Cx e] {T P Q : ∀ i, (B i)[X]} (h : BdT e T P) (hQ : Bd e Q) : BdT e T fun i => P i - Q i := by
  have := Bd.sub h hQ
  simpa only [BdT, sub_right_comm] using this
theorem dval_deg {B : Type} [CommRing B] (T : B[X]) (k : ℕ) (h : T.natDegree ≤ k) (e : B) : dval (k + 1) T e = 0 := by
  have h1 : ∀ m, ∀ P : B[X], ∀ n, (divX^[m] P).coeff n = P.coeff (n + m) := by
    intro m; induction m with
    | zero => intro P n; rfl
    | succ m ih => intro P n; rw [Function.iterate_succ_apply, ih, coeff_divX, add_assoc]
  have h2 : divX^[k + 1] T = 0 := by
    ext n; rw [h1, coeff_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)
  unfold dval; rw [h2, eval_zero]
theorem BdT.lead {e : ∀ i, B i} [hc : Cx e] {T P : ∀ i, (B i)[X]} (h : BdT e T P) (k : ℕ) (hT : ∀ i, (T i).natDegree ≤ k) :
    Oe e fun i => dval k (P i) (e i) - (P i).coeff k := by
  have h1 := Bd.lead h k
  refine (congrArg (Oe e) (funext fun i => ?_)).mp h1
  have h2 : dval k (P i) (e i) = dval k (P i - T i) (e i) + dval k (T i) (e i) := by rw [← dval_add, sub_add_cancel]
  rw [h2, dval_eq k (T i), dval_deg _ _ (hT i), coeff_sub]; ring

/-- `O(e) + O(d)`. -/

def Oc (e d f : ∀ i, B i) : Prop := ∃ M, ∀ i, ‖f i‖ ≤ M * (‖e i‖ + ‖d i‖)

theorem Oe.oc {e d f : ∀ i, B i} (h : Oe e f) : Oc e d f := by
  obtain ⟨M, h⟩ := h
  refine ⟨|M|, fun i => (h i).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _))
theorem Oc.add {e d f g : ∀ i, B i} (h : Oc e d f) (h' : Oc e d g) : Oc e d fun i => f i + g i := by
  obtain ⟨M, h⟩ := h; obtain ⟨N, h'⟩ := h'
  exact ⟨M + N, fun i => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h i) (h' i))⟩
theorem Oc.d {e d g : ∀ i, B i} (h : Be g) : Oc e d fun i => d i * g i := by
  obtain ⟨M, h⟩ := h
  refine ⟨|M|, fun i => (norm_mul_le _ _).trans ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right ((h i).trans (le_abs_self M)) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (abs_nonneg _))

theorem IA.b235 [hc : Cx fun i => (x i).e] (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q) (hs : ∀ i, 2 * (|q| + 2) * ‖(x i).e‖ ≤ 1)
    (bcs : Be fun i => (x i).cs) :
    (BdT (fun i => (x i).e) (fun i => C (x i).La) fun i => (x i).P2 (K i)) ∧
    (BdT (fun i => (x i).e) (fun i => X ^ 2 * C (x i).Lb) fun i => (x i).P3 (K i)) ∧
    (BdT (fun i => (x i).e) (fun i => X * C (x i).LU0 + X ^ 2 * C (x i).LU1 + X ^ 3 * C (x i).Lu) fun i => (x i).P5 (K i)) := by
  obtain ⟨vy, vU0, vU1, vu, vbh, vkh, val, vch, vL1, vQ, vJ, vI2, vth, vgaU0, vgaU1, vgau, vgab, vgbU0, vgbU1, vgbu, vg00, vg01, vg0u, vg11, vg1u, vguu, vGya, vyU0, vyU1, vyu, vyb⟩ := IA.be q x h
  obtain ⟨bsg, vq0, vq, vI1, vFi, vF, vk2, vD, vDi, vA1, vA2, vSt⟩ := IA.fac q K x h hs bcs
  refine ⟨?_, ?_, ?_⟩
  · unfold IA.P2
    repeat' (first | with_reducible exact BdT.refl | with_reducible apply BdT.add | with_reducible apply BdT.sub)
    all_goals bdd (fun i => (x i).e)
  · unfold IA.P3
    repeat' (first | with_reducible exact BdT.refl | with_reducible apply BdT.add | with_reducible apply BdT.sub)
    all_goals bdd (fun i => (x i).e)
  · unfold IA.P5
    repeat' (first | with_reducible exact BdT.refl | with_reducible apply BdT.add | with_reducible apply BdT.sub)
    all_goals bdd (fun i => (x i).e)
theorem IA.b14 [hc : Cx fun i => (x i).e] (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q) (hs : ∀ i, 2 * (|q| + 2) * ‖(x i).e‖ ≤ 1)
    (bcs : Be fun i => (x i).cs) (vLp : Be fun i => (x i).Lp) (vQp : Be fun i => (x i).Qp) (vgcb : Be fun i => (x i).gcb)
    (vGyc : Be fun i => (x i).Gyc) :
    (BdT (fun i => (x i).e) (fun i => C (x i).Lc) fun i => (x i).P1 (K i)) ∧
    (BdT (fun i => (x i).e) (fun i => 2 * X ^ 2 * C (x i).Lk) fun i => (x i).P4 (K i)) := by
  obtain ⟨vy, vU0, vU1, vu, vbh, vkh, val, vch, vL1, vQ, vJ, vI2, vth, vgaU0, vgaU1, vgau, vgab, vgbU0, vgbU1, vgbu, vg00, vg01, vg0u, vg11, vg1u, vguu, vGya, vyU0, vyU1, vyu, vyb⟩ := IA.be q x h
  obtain ⟨bsg, vq0, vq, vI1, vFi, vF, vk2, vD, vDi, vA1, vA2, vSt⟩ := IA.fac q K x h hs bcs
  refine ⟨?_, ?_⟩
  · unfold IA.P1
    repeat' (first | with_reducible exact BdT.refl | with_reducible apply BdT.add | with_reducible apply BdT.sub)
    all_goals bdd (fun i => (x i).e)
  · unfold IA.P4
    repeat' (first | with_reducible exact BdT.refl | with_reducible apply BdT.add | with_reducible apply BdT.sub)
    all_goals bdd (fun i => (x i).e)

end

end

end RowsNL

namespace RowsNL

section

variable {ι : Type*} {B : ι → Type} [∀ i, NormedCommRing (B i)] [∀ i, NormedAlgebra ℝ (B i)]

section

variable (q : ℝ) (K : ι → ℕ) (x : ∀ i, IA (B i)) (r : ∀ i, B i)

theorem IA.row_eq {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] (K : ℕ) (x : IA B) (r : B) :
    (x.rows K 0 = dval 0 (x.P1 K) x.e ∧ x.rows K 1 = dval 0 (x.P2 K) x.e ∧ x.rows K 2 = dval 2 (x.P3 K) x.e ∧
      x.rows K 3 = dval 2 (x.P4 K) x.e ∧ x.rows K 4 = dval 3 (x.P5 K) x.e) ∧
    (x.lead r 0 = x.Lc + x.ch * x.L1 * x.Lp - x.Qp ∧ x.lead r 1 = x.La - 12 * x.ch * x.L1 ∧ x.lead r 2 = x.Lb + 6 * r - 6 ∧
      x.lead r 3 = 2 * x.Lk + 8 * r - 6 ∧ x.lead r 4 = x.Lu - 12 * x.Q + x.gbU0 - 6 * x.kh + algebraMap ℝ B (27 / 5)
        + algebraMap ℝ B (132 / 5) * r - algebraMap ℝ B (93 / 5) * r ^ 2) := by
  delta IA.rows IA.lead
  exact ⟨v5 _ _ _ _ _, v5 _ _ _ _ _⟩
theorem IA.l3 [hc : Cx fun i => (x i).e] (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q) (hs : ∀ i, 2 * (|q| + 2) * ‖(x i).e‖ ≤ 1)
    (bcs : Be fun i => (x i).cs) (hr : ∀ i, (x i).Std (r i)) (j : Fin 5) (hj : j = 1 ∨ j = 2 ∨ j = 4) :
    Oc (fun i => (x i).e) (fun i => (x i).cs - 1) fun i => (x i).rows (K i) j - (x i).lead (r i) j := by
  obtain ⟨vy, vU0, vU1, vu, vbh, vkh, val, vch, vL1, vQ, vJ, vI2, vth, vgaU0, vgaU1, vgau, vgab, vgbU0, vgbU1, vgbu, vg00, vg01, vg0u, vg11, vg1u, vguu, vGya, vyU0, vyU1, vyu, vyb⟩ := IA.be q x h
  obtain ⟨h2, h3, h5⟩ := IA.b235 q K x h hs bcs
  rcases hj with rfl | rfl | rfl
  · have g : Be fun i => -12 * ((x i).ch * (x i).L1) := by bdd (fun i => (x i).e)
    refine (congrArg (Oc _ _) (funext fun i => ?_)).mp ((h2.lead 0 fun i => by compute_degree).oc.add (Oc.d g))
    rw [(IA.row_eq (K i) (x i) (r i)).1.2.1, (IA.row_eq (K i) (x i) (r i)).2.2.1, IA.P2_c0]; ring
  · refine (congrArg (Oc _ _) (funext fun i => ?_)).mp (h3.lead 2 fun i => by compute_degree).oc
    rw [(IA.row_eq (K i) (x i) (r i)).1.2.2.1, (IA.row_eq (K i) (x i) (r i)).2.2.2.1, IA.P3_c2 _ _ (hr i)]
  · refine (congrArg (Oc _ _) (funext fun i => ?_)).mp (h5.lead 3 fun i => by compute_degree).oc
    rw [(IA.row_eq (K i) (x i) (r i)).1.2.2.2.2, (IA.row_eq (K i) (x i) (r i)).2.2.2.2.2, IA.P5_c3 _ _ (hr i)]
theorem IA.l2 [hc : Cx fun i => (x i).e] (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q) (hs : ∀ i, 2 * (|q| + 2) * ‖(x i).e‖ ≤ 1)
    (bcs : Be fun i => (x i).cs) (vLp : Be fun i => (x i).Lp) (vQp : Be fun i => (x i).Qp) (vgcb : Be fun i => (x i).gcb)
    (vGyc : Be fun i => (x i).Gyc) (hr : ∀ i, (x i).Std (r i)) (j : Fin 5) (hj : j = 0 ∨ j = 3) :
    Oc (fun i => (x i).e) (fun i => (x i).cs - 1) fun i => (x i).rows (K i) j - (x i).lead (r i) j := by
  obtain ⟨h1, h4⟩ := IA.b14 q K x h hs bcs vLp vQp vgcb vGyc
  rcases hj with rfl | rfl
  · refine (congrArg (Oc _ _) (funext fun i => ?_)).mp (h1.lead 0 fun i => by compute_degree).oc
    rw [(IA.row_eq (K i) (x i) (r i)).1.1, (IA.row_eq (K i) (x i) (r i)).2.1, IA.P1_c0]
  · refine (congrArg (Oc _ _) (funext fun i => ?_)).mp (h4.lead 2 fun i => by compute_degree).oc
    rw [(IA.row_eq (K i) (x i) (r i)).1.2.2.2.1, (IA.row_eq (K i) (x i) (r i)).2.2.2.2.1, IA.P4_c2 _ _ (hr i)]

end

end

/-- Rows 1 and 4 (`b`) or rows 2, 3, 5 together. -/
structure IdxI (q : ℝ) (b : Prop) : Type 1 where
  B : Type
  [i1 : NormedCommRing B]
  [i2 : NormedAlgebra ℝ B]
  K : ℕ
  x : IA B
  r : B
  one : ‖(1 : B)‖ ≤ 3
  std : x.Std r
  all : x.All' fun a => ‖a‖ ≤ q
  ex : b → ‖x.Lp‖ ≤ q ∧ ‖x.Qp‖ ≤ q ∧ ‖x.gcb‖ ≤ q ∧ ‖x.Gyc‖ ≤ q
  he : 2 * (|q| + 2) * ‖x.e‖ ≤ 1
  hcs : ‖x.cs - 1‖ ≤ 1

attribute [instance] IdxI.i1 IdxI.i2

theorem e_le {B : Type} [NormedCommRing B] {q : ℝ} {e : B} (h : 2 * (|q| + 2) * ‖e‖ ≤ 1) : ‖e‖ ≤ 1 := by
  nlinarith [norm_nonneg e, abs_nonneg q, mul_nonneg (abs_nonneg q) (norm_nonneg e)]
instance (q : ℝ) (b : Prop) : Cx fun i : IdxI q b => i.x.e := ⟨fun i => i.one, fun i => e_le i.he⟩
theorem IdxI.cs (q : ℝ) (b : Prop) : Be fun i : IdxI q b => i.x.cs := by
  have h := Be.add (f := fun i : IdxI q b => i.x.cs - 1) ⟨1, fun i => i.hcs⟩ (Be.one fun i : IdxI q b => i.x.e)
  simpa only [sub_add_cancel] using h
theorem IA.all' {B : Type} [NormedCommRing B] {x : IA B} {p : B → Prop} (h : x.All p) :
    x.All' p ∧ p x.Lp ∧ p x.Qp ∧ p x.gcb ∧ p x.Gyc := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20⟩ := h
  exact ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h13, h14, h15⟩,
    k1, k2, k3, k4, k5, k6, k7, k9, k10, k11, k12, k13, k14, k15, k17, k18, k19, k20⟩, h10, h12, k8, k16⟩
/-- A larger constant. -/
theorem up_le {a M C s t : ℝ} (h : a ≤ M * (s + t)) (hC : |M| ≤ C) (hs : 0 ≤ s) (ht : 0 ≤ t) : a ≤ C * (s + t) :=
  h.trans (mul_le_mul_of_nonneg_right ((le_abs_self M).trans hC) (add_nonneg hs ht))
theorem sm {B : Type} [NormedCommRing B] {e : B} {C D : ℝ} (h : C * ‖e‖ ≤ 1) (hD : D ≤ C) : D * ‖e‖ ≤ 1 :=
  (mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans h

end RowsNL

/-- Rows 2, 3, 5 need only the entries of `All'`. -/
theorem IA.rows_lead' (q : ℝ) : ∃ C > 0, ∀ {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (K : ℕ) (x : IA B)
    (r : B), ‖(1 : B)‖ ≤ 3 → ‖r‖ ≤ q → x.Std r → x.All' (fun a => ‖a‖ ≤ q) → C * ‖x.e‖ ≤ 1 → ‖x.cs - 1‖ ≤ 1 → 4 ≤ K →
    ∀ i, i = 1 ∨ i = 2 ∨ i = 4 → ‖x.rows K i - x.lead r i‖ ≤ C * (‖x.e‖ + ‖x.cs - 1‖) := by
  have key := fun j hj => RowsNL.IA.l3 q (fun i : RowsNL.IdxI q False => i.K) (fun i => i.x) (fun i => i.r) (fun i => i.all) (fun i => i.he)
    (RowsNL.IdxI.cs q False) (fun i => i.std) j hj
  obtain ⟨M1, h1⟩ := key 1 (Or.inl rfl)
  obtain ⟨M2, h2⟩ := key 2 (Or.inr (Or.inl rfl))
  obtain ⟨M4, h4⟩ := key 4 (Or.inr (Or.inr rfl))
  have a0 := abs_nonneg q; have a1 := abs_nonneg M1; have a2 := abs_nonneg M2; have a4 := abs_nonneg M4
  refine ⟨2 * (|q| + 2) + |M1| + |M2| + |M4|, by linarith, ?_⟩
  intro B _ _ _ K x r o hr hstd hall he hcs hK i hi
  let I : RowsNL.IdxI q False := ⟨B, K, x, r, o, hstd, hall, False.elim, RowsNL.sm he (by linarith), hcs⟩
  rcases hi with rfl | rfl | rfl
  · exact RowsNL.up_le (h1 I) (by linarith) (norm_nonneg _) (norm_nonneg _)
  · exact RowsNL.up_le (h2 I) (by linarith) (norm_nonneg _) (norm_nonneg _)
  · exact RowsNL.up_le (h4 I) (by linarith) (norm_nonneg _) (norm_nonneg _)

/-- Rows 1 and 4 (all entries). The constant depends only on the bound `q` of the entries and on `‖1‖`. -/
theorem IA.rows_lead (q : ℝ) : ∃ C > 0, ∀ {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (K : ℕ) (x : IA B)
    (r : B), ‖(1 : B)‖ ≤ 3 → ‖r‖ ≤ q → x.Std r → x.All (fun a => ‖a‖ ≤ q) → C * ‖x.e‖ ≤ 1 → ‖x.cs - 1‖ ≤ 1 → 4 ≤ K →
    ∀ i, ‖x.rows K i - x.lead r i‖ ≤ C * (‖x.e‖ + ‖x.cs - 1‖) := by
  have key := fun j hj => RowsNL.IA.l2 q (fun i : RowsNL.IdxI q True => i.K) (fun i => i.x) (fun i => i.r) (fun i => i.all) (fun i => i.he)
    (RowsNL.IdxI.cs q True) ⟨q, fun i => (i.ex trivial).1⟩ ⟨q, fun i => (i.ex trivial).2.1⟩ ⟨q, fun i => (i.ex trivial).2.2.1⟩
    ⟨q, fun i => (i.ex trivial).2.2.2⟩ (fun i => i.std) j hj
  obtain ⟨M0, h0⟩ := key 0 (Or.inl rfl)
  obtain ⟨M3, h3⟩ := key 3 (Or.inr rfl)
  obtain ⟨C, hC, h⟩ := IA.rows_lead' q
  have a0 := abs_nonneg q; have a1 := abs_nonneg M0; have a3 := abs_nonneg M3
  refine ⟨2 * (|q| + 2) + |M0| + |M3| + C, by linarith, ?_⟩
  intro B _ _ _ K x r o hr hstd hall he hcs hK i
  obtain ⟨ha, hb⟩ := RowsNL.IA.all' hall
  let I : RowsNL.IdxI q True := ⟨B, K, x, r, o, hstd, ha, fun _ => hb, RowsNL.sm he (by linarith), hcs⟩
  have hi : (i = 1 ∨ i = 2 ∨ i = 4) ∨ i = 0 ∨ i = 3 := by omega
  rcases hi with hi | rfl | rfl
  · refine RowsNL.up_le (h K x r o hr hstd ha (RowsNL.sm he (by linarith)) hcs hK i hi) ?_ (norm_nonneg _) (norm_nonneg _)
    rw [abs_of_pos hC]; linarith
  · exact RowsNL.up_le (h0 I) (by linarith) (norm_nonneg _) (norm_nonneg _)
  · exact RowsNL.up_le (h3 I) (by linarith) (norm_nonneg _) (norm_nonneg _)

namespace RowsNL

section

variable {ι : Type*} {B : ι → Type} [∀ i, NormedCommRing (B i)] [∀ i, NormedAlgebra ℝ (B i)]

section

variable (q : ℝ) (K : ι → ℕ) (x : ∀ i, BA (B i)) (ep : ∀ i, B i)

theorem BA.be (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q) :
    (Be fun i => (x i).T) ∧ (Be fun i => (x i).Ti) ∧ (Be fun i => (x i).p1') ∧ (Be fun i => (x i).p2') ∧ (Be fun i => (x i).q1') ∧ (Be fun i => (x i).rr) ∧ (Be fun i => (x i).bh) ∧ (Be fun i => (x i).Vbh) ∧ (Be fun i => (x i).u) ∧ (Be fun i => (x i).Vu) ∧ (Be fun i => (x i).al) ∧ (Be fun i => (x i).Va) := by
  simp only [BA.All', forall_and] at h
  obtain ⟨hT, hTi, hp1', hp2', hq1', hrr, hbh, hVbh, hu, hVu, hal, hVa⟩ := h
  exact ⟨⟨q, hT⟩, ⟨q, hTi⟩, ⟨q, hp1'⟩, ⟨q, hp2'⟩, ⟨q, hq1'⟩, ⟨q, hrr⟩, ⟨q, hbh⟩, ⟨q, hVbh⟩, ⟨q, hu⟩, ⟨q, hVu⟩, ⟨q, hal⟩, ⟨q, hVa⟩⟩
theorem BA.fac [hc : Cx fun i => (x i).e] (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q) : (Bd (fun i => (x i).e) fun i => (x i).p1) ∧ (Bd (fun i => (x i).e) fun i => (x i).p2) ∧ (Bd (fun i => (x i).e) fun i => (x i).q1) ∧ (Bd (fun i => (x i).e) fun i => (x i).ro) ∧ (Bd (fun i => (x i).e) fun i => (x i).Psq) ∧ (Bd (fun i => (x i).e) fun i => (x i).yQ2) ∧ (Bd (fun i => (x i).e) fun i => (x i).Q) ∧ (Bd (fun i => (x i).e) fun i => (x i).VQ) ∧ (Bd (fun i => (x i).e) fun i => (x i).t) ∧ (Bd (fun i => (x i).e) fun i => (x i).E) ∧ (Bd (fun i => (x i).e) fun i => (x i).Z) ∧ (Bd (fun i => (x i).e) fun i => (x i).VP) ∧ (Bd (fun i => (x i).e) fun i => (x i).Vy) ∧ (Bd (fun i => (x i).e) fun i => (x i).S1) ∧ (Bd (fun i => (x i).e) fun i => (x i).N) ∧ (Bd (fun i => (x i).e) fun i => (x i).D) ∧ (Bd (fun i => (x i).e) fun i => (x i).VN) ∧ (Bd (fun i => (x i).e) fun i => (x i).VD) ∧ (Bd (fun i => (x i).e) fun i => (x i).N2) ∧ (Bd (fun i => (x i).e) fun i => (x i).rowr) ∧ (Bd (fun i => (x i).e) fun i => (x i).Fs (K i)) := by
  obtain ⟨vT, vTi, vp1', vp2', vq1', vrr, vbh, vVbh, vu, vVu, val, vVa⟩ := BA.be q x h
  have ve : Be fun i => (x i).e := Be.ie fun i => (x i).e
  have wp1 : (Bd (fun i => (x i).e) fun i => (x i).p1) := by unfold BA.p1; bdd (fun i => (x i).e)
  have wp2 : (Bd (fun i => (x i).e) fun i => (x i).p2) := by unfold BA.p2; bdd (fun i => (x i).e)
  have wq1 : (Bd (fun i => (x i).e) fun i => (x i).q1) := by unfold BA.q1; bdd (fun i => (x i).e)
  have wro : (Bd (fun i => (x i).e) fun i => (x i).ro) := by unfold BA.ro; bdd (fun i => (x i).e)
  have wPsq : (Bd (fun i => (x i).e) fun i => (x i).Psq) := by unfold BA.Psq BA.hf; bdd (fun i => (x i).e)
  have wyQ2 : (Bd (fun i => (x i).e) fun i => (x i).yQ2) := by unfold BA.yQ2 BA.hf; bdd (fun i => (x i).e)
  have wQ : (Bd (fun i => (x i).e) fun i => (x i).Q) := by unfold BA.Q BA.hf; bdd (fun i => (x i).e)
  have wVQ : (Bd (fun i => (x i).e) fun i => (x i).VQ) := by unfold BA.VQ BA.hf; bdd (fun i => (x i).e)
  have wt : (Bd (fun i => (x i).e) fun i => (x i).t) := by unfold BA.t; bdd (fun i => (x i).e)
  have wE : (Bd (fun i => (x i).e) fun i => (x i).E) := by unfold BA.E BA.hf; bdd (fun i => (x i).e)
  have wZ : (Bd (fun i => (x i).e) fun i => (x i).Z) := by unfold BA.Z BA.hf; bdd (fun i => (x i).e)
  have wVP : (Bd (fun i => (x i).e) fun i => (x i).VP) := by unfold BA.VP BA.hf; bdd (fun i => (x i).e)
  have wVy : (Bd (fun i => (x i).e) fun i => (x i).Vy) := by unfold BA.Vy BA.hf; bdd (fun i => (x i).e)
  have wS1 : (Bd (fun i => (x i).e) fun i => (x i).S1) := by unfold BA.S1 BA.hf; bdd (fun i => (x i).e)
  have wN : (Bd (fun i => (x i).e) fun i => (x i).N) := by unfold BA.N BA.hf; bdd (fun i => (x i).e)
  have wD : (Bd (fun i => (x i).e) fun i => (x i).D) := by unfold BA.D BA.hf; bdd (fun i => (x i).e)
  have wVN : (Bd (fun i => (x i).e) fun i => (x i).VN) := by unfold BA.VN BA.hf; bdd (fun i => (x i).e)
  have wVD : (Bd (fun i => (x i).e) fun i => (x i).VD) := by unfold BA.VD BA.hf; bdd (fun i => (x i).e)
  have wN2 : (Bd (fun i => (x i).e) fun i => (x i).N2) := by unfold BA.N2 BA.hf; bdd (fun i => (x i).e)
  have wrowr : (Bd (fun i => (x i).e) fun i => (x i).rowr) := by unfold BA.rowr BA.hf; bdd (fun i => (x i).e)
  have wFs : (Bd (fun i => (x i).e) fun i => (x i).Fs (K i)) := by unfold BA.Fs; bdd (fun i => (x i).e)
  exact ⟨wp1, wp2, wq1, wro, wPsq, wyQ2, wQ, wVQ, wt, wE, wZ, wVP, wVy, wS1, wN, wD, wVN, wVD, wN2, wrowr, wFs⟩
theorem BA.row_eq {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] (K : ℕ) (x : BA B) (ep : B) :
    x.rows K ep 0 = dval 0 x.rowr x.e ∧ x.rows K ep 1 = dval 0 x.rowα x.e ∧ x.rows K ep 2 = dval 0 x.rowVα x.e ∧
      x.rows K ep 3 = dval 3 (x.rowF K) x.e ∧ x.rows K ep 4 = dval 3 (x.rowVF K) x.e ∧ x.rows K ep 5 = dval 2 (x.rowκ K) x.e ∧
      x.rows K ep 6 = ep * dval 3 (x.rowp K) x.e - x.y * x.Xx ^ 2 * x.mRi K := by
  delta BA.rows
  exact v7 _ _ _ _ _ _ _
theorem BA.lead_eq {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] (x : BA B) :
    x.lead 0 = 2 * x.rr - x.p1' - x.p2' + algebraMap ℝ B (Spin.j ^ 2 - 1) * x.y ∧ x.lead 1 = x.al + 2 * algebraMap ℝ B Spin.j ∧
    x.lead 2 = x.Va + 2 * x.al + algebraMap ℝ B Spin.j ∧
    x.lead 3 = 2 * x.u - 2 * x.rr - algebraMap ℝ B (1 / 3) - algebraMap ℝ B (1 / 2) * (x.T + x.Ti)
      - algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.T + x.Ti + 2)) ∧
    x.lead 4 = 2 * x.Vu + 4 * x.u - x.rr - x.p2' - x.q1' - algebraMap ℝ B (1 / 6) + algebraMap ℝ B (1 / 4) * x.T
      - algebraMap ℝ B (3 / 4) * x.Ti + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.T - 2 * x.Ti - 1)) ∧
    x.lead 5 = 2 * x.ka - x.q1' - x.q2' + algebraMap ℝ B (3 / 2) - algebraMap ℝ B (1 / 4) * (x.T + x.Ti) ∧
    x.lead 6 = algebraMap ℝ B (5 / 4) * (x.th - x.u) - x.y * x.Xx ^ 2 := by
  delta BA.lead
  exact v7 _ _ _ _ _ _ _
theorem BA.ow1 [hc : Cx fun i => (x i).e] (hK : ∀ i, 4 ≤ K i) (vu : Be fun i => (x i).u) :
    Oe (fun i => (x i).e) fun i => BA.w1 (K i) (x i) - algebraMap ℝ (B i) (1 / 6) := by
  have hv : Be fun i => -2 + 2 * (x i).e ^ 2 * (x i).u := by bdd (fun i => (x i).e)
  refine (congrArg (Oe _) (funext fun i => ?_)).mp (Oe.tE (e := fun i => (x i).e) K hK hv)
  rw [BA.w1]; congr 2; ring
theorem BA.ow2 [hc : Cx fun i => (x i).e] (hK : ∀ i, 4 ≤ K i) (vu : Be fun i => (x i).u) :
    Oe (fun i => (x i).e) fun i => BA.w2 (K i) (x i) - algebraMap ℝ (B i) (1 / 6) := by
  have hv : Be fun i => 2 - 2 * (x i).e ^ 2 * (x i).u := by bdd (fun i => (x i).e)
  refine (congrArg (Oe _) (funext fun i => ?_)).mp (Oe.tE (e := fun i => (x i).e) K hK hv)
  rw [BA.w2]; congr 2; ring
theorem BA.ow0 [hc : Cx fun i => (x i).e] (hK : ∀ i, 4 ≤ K i) :
    Oe (fun i => (x i).e) fun i => BA.w0 (K i) (x i) - algebraMap ℝ (B i) (1 / 6) := by
  have hv : Be fun i => (-1 : B i) := by bdd (fun i => (x i).e)
  refine (congrArg (Oe _) (funext fun i => ?_)).mp (Oe.tE (e := fun i => (x i).e) K hK hv)
  rw [BA.w0]; congr 2; ring
theorem BA.l5 [hc : Cx fun i => (x i).e] (hK : ∀ i, 4 ≤ K i) (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q) (j : Fin 7)
    (hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) : Oe (fun i => (x i).e) fun i => (x i).rows (K i) (ep i) j - (x i).lead j := by
  obtain ⟨vT, vTi, vp1', vp2', vq1', vrr, vbh, vVbh, vu, vVu, val, vVa⟩ := BA.be q x h
  obtain ⟨wp1, wp2, wq1, wro, wPsq, wyQ2, wQ, wVQ, wt, wE, wZ, wVP, wVy, wS1, wN, wD, wVN, wVD, wN2, wrowr, wFs⟩ := BA.fac q K x h
  have o1 := BA.ow1 K x hK vu
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · have b : Bd (fun i => (x i).e) fun i => (x i).rowr := wrowr
    refine (congrArg (Oe _) (funext fun i => ?_)).mp (b.lead 0)
    rw [(BA.row_eq (K i) (x i) (ep i)).1, (BA.lead_eq (x i)).1, BA.rowr_c0]
  · have b : Bd (fun i => (x i).e) fun i => (x i).rowα := by unfold BA.rowα BA.hf; bdd (fun i => (x i).e)
    refine (congrArg (Oe _) (funext fun i => ?_)).mp (b.lead 0)
    rw [(BA.row_eq (K i) (x i) (ep i)).2.1, (BA.lead_eq (x i)).2.1, BA.rowα_c0]
  · have b : Bd (fun i => (x i).e) fun i => (x i).rowVα := by unfold BA.rowVα BA.hf; bdd (fun i => (x i).e)
    refine (congrArg (Oe _) (funext fun i => ?_)).mp (b.lead 0)
    rw [(BA.row_eq (K i) (x i) (ep i)).2.2.1, (BA.lead_eq (x i)).2.2.1, BA.rowVα_c0]
  · have b : Bd (fun i => (x i).e) fun i => (x i).rowF (K i) := by unfold BA.rowF; bdd (fun i => (x i).e)
    have g : Be fun i => (-8 : B i) := by bdd (fun i => (x i).e)
    refine (congrArg (Oe _) (funext fun i => ?_)).mp ((b.lead 3).add (o1.mul g))
    rw [(BA.row_eq (K i) (x i) (ep i)).2.2.2.1, (BA.lead_eq (x i)).2.2.2.1, BA.rowF_c3]; ring
  · have b : Bd (fun i => (x i).e) fun i => (x i).rowVF (K i) := by unfold BA.rowVF; bdd (fun i => (x i).e)
    have g : Be fun i => (-16 : B i) := by bdd (fun i => (x i).e)
    refine (congrArg (Oe _) (funext fun i => ?_)).mp ((b.lead 3).add (o1.mul g))
    rw [(BA.row_eq (K i) (x i) (ep i)).2.2.2.2.1, (BA.lead_eq (x i)).2.2.2.2.1, BA.rowVF_c3]; ring
theorem BA.l45 [hc : Cx fun i => (x i).e] (hK : ∀ i, 4 ≤ K i) (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q)
    (vq2' : Be fun i => (x i).q2') (vka : Be fun i => (x i).ka) :
    Oe (fun i => (x i).e) fun i => (x i).rows (K i) (ep i) 5 - (x i).lead 5 := by
  obtain ⟨vT, vTi, vp1', vp2', vq1', vrr, vbh, vVbh, vu, vVu, val, vVa⟩ := BA.be q x h
  obtain ⟨wp1, wp2, wq1, wro, wPsq, wyQ2, wQ, wVQ, wt, wE, wZ, wVP, wVy, wS1, wN, wD, wVN, wVD, wN2, wrowr, wFs⟩ := BA.fac q K x h
  have wq2 : Bd (fun i => (x i).e) fun i => (x i).q2 := by unfold BA.q2; bdd (fun i => (x i).e)
  have b : Bd (fun i => (x i).e) fun i => (x i).rowκ (K i) := by unfold BA.rowκ BA.hf; bdd (fun i => (x i).e)
  refine (congrArg (Oe _) (funext fun i => ?_)).mp (b.lead 2)
  rw [(BA.row_eq (K i) (x i) (ep i)).2.2.2.2.2.1, (BA.lead_eq (x i)).2.2.2.2.2.1, BA.rowκ_c2]
theorem BA.l46 [hc : Cx fun i => (x i).e] (hK : ∀ i, 4 ≤ K i) (h : ∀ i, (x i).All' fun a => ‖a‖ ≤ q)
    (hs : ∀ i, 2 * (|q| + 2) * ‖(x i).e‖ ≤ 1) (vka : Be fun i => (x i).ka) (vXx : Be fun i => (x i).Xx) (vth : Be fun i => (x i).th)
    (hep : ∀ i, ‖ep i - algebraMap ℝ (B i) (5 / 8)‖ ≤ 1) :
    Oc (fun i => (x i).e) (fun i => ep i - algebraMap ℝ (B i) (5 / 8)) fun i => (x i).rows (K i) (ep i) 6 - (x i).lead 6 := by
  obtain ⟨vT, vTi, vp1', vp2', vq1', vrr, vbh, vVbh, vu, vVu, val, vVa⟩ := BA.be q x h
  obtain ⟨wp1, wp2, wq1, wro, wPsq, wyQ2, wQ, wVQ, wt, wE, wZ, wVP, wVy, wS1, wN, wD, wVN, wVD, wN2, wrowr, wFs⟩ := BA.fac q K x h
  have ve : Be fun i => (x i).e := Be.ie fun i => (x i).e
  have vt : Be fun i => tI (K i) ((x i).e ^ 2 * (algebraMap ℝ (B i) (1 / 2) + (x i).bh)) := Be.tI (e := fun i => (x i).e) K fun i => by
    refine small ((norm_add_le _ _).trans ?_) (hc.le i) (hs i)
    have h1 : ‖algebraMap ℝ (B i) (1 / 2)‖ ≤ 3 / 2 := by
      rw [norm_algebraMap, Real.norm_of_nonneg (by norm_num)]; linarith [hc.one i]
    have h2 : ‖(x i).bh‖ ≤ q := (h i).2.2.2.2.2.2.1
    linarith [le_abs_self q]
  have vep : Be ep := by
    have := Be.add (f := fun i => ep i - algebraMap ℝ (B i) (5 / 8)) ⟨1, hep⟩ (Be.alg (fun i => (x i).e) (5 / 8))
    simpa only [sub_add_cancel] using this
  have vy : Be fun i => (x i).y := by unfold BA.y; bdd (fun i => (x i).e)
  have wsg : Bd (fun i => (x i).e) fun i => (IA.sg : (B i)[X]) := by unfold IA.sg; bdd (fun i => (x i).e)
  have wFsi : Bd (fun i => (x i).e) fun i => (x i).Fsi (K i) := by unfold BA.Fsi; bdd (fun i => (x i).e)
  have b : Bd (fun i => (x i).e) fun i => (x i).rowp (K i) := by unfold BA.rowp; bdd (fun i => (x i).e)
  have b' : Bd (fun i => (x i).e) fun i => BA.Pm (K i) (x i) := by unfold BA.Pm BA.hf; bdd (fun i => (x i).e)
  have g1 : Be fun i => 8 * ep i := by bdd (fun i => (x i).e)
  have g2 : Be fun i => -2 * ep i := by bdd (fun i => (x i).e)
  have g3 : Be fun i => -((x i).y * (x i).Xx ^ 2) := by bdd (fun i => (x i).e)
  have g4 : Be fun i => 2 * ((x i).th - (x i).u) := by bdd (fun i => (x i).e)
  have o := ((((b.lead 3).mul vep).add ((BA.ow2 K x hK vu).mul g1)).add ((BA.ow0 K x hK).mul g2)).add ((b'.lead 0).mul g3)
  refine (congrArg (Oc _ _) (funext fun i => ?_)).mp (o.oc.add (Oc.d g4))
  have h58 : algebraMap ℝ (B i) (5 / 4) = 2 * algebraMap ℝ (B i) (5 / 8) := by algebra
  rw [(BA.row_eq (K i) (x i) (ep i)).2.2.2.2.2.2, (BA.lead_eq (x i)).2.2.2.2.2.2, BA.rowp_c3, BA.Pm_ev, BA.Pm_c0, h58]; ring

end

end

/-- All rows on `S` (`b`) or the rows 0 to 4 together. -/
structure IdxB (q : ℝ) (b : Prop) : Type 1 where
  B : Type
  [i1 : NormedCommRing B]
  [i2 : NormedAlgebra ℝ B]
  K : ℕ
  x : BA B
  ep : B
  one : ‖(1 : B)‖ ≤ 3
  hK : 4 ≤ K
  all : x.All' fun a => ‖a‖ ≤ q
  ex : b → ‖x.q2'‖ ≤ q ∧ ‖x.ka‖ ≤ q ∧ ‖x.Xx‖ ≤ q ∧ ‖x.th‖ ≤ q ∧ ‖ep - algebraMap ℝ B (5 / 8)‖ ≤ 1
  he : 2 * (|q| + 2) * ‖x.e‖ ≤ 1

attribute [instance] IdxB.i1 IdxB.i2

instance (q : ℝ) (b : Prop) : Cx fun i : IdxB q b => i.x.e := ⟨fun i => i.one, fun i => e_le i.he⟩
theorem BA.all' {B : Type} [NormedCommRing B] {x : BA B} {p : B → Prop} (h : x.All p) :
    x.All' p ∧ p x.q2' ∧ p x.ka ∧ p x.Xx ∧ p x.th := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h13, h14⟩, h6, h12, h15, h16⟩

end RowsNL

/-- Rows 0 to 4 need only the entries of `All'`. -/
theorem BA.rows_lead' (q : ℝ) : ∃ C > 0, ∀ {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (K : ℕ) (x : BA B)
    (ep : B), ‖(1 : B)‖ ≤ 3 → x.T * x.Ti = 1 → x.All' (fun a => ‖a‖ ≤ q) → C * ‖x.e‖ ≤ 1 → 4 ≤ K →
    ∀ i : Fin 7, i.1 < 5 → ‖x.rows K ep i - x.lead i‖ ≤ C * ‖x.e‖ := by
  have key := fun j hj => RowsNL.BA.l5 q (fun i : RowsNL.IdxB q False => i.K) (fun i => i.x) (fun i => i.ep) (fun i => i.hK)
    (fun i => i.all) j hj
  obtain ⟨M0, h0⟩ := key 0 (by omega)
  obtain ⟨M1, h1⟩ := key 1 (by omega)
  obtain ⟨M2, h2⟩ := key 2 (by omega)
  obtain ⟨M3, h3⟩ := key 3 (by omega)
  obtain ⟨M4, h4⟩ := key 4 (by omega)
  have a := abs_nonneg q; have a0 := abs_nonneg M0; have a1 := abs_nonneg M1; have a2 := abs_nonneg M2
  have a3 := abs_nonneg M3; have a4 := abs_nonneg M4
  refine ⟨2 * (|q| + 2) + |M0| + |M1| + |M2| + |M3| + |M4|, by linarith, ?_⟩
  intro B _ _ _ K x ep o _ hall he hK i hi
  let I : RowsNL.IdxB q False := ⟨B, K, x, ep, o, hK, hall, False.elim, RowsNL.sm he (by linarith)⟩
  have fin : ∀ {a M C : ℝ}, a ≤ M * ‖x.e‖ → |M| ≤ C → a ≤ C * ‖x.e‖ := fun h h' =>
    h.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h') (norm_nonneg _))
  have hj : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact fin (h0 I) (by linarith)
  · exact fin (h1 I) (by linarith)
  · exact fin (h2 I) (by linarith)
  · exact fin (h3 I) (by linarith)
  · exact fin (h4 I) (by linarith)

/-- The rows on `S`; `e = m² ep`. -/
theorem BA.rows_lead (q : ℝ) : ∃ C > 0, ∀ {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (K : ℕ) (x : BA B)
    (ep : B), ‖(1 : B)‖ ≤ 3 → x.T * x.Ti = 1 → x.All (fun a => ‖a‖ ≤ q) → ‖ep - algebraMap ℝ B (5 / 8)‖ ≤ 1 → C * ‖x.e‖ ≤ 1 → 4 ≤ K →
    ∀ i, ‖x.rows K ep i - x.lead i‖ ≤ C * (‖x.e‖ + ‖ep - algebraMap ℝ B (5 / 8)‖) := by
  obtain ⟨M5, h5⟩ := (RowsNL.BA.l45 q (fun i : RowsNL.IdxB q True => i.K) (fun i => i.x) (fun i => i.ep) (fun i => i.hK)
    (fun i => i.all) ⟨q, fun i => (i.ex trivial).1⟩ ⟨q, fun i => (i.ex trivial).2.1⟩).oc (d := fun i : RowsNL.IdxB q True => i.ep - algebraMap ℝ i.B (5 / 8))
  obtain ⟨M6, h6⟩ := RowsNL.BA.l46 q (fun i : RowsNL.IdxB q True => i.K) (fun i => i.x) (fun i => i.ep) (fun i => i.hK)
    (fun i => i.all) (fun i => i.he) ⟨q, fun i => (i.ex trivial).2.1⟩ ⟨q, fun i => (i.ex trivial).2.2.1⟩
    ⟨q, fun i => (i.ex trivial).2.2.2.1⟩ (fun i => (i.ex trivial).2.2.2.2)
  obtain ⟨C, hC, h⟩ := BA.rows_lead' q
  have a := abs_nonneg q; have a5 := abs_nonneg M5; have a6 := abs_nonneg M6
  refine ⟨2 * (|q| + 2) + |M5| + |M6| + C, by linarith, ?_⟩
  intro B _ _ _ K x ep o hT hall hep he hK i
  obtain ⟨ha, hb1, hb2, hb3, hb4⟩ := RowsNL.BA.all' hall
  let I : RowsNL.IdxB q True := ⟨B, K, x, ep, o, hK, ha, fun _ => ⟨hb1, hb2, hb3, hb4, hep⟩, RowsNL.sm he (by linarith)⟩
  have hi : i.1 < 5 ∨ i = 5 ∨ i = 6 := by omega
  rcases hi with hi | rfl | rfl
  · refine (h K x ep o hT ha (RowsNL.sm he (by linarith)) hK i hi).trans ?_
    exact mul_le_mul (by linarith) (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) (by linarith)
  · exact RowsNL.up_le (h5 I) (by linarith) (norm_nonneg _) (norm_nonneg _)
  · exact RowsNL.up_le (h6 I) (by linarith) (norm_nonneg _) (norm_nonneg _)

end

end ExA

end KerrPerfectFluid
