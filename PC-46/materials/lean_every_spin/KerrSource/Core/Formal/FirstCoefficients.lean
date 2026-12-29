import KerrSource.Core.Estimate.Identities
import KerrSource.Core.Estimate.LeadingRows

/-! # The formal solution: the first coefficients of the rows as polynomials in `e` -/

open Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace Formal1

section c4

variable {B : Type*} [CommRing B] [Algebra ℝ B]

/-- The first four coefficients. -/
def c4 (P : B[X]) (a b c d : B) : Prop := P.coeff 0 = a ∧ P.coeff 1 = b ∧ P.coeff 2 = c ∧ P.coeff 3 = d

theorem c4.congr {P : B[X]} {a b c d a' b' c' d' : B} (h : c4 P a b c d) (h0 : a = a') (h1 : b = b') (h2 : c = c') (h3 : d = d') :
    c4 P a' b' c' d' := by subst h0 h1 h2 h3; exact h
theorem c4_add {P Q : B[X]} {a b c d a' b' c' d' : B} (h : c4 P a b c d) (h' : c4 Q a' b' c' d') :
    c4 (P + Q) (a + a') (b + b') (c + c') (d + d') := by
  obtain ⟨h0, h1, h2, h3⟩ := h; obtain ⟨g0, g1, g2, g3⟩ := h'
  exact ⟨by rw [coeff_add, h0, g0], by rw [coeff_add, h1, g1], by rw [coeff_add, h2, g2], by rw [coeff_add, h3, g3]⟩
theorem c4_sub {P Q : B[X]} {a b c d a' b' c' d' : B} (h : c4 P a b c d) (h' : c4 Q a' b' c' d') :
    c4 (P - Q) (a - a') (b - b') (c - c') (d - d') := by
  obtain ⟨h0, h1, h2, h3⟩ := h; obtain ⟨g0, g1, g2, g3⟩ := h'
  exact ⟨by rw [coeff_sub, h0, g0], by rw [coeff_sub, h1, g1], by rw [coeff_sub, h2, g2], by rw [coeff_sub, h3, g3]⟩
theorem c4_neg {P : B[X]} {a b c d : B} (h : c4 P a b c d) : c4 (-P) (-a) (-b) (-c) (-d) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨by rw [coeff_neg, h0], by rw [coeff_neg, h1], by rw [coeff_neg, h2], by rw [coeff_neg, h3]⟩
theorem c4_mul {P Q : B[X]} {a b c d a' b' c' d' : B} (h : c4 P a b c d) (h' : c4 Q a' b' c' d') :
    c4 (P * Q) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') (a * d' + b * c' + c * b' + d * a') := by
  obtain ⟨h0, h1, h2, h3⟩ := h; obtain ⟨g0, g1, g2, g3⟩ := h'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_cons, Finset.sum_map, Finset.map_singleton,
    Finset.sum_singleton, Finset.map_cons, Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map, Function.Embedding.refl_apply,
    Nat.succ_eq_add_one, zero_add, h0, h1, h2, h3, g0, g1, g2, g3, Nat.reduceAdd] <;> ring
theorem c4_C (a : B) : c4 (C a) a 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_C]
theorem c4_one : c4 (1 : B[X]) 1 0 0 0 := by simpa using c4_C (1 : B)
theorem c4_num (n : ℕ) [n.AtLeastTwo] : c4 (OfNat.ofNat n : B[X]) (OfNat.ofNat n) 0 0 0 := by
  have h := c4_C (OfNat.ofNat n : B)
  rwa [show (C (OfNat.ofNat n : B) : B[X]) = OfNat.ofNat n from map_ofNat C n] at h
theorem c4_X : c4 (X : B[X]) 0 1 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_X]
theorem c4_X2 : c4 (X ^ 2 : B[X]) 0 0 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_X_pow]
theorem c4_X3 : c4 (X ^ 3 : B[X]) 0 0 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_X_pow]
theorem c4_X4 : c4 (X ^ 4 : B[X]) 0 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_X_pow]
theorem c4_X6 : c4 (X ^ 6 : B[X]) 0 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [coeff_X_pow]
theorem c4_smul (r : ℝ) {P : B[X]} {a b c d : B} (h : c4 P a b c d) : c4 (r • P) (r • a) (r • b) (r • c) (r • d) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨by rw [coeff_smul, h0], by rw [coeff_smul, h1], by rw [coeff_smul, h2], by rw [coeff_smul, h3]⟩
theorem c4_sq {P : B[X]} {a b c d : B} (h : c4 P a b c d) :
    c4 (P ^ 2) (a * a) (a * b + b * a) (a * c + b * b + c * a) (a * d + b * c + c * b + d * a) := by
  rw [pow_two]; exact c4_mul h h
theorem c4_p4 {P : B[X]} {a b c d : B} (h : c4 P a b c d) : c4 (P ^ 4) (a * a * (a * a)) (4 * a ^ 3 * b)
    (4 * a ^ 3 * c + 6 * a ^ 2 * b ^ 2) (4 * a ^ 3 * d + 12 * a ^ 2 * b * c + 4 * a * b ^ 3) := by
  have e : P ^ 4 = (P ^ 2) ^ 2 := by ring
  rw [e]
  refine c4.congr (c4_sq (c4_sq h)) ?_ ?_ ?_ ?_ <;> ring
theorem c4_p3 {P : B[X]} {a b c d : B} (h : c4 P a b c d) : c4 (P ^ 3) (a ^ 3) (3 * a ^ 2 * b) (3 * a ^ 2 * c + 3 * a * b ^ 2)
    (3 * a ^ 2 * d + 6 * a * b * c + b ^ 3) := by
  have e : P ^ 3 = P ^ 2 * P := by ring
  rw [e]
  refine c4.congr (c4_mul (c4_sq h) h) ?_ ?_ ?_ ?_ <;> ring
theorem c4.c0 {P : B[X]} {a b c d a' : B} (h : c4 P a b c d) (g : a = a') : P.coeff 0 = a' := h.1.trans g
theorem c4.c2 {P : B[X]} {a b c d a' : B} (h : c4 P a b c d) (g : c = a') : P.coeff 2 = a' := h.2.2.1.trans g
theorem c4.c3 {P : B[X]} {a b c d a' : B} (h : c4 P a b c d) (g : d = a') : P.coeff 3 = a' := h.2.2.2.trans g

theorem coeff_divX_it (k : ℕ) (P : B[X]) (j : ℕ) : ((divX^[k]) P).coeff j = P.coeff (j + k) := by
  induction k generalizing P j with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, coeff_divX]; congr 1
theorem dval_zero (k : ℕ) (P : B[X]) : dval k P 0 = P.coeff k := by
  rw [dval, ← coeff_zero_eq_eval_zero, coeff_divX_it, zero_add]
/-- `dval` divides by `e^k` when the low coefficients vanish. -/
theorem dval_mul (k : ℕ) (P : B[X]) (e : B) (h : ∀ j < k, P.coeff j = 0) : e ^ k * dval k P e = P.eval e := by
  have : P = X ^ k * (divX^[k]) P := by
    ext j
    rw [coeff_X_pow_mul']
    split_ifs with hj
    · rw [coeff_divX_it, Nat.sub_add_cancel hj]
    · exact h j (not_le.1 hj)
  conv_rhs => rw [this]
  rw [eval_mul, eval_pow, eval_X]; rfl

theorem tE_zero {K : ℕ} (hK : 1 ≤ K) : tE K (0 : B) = algebraMap ℝ B (1 / 6) := by
  rw [tE, Finset.sum_eq_single 0]
  · rw [pow_zero, Algebra.algebraMap_eq_smul_one]; norm_num [Nat.factorial]
  · intro b _ hb; rw [zero_pow hb, smul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hK) h
theorem tI_zero {K : ℕ} (hK : 1 ≤ K) : tI K (0 : B) = 1 := by
  rw [tI, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; rw [neg_zero, zero_pow hb]
  · intro h; exact absurd (Finset.mem_range.2 hK) h

end c4

/-- One step: decompose. -/

macro "c4s" : tactic => `(tactic| repeat (first
  | with_reducible assumption
  | with_reducible exact c4_X2 | with_reducible exact c4_X3 | with_reducible exact c4_X4 | with_reducible exact c4_X6
  | with_reducible exact c4_X | with_reducible exact c4_one | with_reducible exact c4_C _
  | with_reducible apply c4_add | with_reducible apply c4_sub | with_reducible apply c4_mul | with_reducible apply c4_sq
  | with_reducible apply c4_p4 | with_reducible apply c4_p3 | with_reducible apply c4_neg | with_reducible apply c4_smul | exact c4_num _))

section lead

variable {B : Type*} [CommRing B] [Algebra ℝ B]

local notation "κ" => algebraMap ℝ B

section int

variable {K : ℕ} {x : IA B}

theorem c4_sg : c4 (IA.sg : B[X]) 1 (-κ (16 / 5)) 0 0 := by
  unfold IA.sg; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem c4_q (he : x.e = 0) (hK : 1 ≤ K) : c4 (x.q K) 1 (-1) (κ (1 / 2) + x.Q) (x.th - κ (1 / 6)) := by
  unfold IA.q IA.q0 xp; rw [he, neg_zero, tE_zero hK]
  refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem c4_I1 (he : x.e = 0) (hK : 1 ≤ K) : c4 (x.I1 K) 1 (-1) (κ (1 / 2) + x.J) (x.th - κ (1 / 6)) := by
  unfold IA.I1 IA.q0 xp; rw [he, neg_zero, tE_zero hK]
  refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem c4_up : c4 x.up x.U0 x.U1 x.u 0 := by
  unfold IA.up; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem c4_Fi (he : x.e = 0) (hK : 1 ≤ K) : c4 (x.Fi K) 1 (-2 * x.U0) (2 * x.U0 ^ 2 - 2 * x.U1)
    (-2 * x.u + 4 * x.U0 * x.U1 - κ (4 / 3) * x.U0 ^ 3) := by
  have hu := c4_up (x := x)
  unfold IA.Fi xp; rw [he, mul_zero, zero_mul, tE_zero hK]
  refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem c4_F (he : x.e = 0) (hK : 1 ≤ K) : c4 (x.F K) 1 (2 * x.U0) (2 * x.U0 ^ 2 + 2 * x.U1)
    (2 * x.u + 4 * x.U0 * x.U1 + κ (4 / 3) * x.U0 ^ 3) := by
  have hu := c4_up (x := x)
  unfold IA.F xp; rw [he, mul_zero, zero_mul, tE_zero hK]
  refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem c4_k2 (he : x.e = 0) (hK : 1 ≤ K) : c4 (x.k2 K) 1 0 (2 * x.kh) 0 := by
  unfold IA.k2 xp; rw [he, zero_pow two_ne_zero, mul_zero, zero_mul, tE_zero hK]
  refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem c4_D : c4 x.D 1 0 x.bh 0 := by
  unfold IA.D; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem c4_Di (he : x.e = 0) (hK : 1 ≤ K) : c4 (x.Di K) 1 0 (-x.bh) 0 := by
  unfold IA.Di; rw [he, zero_pow two_ne_zero, zero_mul, tI_zero hK]
  refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring

theorem c4_A1 (he : x.e = 0) (hc : x.cs = 1) (hK : 1 ≤ K) : c4 (x.A1 K) (x.ch * x.L1) (-x.al) x.al (-(x.al * (κ (1 / 2) + x.Q))) := by
  have h := c4_q (x := x) he hK
  unfold IA.A1; rw [hc]; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem c4_St (he : x.e = 0) (hK : 1 ≤ K) : c4 (x.St K) 0 3 (-κ (48 / 5) - 12 - 18 * x.U0)
    (3 * (κ (16 / 5) * (4 + 6 * x.U0) + 2 * x.kh + 2 * (2 + 2 * x.Q + 8 * x.U0 + 8 * x.U0 ^ 2 - 4 * x.U1)
      - (2 * x.U0 ^ 2 - 2 * x.U1))) := by
  have h1 := c4_q (x := x) he hK
  have h2 := c4_Fi (x := x) he hK
  have h3 := c4_k2 (x := x) he hK
  have h4 := c4_Di (x := x) he hK
  have h5 := c4_I1 (x := x) he hK
  have h6 := c4_sg (B := B)
  unfold IA.St; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem U0_eq {r : B} (h : x.Std r) : x.U0 = κ (1 / 2) * r - κ (3 / 2) := by
  have h1 := h.U0
  have : κ (1 / 2) * (2 * x.U0) = κ (1 / 2) * (r - 3) := by rw [h1]
  calc x.U0 = κ (1 / 2) * (2 * x.U0) := by algebra
    _ = _ := by rw [this]; algebra
theorem U1_eq {r : B} (h : x.Std r) : x.U1 = κ (9 / 10) * r - κ (9 / 20) * r ^ 2 - κ (9 / 20) := by
  have h1 := h.U1
  have : κ (1 / 20) * (20 * x.U1) = κ (1 / 20) * (18 * r - 9 * r ^ 2 - 9) := by rw [h1]
  calc x.U1 = κ (1 / 20) * (20 * x.U1) := by algebra
    _ = _ := by rw [this]; algebra

theorem rows_zero {r : B} (h : x.Std r) (he : x.e = 0) (hc : x.cs = 1) (hK : 1 ≤ K) (i : Fin 5) : x.rows K i = x.lead r i := by
  have h1 := c4_q (x := x) he hK
  have h2 := c4_Fi (x := x) he hK
  have h3 := c4_k2 (x := x) he hK
  have h4 := c4_Di (x := x) he hK
  have h5 := c4_I1 (x := x) he hK
  have h6 := c4_sg (B := B)
  have h7 := c4_A1 (x := x) he hc hK
  have h8 := c4_F (x := x) he hK
  have h9 := c4_D (x := x)
  have h10 := c4_St (x := x) he hK
  have h11 : ∃ a b c d, c4 (x.A2 K) a b c d := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, b, c, d, h11⟩ := h11
  match i with
  | 0 =>
    show dval 0 (x.P1 K) x.e = x.Lc + x.ch * x.L1 * x.Lp - x.Qp
    rw [he, dval_zero, IA.P1, hc]
    refine c4.c0 (by c4s) ?_
    algebra
  | 1 =>
    show dval 0 (x.P2 K) x.e = x.La - 12 * x.ch * x.L1
    rw [he, dval_zero, IA.P2, hc]
    refine c4.c0 (by c4s) ?_
    algebra
  | 2 =>
    show dval 2 (x.P3 K) x.e = x.Lb + 6 * r - 6
    rw [he, dval_zero, IA.P3]
    refine c4.c2 (by c4s) ?_
    rw [U0_eq h]
    algebra
  | 3 =>
    show dval 2 (x.P4 K) x.e = 2 * x.Lk + 8 * r - 6
    rw [he, dval_zero, IA.P4]
    refine c4.c2 (by c4s) ?_
    rw [U0_eq h, h.g00]
    algebra
  | 4 =>
    show dval 3 (x.P5 K) x.e = x.Lu - 12 * x.Q + x.gbU0 - 6 * x.kh + algebraMap ℝ B (27 / 5) + algebraMap ℝ B (132 / 5) * r
      - algebraMap ℝ B (93 / 5) * r ^ 2
    rw [he, dval_zero, IA.P5]
    refine c4.c3 (by c4s) ?_
    rw [U0_eq h, U1_eq h]
    algebra

end int

section bdy

variable {K : ℕ} {x : BA B}

theorem b_p1 : c4 x.p1 1 0 x.p1' 0 := by unfold BA.p1; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_p2 : c4 x.p2 1 0 x.p2' 0 := by unfold BA.p2; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_q1 : c4 x.q1 1 0 x.q1' 0 := by unfold BA.q1; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_q2 : c4 x.q2 1 0 x.q2' 0 := by unfold BA.q2; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_ro : c4 x.ro 1 0 x.rr 0 := by unfold BA.ro; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_hf (c : ℝ) : c4 (BA.hf c : B[X]) (κ c) 0 0 0 := c4_C _
theorem b_Psq : c4 x.Psq (κ (1 / 4) * (x.Ti + 2 + x.T)) 0
    (κ (1 / 2) * (x.Ti * x.p1' + (x.p1' + x.p2') + x.T * x.p2')) 0 := by
  have h1 := b_p1 (x := x); have h2 := b_p2 (x := x); have h3 := b_hf (B := B) (1 / 4)
  unfold BA.Psq; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem b_yQ2 : c4 x.yQ2 (-κ (1 / 4) * (x.Ti - 2 + x.T)) 0
    (-κ (1 / 2) * (x.Ti * x.p1' - (x.p1' + x.p2') + x.T * x.p2')) 0 := by
  have h1 := b_p1 (x := x); have h2 := b_p2 (x := x); have h3 := b_hf (B := B) (1 / 4)
  unfold BA.yQ2; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem b_Q : c4 x.Q 1 0 (κ (1 / 2) + x.bh) 0 := by
  have h3 := b_hf (B := B) (1 / 2)
  unfold BA.Q; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_VQ : c4 x.VQ 0 0 (κ (1 / 4) + x.Vbh) 0 := by
  have h3 := b_hf (B := B) (1 / 4)
  unfold BA.VQ; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_t : c4 x.t 1 0 (2 * x.rr) 0 := by
  have := b_ro (x := x); unfold BA.t; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_E : c4 x.E 1 0 (2 * x.rr + κ (Spin.j ^ 2 - 1)) 0 := by
  have := b_t (x := x); have := b_hf (B := B) (Spin.j ^ 2 - 1); unfold BA.E; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_Z : c4 x.Z 1 0 (4 * x.rr + κ (Spin.j ^ 2 - 1) - x.p1' - x.p2') 0 := by
  have := b_t (x := x); have := b_hf (B := B) (Spin.j ^ 2 - 1); have := b_p1 (x := x); have := b_p2 (x := x)
  unfold BA.Z; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_VP : ∃ a c, c4 x.VP (κ (1 / 2) * (x.Ti + 1)) 0 a c := by
  have h1 := b_hf (B := B) (1 / 2); have h2 := b_p1 (x := x); have h3 := b_p2 (x := x); have h4 := b_q1 (x := x)
  exact ⟨_, _, by unfold BA.VP; exact c4.congr (by c4s) (by ring) (by ring) rfl rfl⟩
theorem b_S1 : c4 x.S1 1 0 (2 * x.rr + x.q1' + x.p2' + κ (Spin.j ^ 2 - 1) * (κ (1 / 2) * (x.Ti + 1))) 0 := by
  have h1 := b_hf (B := B) (Spin.j ^ 2 - 1); have h2 := b_t (x := x); have h3 := b_p2 (x := x); have h4 := b_q1 (x := x)
  obtain ⟨a, c, h5⟩ := b_VP (x := x)
  unfold BA.S1; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_N : c4 x.N 1 0 (4 * x.rr - 1 + κ (Spin.j ^ 2) * (κ (1 / 4) * (x.Ti + 2 + x.T))) 0 := by
  have h1 := b_hf (B := B) (Spin.j ^ 2); have h2 := b_t (x := x); have h3 := b_Psq (x := x)
  unfold BA.N; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_D : c4 x.D 1 2 (1 + 4 * x.rr + κ (Spin.j ^ 2) * (κ (1 / 4) * (x.Ti + 2 + x.T))) (6 * x.rr) := by
  have h1 := b_hf (B := B) (Spin.j ^ 2); have h2 := b_t (x := x); have h3 := b_Psq (x := x); have h4 := b_ro (x := x)
  unfold BA.D; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
theorem b_N2 : c4 x.N2 1 0 (4 * x.rr + 2 * κ (Spin.j ^ 2 - 1) + κ (Spin.j ^ 2) * (κ (1 / 4) * (x.Ti - 2 + x.T))) 0 := by
  have h1 := b_hf (B := B) (Spin.j ^ 2); have h2 := b_E (x := x); have h3 := b_yQ2 (x := x)
  unfold BA.N2; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> ring
/-- The coefficients of the exponentials are those of the exact ones, for every value of the remainder. -/
theorem b_Fs : c4 (x.Fs K) 1 (-2) 2 (2 * x.u - 8 * tE K (-2 * x.e + 2 * x.e ^ 3 * x.u)) := by
  unfold BA.Fs xp; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem b_Fsi : c4 (x.Fsi K) 1 2 2 (-2 * x.u + 8 * tE K (2 * x.e - 2 * x.e ^ 3 * x.u)) := by
  unfold BA.Fsi xp; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem b_rowr : x.rowr.coeff 0 = 2 * x.rr - x.p1' - x.p2' + κ (Spin.j ^ 2 - 1) * (κ (1 / 4) * (2 - x.T - x.Ti)) := by
  have h1 := b_hf (B := B) (Spin.j ^ 2 - 1); have h2 := b_t (x := x); have h3 := b_Psq (x := x)
  unfold BA.rowr; refine c4.c0 (by c4s) ?_; algebra
theorem b_rowα : x.rowα.coeff 0 = x.al + 2 * κ Spin.j := by
  have h1 := b_hf (B := B) Spin.j; have h2 := b_N2 (x := x); have h3 := b_ro (x := x); have h4 := b_Q (x := x)
  unfold BA.rowα; refine c4.c0 (by c4s) ?_; ring
theorem b_rowVα : x.rowVα.coeff 0 = x.Va + 2 * x.al + κ Spin.j := by
  have h1 := b_hf (B := B) Spin.j; have h2 := b_N2 (x := x); have h3 := b_ro (x := x); have h4 := b_Q (x := x)
  have h5 := b_hf (B := B) (Spin.j ^ 2); have h6 := b_E (x := x); have h7 := b_Z (x := x); have h8 := b_S1 (x := x)
  have h9 := b_VQ (x := x); have h10 := b_hf (B := B) (1 / 2)
  have h11 : ∃ a b c d, c4 x.Vy a b c d := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, b, c, d, h11⟩ := h11
  unfold BA.rowVα; refine c4.c0 (by c4s) ?_; algebra
theorem b_rowF : c4 (x.rowF K) 0 0 0 (2 * x.u - 8 * tE K (-2 * x.e + 2 * x.e ^ 3 * x.u) - 2 * x.rr + 2
    - κ (Spin.j ^ 2) * (κ (1 / 2) * (x.Ti + 2 + x.T))) := by
  have h1 := b_Fs (x := x) (K := K); have h2 := b_D (x := x); have h3 := b_N (x := x)
  unfold BA.rowF; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem b_rowVF : c4 (x.rowVF K) 0 0 0 (2 * x.Vu + 4 * x.u - 16 * tE K (-2 * x.e + 2 * x.e ^ 3 * x.u) - x.rr - x.p2' - x.q1' + κ (5 / 2)
      + κ (1 / 4) * x.T - κ (3 / 4) * x.Ti + κ (Spin.j ^ 2 - 1) * (κ (1 / 2) * (x.T - 2 * x.Ti - 1))) := by
  have h1 := b_Fs (x := x) (K := K); have h2 := b_D (x := x); have h3 := b_Z (x := x); have h4 := b_S1 (x := x)
  have h5 := b_hf (B := B) (Spin.j ^ 2); have h6 := b_t (x := x); have h7 := b_ro (x := x); obtain ⟨a, c, h8⟩ := b_VP (x := x)
  have h9 : ∃ a b c, c4 x.rowr (2 * x.rr - x.p1' - x.p2' + κ (Spin.j ^ 2 - 1) * (κ (1 / 4) * (2 - x.T - x.Ti))) a b c :=
    ⟨_, _, _, b_rowr, rfl, rfl, rfl⟩
  obtain ⟨a', b', c', h9⟩ := h9
  unfold BA.rowVF BA.VD BA.VN; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem b_rowκ : c4 (x.rowκ K) 0 0 (2 * x.ka - x.q1' - x.q2' + κ (3 / 2) - κ (1 / 4) * (x.T + x.Ti)) 0 := by
  have h1 := b_t (x := x); have h2 := b_N (x := x); have h3 := b_q1 (x := x); have h4 := b_q2 (x := x)
  have h5 := b_hf (B := B) (1 / 2); have h6 := b_hf (B := B) (Spin.j ^ 2 - 1); have h7 := b_Psq (x := x)
  unfold BA.rowκ xp; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem b_rowp : c4 (x.rowp K) 0 0 0 (2 * x.th - 2 * tE K (-x.e) - 2 * x.u + 8 * tE K (2 * x.e - 2 * x.e ^ 3 * x.u) - 1) := by
  have h1 := b_Fsi (x := x) (K := K); have h2 := b_Fs (x := x) (K := K); have h3 := b_hf (B := B) (1 / 2)
  have h4 := c4_sg (B := B)
  unfold BA.rowp xp; refine c4.congr (by c4s) ?_ ?_ ?_ ?_ <;> algebra
theorem b_mRi (he : x.e = 0) : x.mRi K = 1 := by
  have h1 := b_Fs (x := x) (K := K)
  unfold BA.mRi xp; rw [he, ← coeff_zero_eq_eval_zero, h1.1, ← coeff_zero_eq_eval_zero]
  have h3 := b_hf (B := B) (1 / 2)
  rw [c4.c0 (P := _) (a' := 1) (by c4s) (by algebra)]
  ring
theorem brows_zero (he : x.e = 0) (hK : 1 ≤ K) (i : Fin 7) : x.rows K (κ (5 / 8)) i = x.lead i := by
  have z1 : -2 * x.e + 2 * x.e ^ 3 * x.u = 0 := by rw [he]; ring
  have z2 : 2 * x.e - 2 * x.e ^ 3 * x.u = 0 := by rw [he]; ring
  match i with
  | 0 =>
    show dval 0 x.rowr x.e = 2 * x.rr - x.p1' - x.p2' + κ (Spin.j ^ 2 - 1) * (κ (1 / 4) * (2 - x.T - x.Ti))
    rw [he, dval_zero, b_rowr]
  | 1 =>
    show dval 0 x.rowα x.e = x.al + 2 * κ Spin.j
    rw [he, dval_zero, b_rowα]
  | 2 =>
    show dval 0 x.rowVα x.e = x.Va + 2 * x.al + κ Spin.j
    rw [he, dval_zero, b_rowVα]
  | 3 =>
    show dval 3 (x.rowF K) x.e = 2 * x.u - 2 * x.rr - κ (1 / 3) - κ (1 / 2) * (x.T + x.Ti)
      - κ (Spin.j ^ 2 - 1) * (κ (1 / 2) * (x.T + x.Ti + 2))
    have h := (b_rowF (x := x) (K := K)).2.2.2
    rw [z1, tE_zero hK] at h
    rw [he, dval_zero, h]; algebra
  | 4 =>
    show dval 3 (x.rowVF K) x.e = 2 * x.Vu + 4 * x.u - x.rr - x.p2' - x.q1' - κ (1 / 6) + κ (1 / 4) * x.T - κ (3 / 4) * x.Ti
      + κ (Spin.j ^ 2 - 1) * (κ (1 / 2) * (x.T - 2 * x.Ti - 1))
    have h := (b_rowVF (x := x) (K := K)).2.2.2
    rw [z1, tE_zero hK] at h
    rw [he, dval_zero, h]; algebra
  | 5 =>
    show dval 2 (x.rowκ K) x.e = 2 * x.ka - x.q1' - x.q2' + κ (3 / 2) - κ (1 / 4) * (x.T + x.Ti)
    rw [he, dval_zero, (b_rowκ (x := x) (K := K)).2.2.1]
  | 6 =>
    show κ (5 / 8) * dval 3 (x.rowp K) x.e - x.y * x.Xx ^ 2 * x.mRi K = κ (5 / 4) * (x.th - x.u) - x.y * x.Xx ^ 2
    have h := (b_rowp (x := x) (K := K)).2.2.2
    rw [z2, tE_zero hK, he, neg_zero, tE_zero hK] at h
    rw [b_mRi he, he, dval_zero, h]; algebra

end bdy

end lead

end Formal1

end

end ExA

end KerrPerfectFluid
