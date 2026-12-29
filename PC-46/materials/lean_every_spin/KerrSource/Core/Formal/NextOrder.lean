import KerrSource.Core.Formal.OneOrder
import KerrSource.Core.Estimate.LeadingRows
import KerrSource.Core.Equation.CoreNorm

/-! # From the orders below `n` to the order `n` -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace Formal3

/-! ## The number `K` of terms does not matter once `e^K = 0` -/

section stab

variable {B : Type*} [CommRing B] [Algebra ℝ B]

theorem tE_stab {x : B} {m K : ℕ} (h : x ^ m = 0) (hK : m ≤ K) : tE K x = tE m x := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hK) fun k _ hk => ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  rw [pow_eq_zero_of_le hk h, smul_zero]
theorem tI_stab {x : B} {m K : ℕ} (h : x ^ m = 0) (hK : m ≤ K) : tI K x = tI m x := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 hK) fun k _ hk => ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  rw [neg_pow, pow_eq_zero_of_le hk h, mul_zero]
theorem mul_nil {e z x : B} {m : ℕ} (h : e ^ m = 0) (hx : x = e * z) : x ^ m = 0 := by rw [hx, mul_pow, h, zero_mul]

theorem IA_stab (x : IA B) {m K : ℕ} (h : x.e ^ m = 0) (hK : m ≤ K) : x.rows K = x.rows m := by
  have a1 := tE_stab (mul_nil h (show -x.e = x.e * (-1) by ring)) hK
  have a2 := tE_stab (mul_nil h (show -2 * x.e * x.upv = x.e * (-2 * x.upv) by ring)) hK
  have a3 := tE_stab (mul_nil h (show 2 * x.e * x.upv = x.e * (2 * x.upv) by ring)) hK
  have a4 := tE_stab (mul_nil h (show 2 * x.e ^ 2 * x.kh = x.e * (2 * x.e * x.kh) by ring)) hK
  have a5 := tI_stab (mul_nil h (show x.e ^ 2 * x.bh = x.e * (x.e * x.bh) by ring)) hK
  have b1 : x.q0 K = x.q0 m := by unfold IA.q0; rw [a1]
  have b2 : x.Fi K = x.Fi m := by unfold IA.Fi; rw [a2]
  have b3 : x.F K = x.F m := by unfold IA.F; rw [a3]
  have b4 : x.k2 K = x.k2 m := by unfold IA.k2; rw [a4]
  have b5 : x.Di K = x.Di m := by unfold IA.Di; rw [a5]
  have b6 : x.q K = x.q m := by unfold IA.q; rw [b1]
  have b7 : x.I1 K = x.I1 m := by unfold IA.I1; rw [b1]
  have b8 : x.A1 K = x.A1 m := by unfold IA.A1; rw [b6]
  have b9 : x.A2 K = x.A2 m := by unfold IA.A2; rw [b7]
  have c0 : x.St K = x.St m := by unfold IA.St; rw [b2, b4, b5, b6, b7]
  have c1 : x.P1 K = x.P1 m := by unfold IA.P1; rw [b2, b4, b5, b6, b7, b8, b9]
  have c2 : x.P2 K = x.P2 m := by unfold IA.P2; rw [b2, b4, b5, b6, b7, b9]
  have c3 : x.P3 K = x.P3 m := by unfold IA.P3; rw [b2, b4, b5, b6, b7, b8, b9]
  have c4 : x.P4 K = x.P4 m := by unfold IA.P4; rw [b2, b3, b4, b5, b6, b7, b8, b9, c0]
  have c5 : x.P5 K = x.P5 m := by unfold IA.P5; rw [b3, b5, c0]
  unfold IA.rows; rw [c1, c2, c3, c4, c5]

theorem BA_stab (x : BA B) (ep : B) {m K : ℕ} (h : x.e ^ m = 0) (hK : m ≤ K) : x.rows K ep = x.rows m ep := by
  have a1 := tE_stab (mul_nil h (show -x.e = x.e * (-1) by ring)) hK
  have a2 := tE_stab (mul_nil h (show -2 * x.e + 2 * x.e ^ 3 * x.u = x.e * (-2 + 2 * x.e ^ 2 * x.u) by ring)) hK
  have a3 := tE_stab (mul_nil h (show 2 * x.e - 2 * x.e ^ 3 * x.u = x.e * (2 - 2 * x.e ^ 2 * x.u) by ring)) hK
  have a4 := tE_stab (mul_nil h (show 2 * x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.ka) = x.e * (2 * x.e * (algebraMap ℝ B (1 / 2) + x.ka)) by ring)) hK
  have a5 := tE_stab (mul_nil h (show -2 * x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.ka) = x.e * (-2 * x.e * (algebraMap ℝ B (1 / 2) + x.ka)) by ring)) hK
  have a6 := tI_stab (mul_nil h (show x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.bh) = x.e * (x.e * (algebraMap ℝ B (1 / 2) + x.bh)) by ring)) hK
  have b1 : x.Fs K = x.Fs m := by unfold BA.Fs; rw [a2]
  have b2 : x.Fsi K = x.Fsi m := by unfold BA.Fsi; rw [a3]
  have c1 : x.rowF K = x.rowF m := by unfold BA.rowF; rw [b1]
  have c2 : x.rowVF K = x.rowVF m := by unfold BA.rowVF; rw [b1]
  have c3 : x.rowκ K = x.rowκ m := by unfold BA.rowκ; rw [a4]
  have c4 : x.rowp K = x.rowp m := by unfold BA.rowp; rw [b1, b2, a1, a6]
  have c5 : x.mRi K = x.mRi m := by unfold BA.mRi; rw [b1, a5, a6]
  unfold BA.rows; rw [c1, c2, c3, c4, c5]

end stab

/-! ## The rows at `e = 0` -/

section jet

variable {B : Type*} [CommRing B] [Algebra ℝ B]

/-- The first four coefficients. -/
structure J (P : B[X]) (a b c d : B) : Prop where
  h0 : P.coeff 0 = a
  h1 : P.coeff 1 = b
  h2 : P.coeff 2 = c
  h3 : P.coeff 3 = d
theorem J.cast {P : B[X]} {a b c d a' b' c' d' : B} (h : J P a b c d) (e0 : a = a') (e1 : b = b') (e2 : c = c') (e3 : d = d') : J P a' b' c' d' := by
  subst e0 e1 e2 e3; exact h
theorem J.c3 {P : B[X]} {a b c d a' b' c' : B} (h : J P a b c d) (e0 : a = a') (e1 : b = b') (e2 : c = c') : J P a' b' c' (P.coeff 3) :=
  h.cast e0 e1 e2 h.h3.symm
theorem J.C (a : B) : J (C a) a 0 0 0 := ⟨by simp, by simp [coeff_C], by simp [coeff_C], by simp [coeff_C]⟩
theorem J.X : J (X : B[X]) 0 1 0 0 := ⟨by simp, by simp, by simp [coeff_X], by simp [coeff_X]⟩
theorem J.one : J (1 : B[X]) 1 0 0 0 := J.C 1
theorem J.num (n : ℕ) [n.AtLeastTwo] : J (OfNat.ofNat n : B[X]) (OfNat.ofNat n) 0 0 0 := J.C (OfNat.ofNat n)
theorem J.add {P Q : B[X]} {a b c d a' b' c' d' : B} (h : J P a b c d) (h' : J Q a' b' c' d') : J (P + Q) (a + a') (b + b') (c + c') (d + d') :=
  ⟨by rw [coeff_add, h.h0, h'.h0], by rw [coeff_add, h.h1, h'.h1], by rw [coeff_add, h.h2, h'.h2], by rw [coeff_add, h.h3, h'.h3]⟩
theorem J.neg {P : B[X]} {a b c d : B} (h : J P a b c d) : J (-P) (-a) (-b) (-c) (-d) :=
  ⟨by rw [coeff_neg, h.h0], by rw [coeff_neg, h.h1], by rw [coeff_neg, h.h2], by rw [coeff_neg, h.h3]⟩
theorem J.sub {P Q : B[X]} {a b c d a' b' c' d' : B} (h : J P a b c d) (h' : J Q a' b' c' d') : J (P - Q) (a - a') (b - b') (c - c') (d - d') :=
  ⟨by rw [coeff_sub, h.h0, h'.h0], by rw [coeff_sub, h.h1, h'.h1], by rw [coeff_sub, h.h2, h'.h2], by rw [coeff_sub, h.h3, h'.h3]⟩
theorem J.mul {P Q : B[X]} {a b c d a' b' c' d' : B} (h : J P a b c d) (h' : J Q a' b' c' d') :
    J (P * Q) (a * a') (a * b' + b * a') (a * c' + b * b' + c * a') (a * d' + b * c' + c * b' + d * a') := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    simp [Finset.sum_range_succ, h.h0, h.h1, h.h2, h.h3, h'.h0, h'.h1, h'.h2, h'.h3]
/-- Nothing below order 4. -/
theorem J.r0 {P : B[X]} (h : J P 0 0 0 0) (Q : B[X]) : J (P * Q) 0 0 0 0 := by
  have h' : J Q _ _ _ _ := ⟨rfl, rfl, rfl, rfl⟩
  exact (h.mul h').cast (by ring) (by ring) (by ring) (by ring)
theorem J.l0 {P : B[X]} (h : J P 0 0 0 0) (Q : B[X]) : J (Q * P) 0 0 0 0 := by rw [mul_comm]; exact h.r0 Q
/-- Nothing below order 3. -/
theorem J.r3 {P Q : B[X]} {d a b c d' : B} (h : J P 0 0 0 d) (h' : J Q a b c d') : J (P * Q) 0 0 0 (d * a) :=
  (h.mul h').cast (by ring) (by ring) (by ring) (by ring)
theorem J.sq {P : B[X]} {a b c d : B} (h : J P a b c d) : J (P ^ 2) (a * a) (a * b + b * a) (a * c + b * b + c * a) (a * d + b * c + c * b + d * a) := by
  rw [_root_.sq]; exact h.mul h
theorem J.smul {P : B[X]} {a b c d : B} (r : ℝ) (h : J P a b c d) : J (r • P) (r • a) (r • b) (r • c) (r • d) :=
  ⟨by rw [coeff_smul, h.h0], by rw [coeff_smul, h.h1], by rw [coeff_smul, h.h2], by rw [coeff_smul, h.h3]⟩
theorem J.X2 : J (Polynomial.X ^ 2 : B[X]) 0 0 1 0 := by
  constructor <;> simp [coeff_X_pow]
theorem J.X3 : J (Polynomial.X ^ 3 : B[X]) 0 0 0 1 := by
  constructor <;> simp [coeff_X_pow]
theorem J.X4 (n : ℕ) : J (Polynomial.X ^ (n + 4) : B[X]) 0 0 0 0 := by
  constructor <;> rw [coeff_X_pow, if_neg (by omega)]
/-- The exponential of a polynomial without constant term. -/
theorem J.xp {x : B[X]} {b c d w : B} (h : J x 0 b c d) (hw : w = (1 / 6 : ℝ) • 1) :
    J (xp x w) 1 b (c + (1 / 2 : ℝ) • b ^ 2) (d + b * c + (1 / 6 : ℝ) • b ^ 3) := by
  have h2 := h.sq
  have h3 := h2.mul h
  rw [show x ^ 2 * x = x ^ 3 by ring] at h3
  subst hw
  exact (((J.one.add h).add (h2.smul (1 / 2))).add ((J.C _).mul h3)).cast (by algebra) (by algebra) (by algebra) (by algebra)

theorem dval_zero (k : ℕ) (P : B[X]) : dval k P 0 = P.coeff k := by
  have h : ∀ (k n : ℕ) (P : B[X]), ((divX^[k]) P).coeff n = P.coeff (n + k) := fun k => by
    induction k with
    | zero => intro n P; rfl
    | succ k ih => intro n P; rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 1; ring
  rw [dval, ← coeff_zero_eq_eval_zero, h, zero_add]

theorem tE_one (x : B) : tE 1 x = (1 / 6 : ℝ) • 1 := by
  simp only [tE, Finset.sum_range_one, pow_zero]; norm_num [Nat.factorial]
theorem tI_one (x : B) : tI 1 x = 1 := by simp [tI]

theorem coeff_zero_eq_eval_zero' {e : B} (he : e = 0) {P : B[X]} : P.coeff 0 = P.eval e := by rw [he, coeff_zero_eq_eval_zero]

theorem IA_zero (x : IA B) (r : B) (he : x.e = 0) (hc : x.cs = 1) (hS : x.Std r) (i : Fin 5) : x.rows 1 i = x.lead r i := by
  have jup : J x.up x.U0 x.U1 x.u 0 := (((J.C _).add (J.X.mul (J.C _))).add (J.X2.mul (J.C _))).cast (by ring) (by ring) (by ring) (by ring)
  have jsg : J (IA.sg : B[X]) 1 (-algebraMap ℝ B (16 / 5)) 0 0 := (J.one.sub ((J.C _).mul J.X)).cast (by ring) (by ring) (by ring) (by ring)
  have jq0 : J (x.q0 1) 1 (-1) ((1 / 2 : ℝ) • 1) (x.th - (1 / 6 : ℝ) • 1) :=
    ((J.xp (J.X.neg.cast (by ring) rfl rfl rfl) (tE_one _)).mul (J.one.add (J.X3.mul (J.C x.th)))).cast (by algebra) (by algebra) (by algebra) (by algebra)
  have jq : J (x.q 1) 1 (-1) ((1 / 2 : ℝ) • 1 + x.Q) (x.th - (1 / 6 : ℝ) • 1) :=
    (jq0.add (J.X2.mul (J.C x.Q))).cast (by ring) (by ring) (by ring) (by ring)
  have jI1 : J (x.I1 1) 1 (-1) ((1 / 2 : ℝ) • 1 + x.J) (x.th - (1 / 6 : ℝ) • 1) :=
    (jq0.add (J.X2.mul (J.C x.J))).cast (by ring) (by ring) (by ring) (by ring)
  have jF1 : J (x.Fi 1) 1 (-2 * x.U0) (-2 * x.U1 + 2 * x.U0 ^ 2) (-2 * x.u + 4 * x.U0 * x.U1 - (4 / 3 : ℝ) • x.U0 ^ 3) :=
    (J.xp ((((J.num 2).neg.mul J.X).mul jup).cast (by ring) rfl rfl rfl) (tE_one _)).cast (by ring) (by ring) (by algebra) (by algebra)
  have jF : J (x.F 1) 1 (2 * x.U0) (2 * x.U1 + 2 * x.U0 ^ 2) (2 * x.u + 4 * x.U0 * x.U1 + (4 / 3 : ℝ) • x.U0 ^ 3) :=
    (J.xp ((((J.num 2).mul J.X).mul jup).cast (by ring) rfl rfl rfl) (tE_one _)).cast (by ring) (by ring) (by algebra) (by algebra)
  have jk : J (x.k2 1) 1 0 (2 * x.kh) 0 :=
    (J.xp ((((J.num 2).mul J.X2).mul (J.C x.kh)).cast (by ring) rfl rfl rfl) (tE_one _)).cast (by ring) (by ring) (by algebra) (by algebra)
  have jD : J x.D 1 0 x.bh 0 := (J.one.add (J.X2.mul (J.C x.bh))).cast (by ring) (by ring) (by ring) (by ring)
  have jDi : J (x.Di 1) 1 0 (-x.bh) 0 := by
    unfold IA.Di; rw [tI_one, mul_one]
    exact (J.one.sub (J.X2.mul (J.C x.bh))).cast (by ring) (by ring) (by ring) (by ring)
  have jA1 : J (x.A1 1) (x.ch * x.L1) (-x.al) x.al (-(x.al * ((1 / 2 : ℝ) • 1 + x.Q))) := by
    unfold IA.A1; rw [hc]
    exact ((J.C _).sub ((J.X.mul (J.C _)).mul jq)).cast (by ring) (by ring) (by ring) (by ring)
  have jA2 : J (x.A2 1) (x.ch * x.I2) (-x.al) x.al (-(x.al * ((1 / 2 : ℝ) • 1 + x.J))) := by
    unfold IA.A2; rw [hc]
    exact ((J.C _).sub ((J.X.mul (J.C _)).mul jI1)).cast (by ring) (by ring) (by ring) (by ring)
  have jq2 : J (x.q 1 ^ 2) 1 (-2) (2 + 2 * x.Q) (2 * x.th - (4 / 3 : ℝ) • 1 - 2 * x.Q) := jq.sq.cast (by ring) (by ring) (by algebra) (by algebra)
  have jF2 : J (x.Fi 1 ^ 2) 1 (-4 * x.U0) (-4 * x.U1 + 8 * x.U0 ^ 2) ((x.Fi 1 ^ 2).coeff 3) := jF1.sq.c3 (by ring) (by ring) (by algebra)
  have jqF : J (x.q 1 ^ 2 * x.Fi 1 ^ 2) 1 (-2 - 4 * x.U0) (2 + 2 * x.Q + 8 * x.U0 - 4 * x.U1 + 8 * x.U0 ^ 2) ((x.q 1 ^ 2 * x.Fi 1 ^ 2).coeff 3) :=
    (jq2.mul jF2).c3 (by ring) (by ring) (by ring)
  have jsk : J (IA.sg * x.k2 1) 1 (-algebraMap ℝ B (16 / 5)) (2 * x.kh) ((IA.sg * x.k2 1).coeff 3) := (jsg.mul jk).c3 (by ring) (by ring) (by ring)
  have jSt : J (x.St 1) 0 3 (3 * (-4 - 6 * x.U0 - algebraMap ℝ B (16 / 5)))
      (3 * (4 + 4 * x.Q + 16 * x.U0 - 6 * x.U1 + 14 * x.U0 ^ 2 + algebraMap ℝ B (16 / 5) * (4 + 6 * x.U0) + 2 * x.kh)) := by
    have hb : J (2 * x.q 1 ^ 2 * x.Fi 1 ^ 2 - x.Fi 1 - 24 * X ^ 3 * C (x.y * x.ch ^ 2) * x.I1 1 ^ 2 * x.Fi 1 ^ 2 * x.Di 1 ^ 2)
        1 (-4 - 6 * x.U0) (4 + 4 * x.Q + 16 * x.U0 - 6 * x.U1 + 14 * x.U0 ^ 2)
        ((2 * x.q 1 ^ 2 * x.Fi 1 ^ 2 - x.Fi 1 - 24 * X ^ 3 * C (x.y * x.ch ^ 2) * x.I1 1 ^ 2 * x.Fi 1 ^ 2 * x.Di 1 ^ 2).coeff 3) := by
      have h3 :=
        ((((((J.num (B := B) 24).mul J.X3).cast (d' := 24) (by ring) (by ring) (by ring) (by ring)).r3 (J.C (x.y * x.ch ^ 2))).r3 jI1.sq).r3 jF1.sq).r3 jDi.sq
      have h2 := (J.num (B := B) 2).mul jqF
      rw [← mul_assoc] at h2
      exact ((h2.sub jF1).sub h3).c3 (by ring) (by ring) (by ring)
    have h1 := (((J.num (B := B) 3).mul J.X).mul jsk).mul hb
    unfold IA.St
    rw [← mul_assoc] at h1
    exact h1.cast (by ring) (by ring) (by ring) (by ring)
  have hr : r = 2 * x.U0 + 3 := by linear_combination -hS.U0
  have hU1 : x.U1 = (1 / 20 : ℝ) • (18 * r - 9 * r ^ 2 - 9) := by rw [← hS.U1]; algebra
  have hg : x.g00 = r := hS.g00
  have e1 : (x.P1 1).coeff 0 = x.Lc + x.ch * x.L1 * x.Lp - x.Qp := by
    unfold IA.P1
    have := (((J.C x.Lc).sub ((J.X2.mul (J.C x.gcb)).mul jDi)).sub ((((J.num 4).mul J.X2).mul (J.C (x.ch * x.yb))).mul jDi)).add
      (jk.mul ((((((jD.sq.neg.mul jsg).mul jq).mul (J.C x.Qp)).mul jF1.sq).add
        (jA1.mul ((J.C x.Lp).sub (J.X3.mul (J.C (x.cs * x.y * x.al * x.Qp)))))).add
        ((((((J.num 12).mul J.X).mul jsg).mul jq).mul (J.C x.ch)).mul jI1 |>.mul jF1.sq) |>.sub
        ((((((J.num 12).mul J.X3).mul (J.C (x.y * x.ch))).mul jA1).mul jA2).mul jDi.sq)))
    exact this.h0.trans (by ring)
  have e2 : (x.P2 1).coeff 0 = x.La - 12 * x.ch * x.L1 := by
    unfold IA.P2; rw [hc]
    have := (((J.C x.La).add (((J.num 4).mul J.X).mul (((J.C x.gaU0).add (J.X.mul (J.C x.gaU1))).add (J.X2.mul (J.C x.gau))))).sub
      ((J.X2.mul (J.C x.gab)).mul jDi)).add (((J.num 4).mul (J.C x.al)).mul ((((J.num 4).mul J.X).mul (((J.C x.yU0).add (J.X.mul (J.C x.yU1))).add
        (J.X2.mul (J.C x.yu)))).sub ((J.X2.mul (J.C x.yb)).mul jDi))) |>.add
      ((jk.mul jF1.sq).mul ((((J.num 12).neg.mul (J.C (1 * x.ch * x.L1))).mul jq).add ((((((J.num 12).mul J.X).mul jsg).mul jq.sq).mul (J.C x.al))) |>.add
        (((((J.num 144).mul J.X3).mul (J.C (1 * x.y * x.ch ^ 2))).mul jI1).mul jA2 |>.mul jDi.sq)))
    exact this.h0.trans (by ring)
  have e3 : (x.P3 1).coeff 2 = x.Lb + 6 * r - 6 := by
    unfold IA.P3
    have h4 := ((((((J.l0 (J.X4 (B := B) 0) 72).r0 IA.sg).r0 (x.k2 1)).r0 (C (x.y * x.ch ^ 2))).r0 (x.I1 1 ^ 2)).r0 (x.Fi 1 ^ 2)).r0 (x.Di 1)
    have h6 := ((((J.l0 (J.X4 (B := B) 2) 72).r0 (x.k2 1)).r0 (C (x.y ^ 2 * x.ch ^ 2))).r0 (x.A2 1 ^ 2)).r0 (x.Di 1 ^ 3)
    have h3 := (((((J.num (B := B) 6).mul J.X3).cast (d' := 6) (by ring) (by ring) (by ring) (by ring)).r3 (J.C x.y)).r3 jA1.sq).r3 jDi.sq
    have a1 := (((J.num (B := B) 6).neg.mul J.X).mul jsg).mul jqF
    rw [← mul_assoc] at a1
    have a2 := ((((J.num (B := B) 6).mul J.X).mul jsg).mul jD |>.mul jk).mul jF1
    have := (((J.X2.mul (J.C x.Lb)).add ((jD.mul jk).mul (a1.add h3))).add a2 |>.add h4).sub h6
    refine this.h2.trans ?_
    rw [hr]; algebra
  have e4 : (x.P4 1).coeff 2 = 2 * x.Lk + 8 * r - 6 := by
    unfold IA.P4
    have h1 := ((J.l0 (J.X4 (B := B) 0) (C (algebraMap ℝ B (1 / 2)))).r0 (x.F 1 ^ 2)).r0 (C x.Gya) |>.r0 (x.Di 1 ^ 2)
    have h2 := (((((J.num (B := B) 6).mul J.X3).cast (d' := 6) (by ring) (by ring) (by ring) (by ring)).r3 (J.C x.Gyc)).r3 jDi.sq)
    have h3 := ((((((J.num (B := B) 6).mul J.X3).cast (d' := 6) (by ring) (by ring) (by ring) (by ring)).r3 jk).r3 (J.C x.y)).r3 jA1.sq).r3 jDi.sq
    have h4 := ((((((J.l0 (J.X4 (B := B) 0) 216).r0 IA.sg).r0 (x.k2 1)).r0 (C (x.y * x.ch ^ 2))).r0 (x.I1 1 ^ 2)).r0 (x.Fi 1 ^ 2)).r0 (x.Di 1 ^ 2)
    have h6 := ((((J.l0 (J.X4 (B := B) 2) 216).r0 (x.k2 1)).r0 (C (x.y ^ 2 * x.ch ^ 2))).r0 (x.A2 1 ^ 2)).r0 (x.Di 1 ^ 4)
    have a1 := (((J.num (B := B) 6).mul J.X).mul jsk).mul jqF
    rw [← mul_assoc, ← mul_assoc] at a1
    have a2 := ((J.num (B := B) 2).mul J.X2).mul (((((J.C x.g00).add (((J.num 2).mul J.X).mul (J.C x.g01))).add (J.X2.mul (J.C x.g11))).add
      (((J.num 2).mul J.X2).mul (J.C x.g0u))).add (((J.num 2).mul J.X3).mul (J.C x.g1u)) |>.add ((J.X4 0).mul (J.C x.guu)))
    have := ((((((((J.num (B := B) 2).mul J.X2).mul (J.C x.Lk)).sub ((J.num 2).mul jSt)).add h1).add a2).add h2).add a1 |>.sub h3 |>.sub h4).add h6
    refine this.h2.trans ?_
    rw [hg, hr]; algebra
  have e5 : (x.P5 1).coeff 3 = x.Lu - 12 * x.Q + x.gbU0 - 6 * x.kh + algebraMap ℝ B (27 / 5) + algebraMap ℝ B (132 / 5) * r
      - algebraMap ℝ B (93 / 5) * r ^ 2 := by
    unfold IA.P5
    have h1 := ((J.l0 (J.X4 (B := B) 0) (C (algebraMap ℝ B (1 / 2)))).r0 (x.F 1 ^ 2)).r0 (C x.Gya) |>.r0 (x.Di 1 ^ 2)
    have := (((((J.X.mul (J.C x.LU0)).add (J.X2.mul (J.C x.LU1))).add (J.X3.mul (J.C x.Lu))).add ((J.X2.mul (((J.X.mul (J.C x.gbU0)).add
      (J.X2.mul (J.C x.gbU1))).add (J.X3.mul (J.C x.gbu)))).mul jDi)).add h1).sub jSt
    refine this.h3.trans ?_
    rw [hU1, hr]; algebra
  have hz : ∀ k P, dval k P x.e = P.coeff k := fun k P => by rw [he]; exact dval_zero k P
  unfold IA.rows IA.lead
  rw [hz, hz, hz, hz, hz, e1, e2, e3, e4, e5]

theorem BA_zero (x : BA B) (he : x.e = 0) (i : Fin 7) : x.rows 1 (algebraMap ℝ B (5 / 8)) i = x.lead i := by
  have mk : ∀ a : B, J (1 + X ^ 2 * C a) 1 0 a 0 := fun a => (J.one.add (J.X2.mul (J.C a))).cast (by ring) (by ring) (by ring) (by ring)
  have j1 : J x.p1 1 0 x.p1' 0 := mk _
  have j2 : J x.p2 1 0 x.p2' 0 := mk _
  have k1 : J x.q1 1 0 x.q1' 0 := mk _
  have k2 : J x.q2 1 0 x.q2' 0 := mk _
  have jr : J x.ro 1 0 x.rr 0 := mk _
  have hf : ∀ c : ℝ, J (BA.hf c : B[X]) (algebraMap ℝ B c) 0 0 0 := fun c => J.C _
  have jP : J x.Psq (algebraMap ℝ B (1 / 4) * (x.Ti + 2 + x.T)) 0 (x.Psq.coeff 2) (x.Psq.coeff 3) := by
    have : J x.Psq _ _ _ _ := (hf (1 / 4)).mul ((((J.C x.Ti).mul j1.sq).add (((J.num 2).mul j1).mul j2)).add ((J.C x.T).mul j2.sq))
    exact this.cast (by ring) (by ring) this.h2.symm this.h3.symm
  have jy : J x.yQ2 (-(algebraMap ℝ B (1 / 4) * (x.Ti - 2 + x.T))) 0 (x.yQ2.coeff 2) (x.yQ2.coeff 3) := by
    have : J x.yQ2 _ _ _ _ := (hf (1 / 4)).neg.mul ((((J.C x.Ti).mul j1.sq).sub (((J.num 2).mul j1).mul j2)).add ((J.C x.T).mul j2.sq))
    exact this.cast (by ring) (by ring) this.h2.symm this.h3.symm
  have jQ : J x.Q 1 0 (algebraMap ℝ B (1 / 2) + x.bh) 0 :=
    (J.one.add (J.X2.mul ((hf (1 / 2)).add (J.C x.bh)))).cast (by ring) (by ring) (by ring) (by ring)
  have jVQ : J x.VQ 0 0 (algebraMap ℝ B (1 / 4) + x.Vbh) 0 :=
    (J.X2.mul ((hf (1 / 4)).add (J.C x.Vbh))).cast (by ring) (by ring) (by ring) (by ring)
  have kκ : J (BA.hf (Spin.j ^ 2 - 1) : B[X]) _ 0 0 0 := hf (Spin.j ^ 2 - 1)
  have kj2 : J (BA.hf (Spin.j ^ 2) : B[X]) _ 0 0 0 := hf (Spin.j ^ 2)
  have kj : J (BA.hf Spin.j : B[X]) _ 0 0 0 := hf Spin.j
  have jt : J x.t 1 0 (2 * x.rr) 0 := jr.sq.cast (by ring) (by ring) (by ring) (by ring)
  have jE : J x.E 1 0 (2 * x.rr + algebraMap ℝ B (Spin.j ^ 2 - 1)) 0 := (jt.add (J.X2.mul kκ)).cast (by ring) (by ring) (by ring) (by ring)
  have jZ : J x.Z 1 0 (4 * x.rr + algebraMap ℝ B (Spin.j ^ 2 - 1) - x.p1' - x.p2') 0 :=
    ((((J.num 2).mul jt).add (J.X2.mul kκ)).sub (j1.mul j2)).cast (by ring) (by ring) (by ring) (by ring)
  have jVP : J x.VP (algebraMap ℝ B (1 / 2) * (x.Ti + 1)) 0 (x.VP.coeff 2) (x.VP.coeff 3) := by
    have : J x.VP _ _ _ _ := ((hf (1 / 2)).mul (((J.C x.Ti).mul j1).add j2)).mul k1
    exact this.cast (by ring) (by ring) this.h2.symm this.h3.symm
  have jVy : J x.Vy (-(algebraMap ℝ B (1 / 2) * (x.Ti - 1))) 0 (x.Vy.coeff 2) (x.Vy.coeff 3) := by
    have : J x.Vy _ _ _ _ := ((hf (1 / 2)).neg.mul (((J.C x.Ti).mul j1).sub j2)).mul k1
    exact this.cast (by ring) (by ring) this.h2.symm this.h3.symm
  have jS1 : J x.S1 1 0 (2 * x.rr + x.q1' + x.p2' + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.Ti + 1))) 0 :=
    (((jt.mul k1).mul j2).add ((J.X2.mul kκ).mul jVP)).cast (by ring) (by ring) (by ring) (by ring)
  have jN : J x.N 1 0 (4 * x.rr - 1 + algebraMap ℝ B (Spin.j ^ 2) * (algebraMap ℝ B (1 / 4) * (x.Ti + 2 + x.T))) 0 :=
    ((jt.sq.sub (J.X2.mul jt)).add ((J.X2.mul kj2).mul jP)).cast (by ring) (by ring) (by ring) (by ring)
  have jN2 : J x.N2 1 0 (4 * x.rr + 2 * algebraMap ℝ B (Spin.j ^ 2 - 1) + algebraMap ℝ B (Spin.j ^ 2) * (algebraMap ℝ B (1 / 4) * (x.Ti - 2 + x.T))) 0 :=
    (jE.sq.sub ((J.X2.mul kj2).mul jy)).cast (by ring) (by ring) (by ring) (by ring)
  have jrX : J (x.ro + X) 1 1 x.rr 0 := (jr.add J.X).cast (by ring) (by ring) (by ring) (by ring)
  have jD : J x.D 1 2 (1 + 4 * x.rr + algebraMap ℝ B (Spin.j ^ 2) * (algebraMap ℝ B (1 / 4) * (x.Ti + 2 + x.T))) (6 * x.rr) :=
    ((jt.mul jrX.sq).add ((J.X2.mul kj2).mul jP)).cast (by ring) (by ring) (by ring) (by ring)
  have jVN : J x.VN 2 0 (2 * (2 * x.rr + x.q1' + x.p2' + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.Ti + 1))) + 4 * x.rr - 1
      + algebraMap ℝ B (Spin.j ^ 2) * (algebraMap ℝ B (1 / 2) * (x.Ti + 1))) 0 :=
    (((((J.num 2).mul jt).sub J.X2).mul jS1).add (((J.X2.mul kj2).mul jVP).mul jZ)).cast (by ring) (by ring) (by ring) (by ring)
  have jVD : J x.VD 2 3 (2 * (2 * x.rr + x.q1' + x.p2' + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.Ti + 1))) + 4 * x.rr + 1
      + algebraMap ℝ B (Spin.j ^ 2) * (algebraMap ℝ B (1 / 2) * (x.Ti + 1)))
      (3 * x.rr + 3 * (2 * x.rr + x.q1' + x.p2' + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.Ti + 1)))) :=
    (((((J.num 2).mul jt).add (((J.num 3).mul J.X).mul jr)).add J.X2 |>.mul jS1).add (((J.X2.mul kj2).mul jVP).mul jZ)).cast
      (by ring) (by ring) (by ring) (by ring)
  have jF : J (x.Fs 1) 1 (-2) 2 (2 * x.u - (4 / 3 : ℝ) • 1) :=
    (J.xp ((((J.num 2).neg.mul J.X).add (((J.num 2).mul J.X3).mul (J.C x.u))).cast (by ring) rfl rfl rfl) (tE_one _)).cast
      (by ring) (by ring) (by algebra) (by algebra)
  have jFi : J (x.Fsi 1) 1 2 2 (-2 * x.u + (4 / 3 : ℝ) • 1) :=
    (J.xp ((((J.num 2).mul J.X).sub (((J.num 2).mul J.X3).mul (J.C x.u))).cast (by ring) rfl rfl rfl) (tE_one _)).cast
      (by ring) (by ring) (by algebra) (by algebra)
  have jk : ∀ w, w = (1 / 6 : ℝ) • 1 → J (xp (2 * X ^ 2 * (BA.hf (1 / 2) + C x.ka)) w) 1 0 (1 + 2 * x.ka) 0 := fun w hw =>
    (J.xp (((((J.num 2).mul J.X2).mul ((hf (1 / 2)).add (J.C x.ka)))).cast (by ring) rfl rfl rfl) hw).cast
      (by ring) (by ring) (by algebra) (by algebra)
  have jk' : ∀ w, w = (1 / 6 : ℝ) • 1 → J (xp (-2 * X ^ 2 * (BA.hf (1 / 2) + C x.ka)) w) 1 0 (-(1 + 2 * x.ka)) 0 := fun w hw =>
    (J.xp (((((J.num 2).neg.mul J.X2).mul ((hf (1 / 2)).add (J.C x.ka)))).cast (by ring) rfl rfl rfl) hw).cast
      (by ring) (by ring) (by algebra) (by algebra)
  have jrr : J x.rowr (2 * x.rr - x.p1' - x.p2' + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 4) * (2 - x.T - x.Ti)))
      (x.rowr.coeff 1) (x.rowr.coeff 2) (x.rowr.coeff 3) := by
    have : J x.rowr _ _ _ _ := (jt.mul ((((J.num 2).mul (J.C x.rr)).add (J.X2.mul (J.C (x.rr ^ 2)))).sub (J.C (x.p1' + x.p2')) |>.sub
      (J.X2.mul (J.C (x.p1' * x.p2'))))).add (kκ.mul (jt.sub jP))
    exact this.cast (by algebra) this.h1.symm this.h2.symm this.h3.symm
  have e0 := jrr.h0
  have e1 : x.rowα.coeff 0 = x.al + 2 * algebraMap ℝ B Spin.j := by
    unfold BA.rowα
    have := ((J.C x.al).mul jN2).add ((((J.num 2).mul kj).mul jrX).mul jQ.sq)
    exact this.h0.trans (by ring)
  have e2 : x.rowVα.coeff 0 = x.Va + 2 * x.al + algebraMap ℝ B Spin.j := by
    unfold BA.rowVα
    have := ((((jr.mul jZ).mul (J.C x.Va)).mul jN2).add ((jr.mul (J.C x.al)).mul ((((J.num 2).mul jE).mul jS1).sub
      (((J.X2.mul kj2).mul jVy).mul jZ)))).add (((J.num 2).mul kj).mul ((((hf (1 / 2)).mul jS1).mul jQ.sq).add
      ((((((J.num 2).mul jrX).mul jr).mul jZ).mul jQ).mul jVQ)))
    exact this.h0.trans (by algebra)
  have e3 : (x.rowF 1).coeff 3 = 2 * x.u - 2 * x.rr - algebraMap ℝ B (1 / 3) - algebraMap ℝ B (1 / 2) * (x.T + x.Ti)
      - algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.T + x.Ti + 2)) := by
    unfold BA.rowF
    exact ((jF.mul jD).sub jN).h3.trans (by algebra)
  have e4 : (x.rowVF 1).coeff 3 = 2 * x.Vu + 4 * x.u - x.rr - x.p2' - x.q1' - algebraMap ℝ B (1 / 6) + algebraMap ℝ B (1 / 4) * x.T
      - algebraMap ℝ B (3 / 4) * x.Ti + algebraMap ℝ B (Spin.j ^ 2 - 1) * (algebraMap ℝ B (1 / 2) * (x.T - 2 * x.Ti - 1)) := by
    unfold BA.rowVF
    have := ((((jZ.mul (J.X.add (((J.num 2).mul J.X3).mul (J.C x.Vu)))).mul jF).mul jD).add (jF.mul jVD)).sub jVN |>.sub (J.X3.mul jrr)
    exact this.h3.trans (by algebra)
  have e5 : (x.rowκ 1).coeff 2 = 2 * x.ka - x.q1' - x.q2' + algebraMap ℝ B (3 / 2) - algebraMap ℝ B (1 / 4) * (x.T + x.Ti) := by
    unfold BA.rowκ
    exact (((jk _ (tE_one _)).mul (jt.sq.add ((J.X2.mul kκ).mul jP))).sub ((jN.mul k1).mul k2)).h2.trans (by algebra)
  have e6 : (x.rowp 1).coeff 3 = 2 * (x.th - x.u) := by
    unfold BA.rowp
    have jsg : J (IA.sg : B[X]) 1 (-algebraMap ℝ B (16 / 5)) 0 0 := (J.one.sub ((J.C _).mul J.X)).cast (by ring) (by ring) (by ring) (by ring)
    have jq0 : J (xp (-X) (tE 1 (-x.e)) * (1 + X ^ 3 * C x.th)) 1 (-1) ((1 / 2 : ℝ) • 1) (x.th - (1 / 6 : ℝ) • 1) :=
      ((J.xp (J.X.neg.cast (by ring) rfl rfl rfl) (tE_one _)).mul (J.one.add (J.X3.mul (J.C x.th)))).cast (by algebra) (by algebra) (by algebra) (by algebra)
    have h4 := (((J.X4 (B := B) 0).r0 (x.Fs 1)).r0 (C (x.y * x.al ^ 2))).r0 ((1 - X ^ 2 * C ((algebraMap ℝ B (1 / 2) + x.bh)
      * tI 1 (x.e ^ 2 * (algebraMap ℝ B (1 / 2) + x.bh)))) ^ 2)
    have hin := ((jq0.sq.mul (jFi.sub h4)).sub J.one).cast (a' := 0) (b' := 0) (c' := 0) (d' := 2 * (x.th - x.u)) (by ring) (by ring) (by algebra) (by algebra)
    exact (jsg.mul hin).h3.trans (by ring)
  have e7 : x.mRi 1 = 1 := by
    unfold BA.mRi
    rw [← coeff_zero_eq_eval_zero' he, ← coeff_zero_eq_eval_zero' he, jF.h0, (jk' _ (tE_one _)).h0, he]; ring
  have hz : ∀ k P, dval k P x.e = P.coeff k := fun k P => by rw [he]; exact dval_zero k P
  unfold BA.rows BA.lead
  rw [hz, hz, hz, hz, hz, hz, hz, e0, e1, e2, e3, e4, e5, e6, e7]
  have : algebraMap ℝ B (5 / 8) * (2 * (x.th - x.u)) - x.y * x.Xx ^ 2 * 1 = algebraMap ℝ B (5 / 4) * (x.th - x.u) - x.y * x.Xx ^ 2 := by algebra
  rw [this]

end jet

end Formal3

namespace Formal3

/-! ## Congruence modulo `μ^n` -/

section eqn

variable {α β : Type} [CommRing α] [Algebra ℝ α] [Semiring β]

def Eqn (n : ℕ) (F G : Mu α) : Prop := ∀ k < n, PowerSeries.coeff k F = PowerSeries.coeff k G

variable {n : ℕ} {F G F' G' : Mu α}

theorem Eqn.rfl' (F : Mu α) : Eqn n F F := fun _ _ => rfl
theorem Eqn.add (h : Eqn n F G) (h' : Eqn n F' G') : Eqn n (F + F') (G + G') := fun k hk => by rw [map_add, map_add, h k hk, h' k hk]
theorem Eqn.sub (h : Eqn n F G) (h' : Eqn n F' G') : Eqn n (F - F') (G - G') := fun k hk => by rw [map_sub, map_sub, h k hk, h' k hk]
theorem Eqn.mul (h : Eqn n F G) (h' : Eqn n F' G') : Eqn n (F * F') (G * G') := fun k hk => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [h p.1 (by omega), h' p.2 (by omega)]
theorem Eqn.pow (h : Eqn n F G) (m : ℕ) : Eqn n (F ^ m) (G ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; exact Eqn.rfl' _
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem Eqn.mc (φ : α → β) (h : Eqn n F G) : ∀ k < n, PowerSeries.coeff k (mc φ F) = PowerSeries.coeff k (ExA.mc φ G) := fun k hk => by
  rw [coeff_mc, coeff_mc, h k hk]
theorem Eqn.aeval (p : ℝ[X]) (h : Eqn n F G) : Eqn n (Polynomial.aeval F p) (Polynomial.aeval G p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | monomial m r => rw [aeval_monomial, aeval_monomial]; exact (Eqn.rfl' _).mul (h.pow m)
theorem Eqn.cpl {E E' : Mu ℝ[X]} (hE : ∀ k < n, PowerSeries.coeff k E = PowerSeries.coeff k E') (h : Eqn n F G) :
    Eqn n (ExA.cpl E F) (ExA.cpl E' G) := fun k hk => by
  rw [ExA.cpl, ExA.cpl, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [hE i (by omega)]; exact h.aeval _ (k - i) (by omega)

end eqn

theorem cF_mul' (c : ℝ) (x : Mu Fld) : cF c * x = c • x := by
  ext k : 1
  rw [cF, K0, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, Algebra.smul_def]

/-- The quotient by `μ^n`. -/
def Qi (n : ℕ) : Ideal (Mu Fld) := Ideal.span {(PowerSeries.X : Mu Fld) ^ n}
def Qn (n : ℕ) : Type := Mu Fld ⧸ Qi n
instance (n : ℕ) : CommRing (Qn n) := inferInstanceAs (CommRing (Mu Fld ⧸ Qi n))
instance (n : ℕ) : Algebra ℝ (Qn n) := inferInstanceAs (Algebra ℝ (Mu Fld ⧸ Qi n))
def qn (n : ℕ) : Mu Fld →ₐ[ℝ] Qn n := (Ideal.Quotient.mkₐ ℝ (Qi n) : Mu Fld →ₐ[ℝ] Mu Fld ⧸ Qi n)
theorem qn_eq {n : ℕ} {F G : Mu Fld} : qn n F = qn n G ↔ Eqn n F G := by
  change Ideal.Quotient.mk (Qi n) F = Ideal.Quotient.mk (Qi n) G ↔ _
  rw [Ideal.Quotient.eq, Qi, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  exact forall₂_congr fun k _ => by rw [map_sub, sub_eq_zero]

/-- All unknowns agree below order `n`. -/
structure Sm' (n : ℕ) (w w' : St) : Prop where
  ch : Eqn n w.ch w'.ch
  al : Eqn n w.al w'.al
  bs : Eqn n w.bs w'.bs
  ks : Eqn n w.ks w'.ks
  vs : Eqn n w.vs w'.vs
  Xs : Eqn n w.Xs w'.Xs
  rr : Eqn n w.rr w'.rr
  hh : ∀ k < n, PowerSeries.coeff k w.hh = PowerSeries.coeff k w'.hh
  E : ∀ k < n, PowerSeries.coeff k w.E = PowerSeries.coeff k w'.E
  be : ∀ k < n, PowerSeries.coeff k w.be = PowerSeries.coeff k w'.be
  th : ∀ k < n, PowerSeries.coeff k w.th = PowerSeries.coeff k w'.th

section same

variable {n : ℕ} {w w' : St} (h : Sm' n w w')
include h

theorem Sm'.hz : Eqn n w.hz w'.hz := fun k hk => by rw [St.hz, St.hz, coeff_mc, coeff_mc, h.hh k hk]
theorem Sm'.hn : Eqn n w.hn w'.hn := fun k hk => by rw [St.hn, St.hn, coeff_mc, coeff_mc, h.hh k hk]
theorem Sm'.bhh : Eqn n w.bhh w'.bhh := Eqn.mc _ (((Eqn.rfl' _).mul h.hn).sub ((Eqn.rfl' _).mul h.hz))
theorem Sm'.kah : Eqn n w.kah w'.kah := (Eqn.rfl' _).mul ((show Eqn n _ _ from Eqn.mc _ ((Eqn.rfl' _).mul h.hz)).add
  (show Eqn n _ _ from Eqn.mc _ ((Eqn.rfl' _).mul h.hn)))
theorem Sm'.uu : Eqn n w.uu w'.uu := ((Eqn.rfl' _).mul ((Eqn.rfl' _).mul (h.hz.add h.hn))).add h.vs
theorem Sm'.bb : Eqn n w.bb w'.bb := ((Eqn.rfl' _).add h.bhh).add h.bs
theorem Sm'.kk : Eqn n w.kk w'.kk := ((Eqn.rfl' _).add h.kah).add h.ks
theorem Sm'.s : Eqn n w.s w'.s := (Eqn.rfl' _).mul h.ch
theorem Sm'.bS : Eqn n w.bS w'.bS := Eqn.mc _ h.bs
theorem Sm'.hs : Eqn n w.hs w'.hs := Eqn.mc _ h.bS
theorem Sm'.L1 (t : ℝ) : ∀ k < n, PowerSeries.coeff k (w.L1 t) = PowerSeries.coeff k (w'.L1 t) := fun k hk => by
  rw [St.L1, St.L1, map_add, map_add, h.E k hk]
theorem Sm'.Qp (t : ℝ) : ∀ k < n, PowerSeries.coeff k (w.Qp t) = PowerSeries.coeff k (w'.Qp t) := fun k hk => by
  rw [St.Qp, St.Qp, map_add, map_add, h.be k hk]
theorem Sm'.cth : Eqn n (cM w.th) (cM w'.th) := fun k hk => by rw [cM, cM, coeff_mc, coeff_mc, h.th k hk]

end same

theorem mcE {n : ℕ} (φ : ℝ[X] → ℝ[X]) {E E' : Mu ℝ[X]} (h : ∀ k < n, PowerSeries.coeff k E = PowerSeries.coeff k E') :
    ∀ k < n, PowerSeries.coeff k (mc φ E) = PowerSeries.coeff k (mc φ E') := fun k hk => by rw [coeff_mc, coeff_mc, h k hk]
theorem Eqn.gM {n : ℕ} {F G F' G' : Mu Fld} (h : Eqn n F G) (h' : Eqn n F' G') : Eqn n (gM F F') (ExA.gM G G') :=
  (Eqn.rfl' _).mul (((show Eqn n _ _ from Eqn.mc _ h).mul (show Eqn n _ _ from Eqn.mc _ h')).add
    ((show Eqn n _ _ from Eqn.mc _ h).mul (show Eqn n _ _ from Eqn.mc _ h')))
theorem Eqn.GyM {n : ℕ} {F G : Mu Fld} (h : Eqn n F G) : Eqn n (GyM F) (ExA.GyM G) :=
  (((Eqn.rfl' _).mul (h.gM h)).add ((Eqn.rfl' _).mul (((Eqn.rfl' _).mul h).mul (show Eqn n _ _ from Eqn.mc _ h)))).add ((Eqn.rfl' _).mul (h.pow 2))
theorem Eqn.D {n : ℕ} (D : Fld →ₗ[ℝ] Fld) {F G : Mu Fld} (h : Eqn n F G) : Eqn n (ExA.mc D F) (ExA.mc D G) := Eqn.mc _ h

set_option maxHeartbeats 2000000 in
theorem ia_same (t : ℝ) {n : ℕ} {w w' : St} (h : Sm' n w w') : (w.ia t).map (qn n) = (w'.ia t).map (qn n) := by
  have q : ∀ {a b : Mu Fld}, Eqn n a b → qn n a = qn n b := fun h => qn_eq.2 h
  have r : ∀ F : Mu Fld, Eqn n F F := Eqn.rfl'
  simp only [IA.map, St.ia, IA.mk.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q h.uu
  · exact q h.bb
  · exact q h.kk
  · exact q h.al
  · exact q h.ch
  · exact q (Eqn.cpl (h.L1 t) h.s)
  · exact q (Eqn.cpl (mcE _ (h.L1 t)) h.s)
  · exact q (Eqn.cpl (mcE _ (h.Qp t)) h.s)
  · exact q (Eqn.cpl (h.Qp t) h.s)
  · exact q (Eqn.cpl (mcE _ (h.Qp t)) h.s)
  · exact q (Eqn.cpl (mcE _ (h.L1 t)) h.s)
  · exact q h.cth
  · exact q (h.al.gM (r _))
  · exact q (h.al.gM (r _))
  · exact q (h.al.gM h.uu)
  · exact q (h.al.gM h.bb)
  · exact q (h.bb.gM (r _))
  · exact q (h.bb.gM (r _))
  · exact q (h.bb.gM h.uu)
  · exact q (h.ch.gM h.bb)
  · exact q ((r _).gM h.uu)
  · exact q ((r _).gM h.uu)
  · exact q (h.uu.gM h.uu)
  · exact q h.al.GyM
  · exact q h.ch.GyM
  · exact q (h.uu.D _)
  · exact q (h.bb.D _)
  · exact q (h.uu.D _)
  · exact q (h.bb.D _)
  · exact q (h.kk.D _)
  · exact q (h.al.D _)
  · exact q (h.ch.D _)

set_option maxHeartbeats 2000000 in
theorem ba_same {n : ℕ} {w w' : St} (h : Sm' n w w') : w.ba.map (qn n) = w'.ba.map (qn n) := by
  have q : ∀ {a b : Mu Fld}, Eqn n a b → qn n a = qn n b := fun h => qn_eq.2 h
  have r : ∀ F : Mu Fld, Eqn n F F := Eqn.rfl'
  simp only [BA.map, St.ba, BA.mk.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q (((r _).add h.hz).add h.hs)
  · exact q (((r _).add h.hn).add ((r _).mul h.hs))
  · exact q (((r _).add (((r _).mul h.hz).D _)).add ((r _).mul h.bS))
  · exact q (((r _).add (((r _).mul h.hn).D _)).add ((r _).mul h.bS))
  · exact q h.rr
  · exact q h.bhh
  · exact q ((h.bhh.D _).add h.bS)
  · exact q h.uu
  · exact q (h.uu.D _)
  · exact q (h.kah.add h.ks)
  · exact q h.al
  · exact q (h.al.D _)
  · exact q h.Xs
  · exact q h.cth

theorem rows_same (t : ℝ) {n : ℕ} {w w' : St} (h : Sm' n w w') (K : ℕ) :
    (∀ i, Eqn n ((w.ia t).rows K i) ((w'.ia t).rows K i)) ∧ ∀ i, Eqn n (w.ba.rows K epr i) (w'.ba.rows K epr i) := by
  constructor
  · intro i
    have e1 := IA.rows_map (qn n) K (w.ia t) i
    have e2 := IA.rows_map (qn n) K (w'.ia t) i
    rw [ia_same t h] at e1
    exact qn_eq.1 (e1.symm.trans e2)
  · intro i
    have e1 := BA.rows_map (qn n) K w.ba epr i
    have e2 := BA.rows_map (qn n) K w'.ba epr i
    rw [ba_same h] at e1
    exact qn_eq.1 (e1.symm.trans e2)

/-- Order `k` of the rows does not depend on `K > k`. -/
theorem rows_K (t : ℝ) (w : St) (n K : ℕ) (hK : n ≤ K) :
    (∀ i, Eqn n ((w.ia t).rows K i) ((w.ia t).rows n i)) ∧ ∀ i, Eqn n (w.ba.rows K epr i) (w.ba.rows n epr i) := by
  have he : (qn n eps) ^ n = 0 := by
    rw [← map_pow, ← map_zero (qn n), qn_eq]
    intro k hk
    rw [eps, mul_pow, ← pow_mul, mu, PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_zero]
  constructor
  · intro i
    have e1 := IA.rows_map (qn n) K (w.ia t) i
    have e2 := IA.rows_map (qn n) n (w.ia t) i
    rw [IA_stab _ (show ((w.ia t).map (qn n)).e ^ n = 0 from he) hK] at e1
    exact qn_eq.1 (e1.symm.trans e2)
  · intro i
    have e1 := BA.rows_map (qn n) K w.ba epr i
    have e2 := BA.rows_map (qn n) n w.ba epr i
    rw [BA_stab _ _ (show (w.ba.map (qn n)).e ^ n = 0 from he) hK] at e1
    exact qn_eq.1 (e1.symm.trans e2)

theorem Sm'.adm {n : ℕ} {w w' : St} (h : Sm' n w w') (hw : w.Adm n) : w'.Adm n where
  sym k hk := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hw.sym k hk
    exact ⟨h.ch k hk ▸ a1, h.al k hk ▸ a2, h.bs k hk ▸ a3, h.ks k hk ▸ a4, h.vs k hk ▸ a5, h.Xs k hk ▸ a6, h.rr k hk ▸ a7⟩
  chS k hk := h.ch k hk ▸ hw.chS k hk
  bsS k hk := h.bs k hk ▸ hw.bsS k hk
theorem Sm'.sol {t : ℝ} {n : ℕ} {w w' : St} (h : Sm' n w w') (hw : w.Sol t n) : w'.Sol t n where
  toAdm := h.adm hw.toAdm
  int K hK k hk i := by rw [← (rows_same t h K).1 i k hk]; exact hw.int K hK k hk i
  bdy K hK k hk i := by rw [← (rows_same t h K).2 i k hk]; exact hw.bdy K hK k hk i
  bch k hk := by
    have : Eqn n (mc V w.ch - cF (1 / 2) * mu * w.Xs) (mc V w'.ch - cF (1 / 2) * mu * w'.Xs) := (h.ch.D V).sub ((Eqn.rfl' _).mul h.Xs)
    rw [← this k hk]; exact hw.bch k hk

end Formal3

/-- The equations of order `< n` contain only the coefficients of order `< n`; and the explicit solution solves order 0. -/
theorem sol_local (t : ℝ) (w w' : St) (n : ℕ) (h : ∀ k < n, PowerSeries.coeff k w.ch = PowerSeries.coeff k w'.ch ∧
    PowerSeries.coeff k w.al = PowerSeries.coeff k w'.al ∧ PowerSeries.coeff k w.bs = PowerSeries.coeff k w'.bs ∧
    PowerSeries.coeff k w.ks = PowerSeries.coeff k w'.ks ∧ PowerSeries.coeff k w.vs = PowerSeries.coeff k w'.vs ∧
    PowerSeries.coeff k w.Xs = PowerSeries.coeff k w'.Xs ∧ PowerSeries.coeff k w.rr = PowerSeries.coeff k w'.rr ∧
    PowerSeries.coeff k w.hh = PowerSeries.coeff k w'.hh ∧ PowerSeries.coeff k w.E = PowerSeries.coeff k w'.E ∧
    PowerSeries.coeff k w.be = PowerSeries.coeff k w'.be ∧ PowerSeries.coeff k w.th = PowerSeries.coeff k w'.th) (hw : w.Sol t n) :
    w'.Sol t n :=
  Formal3.Sm'.sol ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2.1, fun k hk => (h k hk).2.2.1, fun k hk => (h k hk).2.2.2.1,
    fun k hk => (h k hk).2.2.2.2.1, fun k hk => (h k hk).2.2.2.2.2.1, fun k hk => (h k hk).2.2.2.2.2.2.1, fun k hk => (h k hk).2.2.2.2.2.2.2.1,
    fun k hk => (h k hk).2.2.2.2.2.2.2.2.1, fun k hk => (h k hk).2.2.2.2.2.2.2.2.2.1, fun k hk => (h k hk).2.2.2.2.2.2.2.2.2.2⟩ hw

namespace Formal3

/-! ## Order zero -/

def c0 : Mu Fld →ₐ[ℝ] Fld := { (PowerSeries.constantCoeff : Mu Fld →+* Fld) with
  commutes' := fun r => by
    change PowerSeries.constantCoeff (algebraMap ℝ (Mu Fld) r) = _
    rw [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }
theorem c0_eq (F : Mu Fld) : c0 F = PowerSeries.coeff 0 F := (PowerSeries.coeff_zero_eq_constantCoeff_apply F).symm
theorem c0_K0 (a : Fld) : c0 (K0 a) = a := by rw [c0_eq, K0, PowerSeries.coeff_zero_C]
theorem c0_mu : c0 mu = 0 := by rw [c0_eq, mu, PowerSeries.coeff_zero_X]
theorem c0_eps : c0 eps = 0 := by rw [eps, map_mul, map_pow, c0_mu]; ring
theorem c0_epr : c0 epr = algebraMap ℝ Fld (5 / 8) := by rw [epr, map_sub, map_mul, map_pow, c0_mu, c0_K0]; ring
theorem c0_cs : c0 csM = 1 := by rw [csM, map_sub, map_pow, c0_mu, map_one]; ring

theorem IA_lead_map {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (x : IA B) (r : B) (i : Fin 5) :
    (x.map φ).lead (φ r) i = φ (x.lead r i) := by
  have c : ∀ r : ℝ, φ (algebraMap ℝ B r) = algebraMap ℝ B' r := φ.commutes
  fin_cases i <;> simp only [IA.lead, c, IA.map, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg]
theorem BA_lead_map {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (x : BA B) (i : Fin 7) :
    (x.map φ).lead i = φ (x.lead i) := by
  have c : ∀ r : ℝ, φ (algebraMap ℝ B r) = algebraMap ℝ B' r := φ.commutes
  fin_cases i <;> simp only [BA.lead, BA.map, BA.y, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, c]
theorem Std_map {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') {x : IA B} {r : B} (h : x.Std r) :
    (x.map φ).Std (φ r) where
  U0 := by have := congrArg φ h.U0; simpa only [IA.map, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg] using this
  U1 := by have := congrArg φ h.U1; simpa only [IA.map, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg] using this
  LU0 := by have := congrArg φ h.LU0; simpa only [IA.map, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg] using this
  LU1 := by have := congrArg φ h.LU1; simpa only [IA.map, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg] using this
  g00 := congrArg φ h.g00
  g01 := by have := congrArg φ h.g01; simpa only [IA.map, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg] using this

theorem rows0 (t : ℝ) (w : St) (K : ℕ) (hK : 1 ≤ K) :
    (∀ i, PowerSeries.coeff 0 ((w.ia t).rows K i) = PowerSeries.coeff 0 ((w.ia t).lead (K0 rhF) i)) ∧
    ∀ i, PowerSeries.coeff 0 (w.ba.rows K epr i) = PowerSeries.coeff 0 (w.ba.lead i) := by
  constructor
  · intro i
    rw [← c0_eq, ← c0_eq]
    refine (IA.rows_map c0 K _ i).symm.trans (Eq.trans ?_ (IA_lead_map c0 _ (K0 rhF) i))
    rw [IA_stab _ (m := 1) (by rw [pow_one]; exact c0_eps) hK]
    exact IA_zero _ _ c0_eps c0_cs (Std_map _ (ia_std t w)) i
  · intro i
    rw [← c0_eq, ← c0_eq]
    refine (BA.rows_map c0 K _ epr i).symm.trans (Eq.trans ?_ (BA_lead_map c0 _ i))
    rw [BA_stab _ _ (m := 1) (by rw [pow_one]; exact c0_eps) hK, c0_epr]
    exact BA_zero _ c0_eps i

/-! ## Symmetry -/

theorem sym_add {F G : Fld} (h : Sym F) (h' : Sym G) : Sym (F + G) :=
  ⟨fun a b => by rw [show (F + G).1 = F.1 + G.1 from rfl, cf_add, cf_add, h.1, h'.1],
   fun a b o => by rw [show (F + G).1 = F.1 + G.1 from rfl, cf_add, h.2 a b o, h'.2 a b o, add_zero]⟩
theorem sym_smul (c : ℝ) {F : Fld} (h : Sym F) : Sym (c • F) :=
  ⟨fun a b => by rw [show (c • F).1 = c • F.1 from rfl, cf_smul, cf_smul, h.1],
   fun a b o => by rw [show (c • F).1 = c • F.1 from rfl, cf_smul, h.2 a b o, mul_zero]⟩
theorem sym_zero : Sym (0 : Fld) := ⟨fun a b => by simp [cf], fun a b _ => by simp [cf]⟩
theorem cf_one (a b : ℕ) : cf (1 : FR) a b = if a = 0 ∧ b = 0 then 1 else 0 := by
  rw [cf, PowerSeries.coeff_one]
  by_cases hb : b = 0 <;> simp [hb, PowerSeries.coeff_one]
theorem sym_one : Sym (1 : Fld) := by
  refine ⟨fun a b => by rw [show (1 : Fld).1 = 1 from rfl, cf_one, cf_one]; congr 1; exact propext and_comm, fun a b o => by
    rw [show (1 : Fld).1 = 1 from rfl, cf_one, if_neg]; rintro ⟨rfl, rfl⟩; exact absurd o (by decide)⟩
theorem sym_alg (c : ℝ) : Sym (algebraMap ℝ Fld c) := by rw [Algebra.algebraMap_eq_smul_one]; exact sym_smul _ sym_one
theorem cf_sq (a b : ℕ) : cf (zeR ^ 2) a b = (if a = 2 ∧ b = 0 then 1 else 0) ∧ cf (etR ^ 2) a b = if a = 0 ∧ b = 2 then 1 else 0 := by
  have e1 : zeR = PowerSeries.C (PowerSeries.X : PowerSeries ℝ) := FR.ext fun a b => by
    rw [zeR, cf_mkF, cf, PowerSeries.coeff_C]
    by_cases hb : b = 0
    · simp [hb, PowerSeries.coeff_X]
    · simp [hb]
  have e2 : etR = (PowerSeries.X : FR) := FR.ext fun a b => by
    rw [etR, cf_mkF, cf, PowerSeries.coeff_X]
    by_cases hb : b = 1
    · simp [hb, PowerSeries.coeff_one]
    · simp [hb]
  constructor
  · rw [e1, ← map_pow, cf, PowerSeries.coeff_C]
    by_cases hb : b = 0
    · simp [hb, PowerSeries.coeff_X_pow]
    · simp [hb]
  · rw [e2, cf, PowerSeries.coeff_X_pow]
    by_cases hb : b = 2
    · simp [hb, PowerSeries.coeff_one]
    · simp [hb]
theorem sym_TT : Sym (et ^ 2 + ze ^ 2) := by
  have h : ∀ a b, cf (et ^ 2 + ze ^ 2 : Fld).1 a b = (if a = 0 ∧ b = 2 then 1 else 0) + if a = 2 ∧ b = 0 then 1 else 0 := fun a b => by
    rw [← (cf_sq a b).1, ← (cf_sq a b).2, ← cf_add]; rfl
  refine ⟨fun a b => ?_, fun a b o => ?_⟩
  · rw [h, h, add_comm]; congr 2 <;> exact propext and_comm
  · rw [h, if_neg, if_neg, add_zero]
    · rintro ⟨rfl, rfl⟩; exact absurd o (by decide)
    · rintro ⟨rfl, rfl⟩; exact absurd o (by decide)
theorem VS_zero : VS (0 : Fld) := fun d => by
  have : ∀ a b, cf (0 : Fld).1 a b = 0 := fun a b => by simp [cf]
  simp only [rS, this]; simp
theorem syS_of_sym {G : Fld} (h : Sym G) : SyS G := by
  have := symS_of_sym (N := 1) (F := K0 G) (fun k hk => by
    rw [Nat.lt_one_iff.1 hk, K0, PowerSeries.coeff_zero_C]; exact h) 0 one_pos
  rwa [K0, PowerSeries.coeff_zero_C] at this

theorem coeff_lt {α : Type} [CommSemiring α] (F : Mu α) (d : α) {k n : ℕ} (h : k < n) :
    PowerSeries.coeff k F = PowerSeries.coeff k (F + mu ^ n * K0 d) := by
  rw [map_add, mu, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]
theorem coeff_at {α : Type} [CommSemiring α] (F : Mu α) (d : α) (n : ℕ) :
    PowerSeries.coeff n (F + mu ^ n * K0 d) = PowerSeries.coeff n F + d := by
  rw [map_add, mu, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, K0, PowerSeries.coeff_zero_C]
theorem pert_same (w : St) (n : ℕ) (d : Dt) : Sm' n w (w.pert n d) :=
  ⟨fun _ hk => coeff_lt _ _ hk, fun _ hk => coeff_lt _ _ hk, fun _ hk => coeff_lt _ _ hk, fun _ hk => coeff_lt _ _ hk, fun _ hk => coeff_lt _ _ hk,
   fun _ hk => coeff_lt _ _ hk, fun _ hk => coeff_lt _ _ hk, fun _ hk => coeff_lt _ _ hk, fun _ hk => coeff_lt _ _ hk, fun _ hk => coeff_lt _ _ hk,
   fun _ hk => coeff_lt _ _ hk⟩
/-- The conditions of order `n` on the changed state. -/
theorem pert_adm (w : St) (n : ℕ) (d : Dt) (hw : w.Adm n)
    (hs : Sym (PowerSeries.coeff n w.ch + d.ch) ∧ Sym (PowerSeries.coeff n w.al + d.al) ∧ Sym (PowerSeries.coeff n w.bs + d.bs) ∧
      Sym (PowerSeries.coeff n w.ks + d.ks) ∧ Sym (PowerSeries.coeff n w.vs + d.vs) ∧ Sym (PowerSeries.coeff n w.Xs + d.Xs) ∧
      Sym (PowerSeries.coeff n w.rr + d.rr)) (h1 : VS (PowerSeries.coeff n w.ch + d.ch)) (h2 : VS (PowerSeries.coeff n w.bs + d.bs)) :
    (w.pert n d).Adm (n + 1) := by
  have a := (pert_same w n d).adm hw
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
  · exact a.sym k h
  · simp only [St.pert, coeff_at]; exact hs
  · exact a.chS k h
  · simp only [St.pert, coeff_at]; exact h1
  · exact a.bsS k h
  · simp only [St.pert, coeff_at]; exact h2

end Formal3

open Formal3 in
theorem base_sol {t : ℝ} (b : Base t) (hb : b.Lead) : b.st.Sol t 1 where
  sym k hk := by
    rw [Nat.lt_one_iff.1 hk]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Base.st, K0, PowerSeries.coeff_zero_C]; exact b.sym.1
    · rw [Base.st, K0, PowerSeries.coeff_zero_C]; exact b.sym.2.1
    · rw [Base.st, map_zero]; exact sym_zero
    · rw [Base.st, map_zero]; exact sym_zero
    · rw [Base.st, K0, PowerSeries.coeff_zero_C]; exact b.sym.2.2
    · rw [Base.st, cF, K0, PowerSeries.coeff_zero_C]; exact sym_alg _
    · have : PowerSeries.coeff 0 b.st.rr = algebraMap ℝ Fld (1 - Spin.j ^ 2 / 4) + (Spin.j ^ 2 / 8 : ℝ) • (et ^ 2 + ze ^ 2) + algebraMap ℝ Fld b.h1
          + (b.h3 / 2 : ℝ) • (et ^ 2 + ze ^ 2) := by
        rw [← c0_eq]
        simp only [Base.st, cF, map_add, map_mul, c0_K0, Algebra.smul_def]
      rw [this]
      exact sym_add (sym_add (sym_add (sym_alg _) (sym_smul _ sym_TT)) (sym_alg _)) (sym_smul _ sym_TT)
  chS k hk := by rw [Nat.lt_one_iff.1 hk, Base.st, K0, PowerSeries.coeff_zero_C]; exact b.chS.1
  bsS k hk := by rw [Nat.lt_one_iff.1 hk, Base.st, map_zero]; exact VS_zero
  int K hK k hk i := by rw [Nat.lt_one_iff.1 hk, (rows0 t _ K hK).1 i, hb.int i, map_zero]
  bdy K hK k hk i := by rw [Nat.lt_one_iff.1 hk, (rows0 t _ K hK).2 i]; exact hb.bdy i
  bch k hk := by
    have : PowerSeries.coeff 0 (mc V b.st.ch - cF (1 / 2) * mu * b.st.Xs) = V b.ch := by
      rw [← c0_eq, map_sub, map_mul, map_mul, c0_mu, c0_eq, coeff_mc, Base.st, K0, PowerSeries.coeff_zero_C]; ring
    rw [Nat.lt_one_iff.1 hk, this]; exact b.chS.2

open Formal3 in
/-- One more order. -/
theorem sol_step {t : ℝ} (ht : Analytic.IsT1 t) (b : Base t) (w : St) (ho : w.Over b) (n : ℕ) (hn : 1 ≤ n) (hw : w.Sol t n) : ∃ d : Dt, (w.pert n d).Sol t (n + 1) := by
  let d0 : Dt := ⟨-PowerSeries.coeff n w.ch, -PowerSeries.coeff n w.al, -PowerSeries.coeff n w.bs, -PowerSeries.coeff n w.ks,
    -PowerSeries.coeff n w.vs, -PowerSeries.coeff n w.Xs, -PowerSeries.coeff n w.rr, -PowerSeries.coeff n w.hh, -PowerSeries.coeff n w.E,
    -PowerSeries.coeff n w.be, -PowerSeries.coeff n w.th⟩
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = w.pert n d0 := ⟨_, rfl⟩
  have s0 : Sm' n w w0 := hw0 ▸ pert_same w n d0
  have sol0 : w0.Sol t n := s0.sol hw
  have z : PowerSeries.coeff n w0.ch = 0 ∧ PowerSeries.coeff n w0.al = 0 ∧ PowerSeries.coeff n w0.bs = 0 ∧ PowerSeries.coeff n w0.ks = 0 ∧
      PowerSeries.coeff n w0.vs = 0 ∧ PowerSeries.coeff n w0.Xs = 0 ∧ PowerSeries.coeff n w0.rr = 0 := by
    subst hw0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact (coeff_at _ _ _).trans (add_neg_cancel _)
  have adm0 : w0.Adm (n + 1) := by
    rw [hw0]
    refine pert_adm w n d0 hw.toAdm ?_ ?_ ?_
    · simp only [d0, add_neg_cancel]; exact ⟨sym_zero, sym_zero, sym_zero, sym_zero, sym_zero, sym_zero, sym_zero⟩
    · simp only [d0, add_neg_cancel]; exact VS_zero
    · simp only [d0, add_neg_cancel]; exact VS_zero
  have ov0 : w0.Over b := by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := ho
    exact ⟨(s0.ch 0 hn).symm.trans b1, (s0.al 0 hn).symm.trans b2, (s0.bs 0 hn).symm.trans b3, (s0.ks 0 hn).symm.trans b4, (s0.vs 0 hn).symm.trans b5,
      (s0.Xs 0 hn).symm.trans b6, (s0.rr 0 hn).symm.trans b7, (s0.hh 0 hn).symm.trans b8, (s0.E 0 hn).symm.trans b9, (s0.be 0 hn).symm.trans b10,
      (s0.th 0 hn).symm.trans b11⟩
  obtain ⟨y1, y2, y3, y4⟩ := rows_sym t w0 (n + 1) (n + 1) n adm0 (Nat.lt_succ_self n)
  obtain ⟨p1, p2⟩ := rows_pair b w0 ov0 n (n + 1) sol0 adm0 le_rfl
  have eV : ∀ X : Mu Fld, PowerSeries.coeff n (cF (1 / 2) * mu * X) = (1 / 2 : ℝ) • PowerSeries.coeff (n - 1) X := fun X => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [mul_assoc, cF_mul', PowerSeries.coeff_smul, mu, PowerSeries.coeff_succ_X_mul]; rfl
  have hV : SyS (PowerSeries.coeff n (mc V w0.ch - cF (1 / 2) * mu * w0.Xs)) := by
    rw [map_sub, coeff_mc, z.1, map_zero, zero_sub, eV, ← neg_smul]
    exact syS_of_sym (sym_smul _ (sol0.sym (n - 1) (by omega)).2.2.2.2.2.1)
  have p2' : Pair (PowerSeries.coeff n (w0.ba.rows (n + 1) epr 3) + PowerSeries.coeff n (w0.ba.rows (n + 1) epr 0))
      (PowerSeries.coeff n (w0.ba.rows (n + 1) epr 4) + (1 / 2 : ℝ) • PowerSeries.coeff n (w0.ba.rows (n + 1) epr 0)) := by
    rw [map_add, map_add, cF_mul', PowerSeries.coeff_smul] at p2; exact p2
  obtain ⟨d1, a1, i1, b1, v1⟩ := lin_solve ht b (fun i => PowerSeries.coeff n ((w0.ia t).rows (n + 1) i))
    (fun i => PowerSeries.coeff n (w0.ba.rows (n + 1) epr i)) (PowerSeries.coeff n (mc V w0.ch - cF (1 / 2) * mu * w0.Xs)) y1 y2 y3 y4 hV p1 p2'
  have s1 : Sm' n w0 (w0.pert n d1) := pert_same w0 n d1
  have sol1 : (w0.pert n d1).Sol t n := s1.sol sol0
  have fin : (w0.pert n d1).Sol t (n + 1) := by
    refine { toAdm := ?_, int := ?_, bdy := ?_, bch := ?_ }
    · refine pert_adm w0 n d1 sol0.toAdm ?_ ?_ ?_
      · rw [z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2]
        simp only [zero_add]; exact a1.sym
      · rw [z.1, zero_add]; exact a1.chS
      · rw [z.2.2.1, zero_add]; exact a1.bsS
    · intro K hK k hk i
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact sol1.int K (by omega) k h i
      · rw [(lin_step b w0 ov0 k hn d1 K hK).2.1 i, (rows_K t w0 (k + 1) K hK).1 i k (Nat.lt_succ_self k), add_comm]; exact i1 i
    · intro K hK k hk i
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact sol1.bdy K (by omega) k h i
      · rw [(lin_step b w0 ov0 k hn d1 K hK).2.2.2 i, (rows_K t w0 (k + 1) K hK).2 i k (Nat.lt_succ_self k), add_comm]; exact b1 i
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact sol1.bch k h
      · have : PowerSeries.coeff k (mc V (w0.pert k d1).ch - cF (1 / 2) * mu * (w0.pert k d1).Xs) =
            V d1.ch + PowerSeries.coeff k (mc V w0.ch - cF (1 / 2) * mu * w0.Xs) := by
          rw [map_sub, map_sub, eV, eV, ← s1.Xs (k - 1) (by omega), coeff_mc, coeff_mc, show PowerSeries.coeff k (w0.pert k d1).ch = _ from coeff_at _ _ _,
            z.1, map_zero, zero_add]; ring
        rw [this]; exact v1
  refine ⟨⟨d0.ch + d1.ch, d0.al + d1.al, d0.bs + d1.bs, d0.ks + d1.ks, d0.vs + d1.vs, d0.Xs + d1.Xs, d0.rr + d1.rr, d0.hh + d1.hh,
    d0.E + d1.E, d0.be + d1.be, d0.th + d1.th⟩, ?_⟩
  have e : ∀ {α : Type} [CommRing α] (F : Mu α) (x y : α), F + mu ^ n * K0 x + mu ^ n * K0 y = F + mu ^ n * K0 (x + y) := fun F x y => by
    rw [K0, K0, K0, map_add]; ring
  have : w0.pert n d1 = w.pert n ⟨d0.ch + d1.ch, d0.al + d1.al, d0.bs + d1.bs, d0.ks + d1.ks, d0.vs + d1.vs, d0.Xs + d1.Xs, d0.rr + d1.rr,
      d0.hh + d1.hh, d0.E + d1.E, d0.be + d1.be, d0.th + d1.th⟩ := by
    subst hw0; simp only [St.pert, e]
  rw [← this]; exact fin

end

end ExA

end KerrPerfectFluid
