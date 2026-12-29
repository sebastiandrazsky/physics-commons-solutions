import KerrSource.Core.Formal.FirstCoefficients

/-! # The formal solution: algebra behind the compatibility of the rows on `S` -/

open Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace Formal1

/-! ### The identities behind the symmetry and the compatibility of the rows, in a ring with an involution `σ` and a derivation `D` (`-2T∂_T`), modulo an ideal `J` -/

/-- The relations of the entries on `S`. -/
structure SRel {R : Type} [CommRing R] [Algebra ℝ R] (x : BA R) (σ : R →ₐ[ℝ] R) (D : R →ₗ[ℝ] R) (J : Ideal R) : Prop where
  leib : ∀ a b, D (a * b) = D a * b + a * D b
  e : σ x.e = x.e ∧ D x.e = 0
  T : σ x.T = x.Ti ∧ σ x.Ti = x.T
  dT : D x.T = -2 * x.T ∧ D x.Ti = 2 * x.Ti
  p : σ x.p1' - x.p2' ∈ J ∧ σ x.p2' - x.p1' ∈ J
  q : σ x.q1' - x.q2' ∈ J ∧ σ x.q2' - x.q1' ∈ J
  dp : D x.p1' - (x.q1' - x.p1') ∈ J ∧ D x.p2' - (x.p2' - x.q2') ∈ J
  s : σ x.rr = x.rr ∧ σ x.bh = x.bh ∧ σ x.u = x.u ∧ σ x.ka = x.ka ∧ σ x.al = x.al ∧ σ x.Xx = x.Xx ∧ σ x.th = x.th
  V : σ x.Va = x.Va - D x.al ∧ σ x.Vu = x.Vu - D x.u ∧ σ x.Vbh - (x.Vbh - D x.bh) ∈ J

section ident

variable {R : Type} [CommRing R] [Algebra ℝ R] {x : BA R} {σ : R →ₐ[ℝ] R} {D : R →ₗ[ℝ] R} {J : Ideal R}

theorem SRel.one (h : SRel x σ D J) : D 1 = 0 := by
  have := h.leib 1 1
  rw [mul_one, one_mul, mul_one] at this
  linear_combination -this
theorem SRel.alg (h : SRel x σ D J) (c : ℝ) : D (algebraMap ℝ R c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h.one, smul_zero]
theorem SRel.num (h : SRel x σ D J) (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := by
  have := h.alg (OfNat.ofNat n)
  rwa [map_ofNat] at this
theorem SRel.pow (h : SRel x σ D J) (a : R) (n : ℕ) : D (a ^ (n + 1)) = (n + 1 : ℕ) * a ^ n * D a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, h.leib, ih]; push_cast; ring
theorem SRel.p2 (h : SRel x σ D J) (a : R) : D (a ^ 2) = 2 * a * D a := by
  rw [h.pow a 1]; push_cast; ring
theorem SRel.p3 (h : SRel x σ D J) (a : R) : D (a ^ 3) = 3 * a ^ 2 * D a := by
  rw [h.pow a 2]; push_cast; ring
theorem SRel.p4 (h : SRel x σ D J) (a : R) : D (a ^ 4) = 4 * a ^ 3 * D a := by
  rw [h.pow a 3]; push_cast; ring

/-- `J`-congruence as an equation in the quotient. -/
theorem qeq {a b : R} (h : a - b ∈ J) : Ideal.Quotient.mkₐ ℝ J a = Ideal.Quotient.mkₐ ℝ J b := by
  rw [← sub_eq_zero, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.2 h
theorem qmem {a : R} (h : Ideal.Quotient.mkₐ ℝ J a = 0) : a ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 h

local notation "κ" => algebraMap ℝ R
local notation "π" => Ideal.Quotient.mkₐ ℝ J

/-- Values at `e`. -/
theorem e_ro : x.ro.eval x.e = 1 + x.e ^ 2 * x.rr := by simp [BA.ro]; ring

theorem e_r0 : x.rowr.eval x.e = x.ro.eval x.e ^ 2 * (2 * x.rr + x.e ^ 2 * x.rr ^ 2 - (x.p1' + x.p2') - x.e ^ 2 * (x.p1' * x.p2'))
    + κ (Spin.j ^ 2 - 1) * (x.ro.eval x.e ^ 2 - x.Psq.eval x.e) := by
  simp only [BA.rowr, BA.t, BA.hf, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
theorem e_Q : x.Q.eval x.e = 1 + x.e ^ 2 * (κ (1 / 2) + x.bh) := by simp [BA.Q, BA.hf]
theorem e_VQ : x.VQ.eval x.e = x.e ^ 2 * (κ (1 / 4) + x.Vbh) := by simp [BA.VQ, BA.hf]
theorem e_Psq : x.Psq.eval x.e = κ (1 / 4) * (x.Ti * (1 + x.e ^ 2 * x.p1') ^ 2
    + 2 * (1 + x.e ^ 2 * x.p1') * (1 + x.e ^ 2 * x.p2') + x.T * (1 + x.e ^ 2 * x.p2') ^ 2) := by
  simp only [BA.Psq, BA.hf, BA.p1, BA.p2, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
theorem e_yQ2 : x.yQ2.eval x.e = -κ (1 / 4) * (x.Ti * (1 + x.e ^ 2 * x.p1') ^ 2
    - 2 * (1 + x.e ^ 2 * x.p1') * (1 + x.e ^ 2 * x.p2') + x.T * (1 + x.e ^ 2 * x.p2') ^ 2) := by
  simp only [BA.yQ2, BA.hf, BA.p1, BA.p2, eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
theorem e_VP : x.VP.eval x.e = κ (1 / 2) * (x.Ti * (1 + x.e ^ 2 * x.p1') + (1 + x.e ^ 2 * x.p2')) * (1 + x.e ^ 2 * x.q1') := by
  simp only [BA.VP, BA.hf, BA.p1, BA.p2, BA.q1, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one]
theorem e_Vy : x.Vy.eval x.e = -κ (1 / 2) * (x.Ti * (1 + x.e ^ 2 * x.p1') - (1 + x.e ^ 2 * x.p2')) * (1 + x.e ^ 2 * x.q1') := by
  simp only [BA.Vy, BA.hf, BA.p1, BA.p2, BA.q1, eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C, eval_one]
theorem e_E : x.E.eval x.e = x.ro.eval x.e ^ 2 + x.e ^ 2 * κ (Spin.j ^ 2 - 1) := by
  simp only [BA.E, BA.t, BA.hf, eval_add, eval_mul, eval_pow, eval_X, eval_C]
theorem e_Z : x.Z.eval x.e = 2 * x.ro.eval x.e ^ 2 + x.e ^ 2 * κ (Spin.j ^ 2 - 1) - (1 + x.e ^ 2 * x.p1') * (1 + x.e ^ 2 * x.p2') := by
  simp only [BA.Z, BA.t, BA.hf, BA.p1, BA.p2, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
theorem e_S1 : x.S1.eval x.e = x.ro.eval x.e ^ 2 * (1 + x.e ^ 2 * x.q1') * (1 + x.e ^ 2 * x.p2')
    + x.e ^ 2 * κ (Spin.j ^ 2 - 1) * x.VP.eval x.e := by
  simp only [BA.S1, BA.t, BA.hf, BA.q1, BA.p2, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one]
theorem e_N : x.N.eval x.e = (x.ro.eval x.e ^ 2) ^ 2 - x.e ^ 2 * x.ro.eval x.e ^ 2 + x.e ^ 2 * κ (Spin.j ^ 2) * x.Psq.eval x.e := by
  simp only [BA.N, BA.t, BA.hf, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
theorem e_D : x.D.eval x.e = x.ro.eval x.e ^ 2 * (x.ro.eval x.e + x.e) ^ 2 + x.e ^ 2 * κ (Spin.j ^ 2) * x.Psq.eval x.e := by
  simp only [BA.D, BA.t, BA.hf, eval_add, eval_mul, eval_pow, eval_X, eval_C]
theorem e_N2 : x.N2.eval x.e = x.E.eval x.e ^ 2 - x.e ^ 2 * κ (Spin.j ^ 2) * x.yQ2.eval x.e := by
  simp only [BA.N2, BA.hf, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
theorem e_VN : x.VN.eval x.e = (2 * x.ro.eval x.e ^ 2 - x.e ^ 2) * x.S1.eval x.e
    + x.e ^ 2 * κ (Spin.j ^ 2) * x.VP.eval x.e * x.Z.eval x.e := by
  simp only [BA.VN, BA.t, BA.hf, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
theorem e_VD : x.VD.eval x.e = (2 * x.ro.eval x.e ^ 2 + 3 * x.e * x.ro.eval x.e + x.e ^ 2) * x.S1.eval x.e
    + x.e ^ 2 * κ (Spin.j ^ 2) * x.VP.eval x.e * x.Z.eval x.e := by
  simp only [BA.VD, BA.t, BA.hf, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]

theorem half4 {R' : Type} [CommRing R'] [Algebra ℝ R'] : algebraMap ℝ R' (1 / 2) = 2 * algebraMap ℝ R' (1 / 4) := by
  rw [← map_ofNat (algebraMap ℝ R') 2, ← map_mul]; norm_num

theorem two2 {R' : Type} [CommRing R'] [Algebra ℝ R'] : 2 * algebraMap ℝ R' (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap ℝ R') 2, ← map_mul]; norm_num

/-- Differentiate, reduce modulo `J`. -/

macro "dsig" h:term : tactic => `(tactic| simp only [map_add, map_sub, map_neg, SRel.leib $h, SRel.p2 $h, SRel.p3 $h, SRel.p4 $h, SRel.one $h, SRel.alg $h, SRel.num $h,
  map_mul, map_pow, map_one, map_ofNat, AlgHom.commutes, (SRel.e $h).1, (SRel.e $h).2, (SRel.T $h).1, (SRel.T $h).2, (SRel.dT $h).1, (SRel.dT $h).2,
  qeq (SRel.p $h).1, qeq (SRel.p $h).2, qeq (SRel.q $h).1, qeq (SRel.q $h).2, qeq (SRel.dp $h).1, qeq (SRel.dp $h).2,
  (SRel.s $h).1, (SRel.s $h).2.1, (SRel.s $h).2.2.1, (SRel.s $h).2.2.2.1, (SRel.s $h).2.2.2.2.1, (SRel.s $h).2.2.2.2.2.1, (SRel.s $h).2.2.2.2.2.2,
  (SRel.V $h).1, (SRel.V $h).2.1, qeq (SRel.V $h).2.2, zero_mul, mul_zero, add_zero, zero_add, sub_zero, map_zero, neg_zero])

theorem d_Psq (h : SRel x σ D J) : π (D (x.Psq.eval x.e)) = π (x.VP.eval x.e) - π (σ (x.VP.eval x.e)) := by
  rw [e_Psq, e_VP]; dsig h; rw [half4]; ring
theorem d_yQ2 (h : SRel x σ D J) : π (D (x.yQ2.eval x.e)) = π (x.Vy.eval x.e) - π (σ (x.Vy.eval x.e)) := by
  rw [e_yQ2, e_Vy]; dsig h; rw [half4]; ring
theorem d_Q (h : SRel x σ D J) : π (D (x.Q.eval x.e)) = π (x.VQ.eval x.e) - π (σ (x.VQ.eval x.e)) := by
  rw [e_Q, e_VQ]; dsig h; ring
theorem s_ro (h : SRel x σ D J) : σ (x.ro.eval x.e) = x.ro.eval x.e := by rw [e_ro]; dsig h
theorem s_Q (h : SRel x σ D J) : σ (x.Q.eval x.e) = x.Q.eval x.e := by rw [e_Q]; dsig h
theorem s_Psq (h : SRel x σ D J) : π (σ (x.Psq.eval x.e)) = π (x.Psq.eval x.e) := by rw [e_Psq]; dsig h; ring
theorem s_yQ2 (h : SRel x σ D J) : π (σ (x.yQ2.eval x.e)) = π (x.yQ2.eval x.e) := by rw [e_yQ2]; dsig h; ring
theorem s_E (h : SRel x σ D J) : σ (x.E.eval x.e) = x.E.eval x.e := by
  have h4 := s_ro h
  rw [e_E]; generalize x.ro.eval x.e = r at *; dsig h; rw [h4]
theorem s_Z (h : SRel x σ D J) : π (σ (x.Z.eval x.e)) = π (x.Z.eval x.e) := by
  have h4 := s_ro h
  rw [e_Z]; generalize x.ro.eval x.e = r at *; dsig h; rw [h4]; ring
theorem s_r0 (h : SRel x σ D J) : π (σ (x.rowr.eval x.e)) = π (x.rowr.eval x.e) := by
  have h4 := s_ro h; have h5 := s_Psq h
  rw [e_r0]
  generalize x.ro.eval x.e = r at *
  generalize x.Psq.eval x.e = b at *
  dsig h; rw [h4, h5]; ring
theorem s_N (h : SRel x σ D J) : π (σ (x.N.eval x.e)) = π (x.N.eval x.e) := by
  have h4 := s_ro h; have h5 := s_Psq h
  rw [e_N]
  generalize x.ro.eval x.e = r at *
  generalize x.Psq.eval x.e = b at *
  dsig h; rw [h4, h5]
theorem s_D (h : SRel x σ D J) : π (σ (x.D.eval x.e)) = π (x.D.eval x.e) := by
  have h4 := s_ro h; have h5 := s_Psq h
  rw [e_D]
  generalize x.ro.eval x.e = r at *
  generalize x.Psq.eval x.e = b at *
  dsig h; rw [h4, h5]
theorem s_N2 (h : SRel x σ D J) : π (σ (x.N2.eval x.e)) = π (x.N2.eval x.e) := by
  have h4 := s_E h; have h5 := s_yQ2 h
  rw [e_N2]
  generalize x.E.eval x.e = r at *
  generalize x.yQ2.eval x.e = b at *
  dsig h; rw [h4, h5]
/-- `Z D(ro²)` is `S1 - σ S1` up to the derivative of row `r`. -/
theorem d_ro (h : SRel x σ D J) : 2 * π (x.ro.eval x.e) * π (D (x.ro.eval x.e)) * π (x.Z.eval x.e) = π (x.S1.eval x.e) - π (σ (x.S1.eval x.e))
    + π x.e ^ 2 * π (D (x.rowr.eval x.e)) := by
  have h1 := d_Psq h; have h4 := s_ro h
  have h2 : π (D (x.ro.eval x.e)) = π x.e ^ 2 * π (D x.rr) := by rw [e_ro]; dsig h
  have h3 : π (x.ro.eval x.e) = 1 + π x.e ^ 2 * π x.rr := by rw [e_ro]; simp only [map_add, map_mul, map_pow, map_one]
  rw [e_r0, e_Z, e_S1]
  generalize x.ro.eval x.e = r at *
  generalize x.Psq.eval x.e = b at *
  generalize x.VP.eval x.e = vb at *
  dsig h
  rw [h4, h1, h2, h3]; ring
theorem d_N (h : SRel x σ D J) : π (x.Z.eval x.e) * π (D (x.N.eval x.e)) = π (x.VN.eval x.e) - π (σ (x.VN.eval x.e))
    + (2 * π (x.ro.eval x.e) ^ 2 - π x.e ^ 2) * π x.e ^ 2 * π (D (x.rowr.eval x.e)) := by
  have h1 := d_Psq h; have h2 := d_ro h; have h4 := s_ro h; have h5 := s_Z h
  rw [e_N, e_VN]
  generalize x.ro.eval x.e = r at *
  generalize x.Psq.eval x.e = b at *
  generalize x.VP.eval x.e = vb at *
  generalize x.S1.eval x.e = s at *
  generalize x.Z.eval x.e = z at *
  generalize D (x.rowr.eval x.e) = r0 at *
  dsig h
  rw [h4, h5, h1]
  linear_combination (2 * π r ^ 2 - π x.e ^ 2) * h2
theorem d_D (h : SRel x σ D J) : π (x.Z.eval x.e) * π (D (x.D.eval x.e)) = π (x.VD.eval x.e) - π (σ (x.VD.eval x.e))
    + (2 * π (x.ro.eval x.e) ^ 2 + 3 * π x.e * π (x.ro.eval x.e) + π x.e ^ 2) * π x.e ^ 2 * π (D (x.rowr.eval x.e)) := by
  have h1 := d_Psq h; have h2 := d_ro h; have h4 := s_ro h; have h5 := s_Z h
  rw [e_D, e_VD]
  generalize x.ro.eval x.e = r at *
  generalize x.Psq.eval x.e = b at *
  generalize x.VP.eval x.e = vb at *
  generalize x.S1.eval x.e = s at *
  generalize x.Z.eval x.e = z at *
  generalize D (x.rowr.eval x.e) = r0 at *
  dsig h
  rw [h4, h5, h1]
  linear_combination (2 * π r ^ 2 + 3 * π x.e * π r + π x.e ^ 2) * h2
theorem d_N2 (h : SRel x σ D J) : π (x.Z.eval x.e) * π (D (x.N2.eval x.e)) = 2 * π (x.E.eval x.e) * (π (x.S1.eval x.e) - π (σ (x.S1.eval x.e))
      + π x.e ^ 2 * π (D (x.rowr.eval x.e)))
    - π x.e ^ 2 * algebraMap ℝ (R ⧸ J) (Spin.j ^ 2) * (π (x.Vy.eval x.e) - π (σ (x.Vy.eval x.e))) * π (x.Z.eval x.e) := by
  have h1 := d_yQ2 h; have h2 := d_ro h
  have h3 : π (D (x.E.eval x.e)) = 2 * π (x.ro.eval x.e) * π (D (x.ro.eval x.e)) := by
    rw [e_E]; generalize x.ro.eval x.e = r; dsig h
  rw [e_N2]
  generalize x.ro.eval x.e = r at *
  generalize x.E.eval x.e = u at *
  generalize x.yQ2.eval x.e = b at *
  generalize x.Vy.eval x.e = vb at *
  generalize x.S1.eval x.e = s at *
  generalize x.Z.eval x.e = z at *
  generalize D (x.rowr.eval x.e) = r0 at *
  dsig h
  rw [h1, h3]
  linear_combination 2 * π u * h2

/-- The pair `α`, `V_α`. -/
theorem id_α (h : SRel x σ D J) : π (x.rowVα.eval x.e) - π (σ (x.rowVα.eval x.e))
    = π (x.ro.eval x.e) * π (x.Z.eval x.e) * π (D (x.rowα.eval x.e))
    - π x.e ^ 2 * (2 * π (x.ro.eval x.e) * π x.al * π (x.E.eval x.e) + algebraMap ℝ (R ⧸ J) Spin.j * π (x.Q.eval x.e) ^ 2) * π (D (x.rowr.eval x.e)) := by
  have e1 : x.rowα.eval x.e = x.al * x.N2.eval x.e + 2 * κ Spin.j * (x.ro.eval x.e + x.e) * x.Q.eval x.e ^ 2 := by simp [BA.rowα, BA.hf]
  have e2 : x.rowVα.eval x.e = x.ro.eval x.e * x.Z.eval x.e * x.Va * x.N2.eval x.e
      + x.ro.eval x.e * x.al * (2 * x.E.eval x.e * x.S1.eval x.e - x.e ^ 2 * κ (Spin.j ^ 2) * x.Vy.eval x.e * x.Z.eval x.e)
      + 2 * κ Spin.j * (κ (1 / 2) * x.S1.eval x.e * x.Q.eval x.e ^ 2
        + 2 * (x.ro.eval x.e + x.e) * x.ro.eval x.e * x.Z.eval x.e * x.Q.eval x.e * x.VQ.eval x.e) := by
    simp only [BA.rowVα, BA.hf, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  have h1 := d_N2 h; have h2 := d_Q h; have h3 := d_ro h; have h4 := s_ro h; have h5 := s_Q h; have h6 := s_N2 h
  have h7 := s_E h; have h8 := s_Z h; have h9 := two2 (R' := R ⧸ J)
  rw [map_pow] at h1
  rw [e1, e2]
  generalize x.N2.eval x.e = n at *
  generalize x.Q.eval x.e = q at *
  generalize x.ro.eval x.e = r at *
  generalize x.Z.eval x.e = z at *
  generalize x.E.eval x.e = u at *
  generalize x.S1.eval x.e = s at *
  generalize x.Vy.eval x.e = vy at *
  generalize x.VQ.eval x.e = vq at *
  generalize D (x.rowr.eval x.e) = r0 at *
  dsig h
  rw [h4, h5, h6, h7, h8]
  linear_combination -π r * π x.al * h1 - 4 * algebraMap ℝ (R ⧸ J) Spin.j * π r * π z * (π r + π x.e) * π q * h2 - algebraMap ℝ (R ⧸ J) Spin.j * π q ^ 2 * h3
    + algebraMap ℝ (R ⧸ J) Spin.j * π q ^ 2 * (π s - π (σ s)) * h9

/-! ### The truncated exponential -/

/-- `Σ_{j < K+3} a^j/j!`. -/
def Ex (K : ℕ) (a : R) : R := 1 + a + (1 / 2 : ℝ) • a ^ 2 + tE K a * a ^ 3
theorem Ex_succ (K : ℕ) (a : R) : Ex (K + 1) a = Ex K a + (1 / (K + 3).factorial : ℝ) • a ^ (K + 3) := by
  rw [Ex, Ex, tE, tE, Finset.sum_range_succ, add_mul, smul_mul_assoc, ← pow_add]; ring
theorem D_Ex (h : SRel x σ D J) (K : ℕ) (a : R) : D (Ex K a) = D a * (Ex K a - (1 / (K + 2).factorial : ℝ) • a ^ (K + 2)) := by
  induction K with
  | zero =>
    have : tE 0 a = 0 := by simp [tE]
    rw [Ex, this, zero_mul, add_zero, map_add, map_add, h.one, map_smul, h.p2]
    norm_num [Nat.factorial]
    rw [Algebra.smul_def]
    have h2 : algebraMap ℝ R (1 / 2) * 2 = 1 := by rw [← map_ofNat (algebraMap ℝ R) 2, ← map_mul]; norm_num
    linear_combination a * D a * h2
  | succ K ih =>
    rw [Ex_succ, map_add, ih, map_smul, h.pow a (K + 2)]
    have h1 : (1 / (K + 3).factorial : ℝ) • ((K + 2 + 1 : ℕ) * a ^ (K + 2) * D a) = (1 / (K + 2).factorial : ℝ) • (a ^ (K + 2) * D a) := by
      have h3 : (1 / (K + 2).factorial : ℝ) = (1 / (K + 3).factorial : ℝ) * (K + 3 : ℕ) := by
        rw [Nat.factorial_succ (K + 2)]
        have : ((K + 2).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have h4 : ((K + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at h4 ⊢; field_simp; ring
      rw [h3, mul_smul, mul_assoc]
      congr 1
      rw [Algebra.smul_def, map_natCast]
    rw [h1, show K + 1 + 2 = K + 3 by ring, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    ring
theorem map_Ex {R' : Type} [CommRing R'] [Algebra ℝ R'] (φ : R →ₐ[ℝ] R') (K : ℕ) (a : R) : φ (Ex K a) = Ex K (φ a) := by
  simp [Ex, tE]
theorem e_Fs (K : ℕ) : (x.Fs K).eval x.e = Ex K (-2 * x.e + 2 * x.e ^ 3 * x.u) := by
  simp only [BA.Fs, xp, Ex, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, eval_neg, eval_smul]

/-- The pair `F`, `V_F`. The last term comes from the truncation of the exponential. -/
theorem id_F (h : SRel x σ D J) (K : ℕ) : π ((x.rowVF K).eval x.e) - π (σ ((x.rowVF K).eval x.e))
    = π (x.Z.eval x.e) * π (D ((x.rowF K).eval x.e))
    - π x.e ^ 2 * (π ((x.Fs K).eval x.e) * (2 * π (x.ro.eval x.e) ^ 2 + 3 * π x.e * π (x.ro.eval x.e) + π x.e ^ 2)
        - (2 * π (x.ro.eval x.e) ^ 2 - π x.e ^ 2)) * π (D (x.rowr.eval x.e))
    + π (x.e ^ (K + 5) * (2 * D x.u * ((1 / (K + 2).factorial : ℝ) • (-2 + 2 * x.e ^ 2 * x.u) ^ (K + 2)) * x.D.eval x.e * x.Z.eval x.e)) := by
  have e1 : (x.rowF K).eval x.e = (x.Fs K).eval x.e * x.D.eval x.e - x.N.eval x.e := by simp [BA.rowF]
  have e2 : (x.rowVF K).eval x.e = x.Z.eval x.e * (x.e + 2 * x.e ^ 3 * x.Vu) * (x.Fs K).eval x.e * x.D.eval x.e + (x.Fs K).eval x.e * x.VD.eval x.e
      - x.VN.eval x.e - x.e ^ 3 * x.rowr.eval x.e := by
    simp only [BA.rowVF, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat]
  have a1 : D (-2 * x.e + 2 * x.e ^ 3 * x.u) = 2 * x.e ^ 3 * D x.u := by dsig h
  have a2 : (-2 * x.e + 2 * x.e ^ 3 * x.u) ^ (K + 2) = x.e ^ (K + 2) * (-2 + 2 * x.e ^ 2 * x.u) ^ (K + 2) := by rw [← mul_pow]; ring
  have h7 : D ((x.Fs K).eval x.e) = 2 * x.e ^ 3 * D x.u * ((x.Fs K).eval x.e
      - x.e ^ (K + 2) * ((1 / (K + 2).factorial : ℝ) • (-2 + 2 * x.e ^ 2 * x.u) ^ (K + 2))) := by
    rw [e_Fs, D_Ex h, a1, a2, mul_smul_comm]
  have h8 : σ ((x.Fs K).eval x.e) = (x.Fs K).eval x.e := by
    rw [e_Fs, map_Ex]; congr 1; dsig h
  have h1 := d_N h; have h2 := d_D h; have h4 := s_ro h; have h5 := s_D h; have h6 := s_N h; have g1 := s_Z h; have g2 := s_r0 h
  rw [e1, e2]
  generalize x.N.eval x.e = n at *
  generalize x.D.eval x.e = d at *
  generalize x.ro.eval x.e = r at *
  generalize x.Z.eval x.e = y at *
  generalize x.VN.eval x.e = vn at *
  generalize x.VD.eval x.e = vd at *
  generalize (x.Fs K).eval x.e = f at *
  generalize ((1 / (K + 2).factorial : ℝ) • (-2 + 2 * x.e ^ 2 * x.u) ^ (K + 2)) = z at *
  generalize x.rowr.eval x.e = r1 at *
  generalize D r1 = r0 at *
  have h9 : π (D f) = 2 * π x.e ^ 3 * π (D x.u) * (π f - π x.e ^ (K + 2) * π z) := by
    rw [h7]; simp only [map_mul, map_sub, map_pow, map_ofNat]
  dsig h
  rw [h8, h5, h9, g1, g2, show K + 5 = 3 + (K + 2) by ring, pow_add]
  linear_combination h1 - π f * h2
theorem s_F (h : SRel x σ D J) (K : ℕ) : π (σ ((x.rowF K).eval x.e)) = π ((x.rowF K).eval x.e) := by
  have e1 : (x.rowF K).eval x.e = (x.Fs K).eval x.e * x.D.eval x.e - x.N.eval x.e := by simp [BA.rowF]
  have h8 : σ ((x.Fs K).eval x.e) = (x.Fs K).eval x.e := by
    rw [e_Fs, map_Ex]; congr 1; dsig h
  rw [e1, map_sub, map_mul, h8, map_sub, map_mul, s_D h, s_N h, map_sub, map_mul]
theorem s_α (h : SRel x σ D J) : π (σ (x.rowα.eval x.e)) = π (x.rowα.eval x.e) := by
  have e1 : x.rowα.eval x.e = x.al * x.N2.eval x.e + 2 * κ Spin.j * (x.ro.eval x.e + x.e) * x.Q.eval x.e ^ 2 := by simp [BA.rowα, BA.hf]
  have h4 := s_ro h; have h5 := s_Q h; have h6 := s_N2 h
  rw [e1]
  generalize x.N2.eval x.e = n at *
  generalize x.Q.eval x.e = q at *
  generalize x.ro.eval x.e = r at *
  dsig h
  rw [h4, h5, h6]
theorem s_κ (h : SRel x σ D J) (K : ℕ) : π (σ ((x.rowκ K).eval x.e)) = π ((x.rowκ K).eval x.e) := by
  have e1 : (x.rowκ K).eval x.e = Ex K (2 * x.e ^ 2 * (κ (1 / 2) + x.ka))
        * ((x.ro.eval x.e ^ 2) ^ 2 + x.e ^ 2 * κ (Spin.j ^ 2 - 1) * x.Psq.eval x.e)
      - x.N.eval x.e * (1 + x.e ^ 2 * x.q1') * (1 + x.e ^ 2 * x.q2') := by
    simp only [BA.rowκ, xp, Ex, BA.t, BA.hf, BA.q1, BA.q2, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat, eval_neg, eval_smul]
  have h4 := s_ro h; have h6 := s_N h; have h5 := s_Psq h
  rw [e1]
  generalize x.N.eval x.e = n at *
  generalize x.Psq.eval x.e = b at *
  generalize x.ro.eval x.e = r at *
  have h7 : σ (Ex K (2 * x.e ^ 2 * (κ (1 / 2) + x.ka))) = Ex K (2 * x.e ^ 2 * (κ (1 / 2) + x.ka)) := by
    rw [map_Ex]; congr 1; dsig h
  generalize Ex K (2 * x.e ^ 2 * (κ (1 / 2) + x.ka)) = z at *
  dsig h
  rw [h4, h6, h7, h5]; ring
/-- Row 6 sees only symmetric entries. -/
theorem s_p (h : SRel x σ D J) (K : ℕ) (ep : R) (hep : σ ep = ep) : σ (x.rows K ep 6) = x.rows K ep 6 := by
  have h1 := BA.rows_map σ K x ep 6
  rw [← h1, hep]
  show ep * dval 3 ((x.map σ).rowp K) (x.map σ).e - (x.map σ).y * (x.map σ).Xx ^ 2 * (x.map σ).mRi K
    = ep * dval 3 (x.rowp K) x.e - x.y * x.Xx ^ 2 * x.mRi K
  have a1 : (x.map σ).e = x.e := h.e.1
  have a2 : (x.map σ).y = x.y := by
    show κ (1 / 4) * (2 - σ x.T - σ x.Ti) = κ (1 / 4) * (2 - x.T - x.Ti); rw [h.T.1, h.T.2]; ring
  have a3 : (x.map σ).Xx = x.Xx := h.s.2.2.2.2.2.1
  have a4 : (x.map σ).u = x.u := h.s.2.2.1
  have a5 : (x.map σ).al = x.al := h.s.2.2.2.2.1
  have a6 : (x.map σ).bh = x.bh := h.s.2.1
  have a7 : (x.map σ).ka = x.ka := h.s.2.2.2.1
  have a8 : (x.map σ).th = x.th := h.s.2.2.2.2.2.2
  have b1 : (x.map σ).Fs K = x.Fs K := by rw [BA.Fs, BA.Fs, a1, a4]
  have b2 : (x.map σ).Fsi K = x.Fsi K := by rw [BA.Fsi, BA.Fsi, a1, a4]
  have b3 : (x.map σ).rowp K = x.rowp K := by rw [BA.rowp, BA.rowp, b1, b2, a1, a2, a5, a6, a8]
  have b4 : (x.map σ).mRi K = x.mRi K := by rw [BA.mRi, BA.mRi, b1, a1, a6, a7]
  rw [b3, b4, a1, a2, a3]

end ident

end Formal1

end

end ExA

end KerrPerfectFluid
