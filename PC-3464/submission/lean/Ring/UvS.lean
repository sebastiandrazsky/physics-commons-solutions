import Ring.Uv
import Ring.Fields
/-! The constraint identities in terms of the metric. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ring5
namespace Sm
open Matrix
variable {Ω : Set (ℝ × ℝ)} {hΩ : IsOpen Ω}
theorem adj {g K : Mt Ω} (h1 : g * K = 1) : K.adjugate = K.det • g := by
  have h := K.adjugate_mul
  have := congrArg (· * g) h
  simp only [Matrix.mul_assoc, h1' h1, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
  exact this
namespace Sol
variable (S : Sol hΩ)
noncomputable def Rv : Fin 3 → Sm Ω := ![S.r0, S.s * S.s * S.r1, S.s * S.s * S.r2]
@[simp] theorem R0 : S.Rv 0 = S.r0 := rfl
@[simp] theorem R1 : S.Rv 1 = S.s * S.s * S.r1 := rfl
@[simp] theorem R2 : S.Rv 2 = S.s * S.s * S.r2 := rfl
theorem hR : ∀ n, S.Rv n = ∑ k, S.Km n k * S.Av k := by
  refine q3 ?_ ?_ ?_ <;> rw [Fin.sum_univ_three] <;> simp
  · linear_combination -S.j0
  · linear_combination -(S.s ^ 2) * S.j1
  · linear_combination -(S.s ^ 2) * S.j2
theorem hpp : S.pp = ∑ n, S.Av n * S.Rv n := by
  have : S.A0 * S.r0 + S.s ^ 2 * (S.A1 * S.r1 + S.A2 * S.r2) - S.pp = 0 := canc S.uX2 (by linear_combination S.e_pt)
  rw [Fin.sum_univ_three]; simp; linear_combination -this
theorem ubs : (S.X ^ 2 * S.s) * (S.Xi ^ 2 * S.si) = 1 := by
  linear_combination (S.X * S.Xi + 1) * S.s * S.si * S.hX + S.hs
theorem hbe : S.be = ∑ n, S.Av n * S.Bv n := by
  have : S.A0 * S.B0 + (S.A1 * S.B1 + S.A2 * S.B2) - S.be = 0 := canc S.ubs (by linear_combination S.e_be)
  rw [Fin.sum_univ_three]; simp; linear_combination -this
theorem dsi0 : dk hΩ 0 S.si = -(S.si ^ 2) := by rw [Cf.dinv 0 S.hs, S.s0]; ring
theorem dsi1 : dk hΩ 1 S.si = S.si ^ 2 := by rw [Cf.dinv 1 S.hs, S.s1]; ring
/-- `det K = s⁴ / (g(u) g(v))` -/
theorem detK : S.Km.det = S.s ^ 4 * (S.gui * S.gvi) := by
  have ha := adj S.gK
  have h0 := congrFun (congrFun S.gK 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at h0
  have a0' := congrFun (congrFun ha 0) 0
  have a1' := congrFun (congrFun ha 0) 1
  have a2' := congrFun (congrFun ha 0) 2
  rw [Matrix.adjugate_fin_three] at a0' a1' a2'
  simp at a0' a1' a2' h0
  have hG : S.gu * S.gv * (S.gui * S.gvi) = 1 := by linear_combination S.gv * S.gvi * S.hgu + S.hgv
  linear_combination -S.Km.det * h0 - S.k00 * (a0' + S.s ^ 4 * S.gui * S.gvi * (0 : Sm Ω)) - S.s * S.s * S.k01 * a1' - S.s * S.s * S.k02 * a2'
    + S.k00 * (S.gui * S.gvi * S.s ^ 4 * S.d0 - S.s ^ 4 * (S.k11 * S.k22 - S.k12 ^ 2) * hG)
    + S.s * S.s * S.k01 * (S.gui * S.gvi * S.s ^ 4 * S.d1 - S.s ^ 4 * (S.k12 * S.k02 - S.k01 * S.k22) * hG)
    + S.s * S.s * S.k02 * (S.gui * S.gvi * S.s ^ 4 * S.d2 - S.s ^ 4 * (S.k01 * S.k12 - S.k02 * S.k11) * hG)
    + S.s ^ 4 * (S.gui * S.gvi) * h0
/-- Jacobi's formula. -/
theorem jac (i) : dk hΩ i S.Km.det = S.Km.det * ta hΩ S.gm S.Km i := by
  have ha := fun m n => congrFun (congrFun (adj S.gK) m) n
  simp only [Matrix.smul_apply, smul_eq_mul] at ha
  rw [ta, Finset.mul_sum]
  simp only [Finset.mul_sum, ← mul_assoc, ← ha]
  rw [Matrix.adjugate_fin_three, Matrix.det_fin_three]
  simp only [Fin.sum_univ_three, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
  simp
  ring
theorem uK : (S.s ^ 4 * (S.gui * S.gvi)) * (S.si ^ 4 * (S.gu * S.gv)) = 1 := by
  linear_combination (S.s ^ 2 * S.si ^ 2 + 1) * S.gu * S.gui * S.gv * S.gvi * S.hs2 + S.gv * S.gvi * S.hgu + S.hgv
theorem ta0 : ta hΩ S.gm S.Km 0 = 4 * S.si - S.gu1 * S.gui := by
  have h := S.jac 0
  rw [S.detK] at h
  have e : dk hΩ 0 (S.s ^ 4 * (S.gui * S.gvi)) = S.s ^ 4 * (S.gui * S.gvi) * (4 * S.si - S.gu1 * S.gui) := by
    rw [show S.s ^ 4 = S.s * S.s * (S.s * S.s) by ring]
    simp only [Derivation.leibniz, smul_eq_mul, S.s0, Cf.dinv 0 S.hgu, Cf.dinv 0 S.hgv, S.gu0, S.gvu]
    linear_combination -4 * S.s ^ 3 * S.gui * S.gvi * S.hs
  rw [e] at h
  have := canc S.uK (z := ta hΩ S.gm S.Km 0 - (4 * S.si - S.gu1 * S.gui)) (by linear_combination -h)
  linear_combination this
theorem ta1 : ta hΩ S.gm S.Km 1 = -(4 * S.si) - S.gv1 * S.gvi := by
  have h := S.jac 1
  rw [S.detK] at h
  have e : dk hΩ 1 (S.s ^ 4 * (S.gui * S.gvi)) = S.s ^ 4 * (S.gui * S.gvi) * (-(4 * S.si) - S.gv1 * S.gvi) := by
    rw [show S.s ^ 4 = S.s * S.s * (S.s * S.s) by ring]
    simp only [Derivation.leibniz, smul_eq_mul, S.s1, Cf.dinv 1 S.hgu, Cf.dinv 1 S.hgv, S.guv, S.gv0]
    linear_combination 4 * S.s ^ 3 * S.gui * S.gvi * S.hs
  rw [e] at h
  have := canc S.uK (z := ta hΩ S.gm S.Km 1 - (-(4 * S.si) - S.gv1 * S.gvi)) (by linear_combination -h)
  linear_combination this
theorem trX (i) : ∑ m, XX hΩ S.gm S.Km S.Wv i m m = S.Wv i * ta hΩ S.gm S.Km i := by
  simp only [XX, ta, Matrix.smul_apply, Matrix.mul_apply, dM_ap, smul_eq_mul, Fin.sum_univ_three]; simp; ring
theorem htr : ∑ i, dk hΩ i (∑ m, XX hΩ S.gm S.Km S.Wv i m m) = 0 := by
  have e0 : S.Wv 0 * ta hΩ S.gm S.Km 0 = -(4 * (S.gu * (S.si * S.si * S.si))) + S.gu1 * (S.si * S.si) := by
    rw [S.ta0, w0]; linear_combination S.gu1 * S.si ^ 2 * S.hgu
  have e1 : S.Wv 1 * ta hΩ S.gm S.Km 1 = -(4 * (S.gv * (S.si * S.si * S.si))) - S.gv1 * (S.si * S.si) := by
    rw [S.ta1, w1]; linear_combination -S.gv1 * S.si ^ 2 * S.hgv
  rw [Fin.sum_univ_two, trX, trX, e0, e1]
  have d4 : ∀ i, dk hΩ i (4 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 4
  simp only [map_add, map_sub, map_neg, Derivation.leibniz, smul_eq_mul, d4, S.dsi0, S.dsi1, S.gu0, S.gv0, S.gu10, S.gv10]
  linear_combination S.si ^ 4 * S.quart - (S.gu2 - S.gv2) * S.si ^ 2 * S.hs2 + 6 * S.si ^ 3 * (S.gu1 + S.gv1) * S.hs
theorem hM (m n) : ∑ i, dk hΩ i (XX hΩ S.gm S.Km S.Wv i m n) =
      3 * ∑ i, S.Wv i * dk hΩ i (S.Av m) * ∑ k, S.Km n k * dk hΩ i (S.Av k) - if m = n then ∑ i, S.Wv i * Ph hΩ S.Km S.Av i i else 0 :=
  hM_of hΩ S.mb S.py01 S.py02 S.py12 S.py21 S.py10 S.py20 S.pz1 S.pz2 S.htr m n
end Sol
end Sm
end Ring5
