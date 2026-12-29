import Ring.UvS
/-! The three constraint identities, divided by the units. Generated from the identities. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
namespace Ring5
namespace Sm
open Matrix
variable {Ω : Set (ℝ × ℝ)} {hΩ : IsOpen Ω}
namespace Sol
variable (S : Sol hΩ)
noncomputable def Gv : Mt Ω := !![S.G00, S.G01, S.G02; S.G01, S.G11, S.G12; S.G02, S.G12, S.G22]
@[simp] theorem Gl00 : S.Gv 0 0 = S.G00 := rfl
@[simp] theorem Gl01 : S.Gv 0 1 = S.G01 := rfl
@[simp] theorem Gl02 : S.Gv 0 2 = S.G02 := rfl
@[simp] theorem Gl10 : S.Gv 1 0 = S.G01 := rfl
@[simp] theorem Gl11 : S.Gv 1 1 = S.G11 := rfl
@[simp] theorem Gl12 : S.Gv 1 2 = S.G12 := rfl
@[simp] theorem Gl20 : S.Gv 2 0 = S.G02 := rfl
@[simp] theorem Gl21 : S.Gv 2 1 = S.G12 := rfl
@[simp] theorem Gl22 : S.Gv 2 2 = S.G22 := rfl
theorem hGv : ∀ m n, S.gm m n + S.Av m * S.Av n = S.Gv m n := by
  refine q3 (q3 ?_ ?_ ?_) (q3 ?_ ?_ ?_) (q3 ?_ ?_ ?_) <;> simp <;> ring
/-- logarithmic derivatives -/
noncomputable def La (i : Fin 2) : Sm Ω := S.Xi * dk hΩ i S.X
noncomputable def ga : Fin 2 → Sm Ω := ![S.gu1 * S.gui, S.gv1 * S.gvi]
theorem hLa (i) : dk hΩ i S.X = S.X * S.La i := by rw [La]; linear_combination -dk hΩ i S.X * S.hX
theorem hg0 : S.gu1 = S.gu * S.ga 0 := by show _ = S.gu * (S.gu1 * S.gui); linear_combination -S.gu1 * S.hgu
theorem hg1 : S.gv1 = S.gv * S.ga 1 := by show _ = S.gv * (S.gv1 * S.gvi); linear_combination -S.gv1 * S.hgv
theorem ta0' : ta hΩ S.gm S.Km 0 = 4 * S.si - S.ga 0 := S.ta0
theorem ta1' : ta hΩ S.gm S.Km 1 = -(4 * S.si) - S.ga 1 := S.ta1
/-- `Qlem` for the solution -/
theorem Qs (i j) : 2 * ∑ n, dk hΩ i (S.gu * S.gv * S.X * S.Rv n) * dk hΩ j (S.X * S.Av n) - dk hΩ j S.X * dk hΩ i (S.gu * S.gv * S.X * ∑ n, S.Av n * S.Rv n)
      - ∑ m, ∑ n, dk hΩ j (S.X * (S.gm m n + S.Av m * S.Av n)) * dk hΩ i (S.gu * S.gv * S.X * S.Km m n) =
    -(3 * dk hΩ j S.X * dk hΩ i (S.gu * S.gv * S.X)) - dk hΩ j S.X * (S.gu * S.gv * S.X) * ta hΩ S.gm S.Km i + S.X * dk hΩ i (S.gu * S.gv * S.X) * ta hΩ S.gm S.Km j
      - S.X * (S.gu * S.gv * S.X) * TT hΩ S.gm S.Km i j + 2 * S.X * (S.gu * S.gv * S.X) * Ph hΩ S.Km S.Av i j := Qlem hΩ S.gK S.gsym S.Ksym S.Av S.Rv S.hR S.X (S.gu * S.gv * S.X) i j
theorem Bs (i j) : ∑ n, dk hΩ i (S.X * S.Bv n) * dk hΩ j (S.X * S.Av n) - dk hΩ j S.X * dk hΩ i (S.X * ∑ n, S.Av n * S.Bv n) =
      S.X * (dk hΩ i S.X * ∑ n, S.Bv n * dk hΩ j (S.Av n) - dk hΩ j S.X * ∑ n, S.Bv n * dk hΩ i (S.Av n)) + S.X ^ 2 * ∑ n, dk hΩ i (S.Bv n) * dk hΩ j (S.Av n) := Blem hΩ S.Av S.Bv S.X i j
theorem ql01 : ((((2 * S.s) * ((S.s * ((dk hΩ 0 (S.gu * S.gv * S.X * S.r0)) * (dk hΩ 1 (S.X * S.A0)))) + ((S.s ^ 2) * ((((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.r1))) + (2 * (S.gu * S.gv * S.X * S.r1))) * (dk hΩ 1 (S.X * S.A1))) + (((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.r2))) + (2 * (S.gu * S.gv * S.X * S.r2))) * (dk hΩ 1 (S.X * S.A2))))))) - ((S.s ^ 2) * ((dk hΩ 1 S.X) * (dk hΩ 0 (S.gu * S.gv * S.X * S.pp))))) - ((((((S.s ^ 2) * ((dk hΩ 1 (S.X * S.G00)) * (dk hΩ 0 (S.gu * S.gv * S.X * S.k00)))) + ((2 * ((S.s ^ 2) * S.s)) * (((dk hΩ 1 (S.X * S.G01)) * ((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.k01))) + (2 * (S.gu * S.gv * S.X * S.k01)))) + ((dk hΩ 1 (S.X * S.G02)) * ((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.k02))) + (2 * (S.gu * S.gv * S.X * S.k02))))))) + (((S.s * (dk hΩ 1 (S.s * S.s * S.X * S.G11))) - ((-2) * (S.s * S.s * S.X * S.G11))) * ((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.k11))) + (2 * (S.gu * S.gv * S.X * S.k11))))) + (((S.s * (dk hΩ 1 (S.s * S.s * S.X * S.G22))) - ((-2) * (S.s * S.s * S.X * S.G22))) * ((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.k22))) + (2 * (S.gu * S.gv * S.X * S.k22))))) + (2 * (((S.s * (dk hΩ 1 (S.s * S.s * S.X * S.G12))) - ((-2) * (S.s * S.s * S.X * S.G12))) * ((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.k12))) + (2 * (S.gu * S.gv * S.X * S.k12))))))) =
    S.s ^ 2 * (-(3 * dk hΩ 1 S.X * dk hΩ 0 (S.gu * S.gv * S.X)) - dk hΩ 1 S.X * (S.gu * S.gv * S.X) * ta hΩ S.gm S.Km 0 + S.X * dk hΩ 0 (S.gu * S.gv * S.X) * ta hΩ S.gm S.Km 1
      - S.X * (S.gu * S.gv * S.X) * TT hΩ S.gm S.Km 0 1 + 2 * S.X * (S.gu * S.gv * S.X) * Ph hΩ S.Km S.Av 0 1) := by
  have q := S.Qs 0 1
  rw [← S.hpp] at q
  simp only [S.hGv] at q
  rw [← q]; clear q
  simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2, R0, R1, R2, Gl00, K00, Gl01, K01, Gl02, K02, Gl10, K10, Gl11, K11, Gl12, K12, Gl20, K20, Gl21, K21, Gl22, K22] at ⊢
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_neg, map_zero, S.s0, S.s1, S.gu0, S.guv, S.gv0, S.gvu]
  ring
theorem ql00 : ((((2 * S.s) * ((S.s * ((dk hΩ 0 (S.gu * S.gv * S.X * S.r0)) * (dk hΩ 0 (S.X * S.A0)))) + ((S.s ^ 2) * ((((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.r1))) + (2 * (S.gu * S.gv * S.X * S.r1))) * (dk hΩ 0 (S.X * S.A1))) + (((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.r2))) + (2 * (S.gu * S.gv * S.X * S.r2))) * (dk hΩ 0 (S.X * S.A2))))))) - ((S.s ^ 2) * ((dk hΩ 0 S.X) * (dk hΩ 0 (S.gu * S.gv * S.X * S.pp))))) - ((((((S.s ^ 2) * ((dk hΩ 0 (S.X * S.G00)) * (dk hΩ 0 (S.gu * S.gv * S.X * S.k00)))) + ((2 * ((S.s ^ 2) * S.s)) * (((dk hΩ 0 (S.X * S.G01)) * ((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.k01))) + (2 * (S.gu * S.gv * S.X * S.k01)))) + ((dk hΩ 0 (S.X * S.G02)) * ((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.k02))) + (2 * (S.gu * S.gv * S.X * S.k02))))))) + (((S.s * (dk hΩ 0 (S.s * S.s * S.X * S.G11))) - (2 * (S.s * S.s * S.X * S.G11))) * ((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.k11))) + (2 * (S.gu * S.gv * S.X * S.k11))))) + (((S.s * (dk hΩ 0 (S.s * S.s * S.X * S.G22))) - (2 * (S.s * S.s * S.X * S.G22))) * ((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.k22))) + (2 * (S.gu * S.gv * S.X * S.k22))))) + (2 * (((S.s * (dk hΩ 0 (S.s * S.s * S.X * S.G12))) - (2 * (S.s * S.s * S.X * S.G12))) * ((S.s * (dk hΩ 0 (S.gu * S.gv * S.X * S.k12))) + (2 * (S.gu * S.gv * S.X * S.k12))))))) =
    S.s ^ 2 * (-(3 * dk hΩ 0 S.X * dk hΩ 0 (S.gu * S.gv * S.X)) - dk hΩ 0 S.X * (S.gu * S.gv * S.X) * ta hΩ S.gm S.Km 0 + S.X * dk hΩ 0 (S.gu * S.gv * S.X) * ta hΩ S.gm S.Km 0
      - S.X * (S.gu * S.gv * S.X) * TT hΩ S.gm S.Km 0 0 + 2 * S.X * (S.gu * S.gv * S.X) * Ph hΩ S.Km S.Av 0 0) := by
  have q := S.Qs 0 0
  rw [← S.hpp] at q
  simp only [S.hGv] at q
  rw [← q]; clear q
  simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2, R0, R1, R2, Gl00, K00, Gl01, K01, Gl02, K02, Gl10, K10, Gl11, K11, Gl12, K12, Gl20, K20, Gl21, K21, Gl22, K22] at ⊢
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_neg, map_zero, S.s0, S.s1, S.gu0, S.guv, S.gv0, S.gvu]
  ring
theorem ql11 : ((((2 * S.s) * ((S.s * ((dk hΩ 1 (S.gu * S.gv * S.X * S.r0)) * (dk hΩ 1 (S.X * S.A0)))) + ((S.s ^ 2) * ((((S.s * (dk hΩ 1 (S.gu * S.gv * S.X * S.r1))) + ((-2) * (S.gu * S.gv * S.X * S.r1))) * (dk hΩ 1 (S.X * S.A1))) + (((S.s * (dk hΩ 1 (S.gu * S.gv * S.X * S.r2))) + ((-2) * (S.gu * S.gv * S.X * S.r2))) * (dk hΩ 1 (S.X * S.A2))))))) - ((S.s ^ 2) * ((dk hΩ 1 S.X) * (dk hΩ 1 (S.gu * S.gv * S.X * S.pp))))) - ((((((S.s ^ 2) * ((dk hΩ 1 (S.X * S.G00)) * (dk hΩ 1 (S.gu * S.gv * S.X * S.k00)))) + ((2 * ((S.s ^ 2) * S.s)) * (((dk hΩ 1 (S.X * S.G01)) * ((S.s * (dk hΩ 1 (S.gu * S.gv * S.X * S.k01))) + ((-2) * (S.gu * S.gv * S.X * S.k01)))) + ((dk hΩ 1 (S.X * S.G02)) * ((S.s * (dk hΩ 1 (S.gu * S.gv * S.X * S.k02))) + ((-2) * (S.gu * S.gv * S.X * S.k02))))))) + (((S.s * (dk hΩ 1 (S.s * S.s * S.X * S.G11))) - ((-2) * (S.s * S.s * S.X * S.G11))) * ((S.s * (dk hΩ 1 (S.gu * S.gv * S.X * S.k11))) + ((-2) * (S.gu * S.gv * S.X * S.k11))))) + (((S.s * (dk hΩ 1 (S.s * S.s * S.X * S.G22))) - ((-2) * (S.s * S.s * S.X * S.G22))) * ((S.s * (dk hΩ 1 (S.gu * S.gv * S.X * S.k22))) + ((-2) * (S.gu * S.gv * S.X * S.k22))))) + (2 * (((S.s * (dk hΩ 1 (S.s * S.s * S.X * S.G12))) - ((-2) * (S.s * S.s * S.X * S.G12))) * ((S.s * (dk hΩ 1 (S.gu * S.gv * S.X * S.k12))) + ((-2) * (S.gu * S.gv * S.X * S.k12))))))) =
    S.s ^ 2 * (-(3 * dk hΩ 1 S.X * dk hΩ 1 (S.gu * S.gv * S.X)) - dk hΩ 1 S.X * (S.gu * S.gv * S.X) * ta hΩ S.gm S.Km 1 + S.X * dk hΩ 1 (S.gu * S.gv * S.X) * ta hΩ S.gm S.Km 1
      - S.X * (S.gu * S.gv * S.X) * TT hΩ S.gm S.Km 1 1 + 2 * S.X * (S.gu * S.gv * S.X) * Ph hΩ S.Km S.Av 1 1) := by
  have q := S.Qs 1 1
  rw [← S.hpp] at q
  simp only [S.hGv] at q
  rw [← q]; clear q
  simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2, R0, R1, R2, Gl00, K00, Gl01, K01, Gl02, K02, Gl10, K10, Gl11, K11, Gl12, K12, Gl20, K20, Gl21, K21, Gl22, K22] at ⊢
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_neg, map_zero, S.s0, S.s1, S.gu0, S.guv, S.gv0, S.gvu]
  ring
theorem bl11 : (((((S.s * (dk hΩ 1 (S.X * S.s * S.B0))) - ((-1) * (S.X * S.s * S.B0))) * (dk hΩ 1 (S.X * S.A0))) + ((S.s ^ 2) * (((dk hΩ 1 (S.X * S.B1)) * (dk hΩ 1 (S.X * S.A1))) + ((dk hΩ 1 (S.X * S.B2)) * (dk hΩ 1 (S.X * S.A2)))))) - ((dk hΩ 1 S.X) * ((S.s * (dk hΩ 1 (S.X * S.s * S.be))) - ((-1) * (S.X * S.s * S.be))))) = S.s ^ 2 * (S.X ^ 2 * (S.gu * S.si ^ 2 * Ph hΩ S.Km S.Av 0 1)) := by
  have q := S.Bs 1 1
  rw [← S.hbe, Bvv hΩ S.mb, Ph_symm hΩ S.Ksym S.Av 1 0] at q
  simp only [w0] at q
  rw [show S.s ^ 2 * (S.X ^ 2 * (S.gu * S.si ^ 2 * Ph hΩ S.Km S.Av 0 1)) = S.s ^ 2 * (S.X * (dk hΩ 1 S.X * ∑ n, S.Bv n * dk hΩ 1 (S.Av n) - dk hΩ 1 S.X * ∑ n, S.Bv n * dk hΩ 1 (S.Av n)) + S.X ^ 2 * -(-(S.gu * S.si ^ 2) * Ph hΩ S.Km S.Av 0 1)) by ring, ← q]; clear q
  simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_neg, map_zero, S.s0, S.s1]
  ring
theorem bl01 : ((((((S.s * (dk hΩ 1 (S.X * S.s * S.B0))) - ((-1) * (S.X * S.s * S.B0))) * (dk hΩ 0 (S.X * S.A0))) + ((S.s ^ 2) * (((dk hΩ 1 (S.X * S.B1)) * (dk hΩ 0 (S.X * S.A1))) + ((dk hΩ 1 (S.X * S.B2)) * (dk hΩ 0 (S.X * S.A2)))))) - ((dk hΩ 0 S.X) * ((S.s * (dk hΩ 1 (S.X * S.s * S.be))) - ((-1) * (S.X * S.s * S.be))))) + (((((S.s * (dk hΩ 0 (S.X * S.s * S.B0))) - (S.X * S.s * S.B0)) * (dk hΩ 1 (S.X * S.A0))) + ((S.s ^ 2) * (((dk hΩ 0 (S.X * S.B1)) * (dk hΩ 1 (S.X * S.A1))) + ((dk hΩ 0 (S.X * S.B2)) * (dk hΩ 1 (S.X * S.A2)))))) - ((dk hΩ 1 S.X) * ((S.s * (dk hΩ 0 (S.X * S.s * S.be))) - (S.X * S.s * S.be))))) = S.s ^ 2 * (S.X ^ 2 * (S.gu * S.si ^ 2 * Ph hΩ S.Km S.Av 0 0 + S.gv * S.si ^ 2 * Ph hΩ S.Km S.Av 1 1)) := by
  have q := S.Bs 1 0
  have q' := S.Bs 0 1
  have q'' := Buv hΩ S.mb
  rw [← S.hbe] at q q'
  simp only [w0, w1] at q''
  rw [show S.s ^ 2 * (S.X ^ 2 * (S.gu * S.si ^ 2 * Ph hΩ S.Km S.Av 0 0 + S.gv * S.si ^ 2 * Ph hΩ S.Km S.Av 1 1)) = S.s ^ 2 * ((S.X * (dk hΩ 1 S.X * ∑ n, S.Bv n * dk hΩ 0 (S.Av n) - dk hΩ 0 S.X * ∑ n, S.Bv n * dk hΩ 1 (S.Av n)) + S.X ^ 2 * ∑ n, dk hΩ 1 (S.Bv n) * dk hΩ 0 (S.Av n)) + (S.X * (dk hΩ 0 S.X * ∑ n, S.Bv n * dk hΩ 1 (S.Av n) - dk hΩ 1 S.X * ∑ n, S.Bv n * dk hΩ 0 (S.Av n)) + S.X ^ 2 * ∑ n, dk hΩ 0 (S.Bv n) * dk hΩ 1 (S.Av n))) by linear_combination -(S.s ^ 2 * S.X ^ 2) * q'', ← q, ← q']; clear q q' q''
  simp only [Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_neg, map_zero, S.s0, S.s1]
  ring
/-- constraint `uv`, divided by `s² g(u) g(v) X²` -/
theorem C1 : 6 * Ph hΩ S.Km S.Av 0 1 - TT hΩ S.gm S.Km 0 1 - S.La 1 * S.ga 0 + 4 * S.si * S.La 1 - 4 * S.si * S.La 0 - S.La 0 * S.ga 1
    - 2 * S.si * S.ga 0 + 2 * S.si * S.ga 1 + 8 * S.si ^ 2 = 0 := by
  have h := S.e_Cuv
  have q := S.ql01
  have b := S.bl11
  rw [S.ta0', S.ta1'] at q
  simp only [Derivation.leibniz (dk hΩ 0) (S.gu * S.gv) S.X, Derivation.leibniz (dk hΩ 0) S.gu S.gv, smul_eq_mul, S.gu0, S.gvu, S.hLa, S.hg0, S.hg1] at h q b ⊢
  refine canc S.uX2s ?_
  linear_combination h - q - 4 * S.s ^ 2 * S.gv * b - 4 * S.s ^ 2 * S.gu * S.gv * S.X ^ 2 * Ph hΩ S.Km S.Av 0 1 * S.hs2
    + S.gu * S.gv * S.X ^ 2 * (S.s * (8 * S.La 1 + 2 * S.ga 0 + 2 * S.ga 1) * S.hs + 8 * S.hs2)
theorem C2 : S.gu * (6 * Ph hΩ S.Km S.Av 0 0 - TT hΩ S.gm S.Km 0 0 - 2 * S.La 0 * S.ga 0 - S.ga 0 ^ 2 + 8 * S.si * S.La 0 - 8 * S.si ^ 2) + 2 * S.gu2
    + (S.gv * (6 * Ph hΩ S.Km S.Av 1 1 - TT hΩ S.gm S.Km 1 1 - 2 * S.La 1 * S.ga 1 - S.ga 1 ^ 2 - 8 * S.si * S.La 1 - 8 * S.si ^ 2) + 2 * S.gv2) = 0 := by
  have h := S.e_Ctl
  have q := S.ql00
  have q' := S.ql11
  have b := S.bl01
  rw [S.ta0'] at q
  rw [S.ta1'] at q'
  simp only [Derivation.leibniz (dk hΩ _) (S.gu * S.gv) S.X, Derivation.leibniz (dk hΩ _) S.gu S.gv, smul_eq_mul, S.gu0, S.gvu, S.guv, S.gv0, S.hLa, S.hg0, S.hg1] at h q q' b ⊢
  refine canc S.uX2s ?_
  linear_combination h - S.gu * q - S.gv * q' - 4 * S.s ^ 2 * S.gu * S.gv * b
    - 4 * S.s ^ 2 * S.gu * S.gv * S.X ^ 2 * (S.gu * Ph hΩ S.Km S.Av 0 0 + S.gv * Ph hΩ S.Km S.Av 1 1) * S.hs2
    + S.gu * S.gv * S.X ^ 2 * (S.gu * (S.s * (8 * S.La 0 - 4 * S.ga 0) * S.hs - 8 * S.hs2) + S.gv * (S.s * (-(8 * S.La 1) + 4 * S.ga 1) * S.hs - 8 * S.hs2))
theorem C3 : S.gu * (2 * Ph hΩ S.Km S.Av 0 0 - TT hΩ S.gm S.Km 0 0 - 4 * S.La 0 ^ 2 + 2 * S.La 0 * S.ga 0 - S.ga 0 ^ 2 - 8 * S.si * S.ga 0 + 16 * S.si ^ 2 + 4 * (S.Xi * dk hΩ 0 (dk hΩ 0 S.X))) + 2 * S.gu2
    - (S.gv * (2 * Ph hΩ S.Km S.Av 1 1 - TT hΩ S.gm S.Km 1 1 - 4 * S.La 1 ^ 2 + 2 * S.La 1 * S.ga 1 - S.ga 1 ^ 2 + 8 * S.si * S.ga 1 + 16 * S.si ^ 2 + 4 * (S.Xi * dk hΩ 1 (dk hΩ 1 S.X))) + 2 * S.gv2) = 0 := by
  have h := S.e_Ctr
  have q := S.ql00
  have q' := S.ql11
  have x0 : dk hΩ 0 (dk hΩ 0 S.X) = S.X * (S.Xi * dk hΩ 0 (dk hΩ 0 S.X)) := by linear_combination -dk hΩ 0 (dk hΩ 0 S.X) * S.hX
  have x1 : dk hΩ 1 (dk hΩ 1 S.X) = S.X * (S.Xi * dk hΩ 1 (dk hΩ 1 S.X)) := by linear_combination -dk hΩ 1 (dk hΩ 1 S.X) * S.hX
  generalize S.Xi * dk hΩ 0 (dk hΩ 0 S.X) = z0 at x0 ⊢
  generalize S.Xi * dk hΩ 1 (dk hΩ 1 S.X) = z1 at x1 ⊢
  rw [S.ta0'] at q
  rw [S.ta1'] at q'
  rw [x0, x1] at h
  simp only [Derivation.leibniz (dk hΩ _) (S.gu * S.gv) S.X, Derivation.leibniz (dk hΩ _) S.gu S.gv, smul_eq_mul, S.gu0, S.gvu, S.guv, S.gv0, S.hLa, S.hg0, S.hg1] at h q q' ⊢
  refine canc S.uX2s ?_
  linear_combination h - S.gu * q + S.gv * q'
    + S.gu * S.gv * S.X ^ 2 * (S.gu * (-12 * S.s * S.ga 0 * S.hs + 16 * S.hs2) - S.gv * (12 * S.s * S.ga 1 * S.hs + 16 * S.hs2))
end Sol
end Sm
end Ring5
