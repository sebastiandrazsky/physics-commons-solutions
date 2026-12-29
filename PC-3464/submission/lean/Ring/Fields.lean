import Ring.FO
import Ring.Mid
/-! Generated file: metric, inverse metric and gauge field of a solution `Sol`, and the relations used in `Mid`. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ring5
namespace Sm
open Matrix
variable {Ω : Set (ℝ × ℝ)} {hΩ : IsOpen Ω}
namespace Sol
variable (S : Sol hΩ)
noncomputable def Av : Fin 3 → Sm Ω := ![S.A0, S.A1, S.A2]
noncomputable def Bv : Fin 3 → Sm Ω := ![S.B0, S.B1, S.B2]
/-- Killing block of the metric. -/
noncomputable def gm : Mt Ω := !![S.G00 - S.A0 ^ 2, S.G01 - S.A0 * S.A1, S.G02 - S.A0 * S.A2; S.G01 - S.A0 * S.A1, S.G11 - S.A1 ^ 2, S.G12 - S.A1 * S.A2;
  S.G02 - S.A0 * S.A2, S.G12 - S.A1 * S.A2, S.G22 - S.A2 ^ 2]
/-- Its inverse. -/
noncomputable def Km : Mt Ω := !![S.k00, S.s * S.s * S.k01, S.s * S.s * S.k02; S.s * S.s * S.k01, S.s * S.s * S.k11, S.s * S.s * S.k12;
  S.s * S.s * S.k02, S.s * S.s * S.k12, S.s * S.s * S.k22]
noncomputable def Wv : Fin 2 → Sm Ω := ![-(S.gu * S.si ^ 2), S.gv * S.si ^ 2]
section lits
@[simp] theorem a0 : S.Av 0 = S.A0 := rfl
@[simp] theorem a1 : S.Av 1 = S.A1 := rfl
@[simp] theorem a2 : S.Av 2 = S.A2 := rfl
@[simp] theorem b0 : S.Bv 0 = S.B0 := rfl
@[simp] theorem b1 : S.Bv 1 = S.B1 := rfl
@[simp] theorem b2 : S.Bv 2 = S.B2 := rfl
@[simp] theorem w0 : S.Wv 0 = -(S.gu * S.si ^ 2) := rfl
@[simp] theorem w1 : S.Wv 1 = S.gv * S.si ^ 2 := rfl
@[simp] theorem g00 : S.gm 0 0 = S.G00 - S.A0 ^ 2 := rfl
@[simp] theorem K00 : S.Km 0 0 = S.k00 := rfl
@[simp] theorem g01 : S.gm 0 1 = S.G01 - S.A0 * S.A1 := rfl
@[simp] theorem K01 : S.Km 0 1 = S.s * S.s * S.k01 := rfl
@[simp] theorem g02 : S.gm 0 2 = S.G02 - S.A0 * S.A2 := rfl
@[simp] theorem K02 : S.Km 0 2 = S.s * S.s * S.k02 := rfl
@[simp] theorem g10 : S.gm 1 0 = S.G01 - S.A0 * S.A1 := rfl
@[simp] theorem K10 : S.Km 1 0 = S.s * S.s * S.k01 := rfl
@[simp] theorem g11 : S.gm 1 1 = S.G11 - S.A1 ^ 2 := rfl
@[simp] theorem K11 : S.Km 1 1 = S.s * S.s * S.k11 := rfl
@[simp] theorem g12 : S.gm 1 2 = S.G12 - S.A1 * S.A2 := rfl
@[simp] theorem K12 : S.Km 1 2 = S.s * S.s * S.k12 := rfl
@[simp] theorem g20 : S.gm 2 0 = S.G02 - S.A0 * S.A2 := rfl
@[simp] theorem K20 : S.Km 2 0 = S.s * S.s * S.k02 := rfl
@[simp] theorem g21 : S.gm 2 1 = S.G12 - S.A1 * S.A2 := rfl
@[simp] theorem K21 : S.Km 2 1 = S.s * S.s * S.k12 := rfl
@[simp] theorem g22 : S.gm 2 2 = S.G22 - S.A2 ^ 2 := rfl
@[simp] theorem K22 : S.Km 2 2 = S.s * S.s * S.k22 := rfl
end lits
theorem q3 : ∀ {p : Fin 3 → Prop}, p 0 → p 1 → p 2 → ∀ n, p n := fun h0 h1 h2 n => by fin_cases n <;> assumption
theorem gsym : S.gmᵀ = S.gm := by ext1 m n; revert m n; exact q3 (q3 rfl rfl rfl) (q3 rfl rfl rfl) (q3 rfl rfl rfl)
theorem Ksym : S.Kmᵀ = S.Km := by ext1 m n; revert m n; exact q3 (q3 rfl rfl rfl) (q3 rfl rfl rfl) (q3 rfl rfl rfl)
/-- derivatives of the relation `K A = R` -/
theorem dj10 : dk hΩ 0 S.k01 * S.A0 + S.k01 * dk hΩ 0 S.A0 + dk hΩ 0 S.k11 * S.A1 + S.k11 * dk hΩ 0 S.A1 + dk hΩ 0 S.k12 * S.A2 + S.k12 * dk hΩ 0 S.A2 - dk hΩ 0 S.r1 = 0 := by
  have h := congrArg (dk hΩ 0) S.j1
  nrm [S] at h
  linear_combination h
theorem dj20 : dk hΩ 0 S.k02 * S.A0 + S.k02 * dk hΩ 0 S.A0 + dk hΩ 0 S.k12 * S.A1 + S.k12 * dk hΩ 0 S.A1 + dk hΩ 0 S.k22 * S.A2 + S.k22 * dk hΩ 0 S.A2 - dk hΩ 0 S.r2 = 0 := by
  have h := congrArg (dk hΩ 0) S.j2
  nrm [S] at h
  linear_combination h
theorem dj00 : dk hΩ 0 S.k00 * S.A0 + S.k00 * dk hΩ 0 S.A0 + S.s ^ 2 * (dk hΩ 0 S.k01 * S.A1 + S.k01 * dk hΩ 0 S.A1 + dk hΩ 0 S.k02 * S.A2 + S.k02 * dk hΩ 0 S.A2) + 2 * 1 * S.s * (S.k01 * S.A1 + S.k02 * S.A2) - dk hΩ 0 S.r0 = 0 := by
  have h := congrArg (dk hΩ 0) S.j0
  simp only [pow_two] at h
  nrm [S] at h
  linear_combination h
theorem dj11 : dk hΩ 1 S.k01 * S.A0 + S.k01 * dk hΩ 1 S.A0 + dk hΩ 1 S.k11 * S.A1 + S.k11 * dk hΩ 1 S.A1 + dk hΩ 1 S.k12 * S.A2 + S.k12 * dk hΩ 1 S.A2 - dk hΩ 1 S.r1 = 0 := by
  have h := congrArg (dk hΩ 1) S.j1
  nrm [S] at h
  linear_combination h
theorem dj21 : dk hΩ 1 S.k02 * S.A0 + S.k02 * dk hΩ 1 S.A0 + dk hΩ 1 S.k12 * S.A1 + S.k12 * dk hΩ 1 S.A1 + dk hΩ 1 S.k22 * S.A2 + S.k22 * dk hΩ 1 S.A2 - dk hΩ 1 S.r2 = 0 := by
  have h := congrArg (dk hΩ 1) S.j2
  nrm [S] at h
  linear_combination h
theorem dj01 : dk hΩ 1 S.k00 * S.A0 + S.k00 * dk hΩ 1 S.A0 + S.s ^ 2 * (dk hΩ 1 S.k01 * S.A1 + S.k01 * dk hΩ 1 S.A1 + dk hΩ 1 S.k02 * S.A2 + S.k02 * dk hΩ 1 S.A2) + 2 * (-1) * S.s * (S.k01 * S.A1 + S.k02 * S.A2) - dk hΩ 1 S.r0 = 0 := by
  have h := congrArg (dk hΩ 1) S.j0
  simp only [pow_two] at h
  nrm [S] at h
  linear_combination h
theorem gK : S.gm * S.Km = 1 := by
  ext1 m n
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  revert m n
  refine q3 (q3 ?_ ?_ ?_) (q3 ?_ ?_ ?_) (q3 ?_ ?_ ?_)
  · simp; linear_combination S.i00 - S.A0 * S.j0
  · simp; linear_combination S.s ^ 2 * S.i01 - S.s ^ 2 * S.A0 * S.j1
  · simp; linear_combination S.s ^ 2 * S.i02 - S.s ^ 2 * S.A0 * S.j2
  · simp; linear_combination S.i10 - S.A1 * S.j0
  · simp; linear_combination S.i11 - S.s ^ 2 * S.A1 * S.j1
  · simp; linear_combination S.s ^ 2 * S.i12 - S.s ^ 2 * S.A1 * S.j2
  · simp; linear_combination S.i20 - S.A2 * S.j0
  · simp; linear_combination S.s ^ 2 * S.i21 - S.s ^ 2 * S.A2 * S.j1
  · simp; linear_combination S.i22 - S.s ^ 2 * S.A2 * S.j2
theorem mb0v : dk hΩ 1 (S.Bv 0) = -(S.Wv 0 * Jc hΩ S.Av S.Km 0 0) + cr hΩ S.Av 1 0 := by
  simp only [Jc, cr, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
  simp
  linear_combination S.si ^ 2 * S.m0v - (dk hΩ 1 S.B0 - (S.A1 * dk hΩ 1 S.A2 - S.A2 * dk hΩ 1 S.A1)) * S.ss
theorem mb1v : dk hΩ 1 (S.Bv 1) = -(S.Wv 0 * Jc hΩ S.Av S.Km 0 1) + cr hΩ S.Av 1 1 := by
  simp only [Jc, cr, Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
  simp
  linear_combination S.m1v - S.gu * (S.k01 * dk hΩ 0 S.A0 + S.k11 * dk hΩ 0 S.A1 + S.k12 * dk hΩ 0 S.A2) * S.ss
theorem mb2v : dk hΩ 1 (S.Bv 2) = -(S.Wv 0 * Jc hΩ S.Av S.Km 0 2) + cr hΩ S.Av 1 2 := by
  simp only [Jc, cr, Fin.sum_univ_three, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  simp
  linear_combination S.m2v - S.gu * (S.k02 * dk hΩ 0 S.A0 + S.k12 * dk hΩ 0 S.A1 + S.k22 * dk hΩ 0 S.A2) * S.ss
theorem mb0u : dk hΩ 0 (S.Bv 0) = S.Wv 1 * Jc hΩ S.Av S.Km 1 0 + cr hΩ S.Av 0 0 := by
  simp only [Jc, cr, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
  simp
  linear_combination S.si ^ 2 * S.m0u - (dk hΩ 0 S.B0 - (S.A1 * dk hΩ 0 S.A2 - S.A2 * dk hΩ 0 S.A1)) * S.ss
theorem mb1u : dk hΩ 0 (S.Bv 1) = S.Wv 1 * Jc hΩ S.Av S.Km 1 1 + cr hΩ S.Av 0 1 := by
  simp only [Jc, cr, Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
  simp
  linear_combination S.m1u - S.gv * (S.k01 * dk hΩ 1 S.A0 + S.k11 * dk hΩ 1 S.A1 + S.k12 * dk hΩ 1 S.A2) * S.ss
theorem mb2u : dk hΩ 0 (S.Bv 2) = S.Wv 1 * Jc hΩ S.Av S.Km 1 2 + cr hΩ S.Av 0 2 := by
  simp only [Jc, cr, Fin.sum_univ_three, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  simp
  linear_combination S.m2u - S.gv * (S.k02 * dk hΩ 1 S.A0 + S.k12 * dk hΩ 1 S.A1 + S.k22 * dk hΩ 1 S.A2) * S.ss
theorem mb : MB hΩ S.Av S.Bv S.Km S.Wv := ⟨q3 S.mb0v S.mb1v S.mb2v, q3 S.mb0u S.mb1u S.mb2u⟩
theorem n01 : (0 : Fin 3) + 1 = 1 := rfl
theorem n02 : (0 : Fin 3) + 2 = 2 := rfl
theorem n11 : (1 : Fin 3) + 1 = 2 := rfl
theorem n12 : (1 : Fin 3) + 2 = 0 := rfl
theorem n21 : (2 : Fin 3) + 1 = 0 := rfl
theorem n22 : (2 : Fin 3) + 2 = 1 := rfl
theorem py01 : PY hΩ (A := S.Av) (B := S.Bv) (K := S.Km) (g := S.gm) (W := S.Wv) S.Y01 0 1 := by
  constructor
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.ytpv' - (S.gu * ((S.G00 - S.A0 * S.A0) * dk hΩ 0 S.k01 + (S.G01 - S.A0 * S.A1) * dk hΩ 0 S.k11 + (S.G02 - S.A0 * S.A2) * dk hΩ 0 S.k12) * S.ss - S.gu * S.A0 * S.dj10 + 2 * S.gu * S.si ^ 2 * S.s * 1 * (S.i01 - S.A0 * S.j1)) + S.A0 * S.m1v
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.ytpu' - (S.gv * ((S.G00 - S.A0 * S.A0) * dk hΩ 1 S.k01 + (S.G01 - S.A0 * S.A1) * dk hΩ 1 S.k11 + (S.G02 - S.A0 * S.A2) * dk hΩ 1 S.k12) * S.ss - S.gv * S.A0 * S.dj11 + 2 * S.gv * S.si ^ 2 * S.s * (-1) * (S.i01 - S.A0 * S.j1)) + S.A0 * S.m1u
theorem py02 : PY hΩ (A := S.Av) (B := S.Bv) (K := S.Km) (g := S.gm) (W := S.Wv) S.Y02 0 2 := by
  constructor
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.ytsv' - (S.gu * ((S.G00 - S.A0 * S.A0) * dk hΩ 0 S.k02 + (S.G01 - S.A0 * S.A1) * dk hΩ 0 S.k12 + (S.G02 - S.A0 * S.A2) * dk hΩ 0 S.k22) * S.ss - S.gu * S.A0 * S.dj20 + 2 * S.gu * S.si ^ 2 * S.s * 1 * (S.i02 - S.A0 * S.j2)) + S.A0 * S.m2v
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.ytsu' - (S.gv * ((S.G00 - S.A0 * S.A0) * dk hΩ 1 S.k02 + (S.G01 - S.A0 * S.A1) * dk hΩ 1 S.k12 + (S.G02 - S.A0 * S.A2) * dk hΩ 1 S.k22) * S.ss - S.gv * S.A0 * S.dj21 + 2 * S.gv * S.si ^ 2 * S.s * (-1) * (S.i02 - S.A0 * S.j2)) + S.A0 * S.m2u
theorem py12 : PY hΩ (A := S.Av) (B := S.Bv) (K := S.Km) (g := S.gm) (W := S.Wv) S.Y12 1 2 := by
  constructor
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.ypsv' - (S.gu * ((S.G01 - S.A1 * S.A0) * dk hΩ 0 S.k02 + (S.G11 - S.A1 * S.A1) * dk hΩ 0 S.k12 + (S.G12 - S.A1 * S.A2) * dk hΩ 0 S.k22) * S.ss - S.gu * S.A1 * S.dj20 + 2 * S.gu * S.si ^ 2 * S.s * 1 * (S.i12 - S.A1 * S.j2)) + S.A1 * S.m2v
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.ypsu' - (S.gv * ((S.G01 - S.A1 * S.A0) * dk hΩ 1 S.k02 + (S.G11 - S.A1 * S.A1) * dk hΩ 1 S.k12 + (S.G12 - S.A1 * S.A2) * dk hΩ 1 S.k22) * S.ss - S.gv * S.A1 * S.dj21 + 2 * S.gv * S.si ^ 2 * S.s * (-1) * (S.i12 - S.A1 * S.j2)) + S.A1 * S.m2u
theorem py21 : PY hΩ (A := S.Av) (B := S.Bv) (K := S.Km) (g := S.gm) (W := S.Wv) S.Y21 2 1 := by
  constructor
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.yspv' - (S.gu * ((S.G02 - S.A2 * S.A0) * dk hΩ 0 S.k01 + (S.G12 - S.A2 * S.A1) * dk hΩ 0 S.k11 + (S.G22 - S.A2 * S.A2) * dk hΩ 0 S.k12) * S.ss - S.gu * S.A2 * S.dj10 + 2 * S.gu * S.si ^ 2 * S.s * 1 * (S.i21 - S.A2 * S.j1)) + S.A2 * S.m1v
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.yspu' - (S.gv * ((S.G02 - S.A2 * S.A0) * dk hΩ 1 S.k01 + (S.G12 - S.A2 * S.A1) * dk hΩ 1 S.k11 + (S.G22 - S.A2 * S.A2) * dk hΩ 1 S.k12) * S.ss - S.gv * S.A2 * S.dj11 + 2 * S.gv * S.si ^ 2 * S.s * (-1) * (S.i21 - S.A2 * S.j1)) + S.A2 * S.m1u
theorem py10 : PY hΩ (A := S.Av) (B := S.Bv) (K := S.Km) (g := S.gm) (W := S.Wv) S.Y10 1 0 := by
  constructor
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.si ^ 2 * S.yptv' - (dk hΩ 1 S.Y10 - (S.B0 * dk hΩ 1 S.A1 - S.A1 * dk hΩ 1 S.B0)) * S.ss + S.gu * S.si ^ 2 * S.A1 * S.dj00 + S.A1 * (S.si ^ 2 * S.m0v - (dk hΩ 1 S.B0 - (S.A1 * dk hΩ 1 S.A2 - S.A2 * dk hΩ 1 S.A1)) * S.ss)
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.si ^ 2 * S.yptu' - (dk hΩ 0 S.Y10 - (S.B0 * dk hΩ 0 S.A1 - S.A1 * dk hΩ 0 S.B0)) * S.ss + S.gv * S.si ^ 2 * S.A1 * S.dj01 + S.A1 * (S.si ^ 2 * S.m0u - (dk hΩ 0 S.B0 - (S.A1 * dk hΩ 0 S.A2 - S.A2 * dk hΩ 0 S.A1)) * S.ss)
theorem py20 : PY hΩ (A := S.Av) (B := S.Bv) (K := S.Km) (g := S.gm) (W := S.Wv) S.Y20 2 0 := by
  constructor
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.si ^ 2 * S.ystv' - (dk hΩ 1 S.Y20 - (S.B0 * dk hΩ 1 S.A2 - S.A2 * dk hΩ 1 S.B0)) * S.ss + S.gu * S.si ^ 2 * S.A2 * S.dj00 + S.A2 * (S.si ^ 2 * S.m0v - (dk hΩ 1 S.B0 - (S.A1 * dk hΩ 1 S.A2 - S.A2 * dk hΩ 1 S.A1)) * S.ss)
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.si ^ 2 * S.ystu' - (dk hΩ 0 S.Y20 - (S.B0 * dk hΩ 0 S.A2 - S.A2 * dk hΩ 0 S.B0)) * S.ss + S.gv * S.si ^ 2 * S.A2 * S.dj01 + S.A2 * (S.si ^ 2 * S.m0u - (dk hΩ 0 S.B0 - (S.A1 * dk hΩ 0 S.A2 - S.A2 * dk hΩ 0 S.A1)) * S.ss)
theorem pz1 : PZ hΩ (A := S.Av) (B := S.Bv) (K := S.Km) (g := S.gm) (W := S.Wv) S.Yd1 1 2 := by
  constructor
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.yd1v' - ((S.gu * ((S.G01 - S.A1 * S.A0) * dk hΩ 0 S.k01 + (S.G11 - S.A1 * S.A1) * dk hΩ 0 S.k11 + (S.G12 - S.A1 * S.A2) * dk hΩ 0 S.k12) * S.ss - S.gu * S.A1 * S.dj10 - 2 * S.gu * S.si ^ 2 * S.s * 1 * S.A1 * S.j1) - (S.gu * ((S.G02 - S.A2 * S.A0) * dk hΩ 0 S.k02 + (S.G12 - S.A2 * S.A1) * dk hΩ 0 S.k12 + (S.G22 - S.A2 * S.A2) * dk hΩ 0 S.k22) * S.ss - S.gu * S.A2 * S.dj20 - 2 * S.gu * S.si ^ 2 * S.s * 1 * S.A2 * S.j2)) - 2 * S.gu * S.si ^ 2 * S.s * 1 * (S.si ^ 2 * (S.i11 - S.i22) - ((S.G01 * S.k01 + S.G11 * S.k11 + S.G12 * S.k12 - S.A1 * S.r1) - (S.G02 * S.k02 + S.G12 * S.k12 + S.G22 * S.k22 - S.A2 * S.r2)) * S.ss) + S.A1 * S.m1v - S.A2 * S.m2v
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.yd1u' - ((S.gv * ((S.G01 - S.A1 * S.A0) * dk hΩ 1 S.k01 + (S.G11 - S.A1 * S.A1) * dk hΩ 1 S.k11 + (S.G12 - S.A1 * S.A2) * dk hΩ 1 S.k12) * S.ss - S.gv * S.A1 * S.dj11 - 2 * S.gv * S.si ^ 2 * S.s * (-1) * S.A1 * S.j1) - (S.gv * ((S.G02 - S.A2 * S.A0) * dk hΩ 1 S.k02 + (S.G12 - S.A2 * S.A1) * dk hΩ 1 S.k12 + (S.G22 - S.A2 * S.A2) * dk hΩ 1 S.k22) * S.ss - S.gv * S.A2 * S.dj21 - 2 * S.gv * S.si ^ 2 * S.s * (-1) * S.A2 * S.j2)) - 2 * S.gv * S.si ^ 2 * S.s * (-1) * (S.si ^ 2 * (S.i11 - S.i22) - ((S.G01 * S.k01 + S.G11 * S.k11 + S.G12 * S.k12 - S.A1 * S.r1) - (S.G02 * S.k02 + S.G12 * S.k12 + S.G22 * S.k22 - S.A2 * S.r2)) * S.ss) + S.A1 * S.m1u - S.A2 * S.m2u
theorem sss : S.s ^ 3 * S.si ^ 3 = 1 := by linear_combination (S.s ^ 2 * S.si ^ 2 + S.s * S.si + 1) * S.hs
theorem pz2 : PZ hΩ (A := S.Av) (B := S.Bv) (K := S.Km) (g := S.gm) (W := S.Wv) S.Yd2 0 1 := by
  constructor
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.si ^ 3 * S.yd2v' - (dk hΩ 1 S.Yd2 - ((S.B0 * dk hΩ 1 S.A0 - S.A0 * dk hΩ 1 S.B0) - (S.B1 * dk hΩ 1 S.A1 - S.A1 * dk hΩ 1 S.B1)) + S.gu * (S.G01 * dk hΩ 0 S.k01 + S.G11 * dk hΩ 0 S.k11 + S.G12 * dk hΩ 0 S.k12 - S.A1 * dk hΩ 0 S.r1)) * S.sss + S.gu * (S.G00 * dk hΩ 0 S.k00 + S.G01 * (S.s ^ 2 * dk hΩ 0 S.k01 + 2 * 1 * S.s * S.k01) + S.G02 * (S.s ^ 2 * dk hΩ 0 S.k02 + 2 * 1 * S.s * S.k02) - S.A0 * dk hΩ 0 S.r0) * S.si ^ 2 * S.hs + S.gu * S.si ^ 2 * S.A0 * S.dj00 + S.A0 * (S.si ^ 2 * S.m0v - (dk hΩ 1 S.B0 - (S.A1 * dk hΩ 1 S.A2 - S.A2 * dk hΩ 1 S.A1)) * S.ss) + (S.gu * ((S.G01 - S.A1 * S.A0) * dk hΩ 0 S.k01 + (S.G11 - S.A1 * S.A1) * dk hΩ 0 S.k11 + (S.G12 - S.A1 * S.A2) * dk hΩ 0 S.k12) * S.ss - S.gu * S.A1 * S.dj10 - 2 * S.gu * S.si ^ 2 * S.s * 1 * S.A1 * S.j1) + 2 * S.gu * 1 * (S.si ^ 3 * S.i11 - S.si ^ 2 * S.s * (S.G01 * S.k01 + S.G11 * S.k11 + S.G12 * S.k12 - S.A1 * S.r1) * S.hs) - S.A1 * S.m1v
  · simp only [XX, Qf, cr, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul, n01, n02, n11, n12, n21, n22]
    simp only [a0, a1, a2, b0, b1, b2, w0, w1, g00, K00, g01, K01, g02, K02, g10, K10, g11, K11, g12, K12, g20, K20, g21, K21, g22, K22, map_mul, Derivation.leibniz, smul_eq_mul, S.s0, S.s1]
    linear_combination S.si ^ 3 * S.yd2u' - (dk hΩ 0 S.Yd2 - ((S.B0 * dk hΩ 0 S.A0 - S.A0 * dk hΩ 0 S.B0) - (S.B1 * dk hΩ 0 S.A1 - S.A1 * dk hΩ 0 S.B1)) + S.gv * (S.G01 * dk hΩ 1 S.k01 + S.G11 * dk hΩ 1 S.k11 + S.G12 * dk hΩ 1 S.k12 - S.A1 * dk hΩ 1 S.r1)) * S.sss + S.gv * (S.G00 * dk hΩ 1 S.k00 + S.G01 * (S.s ^ 2 * dk hΩ 1 S.k01 + 2 * (-1) * S.s * S.k01) + S.G02 * (S.s ^ 2 * dk hΩ 1 S.k02 + 2 * (-1) * S.s * S.k02) - S.A0 * dk hΩ 1 S.r0) * S.si ^ 2 * S.hs + S.gv * S.si ^ 2 * S.A0 * S.dj01 + S.A0 * (S.si ^ 2 * S.m0u - (dk hΩ 0 S.B0 - (S.A1 * dk hΩ 0 S.A2 - S.A2 * dk hΩ 0 S.A1)) * S.ss) + (S.gv * ((S.G01 - S.A1 * S.A0) * dk hΩ 1 S.k01 + (S.G11 - S.A1 * S.A1) * dk hΩ 1 S.k11 + (S.G12 - S.A1 * S.A2) * dk hΩ 1 S.k12) * S.ss - S.gv * S.A1 * S.dj11 - 2 * S.gv * S.si ^ 2 * S.s * (-1) * S.A1 * S.j1) + 2 * S.gv * (-1) * (S.si ^ 3 * S.i11 - S.si ^ 2 * S.s * (S.G01 * S.k01 + S.G11 * S.k11 + S.G12 * S.k12 - S.A1 * S.r1) * S.hs) - S.A1 * S.m1u
end Sol
end Sm
end Ring5
