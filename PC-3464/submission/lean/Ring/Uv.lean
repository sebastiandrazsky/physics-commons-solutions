import Ring.Mid
/-! The two-dimensional block of the Einstein equation: general identities. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ring5
namespace Sm
open Matrix
variable {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
section
variable (g K : Mt Ω)
/-- `Σ ∂_i K · ∂_j g` -/
noncomputable def TT (i j : Fin 2) : Sm Ω := ∑ m, ∑ n, dk hΩ i (K m n) * dk hΩ j (g m n)
/-- `tr (g ∂_i K)` -/
noncomputable def ta (i : Fin 2) : Sm Ω := ∑ m, ∑ n, g m n * dk hΩ i (K m n)
variable {g K} (h1 : g * K = 1) (hg : gᵀ = g) (hK : Kᵀ = K)
include h1 hg hK
theorem PPm (i) : (Matrix.of (PP hΩ g K i) : Mt Ω) = (half : Sm Ω) • (K * dM hΩ i g) := by
  ext1 m n
  simp only [Matrix.of_apply, PP, Matrix.smul_apply, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, smul_eq_mul]; ring
theorem PPPP (i j) : ∑ m, ∑ n, PP hΩ g K j m n * PP hΩ g K i n m = -(half * half * TT hΩ g K i j) := by
  have e1 : ∑ m, ∑ n, PP hΩ g K j m n * PP hΩ g K i n m = Matrix.trace ((Matrix.of (PP hΩ g K i) : Mt Ω) * Matrix.of (PP hΩ g K j)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]; ring
  have e2 : K * dM hΩ i g = -(dM hΩ i K * g) := by
    have := dM_mul hΩ i K g
    rw [h1' h1, dM_one] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have e3 : K * dM hΩ i g * (K * dM hΩ j g) = -(dM hΩ i K * dM hΩ j g) := by
    rw [e2, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g, h1, Matrix.one_mul]
  have e4 : ∀ m n, g m n = g n m := fun m n => congrFun (congrFun hg n) m
  rw [e1, PPm hΩ h1 hg hK, PPm hΩ h1 hg hK, Matrix.smul_mul, Matrix.mul_smul, e3]
  simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.neg_apply, Matrix.mul_apply, dM_ap, TT, Fin.sum_univ_three, smul_eq_mul,
    e4 1 0, e4 2 0, e4 2 1]
  ring
theorem trPP (i) : ∑ m, PP hΩ g K i m m = -(half * ta hΩ g K i) := by
  have e2 : K * dM hΩ i g = -(dM hΩ i K * g) := by
    have := dM_mul hΩ i K g
    rw [h1' h1, dM_one] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have e4 : ∀ m n, g m n = g n m := fun m n => congrFun (congrFun hg n) m
  have e : ∀ m, PP hΩ g K i m m = half * -(dM hΩ i K * g) m m := fun m => by
    have := congrFun (congrFun (PPm hΩ h1 hg hK i) m) m
    rw [Matrix.of_apply, e2] at this
    exact this
  simp only [e, ta, Matrix.mul_apply, dM_ap, Fin.sum_univ_three, e4 1 0, e4 2 0, e4 2 1]
  ring
omit hg in
theorem tr0 : ∑ m, ∑ n, g m n * K m n = 3 := by
  have k4 : ∀ m n, K m n = K n m := fun m n => congrFun (congrFun hK n) m
  have := fun m => congrFun (congrFun h1 m) m
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_three] at this
  simp only [Fin.sum_univ_three]
  have a := this 0; have b := this 1; have c := this 2
  rw [k4 1 0, k4 2 0] at a; rw [k4 2 1] at b
  rw [k4 1 0, k4 2 0, k4 2 1]
  linear_combination a + b + c
omit hg in
theorem tr1 (j) : ∑ m, ∑ n, dk hΩ j (g m n) * K m n + ta hΩ g K j = 0 := by
  have h := congrArg (dk hΩ j) (tr0 h1 hK)
  rw [show (3 : Sm Ω) = ((3 : ℕ) : Sm Ω) by norm_num, (dk hΩ j).map_natCast] at h
  simp only [Fin.sum_univ_three, map_add, Derivation.leibniz, smul_eq_mul, ta] at h ⊢
  linear_combination h
/-- The bilinear combination that occurs in the constraints. -/
theorem Qlem (A R : Fin 3 → Sm Ω) (hR : ∀ n, R n = ∑ k, K n k * A k) (X Gh : Sm Ω) (i j) :
    2 * ∑ n, dk hΩ i (Gh * R n) * dk hΩ j (X * A n) - dk hΩ j X * dk hΩ i (Gh * ∑ n, A n * R n)
      - ∑ m, ∑ n, dk hΩ j (X * (g m n + A m * A n)) * dk hΩ i (Gh * K m n) =
    -(3 * dk hΩ j X * dk hΩ i Gh) - dk hΩ j X * Gh * ta hΩ g K i + X * dk hΩ i Gh * ta hΩ g K j
      - X * Gh * TT hΩ g K i j + 2 * X * Gh * Ph hΩ K A i j := by
  have t0 := tr0 h1 hK
  have t1 := tr1 hΩ h1 hK j
  have k4 : ∀ m n, K m n = K n m := fun m n => congrFun (congrFun hK n) m
  have g4 : ∀ m n, g m n = g n m := fun m n => congrFun (congrFun hg n) m
  simp only [hR, ta, TT, Ph, Fin.sum_univ_three, k4 1 0, k4 2 0, k4 2 1, g4 1 0, g4 2 0, g4 2 1] at t0 t1 ⊢
  simp only [map_add, Derivation.leibniz, smul_eq_mul]
  linear_combination -(dk hΩ j X * dk hΩ i Gh) * t0 - X * dk hΩ i Gh * t1
end
/-- The part with the dual potential. -/
theorem Blem (A B : Fin 3 → Sm Ω) (X : Sm Ω) (i j) :
    ∑ n, dk hΩ i (X * B n) * dk hΩ j (X * A n) - dk hΩ j X * dk hΩ i (X * ∑ n, A n * B n) =
      X * (dk hΩ i X * ∑ n, B n * dk hΩ j (A n) - dk hΩ j X * ∑ n, B n * dk hΩ i (A n)) + X ^ 2 * ∑ n, dk hΩ i (B n) * dk hΩ j (A n) := by
  simp only [Fin.sum_univ_three, map_add, Derivation.leibniz, smul_eq_mul]; ring
theorem d01 : ((0 : Fin 3) + 1 = 1) ∧ ((0 : Fin 3) + 2 = 2) ∧ ((1 : Fin 3) + 1 = 2) ∧ ((1 : Fin 3) + 2 = 0) ∧ ((2 : Fin 3) + 1 = 0) ∧ ((2 : Fin 3) + 2 = 1) := by decide
section
variable {A B : Fin 3 → Sm Ω} {K : Mt Ω} {W : Fin 2 → Sm Ω} (h : MB hΩ A B K W)
include h
theorem Bvv : ∑ n, dk hΩ 1 (B n) * dk hΩ 1 (A n) = -(W 0 * Ph hΩ K A 1 0) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := d01
  simp only [h.v, Fin.sum_univ_three, Jc, cr, Ph, a1, a2, a3, a4, a5, a6]; ring
theorem Buv : ∑ n, dk hΩ 1 (B n) * dk hΩ 0 (A n) + ∑ n, dk hΩ 0 (B n) * dk hΩ 1 (A n) = -(W 0 * Ph hΩ K A 0 0) + W 1 * Ph hΩ K A 1 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := d01
  simp only [h.v, h.u, Fin.sum_univ_three, Jc, cr, Ph, a1, a2, a3, a4, a5, a6]; ring
end
theorem Ph_symm {K : Mt Ω} (hK : Kᵀ = K) (A : Fin 3 → Sm Ω) (i j) : Ph hΩ K A i j = Ph hΩ K A j i := by
  have k4 : ∀ m n, K m n = K n m := fun m n => congrFun (congrFun hK n) m
  simp only [Ph, Fin.sum_univ_three, k4 1 0, k4 2 0, k4 2 1]; ring
theorem TT_symm {g K : Mt Ω} (h1 : g * K = 1) (hg : gᵀ = g) (hK : Kᵀ = K) (i j) : TT hΩ g K i j = TT hΩ g K j i := by
  have a := PPPP hΩ h1 hg hK i j
  have b := PPPP hΩ h1 hg hK j i
  have c : ∑ m, ∑ n, PP hΩ g K j m n * PP hΩ g K i n m = ∑ m, ∑ n, PP hΩ g K i m n * PP hΩ g K j n m := by
    simp only [Fin.sum_univ_three]; ring
  rw [a, b] at c
  have t := two_half (Ω := Ω)
  linear_combination -4 * c - (TT hΩ g K i j - TT hΩ g K j i) * (2 * half + 1) * t
/-! ### Conformally flat two-dimensional block -/
/-- Data of the block `h = χ (-du²/g(u) + dv²/g(v))`. -/
structure Cf (h H : Fin 2 → Sm Ω) where
  (c ci lu lv gu gv gui gvi gu1 gv1 : Sm Ω)
  hc : c * ci = 1
  hu : gu * gui = 1
  hv : gv * gvi = 1
  cu : dk hΩ 0 c = c * lu
  cv : dk hΩ 1 c = c * lv
  u0 : dk hΩ 0 gu = gu1
  u1 : dk hΩ 1 gu = 0
  v0 : dk hΩ 0 gv = 0
  v1 : dk hΩ 1 gv = gv1
  h0 : h 0 = -(c * gui)
  h1 : h 1 = c * gvi
  H0 : H 0 = -(gu * ci)
  H1 : H 1 = gv * ci
namespace Cf
variable {hΩ}
variable {h H : Fin 2 → Sm Ω} (C : Cf hΩ h H)
theorem dinv (i) {f fi : Sm Ω} (e : f * fi = 1) : dk hΩ i fi = -(fi ^ 2 * dk hΩ i f) := by
  have := congrArg (dk hΩ i) e
  simp only [Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero] at this
  linear_combination fi * this - dk hΩ i fi * e
theorem g000 : G2 hΩ h H 0 0 0 = half * (C.lu - C.gu1 * C.gui) := by
  simp [G2, C.h0, C.H0, C.cu, dinv 0 C.hu, C.u0]
  linear_combination half * (C.gu * C.gui * (C.lu - C.gu1 * C.gui)) * C.hc + half * (C.lu - C.gu1 * C.gui) * C.hu
theorem g001 : G2 hΩ h H 0 0 1 = half * C.lv := by
  simp [G2, C.h0, C.H0, C.cv, dinv 1 C.hu, C.u1]
  linear_combination half * (C.gu * C.gui * C.lv) * C.hc + half * C.lv * C.hu
theorem g010 : G2 hΩ h H 0 1 0 = half * C.lv := by rw [G2_symm, g001 C]
theorem g011 : G2 hΩ h H 0 1 1 = half * (C.gu * C.gvi * C.lu) := by
  simp [G2, C.h1, C.H0, C.cu, dinv 0 C.hv, C.v0]
  linear_combination half * (C.gu * C.gvi * C.lu) * C.hc
theorem g111 : G2 hΩ h H 1 1 1 = half * (C.lv - C.gv1 * C.gvi) := by
  simp [G2, C.h1, C.H1, C.cv, dinv 1 C.hv, C.v1]
  linear_combination half * (C.gv * C.gvi * (C.lv - C.gv1 * C.gvi)) * C.hc + half * (C.lv - C.gv1 * C.gvi) * C.hv
theorem g110 : G2 hΩ h H 1 1 0 = half * C.lu := by
  simp [G2, C.h1, C.H1, C.cu, dinv 0 C.hv, C.v0]
  linear_combination half * (C.gv * C.gvi * C.lu) * C.hc + half * C.lu * C.hv
theorem g101 : G2 hΩ h H 1 0 1 = half * C.lu := by rw [G2_symm, g110 C]
theorem g100 : G2 hΩ h H 1 0 0 = half * (C.gv * C.gui * C.lv) := by
  simp [G2, C.h0, C.H1, C.cv, dinv 1 C.hu, C.u1]
  linear_combination half * (C.gv * C.gui * C.lv) * C.hc
end Cf
end Sm
end Ring5
