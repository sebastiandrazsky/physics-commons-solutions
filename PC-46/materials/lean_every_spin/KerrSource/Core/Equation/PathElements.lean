import KerrSource.Core.Equation.Seminorms
import KerrSource.Core.Equation.CoreNorm

/-! # The elements `ζ̂, η̂, r̂` of the path in the seminorms `gN` -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

/-! ## Algebra of `ζ̂`, `η̂` -/

section alg

variable {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] {N : ℕ}

theorem cst_mul (a b : D) : Tr.cst N a * Tr.cst N b = Tr.cst N (a * b) := by
  unfold Tr.cst; rw [Tr.sgl_mul]; rfl
theorem cst_one : (Tr.cst N (1 : D)) = 1 := rfl
theorem k2_inv (ϖ : ℝ) : (1 - Tr.k2 N ϖ + Tr.k2 N ϖ ^ 2) * (1 + Tr.k2 N ϖ : Tr N D) = 1 := by
  have h : (Tr.k2 N ϖ : Tr N D) ^ 3 = 0 := by
    rw [pow_succ, pow_two]; unfold Tr.k2; rw [Tr.sgl_mul, Tr.sgl_mul]
    refine Tr.ext' fun q hq => ite_eq_right ?_
    rintro ⟨rfl, h1, -⟩
    norm_num at h1
  linear_combination h
theorem ser_mul (c d : ℕ → D) : Tr.ser N c * Tr.ser N d =
    Tr.ser N fun n => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, c q.1 * d q.2 := by
  refine Tr.ext' fun q hq => ?_
  rw [Tr.co_mul _ _ _ hq]
  obtain ⟨a, b, n⟩ := q
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hn : n < N := hq.2
    simp only [Tr.ser, hn, and_self, ite_true]
    refine Finset.sum_bij_ne_zero (fun p _ _ => (p.1.2.2, p.2.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨a1, b1, n1⟩, a2, b2, n2⟩ h1 _
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 ⊢
      simpa using (congrArg (fun q : Ix => q.2.2) h1)
    · rintro ⟨⟨a1, b1, n1⟩, a2, b2, n2⟩ h1 _ ⟨⟨a3, b3, n3⟩, a4, b4, n4⟩ h2 _ h3
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at h1 h2 h3 ⊢
      omega
    · rintro ⟨n1, n2⟩ h1 h2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1
      have h1 : n1 + n2 = n := h1
      refine ⟨((0, 0, n1), (0, 0, n2)), ?_, ?_, rfl⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]; simp [h1]
      · have h3 : n1 < N := by omega
        have h4 : n2 < N := by omega
        simpa [h3, h4] using h2
    · rintro ⟨⟨a1, b1, n1⟩, a2, b2, n2⟩ h1 h2
      by_cases h3 : a1 = 0 ∧ b1 = 0 ∧ n1 < N
      · by_cases h4 : a2 = 0 ∧ b2 = 0 ∧ n2 < N
        · simp [h3, h4]
        · exact absurd (by simp only [h4, if_false, mul_zero]) h2
      · exact absurd (by simp only [h3, if_false, zero_mul]) h2
  · have h0 : ¬ (a = 0 ∧ b = 0 ∧ n < N) := fun h1 => h ⟨h1.1, h1.2.1⟩
    simp only [Tr.ser, h0, if_false]
    refine Finset.sum_eq_zero ?_
    rintro ⟨⟨a1, b1, n1⟩, a2, b2, n2⟩ h1
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h1
    by_cases h3 : a1 = 0 ∧ b1 = 0 ∧ n1 < N
    · have h4 : ¬ (a2 = 0 ∧ b2 = 0 ∧ n2 < N) := by omega
      simp only [h4, if_false, mul_zero]
    · simp only [h3, if_false, zero_mul]
theorem ser_inv (c d : ℕ → D) (h : ∀ n, c n + d n + ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, c q.1 * d q.2 = 0) :
    (1 + Tr.ser N c) * (1 + Tr.ser N d) = 1 := by
  have h1 : Tr.ser N c + Tr.ser N d + Tr.ser N c * Tr.ser N d = 0 := by
    rw [ser_mul]
    refine Tr.ext' fun q hq => ?_
    simp only [Tr.co_add, Tr.ser, Tr.co_zero]
    split
    · exact h _
    · simp
  linear_combination h1
/-- `ζ̂ η̂ = r̂`. -/
theorem zP_mul_nP (ϖ : ℝ) (x sg sgi : D) (l g gi : ℕ → D) (hs : sgi * sg = 1)
    (h : ∀ n, g n + gi n + ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, g q.1 * gi q.2 = 0) :
    Tr.zP N ϖ sgi gi * Tr.nP N ϖ x sg l g = Tr.rP N ϖ x l := by
  have h1 := k2_inv (D := D) (N := N) ϖ
  have h2 := ser_inv (N := N) g gi h
  have h3 : Tr.cst N sgi * Tr.cst N sg = 1 := by rw [cst_mul, hs, cst_one]
  unfold Tr.zP Tr.nP
  calc _ = Tr.rP N ϖ x l * (Tr.cst N sgi * Tr.cst N sg) * ((1 - Tr.k2 N ϖ + Tr.k2 N ϖ ^ 2) * (1 + Tr.k2 N ϖ)) *
        ((1 + Tr.ser N g) * (1 + Tr.ser N gi)) := by ring
    _ = _ := by rw [h1, h2, h3]; ring

end alg

variable {fx : Fx}

/-! ## Elements of the path in `LP` seen in another algebra -/

section path

variable {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] {W : Wgt ℤ E} (p : Par fx) (u : Pth p.toRd)

/-- What a weight and a seminorm must satisfy. -/
structure Gd (w : ℤ → ℝ) (s : Sn E) : Prop where
  w0 : ∀ j, 0 ≤ w j
  wm : ∀ i j, w (i + j) ≤ w i * w j
  w1 : w 0 = 1
  s1 : s.s 1 ≤ 1
  sm : ∀ a b, s.s (a * b) ≤ s.s a * s.s b
  w5 : ∀ j, w j ≤ om p.Ro p.ri j * pw 5 j

/-- A homomorphism that does not change the coefficients. -/
def Cst (φ : p.LP →ₐ[ℝ] LA W) : Prop := ∀ f j, (φ f).co j = algebraMap ℝ E (f.co j)

variable {p} {w : ℤ → ℝ} {s : Sn E}

theorem Gd.one (h : Gd p w s) : w 0 * s.s 1 ≤ 1 := by rw [h.w1, one_mul]; exact h.s1
theorem Gd.cst (h : Gd p w s) (c : ℝ) : s.s (algebraMap ℝ E c) ≤ |c| := by
  rw [Algebra.algebraMap_eq_smul_one, s.smul]; exact mul_le_of_le_one_right (abs_nonneg c) h.s1
theorem LP_enorm (f : p.LP) : ‖f‖ₑ = ∑' j, ENNReal.ofReal (om p.Ro p.ri j * pw 5 j * |f.co j|) := by
  rw [← ofReal_norm, LA.norm_def, ENNReal.ofReal_tsum_of_nonneg (fun j => (Wpt _ _ _ _ 5).nonneg j _) f.sm]; rfl
theorem gL_cst (h : Gd p w s) {φ : p.LP →ₐ[ℝ] LA W} (hφ : Cst p φ) (f : p.LP) : gL w s (φ f) ≤ ‖f‖ₑ := by
  rw [LP_enorm]
  refine ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
  rw [hφ]
  exact mul_le_mul (h.w5 j) (h.cst _) (s.nonneg _) ((h.w0 j).trans (h.w5 j))
theorem gN_serP (h : Gd p w s) {φ : p.LP →ₐ[ℝ] LA W} (hφ : Cst p φ) (c : ℕ → p.LP) :
    gN w s (Tr.ser p.N fun k => p.ν ^ k • φ (c k)) ≤ ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ‖c k‖ₑ := by
  refine (gN_ser _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [gL_smul, abs_of_nonneg (pow_nonneg p.νnn k)]
  exact mul_le_mul_right (gL_cst h hφ _) _
theorem ser_le_pN (u : Pth p.toRd) : (∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ‖u.l k‖ₑ ≤ p.pN u) ∧
    (∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ‖u.g k‖ₑ ≤ p.pN u) ∧
    ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ‖u.gi k‖ₑ ≤ p.pN u := by
  refine ⟨Finset.sum_le_sum fun k _ => ?_, Finset.sum_le_sum fun k _ => ?_, Finset.sum_le_sum fun k _ => ?_⟩ <;>
    refine mul_le_mul_right ?_ _
  · exact le_self_add.trans le_self_add
  · exact le_add_self.trans le_self_add
  · exact le_add_self
theorem gN_cst (h : Gd p w s) (j : ℤ) (a : E) : gN w s (Tr.cst p.N (LA.sgl j a : LA W)) ≤ ENNReal.ofReal (w j * s.s a) :=
  (gN_sgl _ _).trans_eq (gL_sgl _ _)
theorem gN_k (h : Gd p w s) (i : Ix) (c : ℝ) (hc : 0 ≤ c) :
    gN w s (Tr.sgl i (algebraMap ℝ (LA W) c) : Tr p.N (LA W)) ≤ ENNReal.ofReal c := by
  refine (gN_sgl _ _).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, gL_smul, abs_of_nonneg hc, show (1 : LA W) = LA.sgl 0 1 from rfl, gL_sgl]
  exact mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2 h.one)

/-- `ζ̂`, `η̂`, `r̂` over the coefficients `E`; `x` is the parameter. -/
def Pz (φ : p.LP →ₐ[ℝ] LA W) (u : Pth p.toRd) : Tr p.N (LA W) := Tr.zP p.N p.ϖ (LA.sgl (-1) 1) fun k => p.ν ^ k • φ (u.gi k)
def Pr (φ : p.LP →ₐ[ℝ] LA W) (u : Pth p.toRd) (x : E) : Tr p.N (LA W) := Tr.rP p.N p.ϖ (LA.sgl 0 x) fun k => p.ν ^ k • φ (u.l k)
def Pn (φ : p.LP →ₐ[ℝ] LA W) (u : Pth p.toRd) (x : E) : Tr p.N (LA W) :=
  Tr.nP p.N p.ϖ (LA.sgl 0 x) (LA.sgl 1 1) (fun k => p.ν ^ k • φ (u.l k)) fun k => p.ν ^ k • φ (u.g k)

variable {φ : p.LP →ₐ[ℝ] LA W}

theorem ginv (φ : p.LP →ₐ[ℝ] LA W) (u : Pth p.toRd) (n : ℕ) : p.ν ^ n • φ (u.g n) + p.ν ^ n • φ (u.gi n) +
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, (p.ν ^ q.1 • φ (u.g q.1)) * (p.ν ^ q.2 • φ (u.gi q.2)) = 0 := by
  have h1 := congrArg (fun f => p.ν ^ n • φ f) (u.inv n)
  simp only [map_add, map_sum, map_mul, smul_add, map_zero, smul_zero, Finset.smul_sum] at h1
  rw [← h1]; congr 1
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [smul_mul_smul_comm, ← pow_add, hq]
theorem Pz_mul_Pn (x : E) : Pz φ u * Pn φ u x = Pr φ u x := by
  refine zP_mul_nP _ _ _ _ _ _ _ ?_ (ginv φ u)
  rw [LA.sgl_mul, one_mul]; rfl

theorem gN_Pz (h : Gd p w s) (hφ : Cst p φ) :
    gN w s (Pz φ u) ≤ ENNReal.ofReal (w (-1)) * (1 + ENNReal.ofReal p.ϖ + ENNReal.ofReal p.ϖ ^ 2) * (1 + p.pN u) := by
  have hk : gN w s (Tr.k2 p.N p.ϖ : Tr p.N (LA W)) ≤ ENNReal.ofReal p.ϖ := gN_k h _ _ p.ϖpos.le
  have h1 : gN w s (1 : Tr p.N (LA W)) ≤ 1 := gN_one_le h.one
  unfold Pz Tr.zP
  refine (gN_mul h.w0 h.wm h.sm _ _).trans (mul_le_mul' ((gN_mul h.w0 h.wm h.sm _ _).trans (mul_le_mul' ?_ ?_)) ?_)
  · refine (gN_cst h _ _).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (h.w0 _) h.s1))
  · refine (gN_add h.w0 _ _).trans (add_le_add ((gN_sub h.w0 _ _).trans (add_le_add h1 hk)) ?_)
    exact (gN_pow h.w0 h.wm h.one h.sm _ _).trans (by gcongr)
  · exact (gN_add h.w0 _ _).trans (add_le_add h1 ((gN_serP h hφ _).trans (ser_le_pN u).2.2))
theorem gN_Pr (h : Gd p w s) (hφ : Cst p φ) (x : E) :
    gN w s (Pr φ u x) ≤ ENNReal.ofReal (s.s x) + ENNReal.ofReal (s.s (x * (1 - x))) * (p.pN u + ENNReal.ofReal p.ϖ) := by
  have h2 : (LA.sgl 0 x : LA W) * (1 - LA.sgl 0 x) = LA.sgl 0 (x * (1 - x)) := by
    rw [mul_sub, mul_one, LA.sgl_mul]
    refine LA.ext' fun j => ?_
    rw [sub_eq_add_neg, LA.co_add, LA.co_neg]
    simp only [LA.sgl, add_zero]
    split
    · ring
    · simp
  unfold Pr Tr.rP
  rw [h2]
  refine (gN_add h.w0 _ _).trans (add_le_add ?_ ((gN_mul h.w0 h.wm h.sm _ _).trans (mul_le_mul' ?_ ?_)))
  · refine (gN_cst h _ _).trans_eq ?_; rw [h.w1, one_mul]
  · refine (gN_cst h _ _).trans_eq ?_; rw [h.w1, one_mul]
  · exact (gN_add h.w0 _ _).trans (add_le_add ((gN_serP h hφ _).trans (ser_le_pN u).1) (gN_k h _ _ p.ϖpos.le))
theorem gN_Pn (h : Gd p w s) (hφ : Cst p φ) (x : E) :
    gN w s (Pn φ u x) ≤ gN w s (Pr φ u x) * ENNReal.ofReal (w 1) * (1 + ENNReal.ofReal p.ϖ) * (1 + p.pN u) := by
  have h1 : gN w s (1 : Tr p.N (LA W)) ≤ 1 := gN_one_le h.one
  unfold Pn Tr.nP
  refine (gN_mul h.w0 h.wm h.sm _ _).trans (mul_le_mul' ((gN_mul h.w0 h.wm h.sm _ _).trans (mul_le_mul'
    ((gN_mul h.w0 h.wm h.sm _ _).trans (mul_le_mul' le_rfl ?_)) ?_)) ?_)
  · exact (gN_cst h _ _).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (h.w0 _) h.s1))
  · exact (gN_add h.w0 _ _).trans (add_le_add h1 (gN_k h _ _ p.ϖpos.le))
  · exact (gN_add h.w0 _ _).trans (add_le_add h1 ((gN_serP h hφ _).trans (ser_le_pN u).2.1))

/-- **Comparison with the core.** -/
theorem gN_le_co (h : Gd p w s) (z n : Tr p.N (LA W)) (C : ℝ≥0∞) (F : Mu Fld)
    (hF : ∀ k < p.N, ∀ a b, cf (PowerSeries.coeff k F).1 a b ≠ 0 →
      gN w s (z ^ a * n ^ b) ≤ C * ENNReal.ofReal (6 ^ min a b * p.Z ^ ((a - b) + (b - a)))) :
    gN w s (evN (evF z n) p.N (Tr.km p.N p.ν) (Tr.km_pow _ _) F) ≤ C * ‖p.co F‖ₑ := by
  refine (gN_evN h.w0 h.wm h.one h.sm z n p.νnn F).trans ?_
  rw [co_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ?_
  by_cases h0 : cf (PowerSeries.coeff k F).1 q.1 q.2 = 0
  · simp [h0]
  · rw [mul_assoc |cf _ _ _|, ENNReal.ofReal_mul (abs_nonneg _), mul_left_comm]
    exact mul_le_mul_right (hF k (Finset.mem_range.1 hk) _ _ h0) _

end path

end RestrAux

end

end ExA

end KerrPerfectFluid
