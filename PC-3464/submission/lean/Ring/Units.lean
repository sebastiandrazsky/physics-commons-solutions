import Ring.Fin
import Ring.Alg
import Ring.PolysA
import Ring.PolysB
/-! Generated file: the normalized functions built from the polynomials. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ring5
noncomputable def eS : E := (.sub (.var 0) (.var 1))
noncomputable def eS2 : E := (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
noncomputable def eGu : E := (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1))))
noncomputable def eGv : E := (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1))))
noncomputable def eGu1 : E := (.add (.mul (.add (.mul (.con (2)) (.var 0)) (.sub (.var 2) (.con (2)))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))) (.sub (.mul (.con (2)) (.mul (.mul (.var 3) (.var 3)) (.var 0))) (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))))))
noncomputable def eGv1 : E := (.add (.mul (.add (.mul (.con (2)) (.var 1)) (.sub (.var 2) (.con (2)))) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.mul (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))) (.sub (.mul (.con (2)) (.mul (.mul (.var 3) (.var 3)) (.var 1))) (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))))))
noncomputable def eGu2 : E := (.add (.add (.mul (.con (2)) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 0) (.var 0))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 0))) (.con (1)))) (.mul (.con (2)) (.mul (.add (.mul (.con (2)) (.var 0)) (.sub (.var 2) (.con (2)))) (.sub (.mul (.con (2)) (.mul (.mul (.var 3) (.var 3)) (.var 0))) (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))))))) (.mul (.con (2)) (.mul (.mul (.var 3) (.var 3)) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.sub (.var 2) (.con (2))) (.var 0))) (.con (1))))))
noncomputable def eGv2 : E := (.add (.add (.mul (.con (2)) (.add (.sub (.mul (.mul (.var 3) (.var 3)) (.mul (.var 1) (.var 1))) (.mul (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))) (.var 1))) (.con (1)))) (.mul (.con (2)) (.mul (.add (.mul (.con (2)) (.var 1)) (.sub (.var 2) (.con (2)))) (.sub (.mul (.con (2)) (.mul (.mul (.var 3) (.var 3)) (.var 1))) (.sub (.add (.con (1)) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 3) (.var 3)) (.var 2))))))) (.mul (.con (2)) (.mul (.mul (.var 3) (.var 3)) (.add (.add (.mul (.var 1) (.var 1)) (.mul (.sub (.var 2) (.con (2))) (.var 1))) (.con (1))))))
namespace Sm
open Matrix
/-- Parameters and an open set on which the four denominators do not vanish. -/
structure Un {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) where
  (w m q c b : ℝ)
  hX : ∀ p : Ω, XA.d.ev 0 0 ![(cu : Sm Ω), cv, algebraMap ℝ _ w, algebraMap ℝ _ m, algebraMap ℝ _ q, algebraMap ℝ _ c, algebraMap ℝ _ b] p ≠ 0
  hs : ∀ p : Ω, eS.ev ![(cu : Sm Ω), cv, algebraMap ℝ _ w, algebraMap ℝ _ m, algebraMap ℝ _ q, algebraMap ℝ _ c, algebraMap ℝ _ b] p ≠ 0
  hgu : ∀ p : Ω, eGu.ev ![(cu : Sm Ω), cv, algebraMap ℝ _ w, algebraMap ℝ _ m, algebraMap ℝ _ q, algebraMap ℝ _ c, algebraMap ℝ _ b] p ≠ 0
  hgv : ∀ p : Ω, eGv.ev ![(cu : Sm Ω), cv, algebraMap ℝ _ w, algebraMap ℝ _ m, algebraMap ℝ _ q, algebraMap ℝ _ c, algebraMap ℝ _ b] p ≠ 0
namespace Un
variable {Ω : Set (ℝ × ℝ)} {hΩ : IsOpen Ω} (U : Un hΩ)
/-- The seven variables `u v w m q c b`. -/
noncomputable def x : Fin 7 → Sm Ω := ![cu, cv, algebraMap ℝ _ U.w, algebraMap ℝ _ U.m, algebraMap ℝ _ U.q, algebraMap ℝ _ U.c, algebraMap ℝ _ U.b]
/-- Derivatives of a polynomial. -/
noncomputable def p (A : At) (i j : ℕ) : Sm Ω := A.d.ev i j U.x
theorem pev (A : At) (i j) : A.d.ev i j U.x = U.p A i j := rfl
theorem du0 : dk hΩ 0 (U.x 0) = 1 := by show der hΩ (1, 0) cu = 1; rw [der_cu, map_one]
theorem dv0 : dk hΩ 1 (U.x 0) = 0 := by show der hΩ (0, 1) cu = 0; rw [der_cu, map_zero]
theorem du1 : dk hΩ 0 (U.x 1) = 0 := by show der hΩ (1, 0) cv = 0; rw [der_cv, map_zero]
theorem dv1 : dk hΩ 1 (U.x 1) = 1 := by show der hΩ (0, 1) cv = 1; rw [der_cv, map_one]
theorem d2 (i) : dk hΩ i (U.x 2) = 0 := dk_alg i _
theorem d3 (i) : dk hΩ i (U.x 3) = 0 := dk_alg i _
theorem d4 (i) : dk hΩ i (U.x 4) = 0 := dk_alg i _
theorem d5 (i) : dk hΩ i (U.x 5) = 0 := dk_alg i _
theorem d6 (i) : dk hΩ i (U.x 6) = 0 := dk_alg i _
theorem pu0 (A : At) (j) : dk hΩ 0 (U.p A 0 j) = U.p A 1 j := A.d.D_u _ 0 j (by norm_num) U.du0 U.du1 (U.d2 0) (U.d3 0) (U.d4 0) (U.d5 0) (U.d6 0)
theorem pu1 (A : At) (j) : dk hΩ 0 (U.p A 1 j) = U.p A 2 j := A.d.D_u _ 1 j (by norm_num) U.du0 U.du1 (U.d2 0) (U.d3 0) (U.d4 0) (U.d5 0) (U.d6 0)
theorem pv0 (A : At) (i) : dk hΩ 1 (U.p A i 0) = U.p A i 1 := A.d.D_v _ i 0 (by norm_num) U.dv0 U.dv1 (U.d2 1) (U.d3 1) (U.d4 1) (U.d5 1) (U.d6 1)
theorem pv1 (A : At) (i) : dk hΩ 1 (U.p A i 1) = U.p A i 2 := A.d.D_v _ i 1 (by norm_num) U.dv0 U.dv1 (U.d2 1) (U.d3 1) (U.d4 1) (U.d5 1) (U.d6 1)
noncomputable def X : Sm Ω := U.p XA 0 0
noncomputable def s : Sm Ω := eS.ev U.x
noncomputable def gu : Sm Ω := eGu.ev U.x
noncomputable def gv : Sm Ω := eGv.ev U.x
noncomputable def gu1 : Sm Ω := eGu1.ev U.x
noncomputable def gv1 : Sm Ω := eGv1.ev U.x
noncomputable def gu2 : Sm Ω := eGu2.ev U.x
noncomputable def gv2 : Sm Ω := eGv2.ev U.x
theorem nX : ∀ q : Ω, U.X q ≠ 0 := by unfold X Un.p x; exact U.hX
theorem ns : ∀ q : Ω, U.s q ≠ 0 := by unfold s x; exact U.hs
theorem ngu : ∀ q : Ω, U.gu q ≠ 0 := by unfold gu x; exact U.hgu
theorem ngv : ∀ q : Ω, U.gv q ≠ 0 := by unfold gv x; exact U.hgv
noncomputable def Xi : Sm Ω := inv U.X U.nX
noncomputable def si : Sm Ω := inv U.s U.ns
noncomputable def gui : Sm Ω := inv U.gu U.ngu
noncomputable def gvi : Sm Ω := inv U.gv U.ngv
theorem mX : U.X * U.Xi = 1 := mul_inv _ _
theorem ms : U.s * U.si = 1 := mul_inv _ _
theorem mgu : U.gu * U.gui = 1 := mul_inv _ _
theorem mgv : U.gv * U.gvi = 1 := mul_inv _ _
theorem eX : U.p XA 0 0 = U.X := rfl
theorem es : eS.ev U.x = U.s := rfl
theorem es2 : eS2.ev U.x = U.s ^ 2 := (pow_two _).symm
theorem egu : eGu.ev U.x = U.gu := rfl
theorem egv : eGv.ev U.x = U.gv := rfl
theorem egu1 : eGu1.ev U.x = U.gu1 := rfl
theorem egv1 : eGv1.ev U.x = U.gv1 := rfl
theorem egu2 : eGu2.ev U.x = U.gu2 := rfl
theorem egv2 : eGv2.ev U.x = U.gv2 := rfl
/-! cancellation -/
theorem cX (y : Sm Ω) : U.X * (y * U.Xi) = y := by linear_combination y * U.mX
theorem cg (y : Sm Ω) : U.gu * U.gv * U.X * (y * (U.gui * U.gvi * U.Xi)) = y := by
  linear_combination y * (U.gu * U.gui * U.gv * U.gvi * U.mX + U.gv * U.gvi * U.mgu + U.mgv)
theorem cs2 (y : Sm Ω) : U.s * U.s * U.X * (y * (U.si * U.si * U.Xi)) = y := by
  linear_combination y * (U.s ^ 2 * U.si ^ 2 * U.mX + (U.s * U.si + 1) * U.ms)
theorem cs (y : Sm Ω) : U.X * U.s * (y * (U.Xi * U.si)) = y := by linear_combination y * (U.s * U.si * U.mX + U.ms)
theorem cy (y : Sm Ω) : U.X * (U.s * U.s) * (y * (U.Xi * U.si * U.si)) = y := by
  linear_combination y * (U.s ^ 2 * U.si ^ 2 * U.mX + (U.s * U.si + 1) * U.ms)
theorem dnum (i) (n : ℕ) [n.AtLeastTwo] : dk hΩ i (OfNat.ofNat n) = 0 := (dk hΩ i).map_natCast n
theorem f_s0 : dk hΩ 0 U.s = 1 := by
  have d2n : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  simp only [s, eS, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, map_add, map_sub, map_neg, map_zero, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, U.du0, U.dv0, U.du1, U.dv1, U.d2, U.d3, U.d4, U.d5, U.d6, d2n]
  ring
theorem f_s1 : dk hΩ 1 U.s = -1 := by
  have d2n : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  simp only [s, eS, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, map_add, map_sub, map_neg, map_zero, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, U.du0, U.dv0, U.du1, U.dv1, U.d2, U.d3, U.d4, U.d5, U.d6, d2n]
  ring
theorem f_gu0 : dk hΩ 0 U.gu = U.gu1 := by
  have d2n : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  simp only [gu, eGu, gu1, eGu1, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, map_add, map_sub, map_neg, map_zero, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, U.du0, U.dv0, U.du1, U.dv1, U.d2, U.d3, U.d4, U.d5, U.d6, d2n]
  ring
theorem f_guv : dk hΩ 1 U.gu = 0 := by
  have d2n : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  simp only [gu, eGu, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, map_add, map_sub, map_neg, map_zero, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, U.du0, U.dv0, U.du1, U.dv1, U.d2, U.d3, U.d4, U.d5, U.d6, d2n]
  ring
theorem f_gu10 : dk hΩ 0 U.gu1 = U.gu2 := by
  have d2n : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  simp only [gu1, eGu1, gu2, eGu2, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, map_add, map_sub, map_neg, map_zero, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, U.du0, U.dv0, U.du1, U.dv1, U.d2, U.d3, U.d4, U.d5, U.d6, d2n]
  ring
theorem f_gu1v : dk hΩ 1 U.gu1 = 0 := by
  have d2n : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  simp only [gu1, eGu1, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, map_add, map_sub, map_neg, map_zero, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, U.du0, U.dv0, U.du1, U.dv1, U.d2, U.d3, U.d4, U.d5, U.d6, d2n]
  ring
theorem f_gv0 : dk hΩ 1 U.gv = U.gv1 := by
  have d2n : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  simp only [gv, eGv, gv1, eGv1, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, map_add, map_sub, map_neg, map_zero, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, U.du0, U.dv0, U.du1, U.dv1, U.d2, U.d3, U.d4, U.d5, U.d6, d2n]
  ring
theorem f_gvu : dk hΩ 0 U.gv = 0 := by
  have d2n : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  simp only [gv, eGv, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, map_add, map_sub, map_neg, map_zero, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, U.du0, U.dv0, U.du1, U.dv1, U.d2, U.d3, U.d4, U.d5, U.d6, d2n]
  ring
theorem f_gv10 : dk hΩ 1 U.gv1 = U.gv2 := by
  have d2n : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  simp only [gv1, eGv1, gv2, eGv2, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, map_add, map_sub, map_neg, map_zero, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, U.du0, U.dv0, U.du1, U.dv1, U.d2, U.d3, U.d4, U.d5, U.d6, d2n]
  ring
theorem f_gv1u : dk hΩ 0 U.gv1 = 0 := by
  have d2n : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  simp only [gv1, eGv1, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, map_add, map_sub, map_neg, map_zero, Derivation.leibniz, smul_eq_mul, Derivation.map_one_eq_zero, U.du0, U.dv0, U.du1, U.dv1, U.d2, U.d3, U.d4, U.d5, U.d6, d2n]
  ring
theorem f_quart : U.s ^ 2 * (U.gu2 - U.gv2) - 6 * U.s * (U.gu1 + U.gv1) + 12 * (U.gu - U.gv) = 0 := by
  simp only [s, gu, gv, gu1, gv1, gu2, gv2, eS, eGu, eGv, eGu1, eGv1, eGu2, eGv2, E.ev, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
  ring
end Un
end Sm
end Ring5
