import KerrSource.Core.Explicit.Profile

/-! # The explicit solution: `v` and the entries of the rows -/

open Polynomial Set

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace BaseA

local notation "Al" => algebraMap ℝ Fld

theorem Pr.val {κ : ℝ} {g0 g1 g2 g3 : Fld} (h : Pr κ g0 g1 g2 g3) {B : Type} [CommRing B] [Algebra ℝ B] (φ : Fld →ₐ[ℝ] B)
    (hφ : φ rhF = 1) : φ g0 = 0 ∧ φ g1 = 0 ∧ algebraMap ℝ B κ * φ g2 = 1 := by
  obtain ⟨H, hH⟩ := h.s0
  obtain ⟨H', hH'⟩ := h.s1
  have p0 : φ g0 = 0 := by rw [hH, map_mul, map_sub, hφ, map_one, sub_self, zero_mul]
  have p1 : φ g1 = 0 := by rw [hH', map_mul, map_sub, hφ, map_one, sub_self, zero_mul]
  refine ⟨p0, p1, ?_⟩
  have := congrArg φ h.e0
  simp only [map_sub, map_mul, map_add, map_one, AlgHom.commutes, hφ, p0, p1] at this
  linear_combination this

/-- The value of the derivative of the radial part of `v` at `ρ = 1`. -/
def a1c (κ : ℝ) : ℝ := -(25 / 2) * κ + (75 * κ - 27 / 5) / 6 + 133 / 50 + 181 / 140 + 1 / 6 * (3 / 2 + 75 / 4 * κ - 75 / 14)

/-- `v = a + b (ζ² + η²)`. -/
theorem vdata0 {κ : ℝ} {g0 g1 g2 g3 : Fld} (h : Pr κ g0 g1 g2 g3) : ∃ a a1 a2 b b1 b2 : Fld,
    (Ra a a1 ∧ Ra a1 a2 ∧ Ra b b1 ∧ Ra b1 b2) ∧
    4 * (rhF * a2) + Al 6 * a1 - Al 4 * b = Al (75 / 2) * (rhF * g0) - Al (27 / 5) - Al (117 / 5) * rhF + Al (181 / 10) * (rhF * rhF) ∧
    4 * (rhF * b2) + Al 14 * b1 = -(Al (75 / 4) * g0) ∧
    ∀ (B : Type) [CommRing B] [Algebra ℝ B] (φ : Fld →ₐ[ℝ] B), φ rhF = 1 → φ a = algebraMap ℝ B (11 / 12) ∧
      φ b = algebraMap ℝ B (3 / 8) ∧ φ a1 = algebraMap ℝ B (a1c κ) ∧ φ b1 = algebraMap ℝ B (75 / 16 * κ - 75 / 56) := by
  have hj : Ra (Al (75 / 4 * κ) * g0 + Al (75 / 4 * κ ^ 2) * g1 + Al (48 / 7) - Al (75 / 14) * rhF)
      (Al (75 / 4 * κ) * g1 + Al (75 / 4 * κ ^ 2) * g2 - Al (75 / 14)) :=
    ((((h.r0.sm _).add (h.r1.sm _)).add (Ra.al _)).sub (Ra.rh.sm _)).cong (by ring)
  have hj1 : Ra (Al (75 / 4 * κ) * g1 + Al (75 / 4 * κ ^ 2) * g2 - Al (75 / 14))
      (Al (75 / 4 * κ) * g2 + Al (75 / 4 * κ ^ 2) * g3) :=
    (((h.r1.sm _).add (h.r2.sm _)).sub (Ra.al _)).cong (by ring)
  have ha : Ra (Al (-(25 / 2) * κ) * (rhF * g0) + Al (-(25 / 2) * κ ^ 2) * (rhF * g1) + Al (-(75 / 4) * κ ^ 2) * g0
        + Al (2 / 3 - (75 * κ - 27 / 5) / 6 - 133 / 100 - 181 / 420) + Al ((75 * κ - 27 / 5) / 6) * rhF + Al (133 / 100) * (rhF * rhF)
        + Al (181 / 420) * (rhF * (rhF * rhF))
        + Al (1 / 6) * (rhF * (Al (75 / 4 * κ) * g0 + Al (75 / 4 * κ ^ 2) * g1 + Al (48 / 7) - Al (75 / 14) * rhF)))
      (Al (-(25 / 2) * κ) * (g0 + rhF * g1) + Al (-(25 / 2) * κ ^ 2) * (g1 + rhF * g2) + Al (-(75 / 4) * κ ^ 2) * g1
        + Al ((75 * κ - 27 / 5) / 6) + Al (133 / 50) * rhF + Al (181 / 140) * (rhF * rhF)
        + Al (1 / 6) * ((Al (75 / 4 * κ) * g0 + Al (75 / 4 * κ ^ 2) * g1 + Al (48 / 7) - Al (75 / 14) * rhF)
          + rhF * (Al (75 / 4 * κ) * g1 + Al (75 / 4 * κ ^ 2) * g2 - Al (75 / 14)))) :=
    ((((((((Ra.rh.mul h.r0).sm _).add ((Ra.rh.mul h.r1).sm _)).add (h.r0.sm _)).add (Ra.al _)).add (Ra.rh.sm _)).add
      ((Ra.rh.mul Ra.rh).sm _)).add ((Ra.rh.mul (Ra.rh.mul Ra.rh)).sm _)).add ((Ra.rh.mul hj).sm _) |>.cong (by algebra)
  have ha1 : Ra (Al (-(25 / 2) * κ) * (g0 + rhF * g1) + Al (-(25 / 2) * κ ^ 2) * (g1 + rhF * g2) + Al (-(75 / 4) * κ ^ 2) * g1
        + Al ((75 * κ - 27 / 5) / 6) + Al (133 / 50) * rhF + Al (181 / 140) * (rhF * rhF)
        + Al (1 / 6) * ((Al (75 / 4 * κ) * g0 + Al (75 / 4 * κ ^ 2) * g1 + Al (48 / 7) - Al (75 / 14) * rhF)
          + rhF * (Al (75 / 4 * κ) * g1 + Al (75 / 4 * κ ^ 2) * g2 - Al (75 / 14))))
      (Al (-(25 / 2) * κ) * (2 * g1 + rhF * g2) + Al (-(25 / 2) * κ ^ 2) * (2 * g2 + rhF * g3) + Al (-(75 / 4) * κ ^ 2) * g2
        + Al (133 / 50) + Al (181 / 70) * rhF
        + Al (1 / 6) * (2 * (Al (75 / 4 * κ) * g1 + Al (75 / 4 * κ ^ 2) * g2 - Al (75 / 14))
          + rhF * (Al (75 / 4 * κ) * g2 + Al (75 / 4 * κ ^ 2) * g3))) :=
    ((((((((h.r0.add (Ra.rh.mul h.r1)).sm _).add ((h.r1.add (Ra.rh.mul h.r2)).sm _)).add (h.r1.sm _)).add (Ra.al _)).add (Ra.rh.sm _)).add
      ((Ra.rh.mul Ra.rh).sm _)).add ((hj.add (Ra.rh.mul hj1)).sm _)) |>.cong (by algebra)
  refine ⟨_, _, _, _, _, _, ⟨ha, ha1, hj.sm (1 / 4), hj1.sm (1 / 4)⟩, ?_, ?_, fun B _ _ φ hφ => ?_⟩
  · rw [h.e0, h.e1]; algebra
  · rw [h.e0, h.e1]; algebra
  · obtain ⟨p0, p1, p2⟩ := h.val φ hφ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [map_sub, map_mul φ, map_add, AlgHom.commutes, hφ, p0, p1]; algebra
    · simp only [map_sub, map_mul φ, map_add, AlgHom.commutes, hφ, p0, p1]; algebra
    · simp only [map_sub, map_mul φ, map_add, AlgHom.commutes, hφ, p0, p1, a1c]
      linear_combination (norm := algebra) algebraMap ℝ B (-(25 / 2) * κ + 1 / 6 * (75 / 4 * κ)) * p2
    · simp only [map_sub, map_mul φ, map_add, AlgHom.commutes, p1]
      linear_combination (norm := algebra) algebraMap ℝ B (75 / 16 * κ) * p2
/-- For `j`: `b = j² b₁`, `a = j² a₁ + (1 - j²) p` with a polynomial `p` in `ρ`. -/
theorem vdata {κ : ℝ} {g0 g1 g2 g3 : Fld} (h : Pr κ g0 g1 g2 g3) : ∃ a a1 a2 b b1 b2 : Fld,
    (Ra a a1 ∧ Ra a1 a2 ∧ Ra b b1 ∧ Ra b1 b2) ∧
    4 * (rhF * a2) + Al 6 * a1 - Al 4 * b = Al (75 / 2 * Spin.j ^ 2) * (rhF * g0) - Al (27 / 5) - Al (117 / 5) * rhF + Al (181 / 10) * (rhF * rhF) ∧
    4 * (rhF * b2) + Al 14 * b1 = -(Al (75 / 4 * Spin.j ^ 2) * g0) ∧
    ∀ (B : Type) [CommRing B] [Algebra ℝ B] (φ : Fld →ₐ[ℝ] B), φ rhF = 1 → φ a = algebraMap ℝ B (2 / 3 + Spin.j ^ 2 / 4) ∧
      φ b = algebraMap ℝ B (3 / 8 * Spin.j ^ 2) ∧ φ a1 = algebraMap ℝ B (Spin.j ^ 2 * a1c κ - (1 - Spin.j ^ 2) * (1363 / 700)) ∧
      φ b1 = algebraMap ℝ B (Spin.j ^ 2 * (75 / 16 * κ - 75 / 56)) := by
  obtain ⟨a, a1, a2, b, b1, b2, ⟨r1, r2, r3, r4⟩, e1, e2, hs⟩ := vdata0 h
  have q0 : Ra (Al (2 / 3 + 9 / 10 + 117 / 100 - 181 / 420) - Al (9 / 10) * rhF - Al (117 / 100) * (rhF * rhF) + Al (181 / 420) * (rhF * (rhF * rhF)))
      (Al (-(9 / 10)) - Al (117 / 50) * rhF + Al (181 / 140) * (rhF * rhF)) :=
    ((((Ra.al _).sub (Ra.rh.sm _)).sub ((Ra.rh.mul Ra.rh).sm _)).add ((Ra.rh.mul (Ra.rh.mul Ra.rh)).sm _)).cong (by algebra)
  have q1 : Ra (Al (-(9 / 10)) - Al (117 / 50) * rhF + Al (181 / 140) * (rhF * rhF)) (Al (-(117 / 50)) + Al (181 / 70) * rhF) :=
    (((Ra.al _).sub (Ra.rh.sm _)).add ((Ra.rh.mul Ra.rh).sm _)).cong (by algebra)
  refine ⟨_, _, _, _, _, _, ⟨(r1.sm (Spin.j ^ 2)).add (q0.sm (1 - Spin.j ^ 2)), (r2.sm (Spin.j ^ 2)).add (q1.sm (1 - Spin.j ^ 2)),
    r3.sm (Spin.j ^ 2), r4.sm (Spin.j ^ 2)⟩, ?_, ?_, fun B _ _ φ hφ => ?_⟩
  · linear_combination (norm := algebra) Al (Spin.j ^ 2) * e1
  · linear_combination (norm := algebra) Al (Spin.j ^ 2) * e2
  · obtain ⟨p1, p2, p3, p4⟩ := hs B φ hφ
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [map_sub, map_mul φ, map_add, AlgHom.commutes, hφ, p1, p2, p3, p4] <;> algebra

/-! ## The entries of the rows -/

local macro "kk" : tactic => `(tactic| (simp only [K0, cF, map_sub, map_add, map_mul, map_neg, map_pow, map_one, map_zero, map_ofNat, C_alg]; algebra))

theorem cpl_K0 (p : ℝ[X]) (s : Mu Fld) : cpl (K0 p) s = aeval s p := by
  ext k : 1
  rw [cpl, PowerSeries.coeff_mk, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, PowerSeries.coeff_zero_C, Nat.sub_zero]
  intro i _
  rw [PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero i), map_zero, map_zero]
theorem mc_K0 {α β : Type} [Semiring α] [Semiring β] (f : α → β) (h : f 0 = 0) (a : α) : mc f (K0 a) = K0 (f a) := by
  ext k : 1
  rw [coeff_mc, PowerSeries.coeff_C, PowerSeries.coeff_C]; split
  · rfl
  · exact h
theorem scl_C (f : ℕ → ℝ) (a : ℝ) : scl f (C a) = C (f 0 * a) := by
  rw [scl, Polynomial.sum_C_index (by simp)]; rfl
theorem scl_0 (f : ℕ → ℝ) : scl f 0 = 0 := by rw [scl, Polynomial.sum_zero_index]

variable {t : ℝ} (b : Base t)

theorem st_hz : b.st.hz = K0 (Al b.h1 + Al b.h3 * ze ^ 2) := by
  show mc (aeval (ze ^ 2)) (K0 (C b.h1 + C b.h3 * X)) = _
  rw [mc_K0 _ (map_zero _), map_add, map_mul, aeval_C, aeval_C, aeval_X]
theorem st_hn : b.st.hn = K0 (Al b.h1 + Al b.h3 * et ^ 2) := by
  show mc (aeval (et ^ 2)) (K0 (C b.h1 + C b.h3 * X)) = _
  rw [mc_K0 _ (map_zero _), map_add, map_mul, aeval_C, aeval_C, aeval_X]
theorem st_bhh : b.st.bhh = K0 (Al b.h1 + Al b.h3 * (ze ^ 2 + et ^ 2 + rhF)) := by
  show mc dv (K0 et * b.st.hn - K0 ze * b.st.hz) = _
  rw [st_hn, st_hz, show ∀ x y : Fld, K0 et * K0 x - K0 ze * K0 y = K0 (et * x - ze * y) from fun x y => by
    simp only [K0, map_mul, map_sub], Ids.mcK]
  congr 1
  refine Ids.dv_uniq (sw_of ?_) (by rw [rhF]; ring)
  exact add_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (Subalgebra.algebraMap_mem _ _) (add_mem w_sym rh_sym))
theorem Dz_hz : mc Dz (K0 ze * b.st.hz) = K0 (Al b.h1 + Al (3 * b.h3) * ze ^ 2) := by
  rw [st_hz, show ∀ x y : Fld, K0 x * K0 y = K0 (x * y) from fun x y => (map_mul _ _ _).symm, Ids.mcK]
  congr 1
  rw [Ids.Dz_mul, map_add, D_alg, sq, Ids.Dz_mul, Ids.Dz_ze, Ids.Dz_alg]; algebra
theorem Dn_hn : mc Dn (K0 et * b.st.hn) = K0 (Al b.h1 + Al (3 * b.h3) * et ^ 2) := by
  rw [st_hn, show ∀ x y : Fld, K0 x * K0 y = K0 (x * y) from fun x y => (map_mul _ _ _).symm, Ids.mcK]
  congr 1
  rw [Ids.Dn_mul, map_add, D_alg, sq, Ids.Dn_mul, Ids.Dn_et, Ids.Dn_alg]; algebra
theorem st_kah : b.st.kah = K0 (Al b.h1 + Al (3 / 2 * b.h3) * (ze ^ 2 + et ^ 2)) := by
  show cF (1 / 2) * (mc Dz (K0 ze * b.st.hz) + mc Dn (K0 et * b.st.hn)) = _
  rw [Dz_hz, Dn_hn]; kk
theorem be1_eq : be1 = K0 (Al (3 / 4) * rhF - Al (1 / 4) * (rhF * rhF)) := by rw [be1]; kk
theorem st_bb : b.st.bb = K0 (Al (3 / 4) * rhF - Al (1 / 4) * (rhF * rhF) + Al b.h1 + Al b.h3 * rhF + Al b.h3 * (ze ^ 2 + et ^ 2)) := by
  show be1 + b.st.bhh + 0 = _
  rw [st_bhh, be1_eq]; kk
theorem st_kk : b.st.kk = K0 (Al (3 / 4) * rhF - Al (1 / 4) * (rhF * rhF) + Al b.h1 + Al (3 / 2 * b.h3) * (ze ^ 2 + et ^ 2)) := by
  show be1 + b.st.kah + 0 = _
  rw [st_kah, be1_eq]; kk
theorem st_uu {F G : Fld} (hv : b.v = F + G * (ze ^ 2 + et ^ 2)) :
    b.st.uu = K0 (F + Al b.h1 * rhF + (G + Al (b.h3 / 2) * rhF) * (ze ^ 2 + et ^ 2)) := by
  show cF (1 / 2) * (K0 rhF * (b.st.hz + b.st.hn)) + K0 b.v = _
  rw [st_hz, st_hn, hv]; kk
theorem st_hs : b.st.hs = 0 := by
  show mc hsL (mc V 0) = 0
  ext k : 1; simp
theorem st_bS : b.st.bS = 0 := by
  show mc V 0 = 0
  ext k : 1; simp
theorem st_L1 : (b.st.ia t).L1 = K0 (Al (Analytic.lam t)) := by
  show cpl (K0 (C (Analytic.lam t)) + 0) _ = _
  rw [add_zero, cpl_K0, aeval_C, ← C_alg]
theorem st_Lp : (b.st.ia t).Lp = K0 (Al (Analytic.lam t)) := by
  show cpl (mc _ (K0 (C (Analytic.lam t)) + 0)) _ = _
  rw [add_zero, mc_K0 _ (scl_0 _), scl_C, cpl_K0, aeval_C, ← C_alg]; simp
theorem st_Qp : (b.st.ia t).Qp = K0 (Al (Analytic.lam t ^ 2 * Analytic.Amp t)) := by
  show cpl (K0 (C (Analytic.lam t ^ 2 * Analytic.Amp t)) + 0) _ = _
  rw [add_zero, cpl_K0, aeval_C, ← C_alg]
theorem st_Q : (b.st.ia t).Q = K0 (Al (Analytic.lam t ^ 2 * Analytic.Amp t) * (yF * b.ch)) := by
  show cpl (mc _ (K0 (C (Analytic.lam t ^ 2 * Analytic.Amp t)) + 0)) (K0 yF * K0 b.ch) = _
  rw [add_zero, mc_K0 _ (by simp only [scl_0, mul_zero]), scl_C, cpl_K0, map_mul, aeval_X, aeval_C, ← C_alg]
  simp only [K0, map_mul]; simp; ring
theorem gM_U0 (F : Fld) : gM (K0 F) U0F = K0 (ze * Dz F + et * Dn F) := by
  have u0 : U0F = K0 (Al (1 / 2) * rhF - Al (3 / 2)) := by rw [U0F]; simp only [K0, cF, map_sub, map_mul]
  rw [u0, gM, Ids.mcK, Ids.mcK, Ids.mcK, Ids.mcK, map_sub, map_sub, D_alg, D_alg, Ids.Dz_rh, Ids.Dn_rh, Ids.Dz_alg, Ids.Dn_alg]; kk

end BaseA

end

end ExA

end KerrPerfectFluid
