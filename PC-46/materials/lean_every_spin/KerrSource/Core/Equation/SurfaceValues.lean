import KerrSource.Core.Equation.CoreNorm
import KerrSource.Core.Equation.SurfaceModeSum

/-! # First derivatives in the core, and values on `S` recovered from the path -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

/-- First derivatives, and the part with `b ≥ a`. -/
theorem core_ops (fx : Fx) : ∃ C : ℝ≥0, ∀ p : Par fx, ∀ F,
    ‖p.co (mc Dz F)‖ₑ ≤ C * ENNReal.ofReal p.Ro * p.K F ∧ ‖p.co (mc Dn F)‖ₑ ≤ C * ENNReal.ofReal p.Ro * p.K F ∧
    ‖p.co (mc po F)‖ₑ ≤ ‖p.co F‖ₑ ∧ (SymN p.N F → ‖p.co (mc dY F)‖ₑ ≤ C * p.K F) := by
  obtain ⟨C3, h3⟩ := core_PP fx
  have h1 : (1:ℝ≥0∞) ≤ ((2 * (C3 + 1) : ℝ≥0) : ℝ≥0∞) := by
    have : (1:ℝ≥0) ≤ 2 * (C3 + 1) := by
      calc (1:ℝ≥0) ≤ 2 * 1 := by norm_num
        _ ≤ _ := by gcongr; exact le_add_self
    exact_mod_cast this
  refine ⟨2 * (C3 + 1), fun p F => ⟨?_, ?_, RestrAux.co_po p F, fun hF => ?_⟩⟩
  · refine (RestrAux.co_Dz p F).trans (mul_le_mul' ?_ (p.co_le_K F).2.1)
    exact (one_mul _).symm.trans_le (mul_le_mul' h1 le_rfl)
  · refine (RestrAux.co_Dn p F).trans (mul_le_mul' ?_ (p.co_le_K F).2.2)
    exact (one_mul _).symm.trans_le (mul_le_mul' h1 le_rfl)
  · refine (RestrAux.co_dY p F).trans ?_
    calc _ ≤ 2 * (C3 * 1 * p.K F + p.K F) := by
          refine mul_le_mul_right (add_le_add ((h3 p F hF).trans ?_) (p.co_le_K F).2.1) 2
          exact mul_le_mul' (mul_le_mul' le_rfl (RestrAux.Ro_inv_le p)) le_rfl
      _ = _ := by push_cast; ring

/-- The values on `S` are recovered from the path. -/
theorem bd_recover (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd), p.Sm δ u → ∀ F, SymS p.N F →
    p.bC F ≤ C * ‖p.bd u 0 (by norm_num) F‖ₑ := by
  refine ⟨3 * (∑' d : ℤ, ENNReal.ofReal ((1 + |(d:ℝ)|) * (1 / 2) ^ d.natAbs)).toNNReal, 1 / 4, by norm_num, fun p u hs F hF => ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal RestrAux.sumZ.ne]
  exact RestrAux.bC_le p u hs (by norm_num) F hF

/-- What vanishes on `S` vanishes at the end of the path. -/
theorem bd_VS (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) (h : ∀ k < p.N, VS (PowerSeries.coeff k F)) :
    p.bd u a ha F = 0 := RestrAux.bd_VS' p u a ha F h

end

end ExA

end KerrPerfectFluid
