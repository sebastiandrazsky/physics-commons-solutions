import KerrSource.Core.Equation.CoreNorm
import KerrSource.Core.Equation.UpperPart

/-! # Restriction of a field to the path -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace Par

variable (p : Par fx)

/-- The part of `sN` that belongs to `x ≤ θ/4`; to `j < 0`; to `j ≥ 0` and `x = 1`. -/
def sLow (a : ℕ) (c : Cf) : ℝ≥0∞ := ∑' (q : Ix) (j : ℤ), ENNReal.ofReal (om p.Ro p.ri j * pw a j *
  ⨆ x : I01, if (x:ℝ) ≤ fx.θ / 4 then |c q j x| else 0)
def sNeg (a : ℕ) (c : Cf) : ℝ≥0∞ := ∑' (q : Ix) (j : ℤ), if j < 0 then ENNReal.ofReal (om p.Ro p.ri j * pw a j * ‖c q j‖) else 0

end Par

/-- `c ≤ C (…)` for all contexts with small `1/Ro`, `ϖ` and path. -/
def Unif (fx : Fx) (P : ℝ≥0 → ∀ p : Par fx, Pth p.toRd → Prop) : Prop :=
  ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd), p.Sm δ u → P C p u

/-- The part of a field with `b < a` is small on the path. -/
theorem restr_neg (fx : Fx) : Unif fx fun C p u => ∀ F, p.sN 3 (p.h u (F - mc po F)) ≤ C * ENNReal.ofReal p.Ro⁻¹ * ‖p.co F‖ₑ :=
  ⟨Real.toNNReal (9 / (2 * fx.θ)), 1 / 2, by norm_num, fun p u hs F =>
    RestrAux.rneg p u 3 le_rfl hs (by norm_num) RestrAux.nrm RestrAux.nrm_one (fun a b => norm_mul_le a b) F⟩
/-- Near the core, the part with `b ≥ a` is bounded by the norm of the core. -/
theorem restr_low (fx : Fx) : Unif fx fun C p u => ∀ F, p.sLow 3 (p.h u (mc po F)) ≤ C * ‖p.co F‖ₑ :=
  ⟨1, 1 / 100, by norm_num, fun p u hs F => by
    rw [ENNReal.coe_one, one_mul]
    refine le_trans ?_ (RestrAux.rlow p u 3 le_rfl hs (by norm_num) F)
    refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ (p.w_nonneg 3 j))
    haveI : Nonempty I01 := ⟨0⟩
    refine ciSup_le fun x => ?_
    split
    · rename_i hx
      have h1 := ((p.h u (mc po F) q j).comp (RestrAux.mlow fx)).norm_coe_le_norm x
      rwa [ContinuousMap.comp_apply, RestrAux.mlow_of hx] at h1
    · exact norm_nonneg _⟩
/-- The negative modes of the part with `b ≥ a` are bounded by the norm of the core. -/
theorem restr_neg_modes (fx : Fx) : Unif fx fun C p u => ∀ F, p.sNeg 3 (p.h u (mc po F)) ≤ C * ‖p.co F‖ₑ :=
  ⟨1, 1 / 100, by norm_num, fun p u hs F => by
    rw [ENNReal.coe_one, one_mul]
    refine le_trans ?_ (RestrAux.rwi p u hs (by norm_num) F)
    refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun j => ?_
    split
    · rename_i hj
      refine (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [om, if_neg (not_le.2 hj)]; rfl
    · exact zero_le⟩
/-- The bound of `𝖯F` along the path. -/
theorem PP_path (fx : Fx) : Unif fx fun C p u => ∀ a ≤ 3, ∀ F, SymN p.N F →
    p.iN a (p.h u (mc PP F)) ≤ C * ENNReal.ofReal p.Ro⁻¹ * (p.iN a (p.h u (mc V F)) + p.iN a (p.h u (mc Vb F)) + p.K F) := by
  obtain ⟨C3, h3⟩ := core_PP fx
  set B : ℝ≥0 := Real.toNNReal (972 / fx.θ ^ 2) with hB
  refine ⟨_, min (1 / 100) (1 / (2 * (B + 1))), lt_min (by norm_num) (by positivity), fun p u hs a ha F hF =>
    RestrAux.PP_main p u hs ?_ hB ?_ rfl rfl a ha F hF (h3 p F hF)⟩
  · have h : min (1 / 100) (1 / (2 * (B + 1))) ≤ (1 / 100 : ℝ≥0) := min_le_left _ _
    exact_mod_cast h
  · calc B * min (1 / 100) (1 / (2 * (B + 1))) ≤ (B + 1) * (1 / (2 * (B + 1))) :=
          mul_le_mul' le_self_add (min_le_right _ _)
      _ = 1 / 2 := by field_simp

end

end ExA

end KerrPerfectFluid
