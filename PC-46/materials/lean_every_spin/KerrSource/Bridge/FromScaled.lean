import KerrSource.Geometry.Assembly
import KerrSource.Bridge.Solution
import KerrSource.Bridge.Smallness

/-! `ScaledExistence` implies the registered statement. -/

open scoped ContDiff

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

theorem existence_of_scaled' (h : ScaledExistence) : ExistenceMain := by
  obtain ⟨C, δ, e1, h0, h1, he1, H⟩ := h
  refine ⟨δ, h0, h1, fun ε hε => ?_⟩
  obtain ⟨e2, he2, H2⟩ := Scaled.isSol_of_solves' C δ h0
  obtain ⟨e3, he3, H3⟩ := Scaled.small_of_bounded' C δ hε
  have hm : 0 < min e1 (min e2 e3) := lt_min he1 (lt_min he2 he3)
  have hlt : min e1 (min e2 e3) / 2 < min e1 (min e2 e3) := half_lt_self hm
  obtain ⟨S, hS, hE⟩ := H _ (half_pos hm) (hlt.trans_le (min_le_left _ _))
  exact ⟨S.toData _, H2 _ (half_pos hm) (hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) S hS hE,
    H3 _ (half_pos hm) (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) S hS⟩

/-- The existence of the scaled solution, with bounds uniform in `e`, implies the registered statement. -/
theorem kerr_of_scaledExistence' (h : ScaledExistence) : ∃ s : Source, s.IsKerrSource :=
  kerr_of_halves (fun _ h0 h1 => geometry_main' h0 h1) (existence_of_scaled' h)

end

end KerrPerfectFluid
