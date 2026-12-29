import Jellium.Sanity
import Jellium.StrongDefs

/-!
# Body-centred cubic lattices

`bccSet` is the body-centred cubic lattice of density one in standard position: the points
`a m` and `a (m + (½, ½, ½))` with `m ∈ ℤ³` and cube side `a = 2^(1/3)`. It is the lattice
`Sanity.bcc` (`coe_bcc`), whose cells have volume one (`Sanity.covolume_bcc`). `IsBCC X` says that
`X` is obtained from it by a rotation followed by a translation.
-/

open MeasureTheory Set Filter Metric Module
open scoped Topology Real

namespace Jellium.Lewin

/-- The body-centred cubic lattice of density one: the corners `a m` and the centres
`a (m + (½, ½, ½))` of the cubes with side `a = 2^(1/3)`, that is, `a³ = 2`. -/
def bccSet : Set E3 :=
  {x | ∃ m : Fin 3 → ℤ, (∀ i, x i = 2 ^ (1 / 3 : ℝ) * (m i : ℝ)) ∨
    ∀ i, x i = 2 ^ (1 / 3 : ℝ) * ((m i : ℝ) + 1 / 2)}

/-- `X` is a translate of a rotated body-centred cubic lattice of density one. -/
def IsBCC (X : Set E3) : Prop :=
  ∃ (A : E3 ≃ₗᵢ[ℝ] E3) (t : E3), LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1 ∧
    X = (fun x => A x + t) '' bccSet

/-- `bccSet` is the lattice `Sanity.bcc` spanned by the three primitive vectors. -/
theorem coe_bcc : (Sanity.bcc : Set E3) = bccSet := by
  ext v
  rw [SetLike.mem_coe, Sanity.mem_bcc_iff]
  refine exists_congr fun m => ?_
  constructor
  · rintro ⟨e, rfl | rfl, h⟩
    · exact .inl fun i => by rw [h i, Sanity.a]; simp
    · exact .inr fun i => by rw [h i, Sanity.a]; simp
  · rintro (h | h)
    · exact ⟨0, .inl rfl, fun i => by rw [h i, Sanity.a]; simp⟩
    · exact ⟨1, .inr rfl, fun i => by rw [h i, Sanity.a]; simp⟩

/-- `bccSet` is a lattice whose cells have volume one. -/
theorem bccSet_density_one : ∃ L : Submodule ℤ E3, DiscreteTopology L ∧
    Submodule.span ℝ (L : Set E3) = ⊤ ∧ (L : Set E3) = bccSet ∧ ZLattice.covolume L = 1 :=
  ⟨Sanity.bcc, inferInstance, IsZLattice.span_top, coe_bcc, Sanity.covolume_bcc⟩

/-! ## Rotations, reflections and isometries -/

lemma neg_image_bccSet : (fun x : E3 => -x) '' bccSet = bccSet := by
  rw [← coe_bcc]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact Sanity.bcc.neg_mem hy
  · exact fun hx => ⟨-x, Sanity.bcc.neg_mem hx, neg_neg x⟩

/-- Reflected copies give nothing new, because the lattice is symmetric about the origin: `IsBCC`
holds for the images of `bccSet` under all isometries of `ℝ³`. -/
theorem isBCC_iff {X : Set E3} : IsBCC X ↔ ∃ f : E3 ≃ᵢ E3, X = f '' bccSet := by
  constructor
  · rintro ⟨A, t, -, rfl⟩
    exact ⟨A.toIsometryEquiv.trans (IsometryEquiv.addRight t), rfl⟩
  · rintro ⟨f, rfl⟩
    have hg0 : (f.trans (IsometryEquiv.addRight (-(f 0)))) 0 = 0 := by simp
    let g : E3 ≃ₗᵢ[ℝ] E3 :=
      (f.trans (IsometryEquiv.addRight (-(f 0)))).toRealLinearIsometryEquivOfMapZero hg0
    have hg : ∀ x, g x = f x + -(f 0) := fun x => rfl
    have hf : ∀ x, f x = g x + f 0 := fun x => by rw [hg]; abel
    have hdet : LinearMap.det (g.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1 ∨
        LinearMap.det (g.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1 := by
      have h : ‖LinearMap.det (g.toLinearEquiv : E3 →ₗ[ℝ] E3)‖ = 1 := by
        rw [← LinearMap.normDet_eq_norm_det]
        exact g.toLinearIsometry.normDet_eq_one
      exact (abs_eq zero_le_one).1 h
    rcases hdet with h | h
    · exact ⟨g, f 0, h, image_congr fun x _ => hf x⟩
    · refine ⟨(LinearIsometryEquiv.neg ℝ).trans g, f 0, ?_, ?_⟩
      · have e : (((LinearIsometryEquiv.neg ℝ).trans g).toLinearEquiv : E3 →ₗ[ℝ] E3)
            = (-1 : ℝ) • (g.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
          ext x; simp
        rw [e, LinearMap.det_smul, h, finrank_euclideanSpace_fin]
        norm_num
      · conv_lhs => rw [← neg_image_bccSet, image_image]
        exact image_congr fun x _ => by rw [hf]; rfl

/-- A body-centred cubic lattice is a copy of a Bravais lattice. -/
theorem IsBCC.isLatticeCopy {X : Set E3} (h : IsBCC X) : IsLatticeCopy X := by
  obtain ⟨f, rfl⟩ := isBCC_iff.1 h
  rw [← coe_bcc]
  exact Sanity.isLatticeCopy_isometry_bcc f

/-- A body-centred cubic lattice is a crystal with one point per cell. -/
theorem IsBCC.isCrystal {X : Set E3} (h : IsBCC X) : IsCrystal 1 X := h.isLatticeCopy.isCrystal

end Jellium.Lewin
