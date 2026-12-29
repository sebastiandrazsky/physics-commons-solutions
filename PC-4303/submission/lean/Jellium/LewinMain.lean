import Jellium.LewinTrap
import Jellium.LewinBCC
import Jellium.BoundedMain
import Jellium.Density

/-!
# The main theorem in the words of the literature

* `IsLewinEquilibrium X Φ μ`: infinite equilibrium configurations as in Theorem 28 of Lewin's
  review (arXiv:2202.09240) and in part (b) of PC-4303, with inequality (82) written out. It is
  equivalent to `IsEquilibrium X Φ μ` (`isLewinEquilibrium_iff`).
* `hasBoundedField_iff_noLargeHoles`: for equilibrium configurations, "bounded field" and "no large
  holes" are the same condition.
* `exists_lewinEquilibrium_not_lattice`: for every chemical potential there is an equilibrium
  configuration with bounded field, no large holes and density one that is not a copy of any
  Bravais lattice.
* `not_every_equilibrium_isBCC`: not every equilibrium configuration with bounded field and no
  large holes is a translate of a rotated body-centred cubic lattice of density one.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium.Lewin

/-- `X` is an infinite equilibrium configuration of jellium with background density one, potential
`Φ` and chemical potential `μ`, in the form of Lewin's Theorem 28 for `s = 1`, `d = 3`. -/
structure IsLewinEquilibrium (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ) : Prop where
  infinite : X.Infinite
  separated : ∃ δ > 0, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y
  continuousOn : ContinuousOn Φ Xᶜ
  locallyIntegrable : LocallyIntegrable Φ
  /-- (79): at a charge, `Φ` stores the potential of everything else. -/
  eq79 : ∀ z ∈ X, Tendsto (fun x => Φ x - 1 / dist x z) (𝓝[≠] z) (𝓝 (Φ z))
  /-- (81): `-ΔΦ = 4π (∑ δ_x - 1)` in the sense of distributions on `ℝ³`. -/
  eq81 : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -∫ x, Φ x * Δ φ x = 4 * π * (∑ᶠ x ∈ X, φ x - ∫ x, φ x)
  /-- (82) for every bounded measurable `D`. -/
  eq82 : ∀ D : Set E3, Bornology.IsBounded D → MeasurableSet D → Ineq82 X Φ μ D

/-- The definition used in the main theorem is Lewin's. -/
theorem isLewinEquilibrium_iff {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} :
    IsLewinEquilibrium X Φ μ ↔ IsEquilibrium X Φ μ :=
  ⟨fun h => ⟨h.infinite, h.separated, h.continuousOn, h.eq79, h.locallyIntegrable, h.eq81,
    stable_iff_ineq82.2 h.eq82⟩, fun h => ⟨h.infinite, h.separated, h.continuousOn,
    h.locallyIntegrable, h.finitePart, h.poisson, stable_iff_ineq82.1 h.stable⟩⟩

/-- Shifting `Φ` and `μ` by the same constant, for Lewin's form of the definition. -/
theorem isLewinEquilibrium_add_const {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} (c : ℝ) :
    IsLewinEquilibrium X (fun x => Φ x + c) (μ + c) ↔ IsLewinEquilibrium X Φ μ := by
  rw [isLewinEquilibrium_iff, isLewinEquilibrium_iff, isEquilibrium_add_const]

/-! ## Bounded field and no large holes -/

lemma _root_.Jellium.HasBoundedField.add_const {X : Set E3} {Φ : E3 → ℝ}
    (hΦ : LocallyIntegrable Φ) (h : HasBoundedField X Φ) (c : ℝ) :
    HasBoundedField X fun x => Φ x + c := by
  obtain ⟨⟨C, hC⟩, h2⟩ := h
  refine ⟨⟨C + volume.real (ball (0 : E3) 1) * |c|, fun p => ?_⟩, fun s hs => ?_⟩
  · have hi : IntegrableOn (fun x => |Φ x|) (ball p 1) :=
      ((hΦ.integrableOn_isCompact (isCompact_closedBall p 1)).mono_set
        ball_subset_closedBall).abs
    have hc : IntegrableOn (fun _ : E3 => |c|) (ball p 1) :=
      integrableOn_const measure_ball_lt_top.ne
    have hi' : IntegrableOn (fun x => |Φ x + c|) (ball p 1) :=
      (((hΦ.integrableOn_isCompact (isCompact_closedBall p 1)).mono_set
        ball_subset_closedBall).add (integrableOn_const measure_ball_lt_top.ne)).abs
    calc ∫ x in ball p 1, |Φ x + c| ≤ ∫ x in ball p 1, (|Φ x| + |c|) :=
          integral_mono hi' (hi.add hc) fun x => abs_add_le _ _
      _ = (∫ x in ball p 1, |Φ x|) + volume.real (ball (0 : E3) 1) * |c| := by
          rw [integral_add hi hc, setIntegral_const, smul_eq_mul, lp_vol_ball p one_pos, one_pow,
            one_mul]
      _ ≤ _ := by linarith [hC p]
  · obtain ⟨C', hC'⟩ := h2 s hs
    exact ⟨C' + c, fun x hx => by linarith [hC' x hx]⟩

/-- For an equilibrium configuration the field is bounded if and only if there are no large holes.
"Bounded" means: bounded in `L¹` on unit balls, uniformly in the centre, and bounded above at every
fixed distance from the charges. A potential that grows at infinity is excluded on both sides. -/
theorem hasBoundedField_iff_noLargeHoles {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ}
    (h : IsEquilibrium X Φ μ) : HasBoundedField X Φ ↔ NoLargeHoles X := by
  constructor
  · intro hB
    exact noLargeHoles_of_boundedField h.poisson
      ⟨⟨μ, fun x hx => (isEquilibrium_iff.1 h).2.le_of_notMem hx⟩, hB.2 1 one_pos⟩
  · intro hR
    have h0 := isEquilibrium_iff_zero.1 h
    simpa using (h0.hasBoundedField hR).add_const h0.locallyIntegrable μ

/-- For no potential does a finite set, in particular the empty set, satisfy the conditions of an
equilibrium configuration (other than being infinite) together with a bounded field. -/
theorem not_hasBoundedField_of_finite {X : Set E3} (hX : X.Finite) {Φ : E3 → ℝ} {μ : ℝ}
    (h : IsLocalEquilibrium X Φ μ) : ¬ HasBoundedField X Φ :=
  fun hB => (finite_excluded hX Φ μ h).2 (hB.2 1 one_pos)

/-- `X` has density one: the number of points in a ball of radius `r` is its volume, up to an error
of the order of its surface, uniformly in the centre. -/
def DensityOne (X : Set E3) : Prop :=
  ∃ C : ℝ, ∀ (p : E3) (r : ℝ), 1 ≤ r → (X ∩ ball p r).Finite ∧
    |((X ∩ ball p r).ncard : ℝ) - 4 * π / 3 * r ^ 3| ≤ C * r ^ 2

/-- An equilibrium configuration with bounded field, or without large holes, has density one. -/
theorem densityOne_of_noLargeHoles {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} (h : IsEquilibrium X Φ μ)
    (hR : NoLargeHoles X) : DensityOne X :=
  have h0 := isEquilibrium_iff_zero.1 h
  density_one h0 (h0.hasBoundedField hR).1

/-! ## The theorems -/

/-- **Main theorem in Lewin's form.** At every chemical potential `μ` there is an infinite
equilibrium configuration with bounded field, no large holes and density one that is not a
translated, rotated or reflected copy of any Bravais lattice. -/
theorem exists_lewinEquilibrium_not_lattice (μ : ℝ) :
    ∃ (X : Set E3) (Φ : E3 → ℝ), IsLewinEquilibrium X Φ μ ∧ HasBoundedField X Φ ∧
      NoLargeHoles X ∧ DensityOne X ∧ ¬ IsLatticeCopy X := by
  obtain ⟨X, Φ, h1, h2, -, -, h5⟩ := exists_noncrystalline_equilibrium
  have h : IsEquilibrium X (fun x => Φ x + μ) μ := by
    simpa using (isEquilibrium_add_const (X := X) (Φ := Φ) (μ := 0) μ).2 h1
  exact ⟨X, fun x => Φ x + μ, isLewinEquilibrium_iff.2 h, (hasBoundedField_iff_noLargeHoles h).2 h2,
    h2, densityOne_of_noLargeHoles h h2, h5⟩

/-- The same for crystals with at most `N` charges per cell, for every `N`. -/
theorem exists_lewinEquilibrium_not_crystal (N : ℕ) (μ : ℝ) :
    ∃ (X : Set E3) (Φ : E3 → ℝ), IsLewinEquilibrium X Φ μ ∧ HasBoundedField X Φ ∧
      NoLargeHoles X ∧ DensityOne X ∧ ¬ IsCrystal N X := by
  obtain ⟨X, Φ, h1, h2, -, -, h5⟩ := exists_not_isCrystal N
  have h : IsEquilibrium X (fun x => Φ x + μ) μ := by
    simpa using (isEquilibrium_add_const (X := X) (Φ := Φ) (μ := 0) μ).2 h1
  exact ⟨X, fun x => Φ x + μ, isLewinEquilibrium_iff.2 h, (hasBoundedField_iff_noLargeHoles h).2 h2,
    h2, densityOne_of_noLargeHoles h h2, h5⟩

/-- **Part (b) of PC-4303 is false, also with trap potentials excluded:** not every infinite
equilibrium configuration with bounded field and no large holes is a translate of a rotated
body-centred cubic lattice of density one. This holds at every fixed chemical potential. -/
theorem not_every_equilibrium_isBCC (μ : ℝ) :
    ¬ ∀ (X : Set E3) (Φ : E3 → ℝ), IsLewinEquilibrium X Φ μ → HasBoundedField X Φ →
      NoLargeHoles X → IsBCC X := by
  intro h
  obtain ⟨X, Φ, h1, h2, h3, -, h5⟩ := exists_lewinEquilibrium_not_lattice μ
  exact h5 (h X Φ h1 h2 h3).isLatticeCopy

/-- Part (b) of PC-4303 as it is worded there, without the additional clauses. -/
theorem not_partB : ¬ ∀ (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ), IsLewinEquilibrium X Φ μ → IsBCC X :=
  fun h => not_every_equilibrium_isBCC 0 fun X Φ h1 _ _ => h X Φ 0 h1

end Jellium.Lewin
