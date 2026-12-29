import Mathlib

/-!
# Infinite equilibrium configurations of classical jellium

Unit point charges in `ℝ³` with pair energy `1/|x-y|`, in a uniform background of density one.

Convention: for a charge `z ∈ X`, the number `Φ z` stores the finite part
`lim_{x → z} (Φ x - 1/|x-z|)`, i.e. the potential at `z` of everything except the charge at `z`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Four-dimensional Euclidean space (home of the auxiliary 3-spheres). -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Energy of finitely many unit charges at the points of `Y`, in the external potential `V`,
minus the chemical potential `μ` times their number. -/
noncomputable def energy (V : E3 → ℝ) (μ : ℝ) (Y : Finset E3) : ℝ :=
  (∑ p ∈ Y.offDiag, 1 / dist p.1 p.2) / 2 + ∑ y ∈ Y, V y - μ * Y.card

/-- The potential at `y` created by the background and by the charges of `X` outside `D`
(total potential minus the charges in `D`). -/
noncomputable def outerPotential (X : Set E3) (Φ : E3 → ℝ) (D : Set E3) (y : E3) : ℝ :=
  Φ y - ∑ᶠ z ∈ (X ∩ D) \ {y}, 1 / dist y z

/-- `X` is an infinite equilibrium configuration of jellium with potential `Φ` at chemical
potential `μ` (Lewin, *Coulomb and Riesz gases*, Theorem 28; Physics Commons PC-4303). -/
structure IsEquilibrium (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ) : Prop where
  infinite : X.Infinite
  separated : ∃ δ > 0, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y
  continuousOn : ContinuousOn Φ Xᶜ
  finitePart : ∀ z ∈ X, Tendsto (fun x => Φ x - 1 / dist x z) (𝓝[≠] z) (𝓝 (Φ z))
  locallyIntegrable : LocallyIntegrable Φ
  /-- `-ΔΦ = 4π (∑ δ_x - 1)` in the sense of distributions. -/
  poisson : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -∫ x, Φ x * Δ φ x = 4 * π * (∑ᶠ x ∈ X, φ x - ∫ x, φ x)
  /-- For every bounded `D`, no other finite set of points in `D` has lower energy in the field
  of everything outside `D`. -/
  stable : ∀ D : Set E3, Bornology.IsBounded D → ∀ P Y : Finset E3,
    (P : Set E3) = X ∩ D → (Y : Set E3) ⊆ D →
    energy (outerPotential X Φ D) μ P ≤ energy (outerPotential X Φ D) μ Y

/-- `X` is a translated and rotated (or reflected) copy of a Bravais lattice. -/
def IsLatticeCopy (X : Set E3) : Prop :=
  ∃ L : Submodule ℤ E3, DiscreteTopology L ∧ Submodule.span ℝ (L : Set E3) = ⊤ ∧
    ∃ f : E3 ≃ᵢ E3, X = f '' (L : Set E3)

/-- The statement to be proved. -/
def MainStatement : Prop :=
  ∃ (X : Set E3) (Φ : E3 → ℝ), IsEquilibrium X Φ 0 ∧
    (∃ R : ℝ, ∀ p : E3, ∃ x ∈ X, dist x p ≤ R) ∧
    (∀ x ∉ X, 0 ≤ Φ x) ∧
    (∃ C : ℝ, ∀ x, (∀ z ∈ X, 1 ≤ dist x z) → Φ x ≤ C) ∧
    ¬ IsLatticeCopy X

/-! ## The finite problem on a 3-sphere of radius `n` in `ℝ⁴` -/

/-- Chemical potential on the sphere of radius `n`. -/
noncomputable def muS (n : ℝ) : ℝ := 16 * π * n ^ 2 / 3

/-- Energy of a finite set of charges on the sphere (chordal distance). -/
noncomputable def sphereEnergy (n : ℝ) (X : Finset E4) : ℝ :=
  (∑ p ∈ X.offDiag, 1 / dist p.1 p.2) / 2 - muS n * X.card

/-- `X` minimizes the energy among all finite subsets of the sphere of radius `n`. -/
def IsGround (n : ℝ) (X : Finset E4) : Prop :=
  (∀ x ∈ X, ‖x‖ = n) ∧
    ∀ Y : Finset E4, (∀ y ∈ Y, ‖y‖ = n) → sphereEnergy n X ≤ sphereEnergy n Y

/-- Potential on the sphere, with the finite-part convention at the charges. -/
noncomputable def potS (n : ℝ) (X : Finset E4) (x : E4) : ℝ :=
  ∑ y ∈ X.erase x, 1 / dist x y - muS n

/-- Conformal factor of the stereographic chart. -/
noncomputable def mfac (n : ℝ) (ξ : E3) : ℝ := √(1 + ‖ξ‖ ^ 2 / (4 * n ^ 2))

/-- Inverse stereographic projection onto the sphere of radius `n`, centred at `a`;
`T` identifies `ℝ³` with the tangent space at `a`. -/
noncomputable def chart (n : ℝ) (a : E4) (T : E3 →ₗᵢ[ℝ] E4) (ξ : E3) : E4 :=
  ((4 * n ^ 2 - ‖ξ‖ ^ 2) / (4 * n ^ 2 + ‖ξ‖ ^ 2)) • a + (4 * n ^ 2 / (4 * n ^ 2 + ‖ξ‖ ^ 2)) • T ξ

/-- The potential in the chart, divided by the conformal factor:
`(potS (chart ξ) + μ) / m(ξ) - μ`. -/
noncomputable def chartPot (n : ℝ) (a : E4) (T : E3 →ₗᵢ[ℝ] E4) (X : Finset E4) (ξ : E3) : ℝ :=
  (potS n X (chart n a T ξ) + muS n) / mfac n ξ - muS n

open Classical in
/-- Positions in the chart of the charges of `X` (the antipode of `a` is not covered). -/
noncomputable def pull (n : ℝ) (a : E4) (T : E3 →ₗᵢ[ℝ] E4) (X : Finset E4) : Finset E3 :=
  if h : (chart n a T ⁻¹' (X : Set E4)).Finite then h.toFinset else ∅

/-- `T` maps `ℝ³` onto the tangent space at `a`. -/
def IsFrame (a : E4) (T : E3 →ₗᵢ[ℝ] E4) : Prop := ∀ v, inner ℝ a (T v) = (0 : ℝ)

/-- The patch of radius `r` of `X` around `a` is `ε`-close to a lattice whose nonzero vectors
have length at least `δ` and whose covering radius is at most `R`. -/
def GoodPatch (δ R r ε : ℝ) (X : Finset E4) (a : E4) : Prop :=
  ∃ L : Submodule ℤ E3, (∀ v ∈ L, v ≠ 0 → δ ≤ ‖v‖) ∧ (∀ p : E3, ∃ v ∈ L, dist v p ≤ R) ∧
    ∃ A : E3 →ₗᵢ[ℝ] E4,
      (∀ v ∈ L, ‖v‖ ≤ r → ∃ x ∈ X, ‖x - a - A v‖ < ε) ∧
      (∀ x ∈ X, ‖x - a‖ ≤ r → ∃ v ∈ L, ‖x - a - A v‖ < ε)

end Jellium
