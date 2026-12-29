import Jellium.Defs
import Jellium.StrongDefs

/-!
# The final statement

Classical jellium in `ℝ³`: unit point charges with pair energy `1/r`, in a uniform neutralizing
background of density one.

Two definitions come from the imported files.

* `IsEquilibrium X Φ μ` (`Defs.lean`): `X` is an infinite set of charges with a positive minimal
  distance, `Φ` is its electrostatic potential, `-ΔΦ = 4π (∑ δ_x - 1)`, and for every bounded region
  `D` the charges in `D` have the lowest energy among all finite sets of points in `D`, with any
  number of points, in the field of everything outside `D`. The energy is counted with chemical
  potential `μ`. At a charge, `Φ` stores the potential of everything except that charge.
* `IsCrystal N X` (`StrongDefs.lean`): `X` is periodic with respect to some three-dimensional
  lattice of translations and has at most `N` charges per cell of this lattice.

The chemical potential is `0` in the statement. This is a choice of the zero of `Φ` and not a
restriction: `(X, Φ, μ)` is in equilibrium if and only if `(X, Φ + c, μ + c)` is
(`Lewin.isEquilibrium_add_const`). The energies in `IsEquilibrium` leave out the terms of the
background, which cancel in the published inequality (`Lewin.isLewinEquilibrium_iff`).

The inequalities and the Poisson equation alone also have solutions in which the charges do not
neutralize the background, for example no charges at all and `Φ x = (2π/3)|x|²`, a potential that
grows at infinity. `IsEquilibrium` excludes finite sets by definition. Conditions 2, 4 and 5 below
exclude in addition every configuration that has arbitrarily large holes, whose potential grows at
infinity, or whose density is not that of the background. Condition 4 leaves no freedom in `Φ`
except a constant (`final_potential_unique` in `Uniqueness.lean`).

Conditions 3, 4 and 5 follow from `IsEquilibrium` and condition 2, and condition 7 follows from
condition 6. They are stated to make the meaning explicit.

The configuration may depend on `N`. The statement does not give one configuration for all `N`, and
for a given `N` the configuration may be periodic with more than `N` charges per cell.
-/

open MeasureTheory Set Metric
open scoped Real

namespace Jellium

/-- The body-centred cubic lattice with one charge per unit volume. The points are the corners `a m`
and the centres `a (m + (1/2, 1/2, 1/2))` of cubes with side `a`, where `m` runs through all integer
vectors. Each cube has two charges, so `a³ = 2`. -/
def bccLattice : Set E3 :=
  {x | ∃ m : Fin 3 → ℤ,
    (∀ i, x i = 2 ^ (1 / 3 : ℝ) * (m i : ℝ)) ∨
    (∀ i, x i = 2 ^ (1 / 3 : ℝ) * ((m i : ℝ) + 1 / 2))}

/-- `X` is a rotated (or reflected) and translated copy of the body-centred cubic lattice:
`X = {A x + t}` with a linear isometry `A` and a vector `t`. -/
def IsBCCLattice (X : Set E3) : Prop :=
  ∃ (A : E3 ≃ₗᵢ[ℝ] E3) (t : E3), X = {y | ∃ x ∈ bccLattice, y = A x + t}

/-- **The final statement.** For every `N` there is an infinite equilibrium configuration of jellium
with properties 1 to 7. The constants `δ`, `R`, `C`, `K` are the same for all `N`. -/
def FinalStatement : Prop :=
  ∃ δ R C K : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ (X : Set E3) (Φ : E3 → ℝ),
    -- `X` with potential `Φ` is in equilibrium at chemical potential `0`.
    IsEquilibrium X Φ 0 ∧
    -- 1. Two different charges are at least `δ` apart.
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) ∧
    -- 2. There are no large holes: every point of space has a charge within distance `R`.
    (∀ p : E3, ∃ x ∈ X, dist x p ≤ R) ∧
    -- 3. Away from the charges the potential is nonnegative.
    (∀ x ∉ X, 0 ≤ Φ x) ∧
    -- 4. The potential is bounded on average: the integral of `|Φ|` over any unit ball is at
    --    most `C`. (`IsEquilibrium` contains that `Φ` is integrable on bounded sets.)
    (∀ p : E3, (∫ x in ball p 1, |Φ x|) ≤ C) ∧
    -- 5. The density is one: a ball of radius `r ≥ 1` contains finitely many charges, and their
    --    number is the volume of the ball up to an error of at most `K r²`.
    (∀ (p : E3) (r : ℝ), 1 ≤ r → (X ∩ ball p r).Finite ∧
      |((X ∩ ball p r).ncard : ℝ) - 4 * π / 3 * r ^ 3| ≤ K * r ^ 2) ∧
    -- 6. `X` is not a crystal with at most `N` charges per cell.
    ¬ IsCrystal N X ∧
    -- 7. In particular (this follows from 6), if `N ≥ 1`, then `X` is not a body-centred cubic
    --    lattice.
    (1 ≤ N → ¬ IsBCCLattice X)

end Jellium
