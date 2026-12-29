import Jellium.Bounded
import Jellium.StrongMain

/-!
# The main theorems with the bounds on the potential as part of the statement

`HasBoundedField X Φ` collects the two bounds. The trap potential `(2π/3)|x|²` violates the first
one, whatever `X` is (`not_hasBoundedField_trap`), so it is excluded by the statements below
themselves.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace Jellium

/-- `Φ` is bounded in `L¹` on unit balls, uniformly in the centre, and bounded above at every fixed
distance from the points of `X`. -/
def HasBoundedField (X : Set E3) (Φ : E3 → ℝ) : Prop :=
  (∃ C : ℝ, ∀ p : E3, ∫ x in ball p 1, |Φ x| ≤ C) ∧
    ∀ s : ℝ, 0 < s → ∃ C : ℝ, ∀ x, (∀ z ∈ X, s ≤ dist x z) → Φ x ≤ C

/-- A relatively dense equilibrium configuration at chemical potential `0` has a bounded field. -/
theorem IsEquilibrium.hasBoundedField {X : Set E3} {Φ : E3 → ℝ} (h : IsEquilibrium X Φ 0)
    (hcov : ∃ R : ℝ, ∀ p : E3, ∃ x ∈ X, dist x p ≤ R) : HasBoundedField X Φ := by
  obtain ⟨R, hR⟩ := hcov
  obtain ⟨C, hC⟩ := exists_L1_bound R 1
  refine ⟨⟨C, hC X Φ h hR⟩, fun s hs => ?_⟩
  obtain ⟨C', hC'⟩ := exists_upper_bound R hs
  exact ⟨C', hC' X Φ h hR⟩

/-- The main theorem with the bounds on the potential in the statement. -/
theorem exists_noncrystalline_equilibrium_bounded :
    ∃ (X : Set E3) (Φ : E3 → ℝ), IsEquilibrium X Φ 0 ∧
      (∃ R : ℝ, ∀ p : E3, ∃ x ∈ X, dist x p ≤ R) ∧
      (∀ x ∉ X, 0 ≤ Φ x) ∧
      HasBoundedField X Φ ∧
      ¬ IsLatticeCopy X := by
  obtain ⟨X, Φ, h1, h2, h3, -, h5⟩ := exists_noncrystalline_equilibrium
  exact ⟨X, Φ, h1, h2, h3, h1.hasBoundedField h2, h5⟩

/-- The strong theorem with the bounds on the potential in the statement. The constants do not
depend on `N`. -/
theorem exists_not_isCrystal_bounded : ∃ (δ R C : ℝ) (C' : ℝ → ℝ), 0 < δ ∧ ∀ N : ℕ,
    ∃ (X : Set E3) (Φ : E3 → ℝ), IsEquilibrium X Φ 0 ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) ∧
      (∀ p : E3, ∃ x ∈ X, dist x p ≤ R) ∧
      (∀ x ∉ X, 0 ≤ Φ x) ∧
      (∀ p : E3, ∫ x in ball p 1, |Φ x| ≤ C) ∧
      (∀ s : ℝ, 0 < s → ∀ x, (∀ z ∈ X, s ≤ dist x z) → Φ x ≤ C' s) ∧
      ¬ IsCrystal N X := by
  obtain ⟨δ, R, _, hδ, h⟩ := exists_not_isCrystal_uniform
  obtain ⟨C, hC⟩ := exists_L1_bound R 1
  have h' : ∀ s : ℝ, ∃ C' : ℝ, 0 < s → ∀ (X : Set E3) (Φ : E3 → ℝ), IsEquilibrium X Φ 0 →
      (∀ p : E3, ∃ x ∈ X, dist x p ≤ R) → ∀ x, (∀ z ∈ X, s ≤ dist x z) → Φ x ≤ C' := fun s => by
    by_cases hs : 0 < s
    · obtain ⟨C', hC'⟩ := exists_upper_bound R hs
      exact ⟨C', fun _ => hC'⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose C' hC' using h'
  refine ⟨δ, R, C, C', hδ, fun N => ?_⟩
  obtain ⟨X, Φ, h1, h2, h3, h4, -, h6⟩ := h N
  exact ⟨X, Φ, h1, h2, h3, h4, hC X Φ h1 h3, fun s hs => hC' s hs X Φ h1 h3, h6⟩

/-- The quadratic trap potential does not have a bounded field: it violates the `L¹` bound,
whatever `X` is. -/
theorem not_L1_bound_trap :
    ¬ ∃ C : ℝ, ∀ p : E3, ∫ x in ball p 1, |2 * π / 3 * ‖x‖ ^ 2| ≤ C := by
  rintro ⟨C, hC⟩
  set V : ℝ := volume.real (ball (0 : E3) 1) with hV
  have hV0 : 0 < V := lp_vol_pos
  obtain ⟨p, hp⟩ := NormedSpace.exists_lt_norm ℝ E3 (1 + 1 + |C| / V)
  have hCV : 0 ≤ |C| / V := by positivity
  have h1 : ∫ x in ball p 1, (|C| / V + 1) ≤ ∫ x in ball p 1, |2 * π / 3 * ‖x‖ ^ 2| := by
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) ?_ measurableSet_ball
      fun x hx => ?_
    · have hc : Continuous fun x : E3 => |2 * π / 3 * ‖x‖ ^ 2| := by fun_prop
      exact (hc.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall p 1)).mono_set
        ball_subset_closedBall
    · rw [mem_ball, dist_comm, dist_eq_norm] at hx
      have h2 := norm_le_norm_add_norm_sub' p x
      have h3 : 1 + |C| / V ≤ ‖x‖ := by linarith
      have h4 : 1 ≤ 2 * π / 3 := by linarith [Real.pi_gt_three]
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * π / 3 * ‖x‖ ^ 2)]
      calc |C| / V + 1 ≤ 1 * (1 + |C| / V) ^ 2 := by nlinarith
        _ ≤ 2 * π / 3 * ‖x‖ ^ 2 := by gcongr
  rw [setIntegral_const, smul_eq_mul, lp_vol_ball p one_pos, one_pow, one_mul, ← hV] at h1
  have h2 : V * (|C| / V + 1) = |C| + V := by field_simp
  rw [h2] at h1
  linarith [hC p, le_abs_self C]

theorem not_hasBoundedField_trap (X : Set E3) :
    ¬ HasBoundedField X fun x => 2 * π / 3 * ‖x‖ ^ 2 := fun h => not_L1_bound_trap h.1

end Jellium
