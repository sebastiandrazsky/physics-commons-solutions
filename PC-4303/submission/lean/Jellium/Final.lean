import Jellium.FinalDefs
import Jellium.BoundedMain
import Jellium.Density
import Jellium.LewinBCC

/-!
# Proof of the final statement

* `final_theorem : FinalStatement`.
* `not_every_equilibrium_isBCCLattice`: some equilibrium configuration with properties 2 to 5 of
  `FinalStatement` is not a body-centred cubic lattice. Whether that lattice is itself an
  equilibrium configuration is not addressed.
* `trap_violates_field_bound`, `empty_violates_density`: the quadratic trap violates property 4, for
  every set `X`, and the empty set violates property 5.
* `FinalStatement.strongStatement`, `FinalStatement.mainStatement`: the final statement contains the
  earlier ones.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium
namespace Density

/-- `count_bounds` with a constant that depends only on the bound `C` for the potential, and not on
the configuration. The proof is the one of `count_bounds`. -/
theorem count_bounds_uniform (C : ℝ) : ∃ C' : ℝ, ∀ (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ),
    IsEquilibrium X Φ μ → (∀ p, ∫ x in ball p 1, |Φ x| ≤ C) → ∀ (p : E3) (r : ℝ), 1 ≤ r →
      ((X ∩ closedBall p r).ncard : ℝ) ≤ 4 * π / 3 * r ^ 3 + C' * r ^ 2 ∧
      4 * π / 3 * r ^ 3 - C' * r ^ 2 ≤ ((X ∩ ball p r).ncard : ℝ) := by
  obtain ⟨K, hK, hcut⟩ := exists_cutoff
  have hπ := Real.pi_pos
  refine ⟨27 * K * C + 28 * π / 3, fun X Φ μ h hC => ?_⟩
  have hC0 : 0 ≤ C := (integral_nonneg fun x => abs_nonneg _).trans (hC 0)
  set M := 27 * K * C with hM
  have hM0 : 0 ≤ M := by positivity
  have hfin := finite_inter h.separated
  -- the two one-sided estimates with the cut-off of radius `s`
  have key : ∀ (p : E3) (s : ℝ), 1 ≤ s →
      ((X ∩ closedBall p s).ncard : ℝ) ≤ 4 * π / 3 * (s + 1) ^ 3 + M * s ^ 2 ∧
      4 * π / 3 * s ^ 3 - M * s ^ 2 ≤ ((X ∩ ball p (s + 1)).ncard : ℝ) := by
    intro p s hs
    obtain ⟨χ, hχ, hn, hle, h1, h0, hL⟩ := hcut p s (by linarith)
    have hb := abs_le.1 (test_bound h hC hK hs hχ h1 h0 hL)
    have hc : HasCompactSupport χ := by
      refine HasCompactSupport.intro (isCompact_closedBall p (s + 1)) fun x hx => h0 x ?_
      rw [mem_closedBall, not_le] at hx
      exact hx.le
    have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hc
    have hf2 : (X ∩ ball p (s + 1)).Finite :=
      (hfin p (s + 1)).subset (inter_subset_inter_right _ ball_subset_closedBall)
    have hsum : ∑ᶠ x ∈ X, χ x = ∑ x ∈ hf2.toFinset, χ x := by
      refine finsum_mem_eq_sum_of_inter_support_eq χ ?_
      ext x
      simp only [mem_inter_iff, Function.mem_support, Finite.coe_toFinset, mem_ball]
      refine ⟨fun hx => ⟨⟨hx.1, ?_⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
      by_contra h'
      exact hx.2 (h0 x (not_lt.1 h'))
    have iu : ∫ x, χ x ≤ 4 * π / 3 * (s + 1) ^ 3 := by
      rw [← vol_ball p (by linarith), ← integral_indicator_one measurableSet_ball]
      refine integral_mono hχi
        ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne))
        fun x => ?_
      by_cases hx : x ∈ ball p (s + 1)
      · rw [indicator_of_mem hx]
        exact hle x
      · rw [indicator_of_notMem hx, h0 x (not_lt.1 hx)]
    have il : 4 * π / 3 * s ^ 3 ≤ ∫ x, χ x := by
      rw [← vol_ball p (by linarith), ← integral_indicator_one measurableSet_ball]
      refine integral_mono ((integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne)) hχi fun x => ?_
      by_cases hx : x ∈ ball p s
      · rw [indicator_of_mem hx, h1 x (mem_ball.1 hx).le]
        rfl
      · rw [indicator_of_notMem hx]
        exact hn x
    have su : ∑ᶠ x ∈ X, χ x ≤ ((X ∩ ball p (s + 1)).ncard : ℝ) := by
      rw [hsum, ncard_eq_toFinset_card _ hf2]
      simpa using Finset.sum_le_card_nsmul hf2.toFinset χ 1 fun x _ => hle x
    have sl : ((X ∩ closedBall p s).ncard : ℝ) ≤ ∑ᶠ x ∈ X, χ x := by
      rw [hsum, ncard_eq_toFinset_card _ (hfin p s)]
      have hsub : (hfin p s).toFinset ⊆ hf2.toFinset := by
        intro x hx
        rw [Finite.mem_toFinset] at hx ⊢
        exact ⟨hx.1, closedBall_subset_ball (by linarith) hx.2⟩
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hn x)
      rw [Finset.sum_congr rfl fun x hx => h1 x (mem_closedBall.1
        ((Finite.mem_toFinset _).1 hx).2)]
      simp
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  refine fun p r hr => ⟨?_, ?_⟩
  · refine (key p r hr).1.trans ?_
    have h2 : (r + 1) ^ 3 ≤ r ^ 3 + 7 * r ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * π / 3 by positivity)
    linarith
  · rcases lt_or_ge r 2 with h2 | h2
    · refine le_trans ?_ (Nat.cast_nonneg _)
      have h3 : r ^ 3 ≤ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * π / 3 by positivity)
      have h5 : 0 ≤ M * r ^ 2 := by positivity
      have h6 : 0 ≤ π * r ^ 2 := by positivity
      linarith
    · have h3 := (key p (r - 1) (by linarith)).2
      rw [sub_add_cancel] at h3
      refine le_trans ?_ h3
      have h4 : r ^ 3 - 7 * r ^ 2 ≤ (r - 1) ^ 3 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * π / 3 by positivity)
      have h6 : M * (r - 1) ^ 2 ≤ M * r ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hM0
      linarith

end Density

/-- Density one, with a constant that depends only on the bound `C` for the potential. -/
theorem density_one_uniform (C : ℝ) : ∃ K : ℝ, ∀ (X : Set E3) (Φ : E3 → ℝ),
    IsEquilibrium X Φ 0 → (∀ p, ∫ x in ball p 1, |Φ x| ≤ C) → ∀ (p : E3) (r : ℝ), 1 ≤ r →
      (X ∩ ball p r).Finite ∧
        |((X ∩ ball p r).ncard : ℝ) - 4 * π / 3 * r ^ 3| ≤ K * r ^ 2 := by
  obtain ⟨K, hK⟩ := Density.count_bounds_uniform C
  refine ⟨K, fun X Φ h hC p r hr => ?_⟩
  have hfin := Density.finite_inter h.separated p r
  have hsub : X ∩ ball p r ⊆ X ∩ closedBall p r :=
    inter_subset_inter_right _ ball_subset_closedBall
  obtain ⟨h1, h2⟩ := hK X Φ 0 h hC p r hr
  have h3 : ((X ∩ ball p r).ncard : ℝ) ≤ (X ∩ closedBall p r).ncard := by
    exact_mod_cast ncard_le_ncard hsub hfin
  exact ⟨hfin.subset hsub, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ## Body-centred cubic lattices -/

/-- `IsBCCLattice` says that `X` is the image of `bccLattice` under an isometry of `ℝ³`. -/
theorem isBCCLattice_iff {X : Set E3} :
    IsBCCLattice X ↔ ∃ f : E3 ≃ᵢ E3, X = f '' bccLattice := by
  constructor
  · rintro ⟨A, t, rfl⟩
    refine ⟨A.toIsometryEquiv.trans (IsometryEquiv.addRight t), ?_⟩
    ext y
    exact exists_congr fun x => and_congr_right fun _ => eq_comm
  · intro h
    obtain ⟨A, t, -, rfl⟩ := Lewin.isBCC_iff.2 h
    refine ⟨A, t, ?_⟩
    ext y
    exact exists_congr fun x => and_congr_right fun _ => eq_comm

/-- The definition agrees with `Lewin.IsBCC`, where only proper rotations are allowed. -/
theorem isBCCLattice_iff_isBCC {X : Set E3} : IsBCCLattice X ↔ Lewin.IsBCC X :=
  isBCCLattice_iff.trans Lewin.isBCC_iff.symm

/-- A body-centred cubic lattice is a crystal with one charge per cell. -/
theorem IsBCCLattice.isCrystal {X : Set E3} (h : IsBCCLattice X) : IsCrystal 1 X :=
  (isBCCLattice_iff_isBCC.1 h).isCrystal

/-! ## The theorem -/

/-- **Final theorem.** For every `N` there is an infinite equilibrium configuration of classical
jellium in `ℝ³`, without large holes, with density one and with a potential that is bounded on
average over unit balls, that is not a crystal with at most `N` charges per cell. -/
theorem final_theorem : FinalStatement := by
  obtain ⟨δ, R, _, hδ, h⟩ := exists_not_isCrystal_uniform
  obtain ⟨C, hC⟩ := exists_L1_bound R 1
  obtain ⟨K, hK⟩ := density_one_uniform C
  refine ⟨δ, R, C, K, hδ, fun N => ?_⟩
  obtain ⟨X, Φ, h1, h2, h3, h4, -, h6⟩ := h N
  have h5 := hC X Φ h1 h3
  exact ⟨X, Φ, h1, h2, h3, h4, h5, hK X Φ h1 h5, h6, fun hN hX => h6 (hX.isCrystal.mono hN)⟩

/-! ## Consequences -/

/-- Not every equilibrium configuration without large holes, with density one and with a potential
that is nonnegative off the charges and bounded on average over unit balls is a rotated and translated body-centred cubic lattice. -/
theorem not_every_equilibrium_isBCCLattice :
    ¬ ∀ (X : Set E3) (Φ : E3 → ℝ), IsEquilibrium X Φ 0 →
      (∃ R : ℝ, ∀ p : E3, ∃ x ∈ X, dist x p ≤ R) →
      (∀ x ∉ X, 0 ≤ Φ x) →
      (∃ C : ℝ, ∀ p : E3, (∫ x in ball p 1, |Φ x|) ≤ C) →
      (∃ K : ℝ, ∀ (p : E3) (r : ℝ), 1 ≤ r → (X ∩ ball p r).Finite ∧
        |((X ∩ ball p r).ncard : ℝ) - 4 * π / 3 * r ^ 3| ≤ K * r ^ 2) →
      IsBCCLattice X := by
  intro h
  obtain ⟨_, R, C, K, -, hN⟩ := final_theorem
  obtain ⟨X, Φ, h1, -, h2, h3, h4, h5, -, h7⟩ := hN 1
  exact h7 le_rfl (h X Φ h1 ⟨R, h2⟩ h3 ⟨C, h4⟩ ⟨K, h5⟩)

/-- The final statement contains `StrongStatement`. -/
theorem FinalStatement.strongStatement (h : FinalStatement) : StrongStatement := by
  obtain ⟨_, R, C, K, -, hN⟩ := h
  intro N
  obtain ⟨X, Φ, h1, -, h2, h3, -, -, h6, -⟩ := hN N
  exact ⟨X, Φ, h1, ⟨R, h2⟩, h3, (h1.hasBoundedField ⟨R, h2⟩).2 1 one_pos, h6⟩

/-- The final statement contains `MainStatement`. -/
theorem FinalStatement.mainStatement (h : FinalStatement) : MainStatement :=
  h.strongStatement.mainStatement

/-! ## The trap solution is excluded -/

/-- The quadratic trap potential violates property 4 of `FinalStatement`. The set of charges plays
no role in that property. -/
theorem trap_violates_field_bound :
    ¬ ∃ C : ℝ, ∀ p : E3, (∫ x in ball p 1, |2 * π / 3 * ‖x‖ ^ 2|) ≤ C :=
  not_L1_bound_trap

/-- The empty set violates property 5 of `FinalStatement`. -/
theorem empty_violates_density :
    ¬ ∃ K : ℝ, ∀ (p : E3) (r : ℝ), 1 ≤ r → ((∅ : Set E3) ∩ ball p r).Finite ∧
      |(((∅ : Set E3) ∩ ball p r).ncard : ℝ) - 4 * π / 3 * r ^ 3| ≤ K * r ^ 2 := by
  rintro ⟨K, hK⟩
  have h1 : (1 : ℝ) ≤ |K| + 1 := by linarith [abs_nonneg K]
  have h2 := (hK 0 (|K| + 1) h1).2
  have hπ : (1 : ℝ) ≤ 4 * π / 3 := by linarith [Real.pi_gt_three]
  rw [empty_inter, ncard_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (by positivity)] at h2
  have h3 : 0 < (|K| + 1) ^ 2 := by positivity
  have h4 : 1 * (|K| + 1) ^ 3 ≤ 4 * π / 3 * (|K| + 1) ^ 3 := by gcongr
  nlinarith [le_abs_self K]

end Jellium
