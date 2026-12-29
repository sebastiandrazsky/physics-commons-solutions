import Jellium.Main
import Jellium.StrongSphere

/-!
# Equilibrium configurations that are not crystals with at most `N` charges per cell
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace Jellium

/-- Minimizers on spheres of radii tending to infinity, seen from a charge whose patch is not close
to a crystal with at most `N` points per cell. -/
lemma exists_bad_crys_sequence (N : ℕ) (hN : 1 ≤ N) (δ R : ℝ) (hδ : 0 < δ) (hR : 0 < R) (n₀ : ℝ)
    (hn₀ : 1 ≤ n₀)
    (hcov : ∀ n ≥ n₀, ∀ X : Finset E4, IsGround n X → ∀ z : E4, ‖z‖ = n → ∃ x ∈ X, dist x z ≤ R) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∃ (n : ℕ → ℝ) (X : ℕ → Finset E4) (a : ℕ → E4)
      (T : ℕ → E3 →ₗᵢ[ℝ] E4), Tendsto n atTop atTop ∧ (∀ k, IsGround (n k) (X k)) ∧
        (∀ k, a k ∈ X k) ∧ (∀ k, IsFrame (a k) (T k)) ∧
        ∀ k, ¬ GoodCrysPatch N δ R r ε (X k) (a k) := by
  obtain ⟨r, ε, hr, hε, hbad⟩ := not_all_goodCrysPatch N hN δ R hδ hR
  have hn : ∀ k : ℕ, n₀ ≤ (k : ℝ) + n₀ := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  choose X hXne hX using fun k : ℕ => exists_isGround ((k : ℝ) + n₀) (hn₀.trans (hn k))
  choose a ha hab using fun k : ℕ => hbad ((k : ℝ) + n₀) (X k) (hn₀.trans (hn k)) (hXne k)
    (hX k).1 (hcov _ (hn k) (X k) (hX k))
  have ha0 : ∀ k, a k ≠ 0 := fun k h => by
    have h1 := (hX k).1 (a k) (ha k)
    rw [h, norm_zero] at h1
    linarith [hn k]
  choose T hT using fun k => exists_isFrame (a k) (ha0 k)
  exact ⟨r, ε, hr, hε, fun k => (k : ℝ) + n₀, X, a, T,
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop, hX, ha, hT, hab⟩

/-- The strong theorem with constants that do not depend on `N`. -/
theorem exists_not_isCrystal_uniform : ∃ δ R C : ℝ, 0 < δ ∧ ∀ N : ℕ,
    ∃ (X : Set E3) (Φ : E3 → ℝ), IsEquilibrium X Φ 0 ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) ∧
      (∀ p : E3, ∃ x ∈ X, dist x p ≤ R) ∧
      (∀ x ∉ X, 0 ≤ Φ x) ∧
      (∀ x, (∀ z ∈ X, 1 ≤ dist x z) → Φ x ≤ C) ∧
      ¬ IsCrystal N X := by
  obtain ⟨δ, R₁, C, hδ, hR₁, -, hlim⟩ := exists_limit
  obtain ⟨_, R₂, _, n₀, -, -, -, hn₀, hest⟩ := ground_estimates
  refine ⟨δ, R₁, C, hδ, fun N => ?_⟩
  obtain ⟨r, ε, hr, hε, n, X, a, T, hn, hX, ha, hT, hbad⟩ :=
    exists_bad_crys_sequence (N + 1) (by omega) δ (max R₁ R₂) hδ (lt_max_of_lt_left hR₁) n₀ hn₀
      fun n hn X hX z hz => by
        obtain ⟨x, hx, hxz⟩ := (hest n hn X hX).2.1 z hz
        exact ⟨x, hx, hxz.trans (le_max_right _ _)⟩
  obtain ⟨Y, Φ, hY, h0, hsep, hcov, hpos, hbd, hclose⟩ := hlim n hn X hX a ha T hT
  refine ⟨Y, Φ, hY, hsep, hcov, hpos, hbd, fun hcrys => ?_⟩
  obtain ⟨L, -, -, hper, horb⟩ := hcrys.mono (Nat.le_succ N)
  obtain ⟨k, hk1, hk2⟩ := (hclose r ε hr hε).exists
  refine hbad k ⟨Y, L, h0, hper, hsep, fun p => ?_, horb, T k, hk1, hk2⟩
  obtain ⟨v, hv, hvp⟩ := hcov p
  exact ⟨v, hv, hvp.trans (le_max_left _ _)⟩

/-- For every `N` there is an infinite equilibrium configuration of classical jellium in `ℝ³`,
relatively dense and with a potential bounded above at distance at least `1` from the charges, that
is not a periodic crystal with at most `N` charges per primitive cell. -/
theorem exists_not_isCrystal : StrongStatement := by
  obtain ⟨δ, R, C, -, h⟩ := exists_not_isCrystal_uniform
  intro N
  obtain ⟨X, Φ, h1, -, h2, h3, h4, h5⟩ := h N
  exact ⟨X, Φ, h1, ⟨R, h2⟩, h3, ⟨C, h4⟩, h5⟩

/-- The strong statement contains the original one. -/
theorem StrongStatement.mainStatement (h : StrongStatement) : MainStatement := by
  obtain ⟨X, Φ, h1, h2, h3, h4, h5⟩ := h 1
  exact ⟨X, Φ, h1, h2, h3, h4, fun hX => h5 hX.isCrystal⟩

end Jellium
