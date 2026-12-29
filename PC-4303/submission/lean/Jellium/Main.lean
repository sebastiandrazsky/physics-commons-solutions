import Jellium.Limit
import Jellium.Patch

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-- A lattice copy that contains the origin is itself a lattice (Mazur-Ulam). -/
lemma IsLatticeCopy.exists_submodule {Y : Set E3} (h : IsLatticeCopy Y) (h0 : (0 : E3) ∈ Y) :
    ∃ L : Submodule ℤ E3, (L : Set E3) = Y := by
  obtain ⟨L, -, -, f, rfl⟩ := h
  obtain ⟨l, hl, hfl⟩ := h0
  have hg0 : ((IsometryEquiv.addRight l).trans f) 0 = 0 := by simpa using hfl
  let g : E3 ≃ₗᵢ[ℝ] E3 :=
    ((IsometryEquiv.addRight l).trans f).toRealLinearIsometryEquivOfMapZero hg0
  have hg : ∀ x, g x = f (x + l) := fun x => rfl
  refine ⟨L.map (g.toLinearEquiv.toLinearMap.restrictScalars ℤ), ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x + l, L.add_mem hx hl, (hg x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x - l, L.sub_mem hx hl, ?_⟩
    change g (x - l) = f x
    rw [hg, sub_add_cancel]

/-- Minimizers on spheres of radii tending to infinity, seen from a charge with a bad patch. -/
lemma exists_bad_sequence (δ R : ℝ) (hδ : 0 < δ) (hR : 0 < R) (n₀ : ℝ) (hn₀ : 1 ≤ n₀)
    (hcov : ∀ n ≥ n₀, ∀ X : Finset E4, IsGround n X → ∀ z : E4, ‖z‖ = n → ∃ x ∈ X, dist x z ≤ R) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∃ (n : ℕ → ℝ) (X : ℕ → Finset E4) (a : ℕ → E4)
      (T : ℕ → E3 →ₗᵢ[ℝ] E4), Tendsto n atTop atTop ∧ (∀ k, IsGround (n k) (X k)) ∧
        (∀ k, a k ∈ X k) ∧ (∀ k, IsFrame (a k) (T k)) ∧ ∀ k, ¬ GoodPatch δ R r ε (X k) (a k) := by
  obtain ⟨r, ε, hr, hε, hbad⟩ := not_all_goodPatch δ R hδ hR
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

/-- There is an infinite equilibrium configuration of classical jellium in `ℝ³`, relatively dense
and with a potential bounded above at distance at least `1` from the charges, that is not a copy
of any Bravais lattice. -/
theorem exists_noncrystalline_equilibrium : MainStatement := by
  obtain ⟨δ, R₁, C, hδ, hR₁, -, hlim⟩ := exists_limit
  obtain ⟨_, R₂, _, n₀, -, -, -, hn₀, hest⟩ := ground_estimates
  obtain ⟨r, ε, hr, hε, n, X, a, T, hn, hX, ha, hT, hbad⟩ :=
    exists_bad_sequence δ (max R₁ R₂) hδ (lt_max_of_lt_left hR₁) n₀ hn₀ fun n hn X hX z hz => by
      obtain ⟨x, hx, hxz⟩ := (hest n hn X hX).2.1 z hz
      exact ⟨x, hx, hxz.trans (le_max_right _ _)⟩
  obtain ⟨Y, Φ, hY, h0, hsep, hcov, hpos, hbd, hclose⟩ := hlim n hn X hX a ha T hT
  refine ⟨Y, Φ, hY, ⟨R₁, hcov⟩, hpos, ⟨C, hbd⟩, fun hcopy => ?_⟩
  obtain ⟨L, rfl⟩ := hcopy.exists_submodule h0
  obtain ⟨k, hk1, hk2⟩ := (hclose r ε hr hε).exists
  refine hbad k ⟨L, fun v hv hv0 => ?_, fun p => ?_, T k, hk1, hk2⟩
  · simpa using hsep v hv 0 h0 hv0
  · obtain ⟨v, hv, hvp⟩ := hcov p
    exact ⟨v, hv, hvp.trans (le_max_left _ _)⟩

end Jellium
