import KerrSource.Main
import KerrSource.Bridge.Reflect

/-! # Perfect-fluid sources of the Kerr metrics of small mass, for every fixed ratio `a/M = j ≠ 0`

`j > 0` is `kerrSource_family`, `j < 0` follows by the reflection `x₁ ↦ -x₁` (`Source.reflect`). -/

namespace KerrPerfectFluid

/-- The clauses of `kerrSource_family` for a given ratio `j` and mass `M`: equation of state `p = ρ - ρ₀` with `ρ₀ > 0`, positive pressure
inside, a velocity that is not purely azimuthal, and the size of the body. -/
def FamilyClauses (j M : ℝ) (s : Source) : Prop :=
  s.IsKerrSource ∧ s.mass = M ∧ s.spin = j * M ∧
    (0 < 3 * M / (4 * Real.pi) * (1 - 16 * M / 5) ∧
      ∀ ρ, s.eos ρ = ρ - 3 * M / (4 * Real.pi) * (1 - 16 * M / 5)) ∧
    (∀ x ∈ s.interior, 0 < s.pressure x) ∧
    (∃ x ∈ s.interior, x 0 * s.velocity x 1 + x 1 * s.velocity x 2 ≠ 0 ∨ s.velocity x 3 ≠ 0) ∧
    (∀ x : Space, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 / 2 → x ∈ s.interior) ∧
    (∀ x ∈ s.body, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 6 / 5)

theorem Reflect.sq_S (x : Space) : Reflect.S x 0 ^ 2 + Reflect.S x 1 ^ 2 + Reflect.S x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [Reflect.S]

theorem FamilyClauses.reflect {j M : ℝ} {s : Source} (h : FamilyClauses (-j) M s) : FamilyClauses j M s.reflect := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨x, h6, h7⟩, h8, h9⟩ := h
  refine ⟨h1.reflect, h2, ?_, h4, fun x hx => h5 (Reflect.S x) hx, ⟨Reflect.S x, ?_, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · show -s.spin = _
    rw [h3]; ring
  · show s.surface (Reflect.S (Reflect.S x)) < 0
    rw [Reflect.S_S]; exact h6
  · have e : s.reflect.velocity (Reflect.S x) = Reflect.rv (s.velocity x) := by
      show Reflect.rv (s.velocity (Reflect.S (Reflect.S x))) = _
      rw [Reflect.S_S]
    rw [e]
    simpa [Reflect.rv, Reflect.lam, Reflect.S] using h7
  · exact h8 (Reflect.S x) (by rw [Reflect.sq_S]; exact hx)
  · have := h9 (Reflect.S x) hx
    rwa [Reflect.sq_S] at this

/-- For every `j ≠ 0` there is `M0 > 0` such that for every mass `0 < M < M0` there is a source with spin parameter `j M` and the extra clauses. -/
theorem kerrSource_every_spin_clauses (j : ℝ) (hj : j ≠ 0) :
    ∃ M0 > 0, ∀ M : ℝ, 0 < M → M < M0 → ∃ s : Source, FamilyClauses j M s := by
  have pos : ∀ j : ℝ, 0 < j → ∃ M0 > 0, ∀ M : ℝ, 0 < M → M < M0 → ∃ s : Source, FamilyClauses j M s := fun j hj => by
    letI : Spin := ⟨j, hj⟩
    exact kerrSource_family
  rcases lt_or_gt_of_ne hj with h | h
  · obtain ⟨M0, h0, h1⟩ := pos (-j) (neg_pos.mpr h)
    refine ⟨M0, h0, fun M a b => ?_⟩
    obtain ⟨s, hs⟩ := h1 M a b
    exact ⟨s.reflect, hs.reflect⟩
  · exact pos j h

/-- For every `j ≠ 0` there is `M0 > 0` such that for every mass `0 < M < M0` there is a perfect-fluid source of the Kerr metric
with mass `M` and spin parameter `a = j M`. -/
theorem kerrSource_every_spin (j : ℝ) (hj : j ≠ 0) :
    ∃ M0 > 0, ∀ M : ℝ, 0 < M → M < M0 → ∃ s : Source, s.IsKerrSource ∧ s.mass = M ∧ s.spin = j * M := by
  obtain ⟨M0, h0, h⟩ := kerrSource_every_spin_clauses j hj
  refine ⟨M0, h0, fun M a b => ?_⟩
  obtain ⟨s, s1, s2, s3, -⟩ := h M a b
  exact ⟨s, s1, s2, s3⟩

end KerrPerfectFluid
