import Jellium.LewinIneq
import Jellium.Sanity

/-!
# Shifts of the potential, and solutions held by a trap

The shift of `Φ` and `μ` by the same constant and the trap solution are proved in `Sanity.lean`
(`Sanity.isEquilibrium_shift_both`, `Sanity.empty_satisfies_other_clauses`). Here they are put in
the form that is compared with the literature.

* `isEquilibrium_add_const`, `isEquilibrium_iff_zero`: `(Φ, μ)` and `(Φ + c, μ + c)` describe the
  same equilibria, so `μ = 0` is a normalization.
* `IsLocalEquilibrium` is `IsEquilibrium` without the field `infinite` (`isEquilibrium_iff`). The
  empty set in the quadratic trap `Φ(x) = (2π/3)|x|²` satisfies it
  (`isLocalEquilibrium_empty_trap`). So the Poisson equation and the local inequalities alone admit
  configurations that are held by a potential growing at infinity. The field `infinite` excludes
  finite sets, so `IsEquilibrium ∅ Φ μ` is false for all `Φ` and `μ`.
* `noLargeHoles_of_boundedField`: if `Φ` solves the Poisson equation and is bounded away from the
  charges, then `X` has no arbitrarily large holes. So the bound on `Φ` excludes the trap and every
  finite `X` by itself, for every potential (`finite_excluded`).
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium.Lewin

/-! ## Shifting the potential and the chemical potential -/

/-- Adding the same constant to the potential and to the chemical potential changes nothing. -/
theorem isEquilibrium_add_const {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} (c : ℝ) :
    IsEquilibrium X (fun x => Φ x + c) (μ + c) ↔ IsEquilibrium X Φ μ := by
  refine ⟨fun h => ?_, fun h => Sanity.isEquilibrium_shift_both h c⟩
  have h' := Sanity.isEquilibrium_shift_both h (-c)
  simpa using h'

/-- The choice `μ = 0` is a normalization of `Φ` and not a restriction. -/
theorem isEquilibrium_iff_zero {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} :
    IsEquilibrium X Φ μ ↔ IsEquilibrium X (fun x => Φ x - μ) 0 := by
  rw [← isEquilibrium_add_const (-μ)]
  simp [sub_eq_add_neg]

/-! ## The trap -/

/-- All conditions of `IsEquilibrium` except that `X` is infinite. -/
structure IsLocalEquilibrium (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ) : Prop where
  separated : ∃ δ > 0, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y
  continuousOn : ContinuousOn Φ Xᶜ
  finitePart : ∀ z ∈ X, Tendsto (fun x => Φ x - 1 / dist x z) (𝓝[≠] z) (𝓝 (Φ z))
  locallyIntegrable : LocallyIntegrable Φ
  poisson : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -∫ x, Φ x * Δ φ x = 4 * π * (∑ᶠ x ∈ X, φ x - ∫ x, φ x)
  stable : ∀ D : Set E3, Bornology.IsBounded D → ∀ P Y : Finset E3,
    (P : Set E3) = X ∩ D → (Y : Set E3) ⊆ D →
    energy (outerPotential X Φ D) μ P ≤ energy (outerPotential X Φ D) μ Y

theorem isEquilibrium_iff {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} :
    IsEquilibrium X Φ μ ↔ X.Infinite ∧ IsLocalEquilibrium X Φ μ :=
  ⟨fun h => ⟨h.infinite, h.separated, h.continuousOn, h.finitePart, h.locallyIntegrable, h.poisson,
    h.stable⟩, fun ⟨h, h'⟩ => ⟨h, h'.separated, h'.continuousOn, h'.finitePart,
    h'.locallyIntegrable, h'.poisson, h'.stable⟩⟩

/-- **The loophole.** No charges at all, in the quadratic trap `Φ(x) = (2π/3)|x|²`: all conditions
of `IsEquilibrium` hold at `μ = 0`, except that `X` is infinite. -/
theorem isLocalEquilibrium_empty_trap :
    IsLocalEquilibrium ∅ (fun x => 2 * π / 3 * ‖x‖ ^ 2) 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Sanity.empty_satisfies_other_clauses
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- No charge can be added at a point outside `X`. -/
lemma IsLocalEquilibrium.le_of_notMem {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ}
    (h : IsLocalEquilibrium X Φ μ) {x : E3} (hx : x ∉ X) : μ ≤ Φ x := by
  have h1 := h.stable {x} Bornology.isBounded_singleton ∅ {x}
    (by rw [inter_singleton_eq_empty.2 hx, Finset.coe_empty]) (by simp)
  have h2 : outerPotential X Φ {x} x = Φ x := by
    simp [outerPotential, inter_singleton_eq_empty.2 hx]
  simp only [energy, Finset.offDiag_empty, Finset.sum_empty, Finset.card_empty,
    Finset.offDiag_singleton, Finset.sum_singleton, Finset.card_singleton, h2] at h1
  push_cast at h1
  linarith

/-! ## The additional clauses of `MainStatement` -/

/-- Every point of space is within a fixed distance of `X`. -/
def NoLargeHoles (X : Set E3) : Prop := ∃ R : ℝ, ∀ p : E3, ∃ x ∈ X, dist x p ≤ R

/-- The potential is bounded below outside `X`, and bounded above at distance at least one
from `X`. -/
def BoundedField (X : Set E3) (Φ : E3 → ℝ) : Prop :=
  (∃ c : ℝ, ∀ x ∉ X, c ≤ Φ x) ∧ ∃ C : ℝ, ∀ x, (∀ z ∈ X, 1 ≤ dist x z) → Φ x ≤ C

/-- No finite set, in particular not the empty set, is free of large holes. -/
theorem not_noLargeHoles_of_finite {X : Set E3} (hX : X.Finite) : ¬ NoLargeHoles X :=
  fun ⟨_, h⟩ => infinite_of_covering h hX

lemma laplacian_scale {ψ : E3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (p : E3) (s : ℝ) (x : E3) :
    Δ (fun x => ψ (s • (x - p))) x = s ^ 2 * Δ ψ (s • (x - p)) := by
  have hψ2 : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) ψ := hψ.of_le (by norm_cast)
  have h : iteratedFDeriv ℝ 2 (fun x => ψ (s • (x - p))) x
      = s ^ 2 • iteratedFDeriv ℝ 2 ψ (s • (x - p)) := by
    rw [iteratedFDeriv_comp_sub (f := fun z => ψ (s • z)) 2 p x,
      iteratedFDeriv_comp_const_smul s hψ2]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [h, smul_apply, smul_eq_mul, Finset.mul_sum]

/-- A solution of the Poisson equation that is bounded away from the charges leaves no large
holes: in an empty ball of radius `ρ` the background alone would make the potential vary by an
amount of order `ρ²`. Neither stability nor separation is used. -/
theorem noLargeHoles_of_boundedField {X : Set E3} {Φ : E3 → ℝ}
    (hP : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      -∫ x, Φ x * Δ φ x = 4 * π * (∑ᶠ x ∈ X, φ x - ∫ x, φ x))
    (hB : BoundedField X Φ) : NoLargeHoles X := by
  obtain ⟨⟨c, hc⟩, C, hC⟩ := hB
  obtain ⟨ψ, hψs, hψc, hψ, hψ01, hψ0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (ball_mem_nhds (0 : E3) one_pos)
  have hψn : ∀ x, 0 ≤ ψ x := fun x => (hψ01 ⟨x, rfl⟩).1
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hI : 0 < ∫ x, ψ x := hψ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hψc hψn
    (x := 0) (by rw [hψ0]; exact one_ne_zero)
  set K : ℝ := max |c| |C| with hK
  have hK0 : 0 ≤ K := (abs_nonneg c).trans (le_max_left _ _)
  set B : ℝ := ∫ x, |Δ ψ x| with hBdef
  have hB0 : 0 ≤ B := integral_nonneg fun x => abs_nonneg _
  by_contra hno
  unfold NoLargeHoles at hno
  push Not at hno
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ : ℝ, 1 ≤ ρ ∧ K * B < ρ * (4 * π * ∫ x, ψ x) := by
    have hq : 0 < 4 * π * ∫ x, ψ x := by positivity
    refine ⟨K * B / (4 * π * ∫ x, ψ x) + 1, by linarith [div_nonneg (mul_nonneg hK0 hB0) hq.le], ?_⟩
    rw [add_mul, div_mul_cancel₀ _ hq.ne']
    linarith
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨p, hp⟩ := hno (ρ + 1)
  set φ : E3 → ℝ := fun x => ψ (ρ⁻¹ • (x - p)) with hφdef
  have hφ : ContDiff ℝ ∞ φ := hψ.comp (by fun_prop : ContDiff ℝ ∞ fun x : E3 => ρ⁻¹ • (x - p))
  have hzero : ∀ x, ρ ≤ dist x p → ρ⁻¹ • (x - p) ∉ tsupport ψ := by
    intro x hx hmem
    have h1 := mem_ball_zero_iff.1 (hψs hmem)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, inv_mul_lt_iff₀ hρ0, mul_one,
      ← dist_eq_norm] at h1
    linarith
  have hφz : ∀ x, ρ ≤ dist x p → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := ψ) (hzero x hx)
  have hφc : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall p ρ)
    fun x hx => hφz x (not_le.1 hx).le
  have hsum : ∑ᶠ x ∈ X, φ x = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
    exact hφz x (by linarith [hp x hx])
  have hint : ∀ g : E3 → ℝ, ∫ x, g (ρ⁻¹ • (x - p)) = ρ ^ 3 * ∫ x, g x := by
    intro g
    rw [integral_sub_right_eq_self (fun x => g (ρ⁻¹ • x)) p,
      Measure.integral_comp_inv_smul_of_nonneg _ _ hρ0.le, finrank_euclideanSpace_fin, smul_eq_mul]
  have hlap : ∀ x, Δ φ x = ρ⁻¹ ^ 2 * Δ ψ (ρ⁻¹ • (x - p)) := laplacian_scale hψ p ρ⁻¹
  have hpt : ∀ x, ‖Φ x * Δ φ x‖ ≤ K * (ρ⁻¹ ^ 2 * |Δ ψ (ρ⁻¹ • (x - p))|) := by
    intro x
    rcases le_or_gt ρ (dist x p) with h | h
    · rw [hlap, lp_laplacian_zero (hzero x h)]
      simp
    · have hfar : ∀ z ∈ X, 1 ≤ dist x z := fun z hz => by
        have h1 := hp z hz
        have h2 := dist_triangle_left z p x
        linarith
      have hxX : x ∉ X := fun hx => by
        have := hfar x hx
        rw [dist_self] at this
        linarith
      have hΦ : |Φ x| ≤ K := abs_le.2
        ⟨by linarith [hc x hxX, neg_abs_le c, le_max_left |c| |C|],
          by linarith [hC x hfar, le_abs_self C, le_max_right |c| |C|]⟩
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hlap, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ ρ⁻¹ ^ 2)]
      exact mul_le_mul_of_nonneg_right hΦ (by positivity)
  have hLi : Integrable fun x => K * (ρ⁻¹ ^ 2 * |Δ ψ (ρ⁻¹ • (x - p))|) := by
    have h1 : Integrable (Δ φ) := (lp_laplacian_continuous hφ).integrable_of_hasCompactSupport
      (lp_laplacian_hasCompactSupport hφc)
    refine (h1.abs.const_mul K).congr (.of_forall fun x => ?_)
    simp only [hlap, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ρ⁻¹ ^ 2)]
  have hup : ‖∫ x, Φ x * Δ φ x‖ ≤ K * (ρ * B) := by
    refine (norm_integral_le_of_norm_le hLi (.of_forall hpt)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_const_mul, hint fun x => |Δ ψ x|, ← hBdef]
    field_simp
  have hlow : ∫ x, Φ x * Δ φ x = 4 * π * (ρ ^ 3 * ∫ x, ψ x) := by
    have h1 := hP φ hφ hφc
    rw [hsum, hint ψ] at h1
    linarith
  rw [hlow, Real.norm_of_nonneg (by positivity)] at hup
  have h2 : ρ * (4 * π * ∫ x, ψ x) * ρ ^ 2 ≤ K * B * ρ ^ 2 := by
    have h3 : K * (ρ * B) ≤ K * B * ρ ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hK0 hB0) (mul_nonneg hρ0.le (sub_nonneg.2 hρ1))]
    calc ρ * (4 * π * ∫ x, ψ x) * ρ ^ 2 = 4 * π * (ρ ^ 3 * ∫ x, ψ x) := by ring
      _ ≤ _ := hup.trans h3
  exact absurd (le_of_mul_le_mul_right h2 (by positivity)) (not_le.2 hρ)

/-- For no potential does a finite set, in particular the empty set, satisfy the Poisson equation
together with the bound on the field. So the trap potentials are excluded by the field bound alone,
without the clause on holes and without the field `infinite`. -/
theorem not_boundedField_of_finite {X : Set E3} (hX : X.Finite) {Φ : E3 → ℝ}
    (hP : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      -∫ x, Φ x * Δ φ x = 4 * π * (∑ᶠ x ∈ X, φ x - ∫ x, φ x)) : ¬ BoundedField X Φ :=
  fun h => not_noLargeHoles_of_finite hX (noLargeHoles_of_boundedField hP h)

/-- The trap solution violates both kinds of additional clauses. -/
theorem trap_excluded : ¬ NoLargeHoles ∅ ∧ ¬ BoundedField ∅ (fun x => 2 * π / 3 * ‖x‖ ^ 2) :=
  ⟨not_noLargeHoles_of_finite finite_empty,
    not_boundedField_of_finite finite_empty isLocalEquilibrium_empty_trap.poisson⟩

/-- No potential makes a finite set, in particular the empty set, satisfy the additional clauses of
`MainStatement`, even if the field `infinite` is dropped from `IsEquilibrium`. The clause on holes
and the bounds on the potential each exclude it separately; the upper bound is enough, because the
lower bound follows from stability. -/
theorem finite_excluded {X : Set E3} (hX : X.Finite) (Φ : E3 → ℝ) (μ : ℝ)
    (h : IsLocalEquilibrium X Φ μ) :
    (¬ ∃ R : ℝ, ∀ p : E3, ∃ x ∈ X, dist x p ≤ R) ∧
      ¬ ∃ C : ℝ, ∀ x, (∀ z ∈ X, 1 ≤ dist x z) → Φ x ≤ C :=
  ⟨not_noLargeHoles_of_finite hX,
    fun h' => not_boundedField_of_finite hX h.poisson ⟨⟨μ, fun _ hx => h.le_of_notMem hx⟩, h'⟩⟩

end Jellium.Lewin
