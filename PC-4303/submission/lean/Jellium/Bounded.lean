import Jellium.BoundedAux2
import Jellium.LimitPotAux3

/-!
# The potential of a relatively dense equilibrium configuration is bounded

Let `X`, `Φ` be an equilibrium configuration at chemical potential `0` such that every ball of
radius `R` meets `X`. Then

* `IsEquilibrium.nonneg_of_notMem`: `Φ ≥ 0` off `X`, and `IsEquilibrium.nonpos_of_mem`: `Φ ≤ 0`
  at the charges (finite part);
* `exists_L1_bound`: `∫_{B_r(p)} |Φ| ≤ C(R, r)` for every `p`;
* `exists_upper_bound`: `Φ x ≤ C(R, s)` whenever `x` has distance at least `s > 0` from `X`.

The constants depend only on `R` and `r` or `s`, not on `X`, `Φ` or `p`. In particular no
quadratic trap potential can hold such a configuration.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

open Fund Bdd

section
variable {X : Set E3} {Φ : E3 → ℝ}

/-- No charge can be added: the potential is non-negative off the charges. -/
theorem IsEquilibrium.nonneg_of_notMem (h : IsEquilibrium X Φ 0) {x : E3} (hx : x ∉ X) :
    0 ≤ Φ x := by
  have h1 := h.stable {x} Bornology.isBounded_singleton ∅ {x}
    (by rw [inter_singleton_eq_empty.2 hx]; simp) (by simp)
  simpa [energy, outerPotential, inter_singleton_eq_empty.2 hx] using h1

/-- No charge can be removed: the finite part of the potential is non-positive at the charges. -/
theorem IsEquilibrium.nonpos_of_mem (h : IsEquilibrium X Φ 0) {x : E3} (hx : x ∈ X) :
    Φ x ≤ 0 := by
  have hs : X ∩ {x} = {x} := inter_eq_right.2 (singleton_subset_iff.2 hx)
  have h1 := h.stable {x} Bornology.isBounded_singleton {x} ∅
    (by rw [hs]; simp) (by simp)
  simpa [energy, outerPotential, hs] using h1

theorem IsEquilibrium.countable {μ : ℝ} (h : IsEquilibrium X Φ μ) : X.Countable := by
  obtain ⟨δ, hδ, hs⟩ := h.separated
  have : X = ⋃ k : ℕ, X ∩ closedBall 0 k := by
    rw [← inter_iUnion, iUnion_closedBall_nat, inter_univ]
  rw [this]
  exact countable_iUnion fun k => (lp_finite hδ hs k).countable

theorem IsEquilibrium.ae_nonneg (h : IsEquilibrium X Φ 0) : ∀ᵐ x, 0 ≤ Φ x := by
  have h0 : volume X = 0 := h.countable.measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  exact h.nonneg_of_notMem hx

lemma Bdd.integrable_mul {g f : E3 → ℝ} (hg : LocallyIntegrable g) (hf : Continuous f)
    (hc : HasCompactSupport f) : Integrable fun x => g x * f x :=
  hg.integrable_smul_right_of_hasCompactSupport hf hc

variable {a b : ℝ} (P : Profile a b)

/-- The Poisson equation, tested against the test function. -/
theorem IsEquilibrium.identity {μ : ℝ} (h : IsEquilibrium X Φ μ) (ha : 0 < a) (c : ℝ) (y : E3) :
    ∫ x, Φ x * J P c y x = (∫ x, Φ x * K P c y x)
      + 4 * π * (∑ᶠ x ∈ X, tf P c y x) - 4 * π * ∫ x, tf P c y x := by
  have h1 := h.poisson _ (tf_contDiff P c y) (tf_support P ha c y)
  have h2 : ∫ x, Φ x * Δ (tf P c y) x = (∫ x, Φ x * K P c y x) - ∫ x, Φ x * J P c y x := by
    rw [← integral_sub
      (integrable_mul h.locallyIntegrable (K_continuous P c y) (K_support P ha c y))
      (integrable_mul h.locallyIntegrable (J_continuous P c y) (J_support P ha c y))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [lap_tf]
    ring
  rw [h2] at h1
  linarith

theorem IsEquilibrium.tf_le_sum {μ : ℝ} (h : IsEquilibrium X Φ μ) (ha : 0 < a) (c : ℝ) {y : E3}
    (hy : y ∈ X) : tf P c y y ≤ ∑ᶠ x ∈ X, tf P c y x := by
  classical
  obtain ⟨δ, hδ, hs⟩ := h.separated
  have hfin : (Function.support fun x => ∑ᶠ (_ : x ∈ X), tf P c y x).Finite := by
    refine (lp_finite hδ hs (‖y‖ + 2 / a)).subset fun x hx => ?_
    rw [Function.mem_support] at hx
    by_cases hxX : x ∈ X
    · refine ⟨hxX, ?_⟩
      rw [finsum_eq_if, ite_eq_left hxX] at hx
      have h1 : dist x y < 2 / a := by
        by_contra hd
        exact hx (tf_zero P ha (not_lt.1 hd))
      rw [mem_closedBall_zero_iff]
      have h2 := norm_le_norm_add_norm_sub' x y
      rw [← dist_eq_norm] at h2
      linarith
    · rw [finsum_eq_if, ite_eq_right hxX] at hx
      exact absurd rfl hx
  have h1 := single_le_finsum y hfin fun x => finsum_nonneg fun _ => tf_nonneg P c y x
  simpa [finsum_eq_if, hy] using h1

/-- The integral of `Φ` over a shell around a charge, uniformly in the charge. -/
theorem IsEquilibrium.shell (h : IsEquilibrium X Φ 0) (ha : 0 < a) (hb : 0 < b) {z : E3}
    (hz : z ∈ X) : ∀ᶠ c in atTop, ∫ x, Φ x * K P c z x ≤
      1 + (b + a / 2) ^ 4 * invBd (2 / a) + 4 * π * (P.A * invBd (2 / a)) := by
  have hΨ : LocallyIntegrable fun x => Φ x - 1 / dist x z := h.locallyIntegrable.sub (locInt_inv z)
  have hlim := tendsto_J P ha hb hΨ z (h.finitePart z hz)
  have hneg : 4 * π * P.A * Φ z < 1 := by
    have h1 := h.nonpos_of_mem hz
    have h2 : 0 < 4 * π * P.A := mul_pos (by positivity) P.A_pos
    nlinarith
  filter_upwards [hlim.eventually (gt_mem_nhds hneg), eventually_ge_atTop 0] with c hc hc0
  have e1 : ∫ x, (Φ x - 1 / dist x z) * J P c z x
      = (∫ x, Φ x * J P c z x) - ∫ x, 1 / dist x z * J P c z x := by
    rw [← integral_sub
      (integrable_mul h.locallyIntegrable (J_continuous P c z) (J_support P ha c z))
      (inv_dist_integrable z (J_continuous P c z) (J_support P ha c z))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only
    ring
  have e2 := h.identity P ha c z
  have e3 := inv_identity P ha c z
  have e4 := h.tf_le_sum P ha c hz
  have e5 := integral_inv_mul_K_le P ha hb hc0 z
  have e6 := integral_tf_le P ha hc0 z
  have hpi : 0 < 4 * π := by positivity
  have e7 := mul_le_mul_of_nonneg_left e4 hpi.le
  have e8 := mul_le_mul_of_nonneg_left e6 hpi.le
  linarith

end

/-- **Local `L¹` bound.** For an equilibrium configuration at chemical potential `0` that meets
every ball of radius `R`, the integral of `|Φ|` over a ball of radius `r` is bounded by a constant
that depends only on `R` and `r`. -/
theorem exists_L1_bound (R r : ℝ) : ∃ C : ℝ, ∀ (X : Set E3) (Φ : E3 → ℝ), IsEquilibrium X Φ 0 →
    (∀ p : E3, ∃ x ∈ X, dist x p ≤ R) → ∀ p : E3, ∫ x in ball p r, |Φ x| ≤ C := by
  set R' := |R| with hR'
  set r' := |r| with hr'
  have hR0 : 0 ≤ R' := abs_nonneg R
  have hr0 : 0 ≤ r' := abs_nonneg r
  set ρ : ℝ := 2 * r' + 1 + 2 * R' with hρ
  have hρ1 : 1 ≤ ρ := by linarith
  set a : ℝ := 1 / (1 + ρ) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [ha, div_lt_one (by positivity)]; linarith
  obtain ⟨P⟩ := exists_profile ha0 ha1
  refine ⟨(1 + (1 + a / 2) ^ 4 * invBd (2 / a) + 4 * π * (P.A * invBd (2 / a))) / a ^ 6,
    fun X Φ h hcov p => ?_⟩
  -- a charge at distance between `r + 1` and `r + 1 + 2 R` from `p`
  obtain ⟨z, hz, hz1, hz2⟩ : ∃ z ∈ X, r' + 1 ≤ dist z p ∧ dist z p ≤ r' + 1 + 2 * R' := by
    set v : E3 := EuclideanSpace.single 0 (r' + 1 + R') with hv
    have hvn : ‖v‖ = r' + 1 + R' := by
      rw [hv, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    obtain ⟨z, hz, hzd⟩ := hcov (p + v)
    have hzd' : dist z (p + v) ≤ R' := hzd.trans (le_abs_self R)
    have hd : dist (p + v) p = r' + 1 + R' := by simp [dist_eq_norm, hvn]
    have h1 := dist_triangle z (p + v) p
    have h2 := dist_triangle_left (p + v) p z
    exact ⟨z, hz, by linarith, by linarith⟩
  obtain ⟨c, hc, hc1⟩ := ((h.shell P ha0 one_pos hz).and (eventually_ge_atTop 1)).exists
  have hc0 : 0 < c := by linarith
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hc
  have hae := h.ae_nonneg
  have hi1 : IntegrableOn Φ (ball p r) :=
    (h.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall p r)).mono_set
      ball_subset_closedBall
  have hi2 : Integrable fun x => Φ x * K P c z x :=
    integrable_mul h.locallyIntegrable (K_continuous P c z) (K_support P ha0 c z)
  calc (∫ x in ball p r, |Φ x|) * a ^ 6 = ∫ x in ball p r, |Φ x| * a ^ 6 :=
        (integral_mul_const _ _).symm
    _ ≤ ∫ x in ball p r, Φ x * K P c z x := by
        refine integral_mono_ae (hi1.abs.mul_const _) hi2.integrableOn ?_
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_ball] with x hx hxb
        have hxb' : dist x p < r' := (mem_ball.1 hxb).trans_le (le_abs_self r)
        have h1 := dist_triangle_left z p x
        have h2 := dist_triangle x p z
        rw [dist_comm p z] at h2
        have h3 : 1 ≤ dist x z := by linarith
        have h4 : dist x z ≤ ρ := by linarith
        have h5 : u c z x ≤ 1 := by
          refine (u_le (dist_pos.1 (one_pos.trans_le h3))).trans ?_
          rw [div_le_one (by linarith)]
          exact h3
        have h6 : a ≤ u c z x := by
          refine le_u hc0 ha0 ?_
          have e : 1 / a ^ 2 = (1 + ρ) ^ 2 := by rw [ha]; field_simp
          have h7 : 1 / c ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact one_le_pow₀ hc1
          have h8 : dist x z ^ 2 ≤ ρ ^ 2 := by gcongr
          rw [e]
          nlinarith
        simp only [abs_of_nonneg hx]
        exact mul_le_mul_of_nonneg_left (le_K P ha0 z x h3 h6 h5) hx
    _ ≤ ∫ x, Φ x * K P c z x := by
        refine setIntegral_le_integral hi2 ?_
        filter_upwards [hae] with x hx
        exact mul_nonneg hx (K_nonneg P c z x)

/-- **Upper bound away from the charges.** For an equilibrium configuration at chemical potential
`0` that meets every ball of radius `R`, the potential at points of distance at least `s > 0` from
the charges is bounded by a constant that depends only on `R` and `s`. -/
theorem exists_upper_bound (R : ℝ) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, ∀ (X : Set E3) (Φ : E3 → ℝ),
    IsEquilibrium X Φ 0 → (∀ p : E3, ∃ x ∈ X, dist x p ≤ R) →
      ∀ x, (∀ z ∈ X, s ≤ dist x z) → Φ x ≤ C := by
  obtain ⟨C, hC⟩ := exists_L1_bound R s
  set a : ℝ := 2 / s with ha
  have ha0 : 0 < a := by positivity
  have has : 2 / a = s := by rw [ha]; field_simp
  have hb0 : 0 < a + 1 := by linarith
  obtain ⟨P⟩ := exists_profile ha0 (lt_add_one a)
  have hA : 0 < 4 * π * P.A := mul_pos (by positivity) P.A_pos
  refine ⟨(a + 1 + a / 2) ^ 4 * C / (4 * π * P.A), fun X Φ h hcov y hy => ?_⟩
  have hball : ball y s ⊆ Xᶜ := fun x hx hxX => by
    have := hy x hxX
    rw [mem_ball, dist_comm] at hx
    linarith
  have hcont : ContinuousAt Φ y :=
    h.continuousOn.continuousAt (mem_of_superset (ball_mem_nhds y hs) hball)
  have hlim := tendsto_J P ha0 hb0 h.locallyIntegrable y (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [le_div_iff₀ hA, mul_comm]
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 0] with c hc
  have hsum : ∑ᶠ x ∈ X, tf P c y x = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => tf_zero P ha0 ?_
    rw [has, dist_comm]
    exact hy x hx
  have htf : 0 ≤ ∫ x, tf P c y x := integral_nonneg fun x => tf_nonneg P c y x
  have hpi : 0 < 4 * π := by positivity
  have hi : Integrable fun x => Φ x * K P c y x :=
    integrable_mul h.locallyIntegrable (K_continuous P c y) (K_support P ha0 c y)
  have hi1 : IntegrableOn Φ (ball y s) :=
    (h.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall y s)).mono_set
      ball_subset_closedBall
  rw [h.identity P ha0 c y, hsum, mul_zero, add_zero]
  have h1 : ∫ x, Φ x * K P c y x ≤ (a + 1 + a / 2) ^ 4 * C := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball y s)]
    · calc ∫ x in ball y s, Φ x * K P c y x
          ≤ ∫ x in ball y s, (a + 1 + a / 2) ^ 4 * |Φ x| := by
            refine integral_mono_ae hi.integrableOn (hi1.abs.const_mul _) (.of_forall fun x => ?_)
            have h2 := K_le P ha0 hb0 hc y x
            have h3 := K_nonneg P c y x
            calc Φ x * K P c y x ≤ |Φ x| * K P c y x := by gcongr; exact le_abs_self _
              _ ≤ |Φ x| * (a + 1 + a / 2) ^ 4 := by gcongr
              _ = _ := mul_comm _ _
        _ = (a + 1 + a / 2) ^ 4 * ∫ x in ball y s, |Φ x| := integral_const_mul _ _
        _ ≤ _ := by
            have := hC X Φ h hcov y
            gcongr
    · intro x hx
      rw [mem_ball, not_lt] at hx
      rw [K_zero P ha0 (has.le.trans hx), mul_zero]
  nlinarith

end Jellium
