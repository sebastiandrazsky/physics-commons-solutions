import Jellium.LimitPotAux2
import Jellium.LimitSet

/-!
# Lewin's equilibrium inequality (82), written out

M. Lewin, *Coulomb and Riesz gases: The known and the unknown* (arXiv:2202.09240), states the
equilibrium condition in Theorem 28 as inequality (82), with the background in `D` written out.
For `s = 1`, `d = 3`, `ρ_b = 1`:

* `bgPotential D x = ∫_D dy / |x - y|`;
* `selfEnergy D = ½ ∬_{D × D} dx dy / |x - y|`;
* `jelliumEnergy D Y` is the energy (50) of the points `Y` with the background in `D`;
* `extPotential X Φ D` is `Φ_{D^c}`, the potential of the charges and the background outside `D`;
* `Ineq82 X Φ μ D` is inequality (82) for the domain `D`.

The main results are `stable_iff_ineq82` (the field `stable` of `IsEquilibrium` is (82) for all
bounded measurable `D`), `stable_iff_ineq82_ball` (it is enough to have (82) for the balls around
the origin) and `stable_iff_ineq82_of_cofinal` (or for any family of bounded sets that exhausts
space, whatever the word "domain" means).
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace Jellium.Lewin

/-! ## Definitions -/

/-- The potential at `x` of a charge density one in `D`. -/
noncomputable def bgPotential (D : Set E3) (x : E3) : ℝ := ∫ y in D, 1 / dist x y

/-- The self-energy of the background in `D`: half the double integral of `1 / |x - y|`. -/
noncomputable def selfEnergy (D : Set E3) : ℝ := (∫ x in D, ∫ y in D, 1 / dist x y) / 2

/-- Lewin's energy (50): point-point repulsion, minus the interaction of the points with the
background in `D`, plus the self-energy of the background in `D`. -/
noncomputable def jelliumEnergy (D : Set E3) (Y : Finset E3) : ℝ :=
  (∑ p ∈ Y.offDiag, 1 / dist p.1 p.2) / 2 - ∑ y ∈ Y, bgPotential D y + selfEnergy D

/-- Lewin's `Φ_{D^c}`: the potential of the charges and of the background outside `D`. At a charge
of `X` in `D` the singular term is left out, because `Φ` stores the finite part there; see
`tendsto_extPotential`. -/
noncomputable def extPotential (X : Set E3) (Φ : E3 → ℝ) (D : Set E3) (x : E3) : ℝ :=
  Φ x - ∑ᶠ z ∈ (X ∩ D) \ {x}, 1 / dist x z + bgPotential D x

/-- Lewin's inequality (82) for the domain `D`: with `X ∩ D = {x_1, …, x_N}` (the finite set `P`)
and any `Y = {y_1, …, y_n} ⊆ D`,
`∑ Φ_{D^c}(y_j) + E(Y, D) ≥ ∑ Φ_{D^c}(x_j) + E(X ∩ D, D) + μ (n - N)`. -/
def Ineq82 (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ) (D : Set E3) : Prop :=
  ∀ P Y : Finset E3, (P : Set E3) = X ∩ D → (Y : Set E3) ⊆ D →
    ∑ y ∈ Y, extPotential X Φ D y + jelliumEnergy D Y ≥
      ∑ x ∈ P, extPotential X Φ D x + jelliumEnergy D P + μ * ((Y.card : ℝ) - (P.card : ℝ))

/-- The inequality in the field `stable` of `IsEquilibrium`, for one set `D`. -/
def StableOn (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ) (D : Set E3) : Prop :=
  ∀ P Y : Finset E3, (P : Set E3) = X ∩ D → (Y : Set E3) ⊆ D →
    energy (outerPotential X Φ D) μ P ≤ energy (outerPotential X Φ D) μ Y

/-! ## The background terms are honest integrals -/

theorem integrableOn_kernel {D : Set E3} (hD : Bornology.IsBounded D) (x : E3) :
    IntegrableOn (fun y => 1 / dist x y) D := by
  obtain ⟨r, hr⟩ := hD.subset_ball 0
  simpa only [dist_comm x] using (integrableOn_inv_dist 0 x r).mono_set hr

theorem kernel_ball_le (x : E3) {r : ℝ} (hr : 0 < r) :
    ∫ y in ball x r, 1 / dist x y ≤ 2 * π * r ^ 2 := by
  have h1 := average_inv_dist_le' x x hr
  have hv : (volume : Measure E3).real (ball x r) = r ^ 3 * (π * 4 / 3) := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal (by positivity)]
  rw [setAverage_eq, hv, smul_eq_mul, inv_mul_le_iff₀ (by positivity)] at h1
  simp only [dist_comm x]
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-- The potential of a bounded piece of background is continuous. -/
theorem continuous_bgPotential {D : Set E3} (hD : Bornology.IsBounded D) :
    Continuous (bgPotential D) := by
  have hfin : volume D < ⊤ := hD.measure_lt_top
  have hcut : ∀ r : ℝ, 0 < r → Continuous fun x => ∫ y in D, lpKer r (dist x y) := by
    intro r hr
    refine continuous_of_dominated (bound := fun _ => 1 / r) (fun x => ?_) (fun x => ?_) ?_ ?_
    · exact ((lpKer_continuous hr).comp (continuous_const.dist continuous_id)).aestronglyMeasurable
    · refine .of_forall fun y => ?_
      rw [Real.norm_of_nonneg (lpKer_nonneg dist_nonneg)]
      exact lpKer_le hr
    · exact integrableOn_const hfin.ne
    · exact .of_forall fun y => (lpKer_continuous hr).comp (continuous_id.dist continuous_const)
  have hcutint : ∀ r : ℝ, 0 < r → ∀ x, IntegrableOn (fun y => lpKer r (dist x y)) D := by
    intro r hr x
    refine Measure.integrableOn_of_bounded (M := 1 / r) hfin.ne
      ((lpKer_continuous hr).comp (continuous_const.dist continuous_id)).aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (lpKer_nonneg dist_nonneg)]
    exact lpKer_le hr
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ 2 * π * r ^ 2 < ε := by
    refine ⟨√(ε / (4 * π)), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    have := Real.pi_pos
    field_simp
    linarith
  refine ⟨_, hcut r hr, fun x => hεu ?_⟩
  have hnn : ∀ y : E3, 0 ≤ 1 / dist x y - lpKer r (dist x y) := fun y => by
    rcases le_or_gt r (dist x y) with h | h
    · rw [lpKer_of_le hr h, sub_self]
    · rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
      · rw [← h0]; simp [lpKer]
      · rw [lpKer, max_eq_right h.le, sub_nonneg, div_le_div_iff₀ (by positivity) h0]
        nlinarith
  have hle : ∀ y : E3, 1 / dist x y - lpKer r (dist x y)
      ≤ (ball x r).indicator (fun y => 1 / dist x y) y := fun y => by
    rcases le_or_gt r (dist x y) with h | h
    · rw [lpKer_of_le hr h, sub_self]
      exact indicator_nonneg (fun _ _ => by positivity) _
    · rw [indicator_of_mem (mem_ball'.2 h)]
      linarith [lpKer_nonneg (r := r) (dist_nonneg (x := x) (y := y))]
  have hB : IntegrableOn (fun y => 1 / dist x y) (ball x r) :=
    integrableOn_kernel isBounded_ball x
  rw [Real.dist_eq, bgPotential,
    ← integral_sub (integrableOn_kernel hD x) (hcutint r hr x),
    abs_of_nonneg (integral_nonneg hnn)]
  refine lt_of_le_of_lt ?_ hrε
  refine le_trans ?_ (kernel_ball_le x hr)
  rw [← integral_indicator measurableSet_ball]
  refine (integral_mono ((integrableOn_kernel hD x).sub (hcutint r hr x))
    (hB.integrable_indicator measurableSet_ball).integrableOn hle).trans ?_
  exact setIntegral_le_integral (hB.integrable_indicator measurableSet_ball)
    (.of_forall fun y => indicator_nonneg (fun _ _ => by positivity) _)

/-- The outer integral in the self-energy converges as well. -/
theorem integrableOn_bgPotential {D : Set E3} (hD : Bornology.IsBounded D) :
    IntegrableOn (bgPotential D) D := by
  obtain ⟨r, hr⟩ := hD.subset_closedBall 0
  exact ((continuous_bgPotential hD).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 r)).mono_set hr

/-! ## Inequality (82) and the field `stable` -/

/-- The background terms cancel: Lewin's functional is the one used in `IsEquilibrium`, plus the
self-energy of the background and `μ` times the number of points. -/
theorem sum_extPotential_add_jelliumEnergy (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ) (D : Set E3)
    (Y : Finset E3) :
    ∑ y ∈ Y, extPotential X Φ D y + jelliumEnergy D Y
      = energy (outerPotential X Φ D) μ Y + μ * Y.card + selfEnergy D := by
  have h : ∑ y ∈ Y, extPotential X Φ D y
      = ∑ y ∈ Y, outerPotential X Φ D y + ∑ y ∈ Y, bgPotential D y :=
    Finset.sum_add_distrib
  rw [h, jelliumEnergy, energy]
  ring

/-- For one set `D`, inequality (82) is the inequality of `IsEquilibrium`. -/
theorem ineq82_iff_stableOn {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} {D : Set E3} :
    Ineq82 X Φ μ D ↔ StableOn X Φ μ D := by
  refine forall_congr' fun P => forall_congr' fun Y => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [sum_extPotential_add_jelliumEnergy X Φ μ D Y, sum_extPotential_add_jelliumEnergy X Φ μ D P]
  constructor <;> intro h <;> linarith

lemma outer_eq {X D : Set E3} {P : Finset E3} (hP : (P : Set E3) = X ∩ D) (Φ : E3 → ℝ) (y : E3) :
    outerPotential X Φ D y = Φ y - ∑ z ∈ P, 1 / dist y z := by
  classical
  unfold outerPotential
  rw [← hP, ← Finset.coe_erase, finsum_mem_coe_finset]
  by_cases hy : y ∈ P
  · rw [← Finset.add_sum_erase _ _ hy, dist_self, div_zero, zero_add]
  · rw [Finset.erase_eq_of_notMem hy]

lemma sum_offDiag_eq (A : Finset E3) :
    ∑ p ∈ A.offDiag, 1 / dist p.1 p.2 = ∑ x ∈ A, ∑ y ∈ A, 1 / dist x y := by
  classical
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag A), Finset.sum_diag]
  simp

/-- The energy of two disjoint groups of charges, in terms of the field felt by the first. -/
lemma energy_union [DecidableEq E3] {V W : E3 → ℝ} {μ : ℝ} {A Q : Finset E3} (h : Disjoint A Q)
    (hV : ∀ a ∈ A, W a = V a + ∑ q ∈ Q, 1 / dist a q) :
    energy V μ (A ∪ Q) = energy W μ A + energy V μ Q := by
  have hW : ∑ a ∈ A, W a = ∑ a ∈ A, V a + ∑ a ∈ A, ∑ q ∈ Q, 1 / dist a q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hV
  have hs : ∑ q ∈ Q, ∑ a ∈ A, 1 / dist q a = ∑ a ∈ A, ∑ q ∈ Q, 1 / dist a q := by
    rw [Finset.sum_comm]
    simp only [dist_comm]
  simp only [energy, sum_offDiag_eq, Finset.sum_union h, Finset.card_union_of_disjoint h, hW,
    Finset.sum_add_distrib, hs, Nat.cast_add]
  ring

/-- The inequality for a set implies the inequality for every subset: keep the charges in
`D' \ D` where they are. -/
theorem StableOn.mono {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} {D D' : Set E3} (h : StableOn X Φ μ D')
    (hfin : (X ∩ D').Finite) (hD : D ⊆ D') : StableOn X Φ μ D := by
  classical
  intro P Y hP hY
  have hQfin : (X ∩ (D' \ D)).Finite := hfin.subset fun x hx => ⟨hx.1, hx.2.1⟩
  set Q : Finset E3 := hQfin.toFinset with hQ
  have hmQ : ∀ x, x ∈ Q ↔ x ∈ X ∧ x ∈ D' ∧ x ∉ D := fun x => by simp [hQ]
  have hmP : ∀ x, x ∈ P ↔ x ∈ X ∧ x ∈ D := fun x => by
    rw [← Finset.mem_coe, hP]; rfl
  have hdis : ∀ A : Finset E3, (A : Set E3) ⊆ D → Disjoint A Q := fun A hA =>
    Finset.disjoint_left.2 fun x hx hxQ => ((hmQ x).1 hxQ).2.2 (hA hx)
  have hPD : (P : Set E3) ⊆ D := by rw [hP]; exact inter_subset_right
  have hPQ : ((P ∪ Q : Finset E3) : Set E3) = X ∩ D' := by
    ext x
    rw [Finset.mem_coe, Finset.mem_union, hmP, hmQ]
    constructor
    · rintro (hx | hx)
      · exact ⟨hx.1, hD hx.2⟩
      · exact ⟨hx.1, hx.2.1⟩
    · intro hx
      by_cases hxD : x ∈ D
      · exact .inl ⟨hx.1, hxD⟩
      · exact .inr ⟨hx.1, hx.2, hxD⟩
  have hYQ : ((Y ∪ Q : Finset E3) : Set E3) ⊆ D' := by
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · exact hD (hY hx)
    · exact ((hmQ x).1 hx).2.1
  have hV : ∀ a, outerPotential X Φ D a = outerPotential X Φ D' a + ∑ q ∈ Q, 1 / dist a q := by
    intro a
    rw [outer_eq hP, outer_eq hPQ, Finset.sum_union (hdis P hPD)]
    ring
  have key := h (P ∪ Q) (Y ∪ Q) hPQ hYQ
  rw [energy_union (hdis P hPD) fun a _ => hV a, energy_union (hdis Y hY) fun a _ => hV a] at key
  linarith

/-- The inequality only sees the points of `D` that are used. -/
theorem stableOn_of_finite {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ}
    (h : ∀ F : Finset E3, StableOn X Φ μ (F : Set E3)) (D : Set E3) : StableOn X Φ μ D := by
  classical
  intro P Y hP hY
  have hPX : (P : Set E3) = X ∩ ((P ∪ Y : Finset E3) : Set E3) := by
    ext x
    have hx : x ∈ (P : Set E3) ↔ x ∈ X ∩ D := by rw [hP]
    constructor
    · exact fun h => ⟨(hx.1 h).1, by simp [Finset.mem_coe.1 h]⟩
    · rintro ⟨h1, h2⟩
      rcases Finset.mem_union.1 (Finset.mem_coe.1 h2) with h3 | h3
      · exact h3
      · exact hx.2 ⟨h1, hY h3⟩
  have key := h (P ∪ Y) P Y hPX (by simp)
  have e : outerPotential X Φ ((P ∪ Y : Finset E3) : Set E3) = outerPotential X Φ D := by
    ext y
    rw [outer_eq hPX, outer_eq hP]
  rwa [e] at key

/-- **The field `stable` of `IsEquilibrium` is Lewin's inequality (82) for every bounded
measurable `D`**, with the background integrals, the self-energy of the background and the term
`μ (n - N)` written out. No assumption on `X` or `Φ` is needed. -/
theorem stable_iff_ineq82 {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ} :
    (∀ D : Set E3, Bornology.IsBounded D → ∀ P Y : Finset E3,
      (P : Set E3) = X ∩ D → (Y : Set E3) ⊆ D →
      energy (outerPotential X Φ D) μ P ≤ energy (outerPotential X Φ D) μ Y) ↔
    ∀ D : Set E3, Bornology.IsBounded D → MeasurableSet D → Ineq82 X Φ μ D := by
  constructor
  · exact fun h D hD _ => ineq82_iff_stableOn.2 (h D hD)
  · exact fun h D _ => stableOn_of_finite (fun F => ineq82_iff_stableOn.1
      (h F F.finite_toSet.isBounded F.finite_toSet.measurableSet)) D

/-- For a locally finite `X` it is enough to have (82) for a family of bounded sets that exhausts
space. So it does not matter which bounded sets are called domains, as long as every bounded set
is contained in one of them. -/
theorem stable_iff_ineq82_of_cofinal {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ}
    (hX : ∀ D : Set E3, Bornology.IsBounded D → (X ∩ D).Finite) (𝒟 : Set (Set E3))
    (hb : ∀ D ∈ 𝒟, Bornology.IsBounded D)
    (hc : ∀ B : Set E3, Bornology.IsBounded B → ∃ D ∈ 𝒟, B ⊆ D) :
    (∀ D : Set E3, Bornology.IsBounded D → ∀ P Y : Finset E3,
      (P : Set E3) = X ∩ D → (Y : Set E3) ⊆ D →
      energy (outerPotential X Φ D) μ P ≤ energy (outerPotential X Φ D) μ Y) ↔
    ∀ D ∈ 𝒟, Ineq82 X Φ μ D := by
  constructor
  · exact fun h D hD => ineq82_iff_stableOn.2 (h D (hb D hD))
  · intro h B hB
    obtain ⟨D, hD, hBD⟩ := hc B hB
    exact (ineq82_iff_stableOn.1 (h D hD)).mono (hX D (hb D hD)) hBD

lemma finite_inter_of_separated {X : Set E3}
    (hX : ∃ δ > 0, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) {D : Set E3}
    (hD : Bornology.IsBounded D) : (X ∩ D).Finite := by
  obtain ⟨δ, hδ, h⟩ := hX
  obtain ⟨r, hr⟩ := hD.subset_closedBall 0
  exact (finite_inter_closedBall_of_separated hδ h r).subset (inter_subset_inter_right X hr)

/-- For a separated `X` it is enough to have (82) for the balls around the origin. -/
theorem stable_iff_ineq82_ball {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ}
    (hX : ∃ δ > 0, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) :
    (∀ D : Set E3, Bornology.IsBounded D → ∀ P Y : Finset E3,
      (P : Set E3) = X ∩ D → (Y : Set E3) ⊆ D →
      energy (outerPotential X Φ D) μ P ≤ energy (outerPotential X Φ D) μ Y) ↔
    ∀ ρ : ℝ, 0 < ρ → Ineq82 X Φ μ (ball 0 ρ) := by
  rw [stable_iff_ineq82_of_cofinal (fun D hD => finite_inter_of_separated hX hD)
    {D | ∃ ρ : ℝ, 0 < ρ ∧ D = ball 0 ρ}]
  · constructor
    · exact fun h ρ hρ => h _ ⟨ρ, hρ, rfl⟩
    · rintro h _ ⟨ρ, hρ, rfl⟩
      exact h ρ hρ
  · rintro _ ⟨ρ, -, rfl⟩
    exact isBounded_ball
  · intro B hB
    obtain ⟨r, hr0, hr⟩ := hB.subset_ball_lt 0 0
    exact ⟨_, ⟨r, hr0, rfl⟩, hr⟩

/-! ## Two checks of the conventions -/

/-- At a charge `z ∈ X ∩ D` the number `extPotential X Φ D z` is the limit of Lewin's formula
`Φ(x) - ∑_{x_j ∈ D} 1/|x - x_j| + ∫_D dy/|x - y|`, in which the sum contains all charges in `D`. -/
theorem tendsto_extPotential {X : Set E3} {Φ : E3 → ℝ} {D : Set E3} (hD : Bornology.IsBounded D)
    (hfin : (X ∩ D).Finite) {z : E3} (hz : z ∈ X ∩ D)
    (hΦ : Tendsto (fun x => Φ x - 1 / dist x z) (𝓝[≠] z) (𝓝 (Φ z))) :
    Tendsto (fun x => Φ x - ∑ᶠ w ∈ X ∩ D, 1 / dist x w + bgPotential D x) (𝓝[≠] z)
      (𝓝 (extPotential X Φ D z)) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset E3, (P : Set E3) = X ∩ D := ⟨hfin.toFinset, hfin.coe_toFinset⟩
  have hzP : z ∈ P := by rw [← Finset.mem_coe, hP]; exact hz
  have e1 : extPotential X Φ D z
      = Φ z - ∑ w ∈ P.erase z, 1 / dist z w + bgPotential D z := by
    unfold extPotential
    rw [← hP, ← Finset.coe_erase, finsum_mem_coe_finset]
  have e2 : ∀ x, Φ x - ∑ᶠ w ∈ X ∩ D, 1 / dist x w + bgPotential D x
      = (Φ x - 1 / dist x z) - ∑ w ∈ P.erase z, 1 / dist x w + bgPotential D x := by
    intro x
    rw [← hP, finsum_mem_coe_finset, ← Finset.add_sum_erase _ _ hzP]
    ring
  simp only [e2]
  rw [e1]
  refine (hΦ.sub (tendsto_finsetSum _ fun w hw => ?_)).add
    ((continuous_bgPotential hD).tendsto z |>.mono_left nhdsWithin_le_nhds)
  have hne : dist z w ≠ 0 := dist_ne_zero.2 (Finset.ne_of_mem_erase hw).symm
  exact (tendsto_const_nhds.div (tendsto_id.dist tendsto_const_nhds) hne).mono_left
    nhdsWithin_le_nhds

/-- Away from the charges `extPotential` is Lewin's formula, literally. -/
theorem extPotential_of_notMem {X : Set E3} {Φ : E3 → ℝ} {D : Set E3} {x : E3} (hx : x ∉ X ∩ D) :
    extPotential X Φ D x = Φ x - ∑ᶠ z ∈ X ∩ D, 1 / dist x z + bgPotential D x := by
  rw [extPotential, sdiff_singleton_eq_self hx]

/-- Lewin's energy (50) for a list of distinct points, with the sum over `j < k`. -/
theorem jelliumEnergy_list (D : Set E3) {n : ℕ} (y : Fin n → E3) (hy : Function.Injective y) :
    jelliumEnergy D (Finset.univ.map ⟨y, hy⟩)
      = ∑ j, ∑ k ∈ Finset.Ioi j, 1 / dist (y j) (y k) - ∑ j, (∫ x in D, 1 / dist (y j) x)
        + (∫ x in D, ∫ x' in D, 1 / dist x x') / 2 := by
  classical
  have h1 : ∀ j : Fin n, ∑ k, 1 / dist (y j) (y k)
      = ∑ k ∈ Finset.Ioi j, 1 / dist (y j) (y k) + ∑ k ∈ Finset.Iio j, 1 / dist (y j) (y k) := by
    intro j
    have hu : (Finset.univ : Finset (Fin n)) = insert j (Finset.Ioi j ∪ Finset.Iio j) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio, true_iff]
      rcases lt_trichotomy k j with h | h | h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)
    have hd : Disjoint (Finset.Ioi j) (Finset.Iio j) := Finset.disjoint_left.2 fun k hk hk' =>
      lt_asymm (Finset.mem_Ioi.1 hk) (Finset.mem_Iio.1 hk')
    rw [hu, Finset.sum_insert (by simp), Finset.sum_union hd, dist_self, div_zero, zero_add]
  have h2 : ∑ j, ∑ k ∈ Finset.Iio j, 1 / dist (y j) (y k)
      = ∑ j, ∑ k ∈ Finset.Ioi j, 1 / dist (y j) (y k) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun k => Finset.Ioi k) (by simp)]
    simp only [dist_comm]
  rw [jelliumEnergy, sum_offDiag_eq]
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, h1, Finset.sum_add_distrib, h2]
  rw [selfEnergy]
  simp only [bgPotential]
  ring

end Jellium.Lewin
