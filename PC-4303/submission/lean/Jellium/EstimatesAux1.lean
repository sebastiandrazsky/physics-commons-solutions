import Jellium.Newton

/-!
Averages over balls of finite Newtonian potentials `∑ w η / |ξ - η| + k`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff

namespace Jellium

/-- Newtonian potential of finitely many weighted charges plus a constant. -/
noncomputable def npot (S : Finset E3) (w : E3 → ℝ) (k : ℝ) (ξ : E3) : ℝ :=
  ∑ η ∈ S, w η * (1 / dist ξ η) + k

theorem vol_ball_ne_zero (c : E3) {ρ : ℝ} (hρ : 0 < ρ) : volume (ball c ρ) ≠ 0 :=
  (measure_ball_pos volume c hρ).ne'

theorem vol_ball_ne_top (c : E3) (ρ : ℝ) : volume (ball c ρ) ≠ ⊤ := measure_ball_lt_top.ne

theorem vol_real_ball_pos (c : E3) {ρ : ℝ} (hρ : 0 < ρ) : 0 < volume.real (ball c ρ) :=
  ENNReal.toReal_pos (vol_ball_ne_zero c hρ) (vol_ball_ne_top c ρ)

theorem integrableOn_npot (S : Finset E3) (w : E3 → ℝ) (k : ℝ) (c : E3) (ρ : ℝ) :
    IntegrableOn (npot S w k) (ball c ρ) := by
  unfold npot
  refine Integrable.add ?_ (integrableOn_const (vol_ball_ne_top c ρ))
  exact integrable_finsetSum _ fun η _ => (integrableOn_inv_dist c η ρ).const_mul _

theorem setAverage_npot (S : Finset E3) (w : E3 → ℝ) (k : ℝ) (c : E3) {ρ : ℝ} (hρ : 0 < ρ) :
    ⨍ ξ in ball c ρ, npot S w k ξ = ∑ η ∈ S, w η * (⨍ ξ in ball c ρ, 1 / dist ξ η) + k := by
  have hv := vol_real_ball_pos c hρ
  have hi : ∀ η ∈ S, Integrable (fun ξ => w η * (1 / dist ξ η)) (volume.restrict (ball c ρ)) :=
    fun η _ => (integrableOn_inv_dist c η ρ).const_mul _
  unfold npot
  rw [setAverage_eq, integral_add (integrable_finsetSum _ hi)
    (integrableOn_const (vol_ball_ne_top c ρ)), integral_finsetSum _ hi, setIntegral_const]
  simp only [setAverage_eq, integral_const_mul, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun η _ => by ring
  · field_simp

/-- Mean value property away from the charges. -/
theorem setAverage_npot_eq (S : Finset E3) (w : E3 → ℝ) (k : ℝ) (c : E3) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ η ∈ S, ρ ≤ dist c η) : ⨍ ξ in ball c ρ, npot S w k ξ = npot S w k c := by
  rw [setAverage_npot S w k c hρ, npot]
  congr 1
  exact Finset.sum_congr rfl fun η hη => by rw [average_inv_dist_eq c η hρ (h η hη)]

theorem avg_term_le {w : ℝ} (hw : 0 ≤ w) (c η : E3) {ρ : ℝ} (hρ : 0 < ρ) :
    w * (⨍ ξ in ball c ρ, 1 / dist ξ η) ≤
      w * (1 / dist c η) + if η = c then w * (3 / (2 * ρ)) else 0 := by
  split_ifs with h
  · subst h
    have := mul_le_mul_of_nonneg_left (average_inv_dist_le' η η hρ) hw
    simpa using this
  · have := mul_le_mul_of_nonneg_left (average_inv_dist_le c η hρ (Ne.symm h)) hw
    simpa using this

/-- The average is at most the finite part at the centre plus the mean of the central charge. -/
theorem setAverage_npot_le (S : Finset E3) (w : E3 → ℝ) (hw : ∀ η, 0 ≤ w η) (k : ℝ) (c : E3)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ⨍ ξ in ball c ρ, npot S w k ξ ≤ npot S w k c + w c * (3 / (2 * ρ)) := by
  rw [setAverage_npot S w k c hρ, npot]
  have h1 := Finset.sum_le_sum fun η (_ : η ∈ S) => avg_term_le (hw η) c η hρ
  have h2 : ∑ η ∈ S, (if η = c then w η * (3 / (2 * ρ)) else 0) ≤ w c * (3 / (2 * ρ)) := by
    rw [Finset.sum_ite_eq' S c (fun η => w η * (3 / (2 * ρ)))]
    split_ifs
    · exact le_rfl
    · have := hw c; positivity
  rw [Finset.sum_add_distrib] at h1
  linarith

/-- A charge close to the centre lowers the average. -/
theorem setAverage_npot_le_sep (S : Finset E3) (w : E3 → ℝ) (hw : ∀ η, 1 ≤ w η) (k : ℝ) (c : E3)
    {ρ : ℝ} (hρ : 0 < ρ) {ζ : E3} (hζ : ζ ∈ S) (hζc : ζ ≠ c) :
    (⨍ ξ in ball c ρ, npot S w k ξ) + (1 / dist c ζ - 3 / (2 * ρ)) ≤
      npot S w k c + w c * (3 / (2 * ρ)) := by
  classical
  have hw0 : ∀ η, 0 ≤ w η := fun η => zero_le_one.trans (hw η)
  rw [setAverage_npot S w k c hρ, npot]
  have h1 := Finset.sum_le_sum fun η (_ : η ∈ S.erase ζ) => avg_term_le (hw0 η) c η hρ
  have h2 : ∑ η ∈ S.erase ζ, (if η = c then w η * (3 / (2 * ρ)) else 0) ≤ w c * (3 / (2 * ρ)) := by
    rw [Finset.sum_ite_eq' (S.erase ζ) c (fun η => w η * (3 / (2 * ρ)))]
    split_ifs
    · exact le_rfl
    · have := hw0 c; positivity
  rw [Finset.sum_add_distrib] at h1
  have h3 := average_inv_dist_le' c ζ hρ
  have h4 := average_inv_dist_le c ζ hρ (Ne.symm hζc)
  have h5 : 1 / dist c ζ - 3 / (2 * ρ) ≤
      w ζ * (1 / dist c ζ) - w ζ * (⨍ ξ in ball c ρ, 1 / dist ξ ζ) := by
    nlinarith [hw ζ]
  rw [← Finset.add_sum_erase S _ hζ, ← Finset.add_sum_erase S (fun η => w η * (1 / dist c η)) hζ]
  linarith

theorem setAverage_mono' {f g : E3 → ℝ} {c : E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : IntegrableOn f (ball c ρ)) (hg : IntegrableOn g (ball c ρ))
    (h : ∀ᵐ ξ, ξ ∈ ball c ρ → f ξ ≤ g ξ) :
    ⨍ ξ in ball c ρ, f ξ ≤ ⨍ ξ in ball c ρ, g ξ := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on_ae hf hg measurableSet_ball h)
    (inv_nonneg.2 (vol_real_ball_pos c hρ).le)

theorem setAverage_const' (c : E3) {ρ : ℝ} (hρ : 0 < ρ) (k : ℝ) : ⨍ _ in ball c ρ, k = k :=
  setAverage_const (vol_ball_ne_zero c hρ) (vol_ball_ne_top c ρ) k

theorem setAverage_add' {f g : E3 → ℝ} {c : E3} {ρ : ℝ}
    (hf : IntegrableOn f (ball c ρ)) (hg : IntegrableOn g (ball c ρ)) :
    ⨍ ξ in ball c ρ, (f ξ + g ξ) = (⨍ ξ in ball c ρ, f ξ) + ⨍ ξ in ball c ρ, g ξ := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hf hg, smul_add]

/-- The average of `k |ξ|²` over a ball around the origin is at most `k ρ²`. -/
theorem setAverage_sq_le {k ρ : ℝ} (hk : 0 ≤ k) (hρ : 0 < ρ) :
    ⨍ ξ in ball (0 : E3) ρ, k * ‖ξ‖ ^ 2 ≤ k * ρ ^ 2 := by
  rw [← setAverage_const' (0 : E3) hρ (k * ρ ^ 2)]
  refine setAverage_mono' hρ ((Continuous.continuousOn (by fun_prop)).integrableOn_compact
    (isCompact_closedBall (0 : E3) ρ) |>.mono_set ball_subset_closedBall)
    (integrableOn_const (vol_ball_ne_top _ _)) (Eventually.of_forall fun ξ hξ => ?_)
  have h1 : ‖ξ‖ < ρ := by simpa using hξ
  gcongr

theorem ae_notMem_finset (S : Finset E3) : ∀ᵐ ξ : E3, ξ ∉ S := by
  have : volume (S : Set E3) = 0 := S.finite_toSet.measure_zero volume
  simpa using measure_eq_zero_iff_ae_notMem.1 this

/-- The average of a nonnegative function over a ball of radius `1/2` inside `ball 0 2`. -/
theorem setAverage_le_64 {f : E3 → ℝ} {c : E3} (hc : ‖c‖ ≤ 1)
    (hf : IntegrableOn f (ball 0 2)) (h : ∀ᵐ ξ : E3, ξ ∈ ball (0 : E3) 2 → 0 ≤ f ξ) :
    ⨍ ξ in ball c (1 / 2), f ξ ≤ 64 * ⨍ ξ in ball (0 : E3) 2, f ξ := by
  have hsub : ball c (1 / 2) ⊆ ball (0 : E3) 2 := by
    apply ball_subset_ball'
    rw [dist_zero_right]; linarith
  have hv : volume.real (ball (0 : E3) 2) = 64 * volume.real (ball c (1 / 2)) := by
    have h1 := Measure.addHaar_ball (volume : Measure E3) (0 : E3) (r := 2) (by norm_num)
    have h2 := Measure.addHaar_ball (volume : Measure E3) c (r := 1 / 2) (by norm_num)
    rw [measureReal_def, measureReal_def, h1, h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    ring
  have h1 : ∫ ξ in ball c (1 / 2), f ξ ≤ ∫ ξ in ball (0 : E3) 2, f ξ := by
    refine setIntegral_mono_set hf ?_ hsub.eventuallyLE
    exact (ae_restrict_iff' measurableSet_ball).2 h
  have hp := vol_real_ball_pos c (ρ := 1 / 2) (by norm_num)
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hv, mul_inv]
  have : (volume.real (ball c (1 / 2)))⁻¹ * ∫ ξ in ball c (1 / 2), f ξ ≤
      (volume.real (ball c (1 / 2)))⁻¹ * ∫ ξ in ball (0 : E3) 2, f ξ :=
    mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
  linarith

theorem integrableOn_of_continuous {f : E3 → ℝ} (hf : Continuous f) (c : E3) (ρ : ℝ) :
    IntegrableOn f (ball c ρ) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall c ρ)).mono_set ball_subset_closedBall

end Jellium
