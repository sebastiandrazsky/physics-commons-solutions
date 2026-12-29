import KerrSource.Geometry.SourceDefs

/-! Algebra near Minkowski. -/

open scoped BigOperators Matrix ContDiff NNReal Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Data

private theorem NearMink_det {A : Components} {s : Fin 4 → ℝ} (hs : ∀ i, |s i| = 1)
    (h : ∀ i j, |A i j - (Matrix.diagonal s : Components) i j| ≤ 1 / 20) : A.det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
  have h1 : ∑ j ∈ Finset.univ.erase k, ‖A k j‖ ≤ (Finset.univ.erase k).card • (1 / 20 : ℝ) := by
    refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
    have := h k j
    rw [Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hj).symm, sub_zero] at this
    exact this
  have h2 : (Finset.univ.erase k : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k)]; rfl
  rw [h2] at h1
  have h3 := h k k
  rw [Matrix.diagonal_apply_eq] at h3
  have h4 := abs_sub_abs_le_abs_sub (s k) (A k k)
  rw [abs_sub_comm (s k), hs] at h4
  rw [Real.norm_eq_abs (A k k)]
  refine lt_of_le_of_lt h1 ?_
  norm_num
  linarith

/-- An explicit constant: the later modules assume only `κ ≤ 1/100` and cannot use the unspecified `κ`
of `near_mink`. -/
theorem det_J_ne {J : Components} (h : ∀ i j, |J i j - (1 : Components) i j| ≤ 1 / 100) : J.det ≠ 0 := by
  refine NearMink_det (s := fun _ => 1) (fun _ => abs_one) fun i j => ?_
  rw [Matrix.diagonal_one]
  exact (h i j).trans (by norm_num)

theorem det_G_ne {G : Components} (h : ∀ i j, |G i j - minkowski i j| ≤ 1 / 100) : G.det ≠ 0 := by
  refine NearMink_det (s := ![-1, 1, 1, 1]) (fun i => by fin_cases i <;> simp) fun i j => ?_
  exact (h i j).trans (by norm_num)

private theorem NearMink_quad {E : Fin 3 → Fin 3 → ℝ} {c : ℝ} (h : ∀ i j, |E i j| ≤ c) (x : Fin 3 → ℝ) :
    -(3 * c * ∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * (E i j * x j) := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0 0)
  have h1 : |∑ i, ∑ j, x i * (E i j * x j)| ≤ ∑ i, ∑ j, c * (|x i| * |x j|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    calc |x i| * (|E i j| * |x j|) = |E i j| * (|x i| * |x j|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h i j) (by positivity)
  have h2 : ∑ i, ∑ j, c * (|x i| * |x j|) = c * (∑ i, |x i|) ^ 2 := by
    simp only [Fin.sum_univ_three]; ring
  have h3 : (∑ i, |x i|) ^ 2 ≤ 3 * ∑ i, x i ^ 2 := by
    simp only [Fin.sum_univ_three]
    rw [← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2)]
    nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 0| - |x 2|), sq_nonneg (|x 1| - |x 2|)]
  have h4 := (abs_le.mp h1).1
  rw [h2] at h4
  nlinarith [mul_le_mul_of_nonneg_left h3 hc]

private theorem NearMink_eta : ∀ i j : Fin 3, minkowski i.succ j.succ = if i = j then 1 else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [minkowski, Matrix.diagonal]

/-- Everything that is needed about a symmetric matrix within `1/20` of Minkowski. -/
private theorem NearMink_sym {H : Components} (hs : Hᵀ = H) (h : ∀ i j, |H i j - minkowski i j| ≤ 1 / 20) :
    lorentzian H ∧ H 0 0 < 0 ∧ ∀ u : Vector, metricPair H u u = -1 → (H *ᵥ u) 0 < 0 → 0 < u 0 := by
  have h00 : |H 0 0 + 1| ≤ 1 / 20 := by simpa [minkowski] using h 0 0
  have h0 : H 0 0 ≤ -(19 / 20) := by linarith [(abs_le.mp h00).2]
  have hi : ∀ i : Fin 3, |H i.succ 0| ≤ 1 / 20 := fun i => by
    have := h i.succ 0
    rwa [minkowski, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i), sub_zero] at this
  have hj : ∀ i : Fin 3, H 0 i.succ = H i.succ 0 := fun i => congrFun (congrFun hs i.succ) 0
  have hE : ∀ i j : Fin 3, |H i.succ j.succ - if i = j then 1 else 0| ≤ 1 / 20 := fun i j => by
    rw [← NearMink_eta]; exact h _ _
  have hsum : ∀ (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ), ∑ i, ∑ j, x i * (E i j * x j)
      = ∑ i, x i ^ 2 + ∑ i, ∑ j, x i * ((E i j - if i = j then 1 else 0) * x j) := by
    intro E x
    simp [Fin.sum_univ_three]; ring
  refine ⟨lorentzian_of_schur hs (by linarith) ?_, by linarith, ?_⟩
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      rw [hj, hj, show H j.succ i.succ = H i.succ j.succ from congrFun (congrFun hs i.succ) j.succ]
      ring
    · have hpos : 0 < ∑ i, x i ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by
          have : x i ≠ 0 := hi
          positivity⟩
      have e : star x ⬝ᵥ (Matrix.of (fun i j : Fin 3 => H i.succ j.succ - H i.succ 0 * H 0 j.succ / H 0 0) *ᵥ x)
          = ∑ i, ∑ j, x i * ((H i.succ j.succ - H i.succ 0 * H 0 j.succ / H 0 0) * x j) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Pi.star_apply, star_trivial]
      rw [e, hsum]
      have hq := NearMink_quad (c := 1 / 10)
        (E := fun i j => (H i.succ j.succ - H i.succ 0 * H 0 j.succ / H 0 0) - if i = j then 1 else 0) (fun i j => by
          have a1 : |H i.succ 0 * H 0 j.succ / H 0 0| ≤ 1 / 20 := by
            rw [abs_div, abs_mul, hj, div_le_iff₀ (abs_pos.mpr (by linarith)), abs_of_neg (by linarith : H 0 0 < 0)]
            have := mul_le_mul (hi i) (hi j) (abs_nonneg _) (by norm_num)
            nlinarith
          have a2 := abs_sub (H i.succ j.succ - if i = j then 1 else 0) (H i.succ 0 * H 0 j.succ / H 0 0)
          have a3 := hE i j
          rw [show (H i.succ j.succ - H i.succ 0 * H 0 j.succ / H 0 0) - (if i = j then (1:ℝ) else 0)
            = (H i.succ j.succ - if i = j then 1 else 0) - H i.succ 0 * H 0 j.succ / H 0 0 by ring]
          linarith) x
      linarith
  · intro u hu hneg
    by_contra hle
    push Not at hle
    set x : Fin 3 → ℝ := fun i => u i.succ with hx
    have e0 : (H *ᵥ u) 0 = H 0 0 * u 0 + ∑ i, H i.succ 0 * x i := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), hj, hx]
    have e1 : metricPair H u u = u 0 * (H *ᵥ u) 0 + (u 0 * ∑ i, H i.succ 0 * x i)
        + ∑ i, ∑ j, x i * (H i.succ j.succ * x j) := by
      rw [e0]
      simp only [metricPair, Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 3), hj, hx]
      simp only [Fin.sum_univ_three]
      ring
    have hq := NearMink_quad (c := 1 / 20) hE x
    rw [hsum, hu] at e1
    set S := ∑ i, H i.succ 0 * x i with hS
    have hSb : S ^ 2 ≤ 1 / 100 * ∑ i, x i ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 3 => H i.succ 0) x
      have h2 : ∑ i : Fin 3, H i.succ 0 ^ 2 ≤ 1 / 100 := by
        have : ∀ i : Fin 3, H i.succ 0 ^ 2 ≤ 1 / 400 := fun i => by
          rw [← sq_abs]; nlinarith [hi i, abs_nonneg (H i.succ 0)]
        simp only [Fin.sum_univ_three]
        linarith [this 0, this 1, this 2]
      exact this.trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [e0] at hneg e1
    -- `S < 0`, `|u 0| ≤ (20/19) |S|`
    have p0 : 0 ≤ H 0 0 * u 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith) hle
    have p1 : 0 ≤ u 0 * (H 0 0 * u 0 + S) := mul_nonneg_of_nonpos_of_nonpos hle hneg.le
    have p2 : 0 ≤ u 0 * S := mul_nonneg_of_nonpos_of_nonpos hle (by linarith)
    have p3 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith

private theorem NearMink_cont {X : Type*} [TopologicalSpace X] {f g : X → Components} {x : X} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : ContinuousAt (fun p => (f p)ᵀ * g p * f p) x := by
  have hf' : ∀ i j, ContinuousAt (fun p => f p i j) x := fun i j => continuousAt_pi.mp (continuousAt_pi.mp hf i) j
  have hg' : ∀ i j, ContinuousAt (fun p => g p i j) x := fun i j => continuousAt_pi.mp (continuousAt_pi.mp hg i) j
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact tendsto_finsetSum _ fun k _ => (tendsto_finsetSum _ fun l _ => (hf' l i).mul (hg' l k)).mul (hf' k j)

set_option maxHeartbeats 1000000 in
theorem near_mink : ∃ κ > 0, κ ≤ 1 / 100 ∧ ∀ J G : Components, Gᵀ = G → (∀ i j, |J i j - (1 : Components) i j| ≤ κ) →
    (∀ i j, |G i j - minkowski i j| ≤ κ) → J.det ≠ 0 ∧ G.det ≠ 0 ∧ lorentzian ((J⁻¹)ᵀ * G * J⁻¹) ∧
      ((J⁻¹)ᵀ * G * J⁻¹) 0 0 < 0 ∧ ((J⁻¹)ᵀ * G * J⁻¹)⁻¹ 0 0 < 0 ∧
      ∀ u : Vector, metricPair ((J⁻¹)ᵀ * G * J⁻¹) u u = -1 → (((J⁻¹)ᵀ * G * J⁻¹) *ᵥ u) 0 < 0 → 0 < u 0 := by
  have hinv : ∀ A : Components, A.det ≠ 0 → ContinuousAt (fun B : Components => B⁻¹) A := fun A hA =>
    continuousAt_matrix_inv A (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA)
  have m2 : minkowski * minkowski = 1 := by
    rw [minkowski, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i <;> simp
  have mi : minkowski⁻¹ = minkowski := Matrix.inv_eq_left_inv m2
  have md : minkowski.det ≠ 0 := det_G_ne fun i j => by simp
  have c1 : ContinuousAt (fun p : Components × Components => (p.1⁻¹)ᵀ * p.2 * p.1⁻¹) (1, minkowski) := by
    have a : ContinuousAt (fun p : Components × Components => p.1⁻¹) (1, minkowski) :=
      ContinuousAt.comp (g := fun B : Components => B⁻¹) (hinv 1 (by simp)) continuousAt_fst
    exact NearMink_cont a continuousAt_snd
  have v1 : ((1 : Components)⁻¹)ᵀ * minkowski * (1 : Components)⁻¹ = minkowski := by simp
  have c2 : ContinuousAt (fun p : Components × Components => ((p.1⁻¹)ᵀ * p.2 * p.1⁻¹)⁻¹) (1, minkowski) :=
    ContinuousAt.comp (g := fun B : Components => B⁻¹) (hinv _ (by simpa [v1] using md)) c1
  have t1 := c1.tendsto
  have t2 := c2.tendsto
  simp only [v1, mi] at t1 t2
  have ev1 : ∀ᶠ p : Components × Components in nhds (1, minkowski),
      ∀ i j, |((p.1⁻¹)ᵀ * p.2 * p.1⁻¹) i j - minkowski i j| ≤ 1 / 20 := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    have := ((continuous_id.matrix_elem i j).tendsto minkowski).comp t1
    filter_upwards [Metric.tendsto_nhds.mp this (1 / 20) (by norm_num)] with p hp
    exact (Real.dist_eq _ _ ▸ hp).le
  have ev2 : ∀ᶠ p : Components × Components in nhds (1, minkowski),
      ((p.1⁻¹)ᵀ * p.2 * p.1⁻¹)⁻¹ 0 0 < 0 := by
    have := ((continuous_id.matrix_elem 0 0).tendsto minkowski).comp t2
    exact this.eventually_lt_const (by simp [minkowski])
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (ev1.and ev2)
  refine ⟨min (r / 2) (1 / 100), by positivity, min_le_right _ _, fun J G hG hJ hG' => ?_⟩
  have near : dist (J, G) ((1 : Components), minkowski) < r := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun i => (dist_pi_le_iff (by positivity)).mpr
        fun j => ?_) (half_lt_self hr)
      exact (Real.dist_eq _ _).le.trans ((hJ i j).trans (min_le_left _ _))
    · refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun i => (dist_pi_le_iff (by positivity)).mpr
        fun j => ?_) (half_lt_self hr)
      exact (Real.dist_eq _ _).le.trans ((hG' i j).trans (min_le_left _ _))
  obtain ⟨g1, g2⟩ := hb near
  have hs : ((J⁻¹)ᵀ * G * J⁻¹)ᵀ = (J⁻¹)ᵀ * G * J⁻¹ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hG, Matrix.mul_assoc]
  obtain ⟨l1, l2, l3⟩ := NearMink_sym hs g1
  exact ⟨det_J_ne fun i j => (hJ i j).trans (min_le_right _ _),
    det_G_ne fun i j => (hG' i j).trans (min_le_right _ _), l1, l2, g2, l3⟩

end Data

end

end KerrPerfectFluid
