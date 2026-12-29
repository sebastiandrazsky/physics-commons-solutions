import KerrSource.Statement

/-! A smooth map that is `C¹`-close to the identity is a diffeomorphism; connectedness of ball and exterior. -/

open scoped ContDiff NNReal

namespace KerrPerfectFluid

theorem near_id_diffeo {Ψ : Space → Space} (h : ContDiff ℝ ∞ Ψ) {κ : ℝ≥0} (hκ : κ < 1)
    (hb : ∀ x, ‖fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ Space‖ ≤ κ) :
    ∃ e : Space ≃ₜ Space, (∀ x, e x = Ψ x) ∧ ContDiff ℝ ∞ e.symm := by
  have hd : ∀ x, HasFDerivAt Ψ (fderiv ℝ Ψ x) x := fun x => (h.differentiable (by simp) x).hasFDerivAt
  have ha : ApproximatesLinearOn Ψ ((ContinuousLinearEquiv.refl ℝ Space : Space ≃L[ℝ] Space) : Space →L[ℝ] Space)
      Set.univ κ := by
    refine ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.mpr ?_
    refine convex_univ.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun x => fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ Space) (fun x _ => ?_) (fun x _ => hb x)
    exact ((hd x).sub (ContinuousLinearMap.id ℝ Space).hasFDerivAt).hasFDerivWithinAt
  have hN : Subsingleton Space ∨ κ < ‖((ContinuousLinearEquiv.refl ℝ Space).symm : Space →L[ℝ] Space)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℝ Space).symm : Space →L[ℝ] Space)‖₊ = 1 := by
      ext; exact ContinuousLinearMap.norm_id
    rw [this, inv_one]; exact hκ
  let e := ha.toHomeomorph Ψ hN
  have he : ∀ x, e x = Ψ x := fun x => rfl
  -- the derivative is invertible
  have hinv : ∀ x, ∃ L : Space ≃L[ℝ] Space, (L : Space →L[ℝ] Space) = fderiv ℝ Ψ x := by
    intro x
    have h1 : ‖ContinuousLinearMap.id ℝ Space - fderiv ℝ Ψ x‖ < 1 := by
      rw [norm_sub_rev]; exact lt_of_le_of_lt (hb x) (by exact_mod_cast hκ)
    let u := Units.oneSub (ContinuousLinearMap.id ℝ Space - fderiv ℝ Ψ x) h1
    refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ Space u, ?_⟩
    ext v
    simp [u]
  choose L hL using hinv
  refine ⟨e, he, e.contDiff_symm (f₀' := L) (fun x => ?_) (by exact h)⟩
  rw [hL]; exact hd x

/-- Squared Euclidean length. -/
def sq (x : Space) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

theorem ball_connected : IsConnected {x : Space | sq x < 1} := by
  refine ⟨⟨0, by simp [sq]⟩, Convex.isPreconnected ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, sq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  have e : b = 1 - a := by linarith
  subst e
  set X := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 with hX
  set Y := y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 with hY
  have k : a * X + (1 - a) * Y < 1 := by
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h (sub_pos.mpr hx), mul_nonneg hb (sub_nonneg.mpr hy.le)]
  have e : (a * x 0 + (1 - a) * y 0) ^ 2 + (a * x 1 + (1 - a) * y 1) ^ 2 + (a * x 2 + (1 - a) * y 2) ^ 2
      = a * X + (1 - a) * Y - a * (1 - a) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
    rw [hX, hY]; ring
  rw [e]
  have := mul_nonneg (mul_nonneg ha hb) (by positivity : 0 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2)
  linarith

theorem ball_compact : IsCompact {x : Space | sq x ≤ 1} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by unfold sq; fun_prop) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Set.mem_ofPred_eq, sq] at hx
  intro i
  rw [Real.norm_eq_abs]
  have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  have h2 : x 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  fin_cases i
  · exact (sq_le_one_iff_abs_le_one _).mp h0
  · exact (sq_le_one_iff_abs_le_one _).mp h1
  · exact (sq_le_one_iff_abs_le_one _).mp h2

theorem exterior_connected : IsConnected {x : Space | 1 < sq x} := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num
  have h1 : IsConnected (Set.Ioi (1:ℝ) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_Ioi.prod (isConnected_sphere hr 0 zero_le_one)
  have h2 := h1.image (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (fun i => p.1 * p.2 i : Space)) (by fun_prop)
  convert h2 using 1
  have hs : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 = sq (fun i => v i) := by
    intro v; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq]
  ext x
  constructor
  · intro hx
    simp only [Set.mem_ofPred_eq] at hx
    set r := Real.sqrt (sq x) with hr
    have hr2 : r ^ 2 = sq x := Real.sq_sqrt (by linarith)
    have hr1 : 1 < r := by rw [hr]; exact Real.lt_sqrt_of_sq_lt (by simpa using hx)
    refine ⟨(r, WithLp.toLp 2 (fun i => x i / r)), ⟨hr1, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
      rw [hs]
      have hr0 : r ≠ 0 := by positivity
      simp only [sq] at hr2 ⊢
      field_simp; linarith
    · funext i; simp; field_simp
  · rintro ⟨⟨r, v⟩, ⟨hr1, hv⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hv
    have h3 := hs v
    rw [hv] at h3
    simp only [Set.mem_Ioi] at hr1
    simp only [sq] at h3
    simp only [Set.mem_ofPred_eq, sq]
    rw [show (r * v 0) ^ 2 + (r * v 1) ^ 2 + (r * v 2) ^ 2 = r ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) by ring, ← h3]
    nlinarith

end KerrPerfectFluid
