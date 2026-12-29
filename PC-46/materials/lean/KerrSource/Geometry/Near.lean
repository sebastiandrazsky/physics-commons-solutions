import KerrSource.Statement

/-! # The one tool behind `chart_near`, `gpre_near`, `near_mink`; near-Minkowski metrics are Lorentzian; `ricci_congr`. -/

open scoped Matrix ContDiff MatrixOrder

namespace KerrPerfectFluid

/-- A continuous expression that vanishes along a compact family is uniformly small near it. -/
theorem compact_near {X W V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace W] [NormedAddCommGroup V]
    {K : Set X} (hK : IsCompact K) {w0 : X → W} (hw : ContinuousOn w0 K) {O : Set (X × W)} (hO : IsOpen O)
    {T : X × W → V} (hT : ContinuousOn T O) (h0 : ∀ x ∈ K, (x, w0 x) ∈ O ∧ T (x, w0 x) = 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ε > 0, ∀ x ∈ K, ∀ w, dist w (w0 x) ≤ ε → (x, w) ∈ O ∧ ‖T (x, w)‖ < κ := by
  have hS : IsOpen (O ∩ T ⁻¹' Metric.ball 0 κ) := hT.isOpen_inter_preimage hO Metric.isOpen_ball
  have hC : IsCompact ((fun x => (x, w0 x)) '' K) := hK.image_of_continuousOn (continuousOn_id.prodMk hw)
  obtain ⟨r, hr, hsub⟩ := hC.exists_thickening_subset_open hS (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(h0 x hx).1, by simp [(h0 x hx).2, hκ]⟩)
  refine ⟨r / 2, by positivity, fun x hx w hd => ?_⟩
  have hm : (x, w) ∈ Metric.thickening r ((fun x => (x, w0 x)) '' K) :=
    Metric.mem_thickening_iff.mpr ⟨(x, w0 x), ⟨x, hx, rfl⟩, by
      rw [Prod.dist_eq, dist_self]; exact max_lt hr (by linarith)⟩
  have := hsub hm
  exact ⟨this.1, by simpa using this.2⟩

theorem ricci_congr {g g' : Space → Components} {x : Space} (h : g =ᶠ[nhds x] g') : ricci g x = ricci g' x := by
  have sc : ∀ {f f' : Space → ℝ} {y : Space} (i : Fin 4), f =ᶠ[nhds y] f' →
      stationaryPartial i f y = stationaryPartial i f' y := by
    intro f f' y i hf
    refine Fin.cases rfl (fun j => ?_) i
    show fderiv ℝ f y _ = fderiv ℝ f' y _
    rw [hf.fderiv_eq]
  have hc : ∀ᶠ y in nhds x, ∀ k i j, christoffel g y k i j = christoffel g' y k i j := by
    filter_upwards [h.eventuallyEq_nhds] with y hy k i j
    have e : ∀ a b, (fun y => g y a b) =ᶠ[nhds y] fun y => g' y a b := fun a b => hy.mono fun z hz => by
      show g z a b = g' z a b; rw [hz]
    simp only [christoffel, hy.self_of_nhds, sc _ (e _ _)]
  have e : ∀ k i j, (fun y => christoffel g y k i j) =ᶠ[nhds x] fun y => christoffel g' y k i j :=
    fun k i j => hc.mono fun y hy => hy k i j
  funext i j
  simp only [ricci, hc.self_of_nhds, sc _ (e _ _ _)]

/-- Cholesky: a symmetric matrix with `g₀₀ < 0` and positive definite Schur complement is Lorentzian. -/
theorem lorentzian_of_schur {g : Components} (hs : gᵀ = g) (h0 : g 0 0 < 0)
    (hp : (Matrix.of fun i j : Fin 3 => g i.succ j.succ - g i.succ 0 * g 0 j.succ / g 0 0).PosDef) : lorentzian g := by
  set S := Matrix.of fun i j : Fin 3 => g i.succ j.succ - g i.succ 0 * g 0 j.succ / g 0 0 with hS
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  have hBd : B.det ≠ 0 := by
    intro h; have := hp.det_pos; rw [hB, Matrix.star_eq_conjTranspose, Matrix.det_mul, h, mul_zero] at this; exact lt_irrefl _ this
  set n := Real.sqrt (-g 0 0) with hn
  have hn0 : 0 < n := Real.sqrt_pos.mpr (by linarith)
  have hn2 : n * n = -g 0 0 := Real.mul_self_sqrt (by linarith)
  refine ⟨Matrix.of fun i j => Fin.cases (-g 0 j / n) (fun a => Fin.cases 0 (fun b => B a b) j) i, ?_, ?_⟩
  · rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have e : (-g 0 0 / n) ≠ 0 := div_ne_zero (by linarith [h0]) hn0.ne'
    simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Fin.val_zero, pow_zero, one_mul]
    exact mul_ne_zero e hBd
  · have hSe : ∀ a b : Fin 3, ∑ c, B c a * B c b = g a.succ b.succ - g a.succ 0 * g 0 b.succ / g 0 0 := by
      intro a b
      have := congrFun (congrFun hB a) b
      rw [hS] at this
      simp only [Matrix.of_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial] at this
      exact this.symm
    have hsy : ∀ a b, g a b = g b a := fun a b => congrFun (congrFun hs b) a
    have hg : g 0 0 ≠ 0 := h0.ne
    have hq : ∀ u v : ℝ, -(-u / n) * (-v / n) = u * v / g 0 0 := by
      intro u v
      have : g 0 0 = -(n * n) := by linarith
      rw [this]; field_simp
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [minkowski, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_succ (n := 3),
      Fin.cases_zero, Fin.cases_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    have e3 : ∀ a : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) a = 1 := fun a => by fin_cases a <;> rfl
    simp only [e3, one_mul]
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
      simp only [Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    · linear_combination -hq (g 0 0) (g 0 0) - (by field_simp : g 0 0 * g 0 0 / g 0 0 = g 0 0)
    · linear_combination -hq (g 0 0) (g 0 b.succ) - (by field_simp : g 0 0 * g 0 b.succ / g 0 0 = g 0 b.succ)
    · rw [hsy a.succ 0]
      linear_combination -hq (g 0 a.succ) (g 0 0) - (by field_simp : g 0 a.succ * g 0 0 / g 0 0 = g 0 a.succ)
    · rw [hSe a b, hsy a.succ 0]
      linear_combination -hq (g 0 a.succ) (g 0 b.succ)

end KerrPerfectFluid
