import Mathlib
/-! Lorentzian signature: linear algebra. -/
namespace Ring5
/-- `g` has Lorentzian signature: there is a frame `e` in which `g` is diagonal with exactly one entry `-1` and four entries `1`. -/
def Lorentzian (g : Fin 5 → Fin 5 → ℝ) : Prop :=
  ∃ (e : Fin 5 → Fin 5 → ℝ) (n : Fin 5), ∀ a b, ∑ i, ∑ j, e a i * g i j * e b j = if a = b then (if a = n then -1 else 1) else 0
/-- Necessary conditions for a symmetric `3 × 3` matrix to be negative semidefinite. -/
def Nsd (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop := M 0 0 ≤ 0 ∧ 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2 ∧ 0 ≤ M 0 0 * M 2 2 - M 0 2 ^ 2
theorem sig3 (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsHermitian) (hd : M.det < 0) (hn : ¬ Nsd M) :
    ∃ (e : Fin 3 → Fin 3 → ℝ) (n : Fin 3), ∀ a b, ∑ i, ∑ j, e a i * M i j * e b j = if a = b then (if a = n then -1 else 1) else 0 := by
  obtain ⟨l, hl⟩ : ∃ l : Fin 3 → ℝ, l = hM.eigenvalues := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → Fin 3 → ℝ, v = fun a i => hM.eigenvectorBasis a i := ⟨_, rfl⟩
  have hev : ∀ a i, ∑ j, M i j * v a j = l a * v a i := by
    intro a i
    have := congrFun (hM.mulVec_eigenvectorBasis a) i
    rw [hv, hl]; simpa [Matrix.mulVec, dotProduct] using this
  have hon : ∀ a b, ∑ i, v a i * v b i = if a = b then 1 else 0 := by
    intro a b
    have := orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal b a
    rw [hv]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, eq_comm (a := b)] at this
    exact this
  have hdet : M.det = l 0 * l 1 * l 2 := by
    rw [hM.det_eq_prod_eigenvalues, Fin.prod_univ_three, hl]; rfl
  have hq : ∀ a b, ∑ i, ∑ j, v a i * M i j * v b j = if a = b then l b else 0 := by
    intro a b
    have : ∀ i, ∑ j, v a i * M i j * v b j = l b * (v a i * v b i) := fun i => by
      rw [← mul_left_comm, ← hev b i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, hon]; split_ifs <;> simp
  -- the rows of `v` form an orthogonal matrix, hence also the columns
  have hM2 : ∀ i j, M i j = ∑ a, l a * v a i * v a j := by
    have h1 : (Matrix.of v) * (Matrix.of v).transpose = 1 := by
      ext a b; rw [Matrix.mul_apply, Matrix.one_apply]; exact hon a b
    have h2 : (Matrix.of v).transpose * (Matrix.of v) = 1 := mul_eq_one_comm.1 h1
    intro i j
    have h3 : ∀ k, ∑ a, v a k * v a j = if k = j then 1 else 0 := fun k => by
      have := congrFun (congrFun h2 k) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this; exact this
    calc M i j = ∑ k, M i k * (if k = j then 1 else 0) := by simp
      _ = ∑ k, ∑ a, M i k * v a k * v a j := Finset.sum_congr rfl fun k _ => by
          rw [← h3 k, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a, ∑ k, M i k * v a k * v a j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, hev]
  have hneg : ¬ (l 0 < 0 ∧ l 1 < 0 ∧ l 2 < 0) := by
    rintro ⟨h0, h1, h2⟩
    apply hn
    have p01 := mul_pos_of_neg_of_neg h0 h1
    have p02 := mul_pos_of_neg_of_neg h0 h2
    have p12 := mul_pos_of_neg_of_neg h1 h2
    have key : ∀ i, M 0 0 * M i i - M 0 i ^ 2 = l 0 * l 1 * (v 0 0 * v 1 i - v 1 0 * v 0 i) ^ 2 + l 0 * l 2 * (v 0 0 * v 2 i - v 2 0 * v 0 i) ^ 2
        + l 1 * l 2 * (v 1 0 * v 2 i - v 2 0 * v 1 i) ^ 2 := by
      intro i; rw [hM2 0 0, hM2 i i, hM2 0 i]; simp only [Fin.sum_univ_three]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hM2 0 0, Fin.sum_univ_three]
      have := mul_nonneg (neg_nonneg.2 h0.le) (sq_nonneg (v 0 0))
      have := mul_nonneg (neg_nonneg.2 h1.le) (sq_nonneg (v 1 0))
      have := mul_nonneg (neg_nonneg.2 h2.le) (sq_nonneg (v 2 0))
      linarith
    · rw [key 1]; positivity
    · rw [key 2]; positivity
  have hdl : l 0 * l 1 * l 2 < 0 := hdet ▸ hd
  have hex : ∃ n, ∀ a, if a = n then l a < 0 else 0 < l a := by
    have n0 : l 0 ≠ 0 := fun h => by simp [h] at hdl
    have n1 : l 1 ≠ 0 := fun h => by simp [h] at hdl
    have n2 : l 2 ≠ 0 := fun h => by simp [h] at hdl
    rcases lt_or_gt_of_ne n0 with h0 | h0 <;> rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2
    · exact absurd ⟨h0, h1, h2⟩ hneg
    · exact absurd (mul_pos (mul_pos_of_neg_of_neg h0 h1) h2) (not_lt.2 hdl.le)
    · exact absurd (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h0 h1) h2) (not_lt.2 hdl.le)
    · exact ⟨0, by intro a; fin_cases a <;> simpa⟩
    · exact absurd (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h0 h1) h2) (not_lt.2 hdl.le)
    · exact ⟨1, by intro a; fin_cases a <;> simpa⟩
    · exact ⟨2, by intro a; fin_cases a <;> simpa⟩
    · exact absurd (mul_pos (mul_pos h0 h1) h2) (not_lt.2 hdl.le)
  obtain ⟨n, hn'⟩ := hex
  have hne : ∀ a, l a ≠ 0 := fun a => by have := hn' a; split_ifs at this; exacts [this.ne, this.ne']
  refine ⟨fun a i => (√|l a|)⁻¹ * v a i, n, fun a b => ?_⟩
  have : ∑ i, ∑ j, (√|l a|)⁻¹ * v a i * M i j * ((√|l b|)⁻¹ * v b j) = (√|l a|)⁻¹ * (√|l b|)⁻¹ * ∑ i, ∑ j, v a i * M i j * v b j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, hq]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl, ← mul_inv, Real.mul_self_sqrt (abs_nonneg _)]
    have := hn' a
    have h0 := hne a
    split_ifs at this ⊢
    · rw [abs_of_neg this]; field_simp
    · rw [abs_of_pos this]; field_simp
  · rw [if_neg hab, if_neg hab, mul_zero]
/-- Block form: a `3 × 3` block of signature `(-,+,+)` and two positive directions. -/
theorem sig5 (g : Fin 5 → Fin 5 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (p r : ℝ) (hp : 0 < p) (hr : 0 < r)
    (hg : g = fun i j => !![M 0 0, M 0 1, M 0 2, 0, 0; M 1 0, M 1 1, M 1 2, 0, 0; M 2 0, M 2 1, M 2 2, 0, 0; 0, 0, 0, p, 0; 0, 0, 0, 0, r] i j)
    (hM : M.IsHermitian) (hd : M.det < 0) (hn : ¬ Nsd M) : Lorentzian g := by
  obtain ⟨e, n, h⟩ := sig3 M hM hd hn
  have sp : (√p)⁻¹ * p * (√p)⁻¹ = 1 := by
    have : √p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    field_simp; rw [Real.sq_sqrt hp.le]
  have sr : (√r)⁻¹ * r * (√r)⁻¹ = 1 := by
    have : √r ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    field_simp; rw [Real.sq_sqrt hr.le]
  refine ⟨fun a i => !![e 0 0, e 0 1, e 0 2, 0, 0; e 1 0, e 1 1, e 1 2, 0, 0; e 2 0, e 2 1, e 2 2, 0, 0; 0, 0, 0, (√p)⁻¹, 0; 0, 0, 0, 0, (√r)⁻¹] a i, ![0, 1, 2] n, fun a b => ?_⟩
  simp only [Fin.sum_univ_three] at h
  subst hg
  fin_cases a <;> fin_cases b
  · have := h 0 0; fin_cases n <;> simp [Fin.sum_univ_five] at this ⊢ <;> linarith
  · have := h 0 1; fin_cases n <;> simp [Fin.sum_univ_five] at this ⊢ <;> linarith
  · have := h 0 2; fin_cases n <;> simp [Fin.sum_univ_five] at this ⊢ <;> linarith
  · simp [Fin.sum_univ_five]
  · simp [Fin.sum_univ_five]
  · have := h 1 0; fin_cases n <;> simp [Fin.sum_univ_five] at this ⊢ <;> linarith
  · have := h 1 1; fin_cases n <;> simp [Fin.sum_univ_five] at this ⊢ <;> linarith
  · have := h 1 2; fin_cases n <;> simp [Fin.sum_univ_five] at this ⊢ <;> linarith
  · simp [Fin.sum_univ_five]
  · simp [Fin.sum_univ_five]
  · have := h 2 0; fin_cases n <;> simp [Fin.sum_univ_five] at this ⊢ <;> linarith
  · have := h 2 1; fin_cases n <;> simp [Fin.sum_univ_five] at this ⊢ <;> linarith
  · have := h 2 2; fin_cases n <;> simp [Fin.sum_univ_five] at this ⊢ <;> linarith
  · simp [Fin.sum_univ_five]
  · simp [Fin.sum_univ_five]
  · simp [Fin.sum_univ_five]
  · simp [Fin.sum_univ_five]
  · simp [Fin.sum_univ_five]
  · fin_cases n <;> simp [Fin.sum_univ_five] <;> exact sp
  · simp [Fin.sum_univ_five]
  · simp [Fin.sum_univ_five]
  · simp [Fin.sum_univ_five]
  · simp [Fin.sum_univ_five]
  · simp [Fin.sum_univ_five]
  · fin_cases n <;> simp [Fin.sum_univ_five] <;> exact sr
/-- Along a continuous path of symmetric matrices with negative determinant the property `Nsd` does not change. -/
theorem nsd_path (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ t, (M t).IsHermitian) (hc : ∀ i j, ContinuousOn (fun t => M t i j) (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det < 0) (h0 : 0 < M 0 2 2) : ¬ Nsd (M 1) := by
  have hdet : ∀ t, (M t).det = M t 0 0 * (M t 1 1 * M t 2 2 - M t 1 2 ^ 2) - M t 0 1 * (M t 0 1 * M t 2 2 - M t 1 2 * M t 0 2) + M t 0 2 * (M t 0 1 * M t 1 2 - M t 1 1 * M t 0 2) := by
    intro t
    have h10 := (hs t).apply 0 1
    have h20 := (hs t).apply 0 2
    have h21 := (hs t).apply 1 2
    simp only [star_trivial] at h10 h20 h21
    rw [Matrix.det_fin_three, h10, h20, h21]; ring
  have strict : ∀ t ∈ Set.Icc (0 : ℝ) 1, Nsd (M t) → M t 0 0 < 0 ∧ 0 < M t 0 0 * M t 1 1 - M t 0 1 ^ 2 ∧ 0 < M t 0 0 * M t 2 2 - M t 0 2 ^ 2 := by
    rintro t ht ⟨h1, h2, h3⟩
    have d := hd t ht
    rw [hdet t] at d
    have a0 : M t 0 0 ≠ 0 := by
      intro h
      rw [h] at h2 h3 d
      have e1 : M t 0 1 = 0 := by nlinarith [sq_nonneg (M t 0 1)]
      have e2 : M t 0 2 = 0 := by nlinarith [sq_nonneg (M t 0 2)]
      rw [e1, e2] at d; norm_num at d
    have a1 : M t 0 0 < 0 := lt_of_le_of_ne h1 a0
    have key : M t 0 0 * (M t 0 0 * (M t 1 1 * M t 2 2 - M t 1 2 ^ 2) - M t 0 1 * (M t 0 1 * M t 2 2 - M t 1 2 * M t 0 2) + M t 0 2 * (M t 0 1 * M t 1 2 - M t 1 1 * M t 0 2))
        = (M t 0 0 * M t 1 1 - M t 0 1 ^ 2) * (M t 0 0 * M t 2 2 - M t 0 2 ^ 2) - (M t 0 0 * M t 1 2 - M t 0 1 * M t 0 2) ^ 2 := by ring
    have pos := mul_pos_of_neg_of_neg a1 d
    rw [key] at pos
    have pos' : 0 < (M t 0 0 * M t 1 1 - M t 0 1 ^ 2) * (M t 0 0 * M t 2 2 - M t 0 2 ^ 2) := by linarith [sq_nonneg (M t 0 0 * M t 1 2 - M t 0 1 * M t 0 2)]
    refine ⟨a1, lt_of_le_of_ne h2 fun h => ?_, lt_of_le_of_ne h3 fun h => ?_⟩
    · rw [← h, zero_mul] at pos'; exact lt_irrefl _ pos'
    · rw [← h, mul_zero] at pos'; exact lt_irrefl _ pos'
  intro hN
  -- continuous functions on the unit interval
  let I := Set.Icc (0 : ℝ) 1
  have cc : ∀ i j, Continuous fun t : I => M t i j := fun i j => continuousOn_iff_continuous_restrict.1 (hc i j)
  let S : Set I := {t | Nsd (M t)}
  have hcl : IsClosed S := by
    have : S = {t : I | M t 0 0 ≤ 0} ∩ ({t : I | 0 ≤ M t 0 0 * M t 1 1 - M t 0 1 ^ 2} ∩ {t : I | 0 ≤ M t 0 0 * M t 2 2 - M t 0 2 ^ 2}) := rfl
    rw [this]
    exact (isClosed_le (cc 0 0) continuous_const).inter ((isClosed_le continuous_const (((cc 0 0).mul (cc 1 1)).sub ((cc 0 1).pow 2))).inter
      (isClosed_le continuous_const (((cc 0 0).mul (cc 2 2)).sub ((cc 0 2).pow 2))))
  have hop : IsOpen S := by
    have : S = {t : I | M t 0 0 < 0} ∩ ({t : I | 0 < M t 0 0 * M t 1 1 - M t 0 1 ^ 2} ∩ {t : I | 0 < M t 0 0 * M t 2 2 - M t 0 2 ^ 2}) := by
      ext t; exact ⟨fun h => strict t t.2 h, fun h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩⟩
    rw [this]
    exact (isOpen_lt (cc 0 0) continuous_const).inter ((isOpen_lt continuous_const (((cc 0 0).mul (cc 1 1)).sub ((cc 0 1).pow 2))).inter
      (isOpen_lt continuous_const (((cc 0 0).mul (cc 2 2)).sub ((cc 0 2).pow 2))))
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  rcases isClopen_iff.1 ⟨hcl, hop⟩ with h | h
  · have : (⟨1, by constructor <;> norm_num⟩ : I) ∈ S := hN
    rw [h] at this; exact this
  · have h2 : (⟨0, by constructor <;> norm_num⟩ : I) ∈ S := by rw [h]; trivial
    have h3 : Nsd (M 0) := h2
    have h4 := strict 0 (by constructor <;> norm_num) h3
    have := mul_neg_of_neg_of_pos h4.1 h0
    linarith [h4.2.2, sq_nonneg (M 0 0 2)]
end Ring5
