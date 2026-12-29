import KerrSource.Core.Fold.Taylor

/-! # Tools for the adapted path: the truncated algebra -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

/-! ## `Tr`: the part without `κ`, coefficients of `κ^.` -/

section tr

variable {N n : ℕ} {E E' : Type} [NormedCommRing E] [NormedAlgebra ℝ E] [NormedCommRing E'] [NormedAlgebra ℝ E']

def K00 (N : ℕ) (q : Ix) : Prop := q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N
instance (N : ℕ) (q : Ix) : Decidable (K00 N q) := by unfold K00; infer_instance
theorem K00.live {N : ℕ} {q : Ix} (h : K00 N q) : live N q := ⟨by rw [h.1, h.2.1]; norm_num, h.2.2⟩
theorem mem_liveS {N : ℕ} {q : Ix} : q ∈ liveS N ↔ live N q := by
  simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨⟨by have := h.1; omega, by have := h.1; omega, h.2⟩, h⟩⟩

theorem anti_sum {M : Type} [AddCommMonoid M] (i j k : ℕ) (h : Ix × Ix → M) (h0 : ∀ p, p.1.1 ≠ 0 ∨ p.1.2.1 ≠ 0 → h p = 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ((i, j, k) : Ix), h p =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, h ((0, 0, q.1), (i, j, q.2)) := by
  symm
  refine Finset.sum_of_injOn (fun q : ℕ × ℕ => (((0, 0, q.1), (i, j, q.2)) : Ix × Ix)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; simp at h; ext <;> simp [h]
  · rintro ⟨a, b⟩ h
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
    simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
    simp only at this; subst this; simp
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩ hp hn
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at this
    apply h0
    by_contra hc
    push Not at hc
    simp only at hc
    apply hn
    refine ⟨(a3, b3), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]; exact this.2.2
    · simp only [Prod.mk.injEq]; refine ⟨⟨hc.1.symm, hc.2.symm, trivial⟩, ?_, ?_, trivial⟩ <;> omega
  · intro q _; rfl

/-- `κ ↦ 0`, `μ ↦ c μ`, order `n ≥ N`, change of the coefficients. -/
def pr (φ : E →ₐ[ℝ] E') (c : ℝ) (h : N ≤ n) : Tr n E →ₐ[ℝ] Tr N E' :=
  AlgHom.ofLinearMap
    { toFun := fun f => ⟨fun q => if K00 N q then c ^ q.2.2 • φ (f.co q) else 0, fun q hq => if_neg fun h' => hq h'.live⟩
      map_add' := fun f g => Tr.ext' fun q _ => by
        show (if K00 N q then c ^ q.2.2 • φ (f.co q + g.co q) else 0) = (if K00 N q then _ else 0) + (if K00 N q then _ else 0)
        split_ifs <;> simp [map_add, smul_add]
      map_smul' := fun r f => Tr.ext' fun q _ => by
        show (if K00 N q then c ^ q.2.2 • φ (r • f.co q) else 0) = r • (if K00 N q then _ else 0)
        split_ifs
        · rw [map_smul, smul_comm]
        · rw [smul_zero] }
    (Tr.ext' fun q hq => by
      show (if K00 N q then c ^ q.2.2 • φ (if q = (0, 0, 0) ∧ live n q then (1:E) else 0) else 0) = (if q = (0, 0, 0) ∧ live N q then (1:E') else 0)
      by_cases h0 : q = (0, 0, 0)
      · subst h0
        have h1 : 0 < N := hq.2
        rw [if_pos ⟨rfl, rfl, h1⟩, if_pos ⟨rfl, ⟨by norm_num, h1.trans_le h⟩⟩, if_pos ⟨rfl, hq⟩]; simp
      · rw [if_neg (show ¬ (q = (0, 0, 0) ∧ live n q) from fun h' => h0 h'.1), if_neg (show ¬ (q = (0, 0, 0) ∧ live N q) from fun h' => h0 h'.1),
          map_zero, smul_zero, ite_self])
    (fun f g => Tr.ext' fun q hq => by
      obtain ⟨i, j, k⟩ := q
      rw [Tr.co_mul _ _ _ hq]
      show (if K00 N (i, j, k) then c ^ k • φ ((f * g).co (i, j, k)) else 0) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal ((i, j, k) : Ix),
        (if K00 N p.1 then c ^ p.1.2.2 • φ (f.co p.1) else 0) * (if K00 N p.2 then c ^ p.2.2.2 • φ (g.co p.2) else 0)
      split_ifs with h1
      · rw [Tr.co_mul _ _ _ ⟨hq.1, hq.2.trans_le h⟩, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := p
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at h2
        obtain ⟨e1, e2, e3⟩ := h1
        simp only at e1 e2 e3
        rw [if_pos (show K00 N (a1, a2, a3) from ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩),
          if_pos (show K00 N (b1, b2, b3) from ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩)]
        simp only [map_mul, smul_mul_smul_comm, ← pow_add, h2.2.2]
      · symm
        refine Finset.sum_eq_zero fun p hp => ?_
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := p
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at h2
        by_cases ha : K00 N (a1, a2, a3)
        · rw [if_neg (show ¬ K00 N (b1, b2, b3) from fun hb => h1 ⟨by
            have := ha.1; have := hb.1; simp only at *; omega, by have := ha.2.1; have := hb.2.1; simp only at *; omega, hq.2⟩), mul_zero]
        · rw [if_neg ha, zero_mul])

theorem pr_co (φ : E →ₐ[ℝ] E') (c : ℝ) (h : N ≤ n) (f : Tr n E) (q : Ix) :
    (pr φ c h f).co q = if K00 N q then c ^ q.2.2 • φ (f.co q) else 0 := rfl

theorem pr_norm (φ : E →ₐ[ℝ] E') (c : ℝ) (h : N ≤ n) (hc : |c| ≤ 1) (K : ℝ) (hK : 0 ≤ K) (hφ : ∀ a, ‖φ a‖ ≤ K * ‖a‖) (f : Tr n E) :
    ‖pr φ c h f‖ ≤ K * ‖f‖ := by
  show ∑ q ∈ liveS N, ‖(pr φ c h f).co q‖ ≤ K * ∑ q ∈ liveS n, ‖f.co q‖
  have hs : liveS N ⊆ liveS n := fun q hq => mem_liveS.2 ⟨(mem_liveS.1 hq).1, (mem_liveS.1 hq).2.trans_le h⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hs fun q _ _ => norm_nonneg _) hK)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [pr_co]
  split_ifs
  · rw [norm_smul, norm_pow, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hc)).trans (hφ _)
  · rw [norm_zero]; positivity

/-- The part without `κ`. -/
abbrev pz : Tr N E →ₐ[ℝ] Tr N E := pr (AlgHom.id ℝ E) 1 le_rfl
theorem pz_norm (f : Tr N E) : ‖pz f‖ ≤ 1 * ‖f‖ := pr_norm _ _ _ (by simp) 1 zero_le_one (fun a => by simp) f
theorem pz_co (f : Tr N E) (q : Ix) : (pz f).co q = if K00 N q then f.co q else 0 := by rw [pr_co]; simp

theorem ser_mul (c d : ℕ → E) : Tr.ser N c * Tr.ser N d = Tr.ser N fun k => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, c q.1 * d q.2 := by
  refine Tr.ext' fun q hq => ?_
  obtain ⟨i, j, k⟩ := q
  have hk : k < N := hq.2
  rw [Tr.co_mul _ _ _ hq, anti_sum]
  · show ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (if (0 = 0 ∧ 0 = 0 ∧ q.1 < N) then c q.1 else 0) * (if (i = 0 ∧ j = 0 ∧ q.2 < N) then d q.2 else 0) =
      if i = 0 ∧ j = 0 ∧ k < N then _ else 0
    by_cases h : i = 0 ∧ j = 0
    · rw [if_pos ⟨h.1, h.2, hk⟩]
      refine Finset.sum_congr rfl fun q hq => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      simp only at this
      rw [if_pos ⟨rfl, rfl, by omega⟩, if_pos ⟨h.1, h.2, by omega⟩]
    · rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg (show ¬ (i = 0 ∧ j = 0 ∧ q.2 < N) from fun h' => h ⟨h'.1, h'.2.1⟩), mul_zero]
  · rintro ⟨⟨a, b, c'⟩, p2⟩ h
    show (if (a = 0 ∧ b = 0 ∧ c' < N) then c c' else 0) * _ = 0
    rw [if_neg, zero_mul]; rintro ⟨h1, h2, _⟩; simp only at h; omega

theorem ser_add (c d : ℕ → E) : Tr.ser N c + Tr.ser N d = Tr.ser N fun k => c k + d k := Tr.ext' fun q _ => by
  show (if _ then _ else _) + (if _ then _ else _) = if _ then _ else _
  split_ifs <;> simp
theorem ser_norm (c : ℕ → E) : ‖Tr.ser N c‖ = ∑ k ∈ Finset.range N, ‖c k‖ := by
  show ∑ q ∈ liveS N, ‖if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N then c q.2.2 else 0‖ = _
  symm
  refine Finset.sum_of_injOn (fun k : ℕ => ((0, 0, k) : Ix)) (fun a _ b _ h => by simpa using h) (fun k hk => ?_) ?_ fun k hk => ?_
  · exact Finset.mem_coe.2 (mem_liveS.2 ⟨by norm_num, by simpa using hk⟩)
  · rintro ⟨i, j, k⟩ hq hn
    rw [if_neg, norm_zero]
    rintro ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h1 h2
    exact hn ⟨k, by simpa using h3, rfl⟩
  · rw [if_pos ⟨rfl, rfl, by simpa using hk⟩]
theorem ser_zero : Tr.ser N (fun _ => (0:E)) = 0 := Tr.ext' fun q _ => by show (if _ then _ else _) = _; split_ifs <;> rfl

theorem sgl_norm (i : Ix) (c : E) : ‖(Tr.sgl i c : Tr N E)‖ ≤ ‖c‖ := by
  show ∑ q ∈ liveS N, ‖if q = i ∧ live N q then c else 0‖ ≤ _
  calc _ ≤ ∑ q ∈ liveS N, if q = i then ‖c‖ else 0 := Finset.sum_le_sum fun q _ => by
        by_cases h : q = i
        · rw [if_pos h]; split_ifs <;> simp
        · rw [if_neg h, if_neg fun h' => h h'.1, norm_zero]
    _ ≤ _ := by rw [Finset.sum_ite_eq']; split_ifs <;> simp

theorem cst_mul (a b : E) : (Tr.cst N a * Tr.cst N b : Tr N E) = Tr.cst N (a * b) := Tr.sgl_mul _ _ _ _

theorem cst_alg (r : ℝ) : (Tr.cst N (algebraMap ℝ E r) : Tr N E) = algebraMap ℝ _ r := Tr.ext' fun q _ => by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  show (if _ then _ else _) = r • (if _ then _ else _)
  split_ifs <;> simp

/-- The coefficient of `κ₁^i κ₂^j` as an element without `κ`. -/
def kc (i j : ℕ) (f : Tr N E) : Tr N E := ⟨fun q => if K00 N q then f.co (i, j, q.2.2) else 0, fun q hq => if_neg fun h' => hq h'.live⟩
theorem kc_add (i j : ℕ) (f g : Tr N E) : kc i j (f + g) = kc i j f + kc i j g := Tr.ext' fun q _ => by
  show (if _ then _ else _) = (if _ then _ else _) + (if _ then _ else _)
  split_ifs <;> simp

theorem kc_norm {i j : ℕ} (hij : i + j < 3) (f : Tr N E) : ‖kc i j f‖ ≤ ‖f‖ := by
  have e : kc i j f = Tr.ser N fun k => f.co (i, j, k) := Tr.ext' fun q _ => rfl
  rw [e, ser_norm]
  show _ ≤ ∑ q ∈ liveS N, ‖f.co q‖
  have h1 : ∑ k ∈ Finset.range N, ‖f.co (i, j, k)‖ = ∑ q ∈ (Finset.range N).map ⟨fun k => ((i, j, k) : Ix), fun a b h => by simpa using h⟩, ‖f.co q‖ := by
    rw [Finset.sum_map]; rfl
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun q _ _ => norm_nonneg _
  obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hq
  exact mem_liveS.2 ⟨hij, Finset.mem_range.1 hk⟩
theorem kc_mul {i j : ℕ} (hij : i + j < 3) {g : Tr N E} (hg : pz g = g) (f : Tr N E) : kc i j (g * f) = g * kc i j f := by
  have g0 : ∀ q : Ix, q.1 ≠ 0 ∨ q.2.1 ≠ 0 → g.co q = 0 := fun q hq => by
    rw [← hg, pz_co, if_neg]; rintro ⟨h1, h2, _⟩; omega
  refine Tr.ext' fun q hq => ?_
  obtain ⟨a, b, k⟩ := q
  have hk : k < N := hq.2
  rw [Tr.co_mul _ _ _ hq, anti_sum _ _ _ _ fun p hp => by rw [g0 _ hp, zero_mul]]
  show (if K00 N (a, b, k) then (g * f).co (i, j, k) else 0) =
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, g.co (0, 0, q.1) * if K00 N (a, b, q.2) then f.co (i, j, q.2) else 0
  by_cases h : a = 0 ∧ b = 0
  · rw [if_pos ⟨h.1, h.2, hk⟩, Tr.co_mul _ _ _ ⟨hij, hk⟩, anti_sum _ _ _ _ fun p hp => by rw [g0 _ hp, zero_mul]]
    refine Finset.sum_congr rfl fun q hq => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    rw [if_pos ⟨h.1, h.2, by simp only; omega⟩]
  · rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩]
    exact (Finset.sum_eq_zero fun q _ => by rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩, mul_zero]).symm
theorem kc_sgl (i j a b : ℕ) (hab : a + b < 3) : kc i j (Tr.sgl (a, b, 0) 1 : Tr N E) = if i = a ∧ j = b then 1 else 0 := by
  refine Tr.ext' fun q hq => ?_
  obtain ⟨a', b', k⟩ := q
  have hk : k < N := hq.2
  show (if K00 N (a', b', k) then (if (i, j, k) = (a, b, 0) ∧ live N (i, j, k) then (1:E) else 0) else 0) = _
  by_cases h : i = a ∧ j = b
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    show _ = (if (a', b', k) = (0, 0, 0) ∧ live N (a', b', k) then (1:E) else 0)
    by_cases h1 : (a', b', k) = (0, 0, 0)
    · simp only [Prod.mk.injEq] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1
      rw [if_pos (show K00 N (0, 0, 0) from ⟨rfl, rfl, hk⟩), if_pos ⟨rfl, hab, hk⟩, if_pos ⟨rfl, hq⟩]
    · rw [if_neg (show ¬ ((a', b', k) = ((0, 0, 0) : Ix) ∧ live N (a', b', k)) from fun h => h1 h.1)]
      by_cases h2 : K00 N (a', b', k)
      · rw [if_pos h2, if_neg]
        rintro ⟨h3, _⟩
        simp only [Prod.mk.injEq] at h3
        exact h1 (by simp only [Prod.mk.injEq]; exact ⟨h2.1, h2.2.1, h3.2.2⟩)
      · rw [if_neg h2]
  · rw [if_neg h, if_neg (show ¬ ((i, j, k) = ((a, b, 0) : Ix) ∧ live N (i, j, k)) from fun h' => h (by
      have := h'.1; simp only [Prod.mk.injEq] at this; exact ⟨this.1, this.2.1⟩)), ite_self]
    rfl

end tr

end FoldT

end

end ExA

end KerrPerfectFluid
