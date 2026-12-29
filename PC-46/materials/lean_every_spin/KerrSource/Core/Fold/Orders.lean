import KerrSource.Core.Fold.FromFixedPoint
import KerrSource.Core.Estimate.HarmonicPart
import KerrSource.Core.Formal.Compatibility

/-! # Orders of the path: projection, uniqueness, change of `ν` -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

variable {fx : Fx}

/-- `κ = 0`, `μ ↦ cμ`, orders `< N`. -/
def pc {R : Rd fx} {N N' : ℕ} (c : ℝ) (hN : N ≤ N') : Tr N' R.LP →ₐ[ℝ] Tr N R.LP := pr (AlgHom.id ℝ _) c hN
theorem pc_norm {R : Rd fx} {N N' : ℕ} (c : ℝ) (hc : |c| ≤ 1) (hN : N ≤ N') (f : Tr N' R.LP) : ‖pc (R := R) c hN f‖ ≤ 1 * ‖f‖ :=
  pr_norm _ _ _ hc 1 zero_le_one (fun a => by rw [one_mul]; rfl) f
theorem pc_co {R : Rd fx} {N N' : ℕ} (c : ℝ) (hN : N ≤ N') (f : Tr N' R.LP) (q : Ix) : (pc (R := R) c hN f).co q = if K00 N q then c ^ q.2.2 • f.co q else 0 := rfl

section

variable {R : Rd fx} {ϖ ν ϖ' ν' c : ℝ} {N N' : ℕ} (h1 : 0 < ϖ) (h2 : ϖ ≤ 1) (h3 : 0 ≤ ν) (h4 : ν ≤ 1) (h5 : 0 < N)
    (h1' : 0 < ϖ') (h2' : ϖ' ≤ 1) (h3' : 0 ≤ ν') (h4' : ν' ≤ 1) (h5' : 0 < N') (u u' : Pth R) (hN : N ≤ N')

theorem pc_EK (hs : ∀ k < N, u'.l k = u.l k ∧ u'.g k = u.g k ∧ u'.gi k = u.gi k) (hν : ν = c * ν') (hc : |c| ≤ 1) (x : ℝ) (F : Mu Fld) :
    pc c hN (EK (⟨R, ϖ', ν', N', h1', h2', h3', h4', h5'⟩ : Par fx) u 5 le_rfl x F) = EK (⟨R, ϖ, ν, N, h1, h2, h3, h4, h5⟩ : Par fx) u' 5 le_rfl x F :=
  EK_pr h1 h2 h3 h4 h5 h1' h2' h3' h4' h5' u u' hN hs hν hc 5 5 le_rfl le_rfl (AlgHom.id ℝ _) 1 zero_le_one (fun f => by rw [one_mul]; rfl) (fun f j => rfl) x F

theorem pc_ser (hν : ν = c * ν') (d : ℕ → R.LP) :
    pc c hN (Tr.ser N' fun k => ν' ^ k • (⟨R, ϖ', ν', N', h1', h2', h3', h4', h5'⟩ : Par fx).toPT 5 le_rfl (d k)) =
      Tr.ser N fun k => ν ^ k • (⟨R, ϖ, ν, N, h1, h2, h3, h4, h5⟩ : Par fx).toPT 5 le_rfl (d k) := by
  refine Tr.ext' fun q _ => ?_
  rw [pc_co]
  show (if K00 N q then c ^ q.2.2 • (if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N' then ν' ^ q.2.2 • (_ : R.LP) else 0) else 0) = if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N then ν ^ q.2.2 • (_ : R.LP) else 0
  by_cases h : K00 N q
  · rw [if_pos h, if_pos ⟨h.1, h.2.1, h.2.2.trans_le hN⟩, if_pos ⟨h.1, h.2.1, h.2.2⟩, smul_smul, ← mul_pow, ← hν]; rfl
  · rw [if_neg h, if_neg (show ¬ (q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N) from h)]
theorem pc_cst (hh : 0 < N) (f : R.LP) : pc (R := R) c hN (Tr.cst N' f) = Tr.cst N f := by
  refine Tr.ext' fun q hq => ?_
  rw [pc_co]
  show (if K00 N q then c ^ q.2.2 • (if q = (0, 0, 0) ∧ live N' q then f else 0) else 0) = if q = (0, 0, 0) ∧ live N q then f else 0
  by_cases h : q = (0, 0, 0)
  · subst h
    rw [if_pos ⟨rfl, rfl, hq.2⟩, if_pos ⟨rfl, by norm_num, hq.2.trans_le hN⟩, if_pos ⟨rfl, hq⟩, pow_zero, one_smul]
  · rw [if_neg (show ¬ (q = (0, 0, 0) ∧ live N' q) from fun h' => h h'.1), if_neg (show ¬ (q = (0, 0, 0) ∧ live N q) from fun h' => h h'.1),
      smul_zero, ite_self]

/-- `μ ↦ cμ` is injective for `κ = 0`. -/
theorem pc_inj (hc : c ≠ 0) (f g : Tr N R.LP) (hf : ∀ q, ¬ K00 N q → f.co q = 0) (hg : ∀ q, ¬ K00 N q → g.co q = 0) (h : pc c le_rfl f = pc c le_rfl g) : f = g := by
  refine Tr.ext' fun q _ => ?_
  by_cases hq : K00 N q
  · have h1 := congrArg (fun f => Tr.co f q) h
    simp only [pc_co, if_pos hq] at h1
    exact smul_right_injective _ (pow_ne_zero _ hc) h1
  · rw [hf q hq, hg q hq]

/-- **The property does not depend on `ν > 0`.** -/
theorem adp_unscale (hν : 0 < ν) (w : St) (h : (⟨R, ϖ, ν, N, h1, h2, h3, h4, h5⟩ : Par fx).Adp u w) :
    (⟨R, 1, 1, N, one_pos, le_rfl, zero_le_one, le_rfl, h5⟩ : Par fx).Adp u w := by
  obtain ⟨a1, a2⟩ := (adp_iff _ _ 5 le_rfl w).1 h
  refine (adp_iff _ _ 5 le_rfl w).2 ?_
  have E := pc_EK (c := ν) h1 h2 h3 h4 h5 one_pos le_rfl zero_le_one le_rfl h5 u u le_rfl (fun k _ => ⟨rfl, rfl, rfl⟩) (mul_one ν).symm
    (by rw [abs_of_nonneg h3]; exact h4) fx.ρs
  have E0 := fun F q hq => EK_co' (⟨R, 1, 1, N, one_pos, le_rfl, zero_le_one, le_rfl, h5⟩ : Par fx) u 5 le_rfl fx.ρs F q hq
  constructor
  · refine pc_inj (R := R) hν.ne' _ _ (E0 _) (fun q hq => ?_) ((E _).trans (a1.trans ?_))
    · rw [sg_sq, Tr.co_smul]
      show (-fx.Λ) • (if q = (0, 0, 0) ∧ live N q then LA.sgl 2 1 else 0 : R.LP) = 0
      rw [if_neg, smul_zero]; rintro ⟨rfl, h⟩; exact hq ⟨rfl, rfl, h5⟩
    · rw [sg_sq, sg_sq]
      exact ((map_smul (pc (R := R) ν le_rfl) (-fx.Λ) (Tr.cst N (LA.sgl 2 1))).trans (congrArg _ (pc_cst le_rfl h5 _))).symm
  · exact pc_inj (R := R) hν.ne' _ _ (E0 _) (fun q _ => rfl) ((E _).trans (a2.trans (map_zero _).symm))

end

section

variable {R : Rd fx} {ν : ℝ} {n : ℕ} (hν : 0 < ν) (hν1 : ν ≤ 1) (hn : 0 < n) (u u' : Pth R)

/-- **The path from `W` and `I`.** -/
theorem low_eq (hW : Wk (⟨R, 1, ν, n, one_pos, le_rfl, hν.le, hν1, hn⟩ : Par fx) u' 5 le_rfl = Wk (⟨R, 1, ν, n, one_pos, le_rfl, hν.le, hν1, hn⟩ : Par fx) u 5 le_rfl)
    (hI : Ik (⟨R, 1, ν, n, one_pos, le_rfl, hν.le, hν1, hn⟩ : Par fx) u' 5 le_rfl = Ik (⟨R, 1, ν, n, one_pos, le_rfl, hν.le, hν1, hn⟩ : Par fx) u 5 le_rfl) :
    ∀ k < n, u'.l k = u.l k ∧ u'.g k = u.g k ∧ u'.gi k = u.gi k := by
  set p : Par fx := ⟨R, 1, ν, n, one_pos, le_rfl, hν.le, hν1, hn⟩ with hp
  have hx : fx.ρs * (1 - fx.ρs) ≠ 0 := (mul_pos fx.hs.1 (by linarith [fx.hs.2])).ne'
  have cf : ∀ d d' : ℕ → R.LP, (Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (d k) : p.PT 5) = (Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (d' k)) → ∀ k < n, d k = d' k := fun d d' h k hk => by
    have h1 := congrArg (fun f => Tr.co f (0, 0, k)) h
    simp only [ser_coe p _ (show k < p.N from hk)] at h1
    exact smul_right_injective _ (pow_pos hν k).ne' h1
  have hL : Lk p u' 5 le_rfl = Lk p u 5 le_rfl := by
    have h1 := congrArg (fun f => (fx.ρs * (1 - fx.ρs))⁻¹ • f) hW
    simpa only [Wk, smul_smul, inv_mul_cancel₀ hx, one_smul] using h1
  have hG : Gk p u' 5 le_rfl = Gk p u 5 le_rfl := by
    have g1 := GI p u' 5 le_rfl
    have g2 := GI p u 5 le_rfl
    rw [hI] at g1
    linear_combination (1 + Gk p u 5 le_rfl) * g1 - (1 + Gk p u' 5 le_rfl) * g2
  exact fun k hk => ⟨cf _ _ hL k hk, cf _ _ hG k hk, cf _ _ hI k hk⟩

include hn in
/-- One factor `μ`: the values at order `n` need the path below `n` only. -/
theorem EK_low (hs : ∀ k < n, u'.l k = u.l k ∧ u'.g k = u.g k ∧ u'.gi k = u.gi k) (x : ℝ) (F : Mu Fld) (hF : PowerSeries.coeff 0 F = 0) :
    EK (⟨R, 1, ν, n + 1, one_pos, le_rfl, hν.le, hν1, n.succ_pos⟩ : Par fx) u' 5 le_rfl x F = EK (⟨R, 1, ν, n + 1, one_pos, le_rfl, hν.le, hν1, n.succ_pos⟩ : Par fx) u 5 le_rfl x F := by
  set p : Par fx := ⟨R, 1, ν, n + 1, one_pos, le_rfl, hν.le, hν1, n.succ_pos⟩ with hp
  set G := PowerSeries.mk fun k => PowerSeries.coeff (k + 1) F with hG
  rw [EK_X p u' 5 le_rfl x F hF, EK_X p u 5 le_rfl x F hF]
  have e1 := pc_EK (c := 1) (ϖ := 1) (ϖ' := 1) one_pos le_rfl hν.le hν1 hn one_pos le_rfl hν.le hν1 n.succ_pos u u' n.le_succ hs (one_mul ν).symm (by simp) x G
  have e2 := pc_EK (c := 1) (ϖ := 1) (ϖ' := 1) one_pos le_rfl hν.le hν1 hn one_pos le_rfl hν.le hν1 n.succ_pos u' u' n.le_succ (fun k _ => ⟨rfl, rfl, rfl⟩) (one_mul ν).symm (by simp) x G
  have e3 := e2.trans e1.symm
  set D : p.PT 5 := EK p u' 5 le_rfl x G - EK p u 5 le_rfl x G with hD
  have hDz : ∀ q, q ≠ (0, 0, n) → D.co q = 0 := fun q hq => by
    show (EK p u' 5 le_rfl x G).co q - (EK p u 5 le_rfl x G).co q = 0
    by_cases h : K00 (n + 1) q
    · have h' : K00 n q := ⟨h.1, h.2.1, by
        obtain ⟨i, j, k⟩ := q
        obtain ⟨a1, a2, a3⟩ := h
        simp only at a1 a2 a3 ⊢
        subst a1; subst a2
        have : k ≠ n := fun h => hq (by rw [h])
        omega⟩
      have h1 := congrArg (fun f => Tr.co f q) e3
      simp only [pc_co, if_pos h', one_pow, one_smul] at h1
      exact sub_eq_zero.2 h1
    · rw [EK_co' p u' 5 le_rfl x G q h, EK_co' p u 5 le_rfl x G q h, sub_zero]
  have hDs : D = Tr.sgl (0, 0, n) (D.co (0, 0, n)) := Tr.ext' fun q hq => by
    show D.co q = if q = (0, 0, n) ∧ live (n + 1) q then D.co (0, 0, n) else 0
    by_cases h : q = (0, 0, n)
    · rw [if_pos ⟨h, hq⟩, h]
    · rw [hDz q h, if_neg fun h' => h h'.1]
  have hz : (Tr.km p.N p.ν : p.PT 5) * D = 0 := by
    rw [hDs]
    refine (Tr.sgl_mul _ _ _ _).trans (Tr.ext' fun q hq => ?_)
    show (if q = (0, 0, 1) + (0, 0, n) ∧ live (n + 1) q then _ else (0 : R.LP)) = 0
    rw [if_neg]
    rintro ⟨rfl, h⟩
    have := h.2
    simp at this
  rw [hD, mul_sub] at hz
  exact sub_eq_zero.1 hz

/-- The rest of `χ` is small for small `ν`. -/
theorem EK_small (F : Mu Fld) (hF : PowerSeries.coeff 0 F = 0) (x : ℝ) :
    ‖EK (⟨R, 1, ν, n, one_pos, le_rfl, hν.le, hν1, hn⟩ : Par fx) u 5 le_rfl x F‖ ≤
      ν * ‖EK (⟨R, 1, 1, n, one_pos, le_rfl, zero_le_one, le_rfl, hn⟩ : Par fx) u 5 le_rfl x (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) F)‖ := by
  refine (congrArg norm (EK_X (⟨R, 1, ν, n, one_pos, le_rfl, hν.le, hν1, hn⟩ : Par fx) u 5 le_rfl x F hF)).trans_le ?_
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hν.le)
  · refine (sgl_norm _ _).trans ?_
    rw [norm_algebraMap', Real.norm_eq_abs, abs_of_pos hν]
  · rw [← pc_EK (c := ν) one_pos le_rfl hν.le hν1 hn one_pos le_rfl zero_le_one le_rfl hn u u le_rfl (fun k _ => ⟨rfl, rfl, rfl⟩) (mul_one ν).symm
      (by rw [abs_of_pos hν]; exact hν1) x]
    refine (pc_norm _ (by rw [abs_of_pos hν]; exact hν1) _ _).trans (one_mul _).le

end

theorem pow_small {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (n : ℕ) :
    ∑ k ∈ Finset.range n, ν ^ k * c k ≤ c 0 + ν * ∑ k ∈ Finset.range n, c (k + 1) := by
  rcases n with _ | n
  · simpa using hc 0
  rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm, Finset.mul_sum]
  refine add_le_add le_rfl ((Finset.sum_le_sum fun k _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono n.le_succ) fun k _ _ => mul_nonneg h0 (hc _)))
  refine mul_le_mul_of_nonneg_right ?_ (hc _)
  rw [pow_succ]; exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)
theorem ser_small (p : Par fx) (c : ℕ → p.LP) : ‖(Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (c k) : p.PT 5)‖ ≤ ‖c 0‖ + p.ν * ∑ k ∈ Finset.range p.N, ‖c (k + 1)‖ := by
  rw [ser_nrm]
  exact (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (toPT_norm p 5 le_rfl _) (pow_nonneg p.νnn k)).trans (pow_small p.νnn p.νle _ (fun k => norm_nonneg _) _)
theorem Wk_le (p : Par fx) (u : Pth p.toRd) : ‖Wk p u 5 le_rfl‖ ≤ ‖Lk p u 5 le_rfl‖ := by
  have hx : 0 < fx.ρs * (1 - fx.ρs) := mul_pos fx.hs.1 (by linarith [fx.hs.2])
  unfold Wk; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx]
  exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [fx.hs.1, fx.hs.2])
/-- Without orders `< N` the value is zero. -/
theorem EK_zero (p : Par fx) (u : Pth p.toRd) (hN : p.N = 1) (x : ℝ) (F : Mu Fld) (hF : PowerSeries.coeff 0 F = 0) : EK p u 5 le_rfl x F = 0 := by
  rw [EK_X p u 5 le_rfl x F hF]
  have hz := Tr.km_pow (D := LA (Wpt p.Ro p.ri p.ri_pos p.ri_le 5)) p.N p.ν
  have h1 : ∀ n, n = 1 → (Tr.km p.N p.ν : p.PT 5) ^ n = 0 → (Tr.km p.N p.ν : p.PT 5) = 0 := fun n hn h => by rwa [hn, pow_one] at h
  rw [h1 p.N hN hz, zero_mul]
/-- The common smallness constant. -/
theorem small_m (K de : ℝ) (hK : 0 ≤ K) (hde : 0 < de) : ∃ m d : ℝ, 0 < m ∧ 0 < d ∧ m ≤ 1 / 2 ∧ m ≤ de ∧ 2 * K * m ≤ 1 / 2 ∧ d ≤ m / 2 ∧ 2 * K * (3 * d) ≤ m := by
  have h1 : 0 < 1 / (4 * (K + 1)) := by positivity
  set m := min (1 / 2) (min de (1 / (4 * (K + 1)))) with hm
  have m0 : 0 < m := lt_min (by norm_num) (lt_min hde h1)
  have m3 : m ≤ 1 / (4 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at m3
  have e : m / (6 * (K + 1)) * (6 * (K + 1)) = m := div_mul_cancel₀ _ (by positivity)
  have d0 : 0 < m / (6 * (K + 1)) := by positivity
  refine ⟨m, m / (6 * (K + 1)), m0, d0, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), by nlinarith, ?_, ?_⟩ <;>
    nlinarith [mul_nonneg hK d0.le]

/-- Even fields. -/
theorem EK_even (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (hF : ∀ k, PowerSeries.coeff k F ∈ Formal1.evA) :
    pq (EK p u 5 le_rfl fx.ρs F) = EK p u 5 le_rfl fx.ρs F ∧ pq (EK p u 5 le_rfl fx.ρs (mc Vb F)) = EK p u 5 le_rfl fx.ρs (mc Vb F) :=
  ⟨EK_pq p u 5 le_rfl F fun k hk j hj => Harm.h_odd p u F (fun k _ => hF k) _ j hj,
    EK_pq p u 5 le_rfl _ fun k hk j hj => Harm.h_odd p u _ (fun k _ => by rw [coeff_mc]; exact Formal1.ev_Vb (hF k)) _ j hj⟩

end FoldT

end

end ExA

end KerrPerfectFluid
