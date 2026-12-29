import KerrSource.Core.Fold.Parameters

/-! # Tools for the adapted path: `Adp` without `κ`, change of `ν`, `N` and of the weight -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

section adp

variable {fx : Fx} (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5)

theorem pz_K {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] : pz (Ka : Tr N E) = 0 ∧ pz (Kb : Tr N E) = 0 := by
  constructor <;> refine Tr.ext' fun q _ => ?_
  · rw [pz_co]; show (if K00 N q then (if q = (1, 0, 0) ∧ live N q then (1:E) else 0) else 0) = 0
    by_cases h : K00 N q
    · rw [if_pos h, if_neg]; rintro ⟨rfl, _⟩; exact absurd h.1 (by norm_num)
    · rw [if_neg h]
  · rw [pz_co]; show (if K00 N q then (if q = (0, 1, 0) ∧ live N q then (1:E) else 0) else 0) = 0
    by_cases h : K00 N q
    · rw [if_pos h, if_neg]; rintro ⟨rfl, _⟩; exact absurd h.2.1 (by norm_num)
    · rw [if_neg h]

theorem pz_at (x : ℝ) (F : Mu Fld) : pz (p.at_ u a ha x F) = EK p u a ha x F := by
  have h := evN_map (pz (N := p.N) (E := LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a))) 1 pz_norm
    (Tr.zP p.N p.ϖ (LA.sgl (-1) 1) fun k => p.ν ^ k • p.toPT a ha (u.gi k))
    (Tr.nP p.N p.ϖ (algebraMap ℝ _ x) (LA.sgl 1 1) (fun k => p.ν ^ k • p.toPT a ha (u.l k)) fun k => p.ν ^ k • p.toPT a ha (u.g k))
    le_rfl (Tr.km p.N p.ν) (Tr.km_pow _ _) (Tr.km p.N p.ν) (Tr.km_pow _ _) (pz_km _) F
  have k1 : pz (Tr.k1 p.N p.ϖ : p.PT a) = 0 := by rw [k1_eq, map_smul, pz_K.1]; exact Tr.ext' fun q _ => smul_zero _
  have k2 : pz (Tr.k2 p.N p.ϖ : p.PT a) = 0 := by rw [k2_eq, map_smul, pz_K.2]; exact Tr.ext' fun q _ => smul_zero _
  have ez : pz (Tr.zP p.N p.ϖ (LA.sgl (-1) 1) fun k => p.ν ^ k • p.toPT a ha (u.gi k)) = Zk p u a ha := by
    unfold Tr.zP
    simp only [map_mul, map_add, map_sub, map_one, map_pow, k2, pz_cst, pz_ser]
    unfold Zk si Ik; ring
  have en : pz (Tr.nP p.N p.ϖ (algebraMap ℝ _ x) (LA.sgl 1 1) (fun k => p.ν ^ k • p.toPT a ha (u.l k)) fun k => p.ν ^ k • p.toPT a ha (u.g k))
      = Nk p u a ha x := by
    unfold Tr.nP Tr.rP
    rw [show algebraMap ℝ (LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a)) x * (1 - algebraMap ℝ _ x) = algebraMap ℝ _ (x * (1 - x)) by
        rw [map_mul, map_sub, map_one]]
    simp only [map_mul, map_add, map_one, k1, k2, pz_cst, pz_ser]
    rw [← map_mul, cst_alg, cst_alg]
    unfold Nk rk Gk sg Lk
    rw [show ∀ (r : ℝ) (y : p.PT a), r • y = algebraMap ℝ (p.PT a) r * y from fun r y => Algebra.smul_def r y]
    ring
  rw [ez, en] at h
  exact h

theorem EK_co (x : I01) (F : Mu Fld) (k : ℕ) (hk : k < p.N) (j : ℤ) : ((EK p u a ha x F).co (0, 0, k)).co j = p.h u F (0, 0, k) j x := by
  rw [← pz_at, pz_co, if_pos ⟨rfl, rfl, hk⟩, p.at_ph u a ha F x]
theorem EK_co' (x : ℝ) (F : Mu Fld) (q : Ix) (hq : ¬ K00 p.N q) : (EK p u a ha x F).co q = 0 := by
  rw [← pz_EK, pz_co, if_neg hq]

theorem sg_sq : sg p a * sg p a = Tr.cst p.N (LA.sgl 2 1) := by rw [sg, cst_mul, LA.sgl_mul, mul_one]; rfl

/-- `Adp` in the algebra without `κ`, in any weight. -/
theorem adp_iff (w : St) : p.Adp u w ↔ EK p u a ha fx.ρs w.s = (-fx.Λ) • (sg p a * sg p a) ∧ EK p u a ha fx.ρs (mc Dn w.s) = 0 := by
  let x : I01 := ⟨fx.ρs, fx.hs.1.le, fx.hs.2.le⟩
  have cr : ∀ q : Ix, K00 p.N q → ∀ j, (((-fx.Λ) • (sg p a * sg p a)).co q).co j = if q.2.2 = 0 ∧ j = 2 then -fx.Λ else 0 := fun q hq j => by
    obtain ⟨i1, i2, k⟩ := q
    obtain ⟨h1, h2, h3⟩ := hq
    simp only at h1 h2 h3; subst h1 h2
    rw [sg_sq, Tr.co_smul, LA.co_smul]
    show -fx.Λ * (if (0, 0, k) = ((0, 0, 0) : Ix) ∧ live p.N (0, 0, k) then LA.sgl 2 1 else 0 : LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a)).co j = _
    by_cases hk : k = 0
    · subst hk
      rw [if_pos ⟨rfl, by norm_num, h3⟩, sgl_co]
      split_ifs with e1 e2 e2
      · rw [mul_one]
      · exact absurd ⟨rfl, e1⟩ e2
      · exact absurd e2.2 e1
      · rw [mul_zero]
    · rw [if_neg (show ¬ ((0, 0, k) = ((0, 0, 0) : Ix) ∧ live p.N (0, 0, k)) from fun h => hk (by have := h.1; simp only [Prod.mk.injEq] at this; exact this.2.2)),
        if_neg (fun h => hk h.1), LA.co_zero, mul_zero]
  have key : ∀ F q, q.1 = 0 → q.2.1 = 0 → q.2.2 < p.N → ∀ j, ((p.at_ u 3 (by norm_num) fx.ρs F).co q).co j = ((EK p u a ha fx.ρs F).co q).co j := by
    rintro F ⟨i1, i2, k⟩ h1 h2 h3 j
    simp only at h1 h2 h3; subst h1 h2
    exact (p.at_ph u 3 (by norm_num) F x (0, 0, k) j).trans (EK_co p u a ha x F k h3 j).symm
  have dead : ∀ F q, ¬ q.2.2 < p.N → ((p.at_ u 3 (by norm_num) fx.ρs F).co q) = 0 := fun F q h => (p.at_ u 3 (by norm_num) fx.ρs F).van q fun h' => h h'.2
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · refine Tr.ext' fun q hq => ?_
      by_cases hk : K00 p.N q
      · exact LA.ext' fun j => by rw [← key _ q hk.1 hk.2.1 hk.2.2, h1 q ⟨hk.1, hk.2.1⟩ j, cr q hk]
      · rw [EK_co' p u a ha _ _ _ hk]
        have : pz ((-fx.Λ) • (sg p a * sg p a)) = (-fx.Λ) • (sg p a * sg p a) := by rw [map_smul, sg_sq, pz_cst]
        rw [← this, pz_co, if_neg hk]
    · refine Tr.ext' fun q hq => ?_
      by_cases hk : K00 p.N q
      · exact LA.ext' fun j => by rw [← key _ q hk.1 hk.2.1 hk.2.2, h2 q ⟨hk.1, hk.2.1⟩ j]; rfl
      · rw [EK_co' p u a ha _ _ _ hk]; rfl
  · rintro ⟨h1, h2⟩
    constructor
    · intro q hq j
      by_cases hk : q.2.2 < p.N
      · rw [key _ q hq.1 hq.2 hk, h1, cr q ⟨hq.1, hq.2, hk⟩]
      · rw [dead _ q hk, if_neg]; rfl
        rintro ⟨h, _⟩; exact hk (h ▸ p.Npos)
    · intro q hq j
      by_cases hk : q.2.2 < p.N
      · rw [key _ q hq.1 hq.2 hk, h2]; rfl
      · rw [dead _ q hk]; rfl

end adp

/-- Change of `ν`, `N`, the weight; only the orders `< N` of the path enter. -/
theorem EK_pr {fx : Fx} {R : Rd fx} {ϖ ν ϖ' ν' c : ℝ} {N N' : ℕ} (h1 : 0 < ϖ) (h2 : ϖ ≤ 1) (h3 : 0 ≤ ν) (h4 : ν ≤ 1) (h5 : 0 < N)
    (h1' : 0 < ϖ') (h2' : ϖ' ≤ 1) (h3' : 0 ≤ ν') (h4' : ν' ≤ 1) (h5' : 0 < N') (u u' : Pth R) (hN : N ≤ N')
    (hs : ∀ k < N, u'.l k = u.l k ∧ u'.g k = u.g k ∧ u'.gi k = u.gi k) (hν : ν = c * ν') (hc : |c| ≤ 1) (a b : ℕ) (ha : a ≤ 5) (hb : b ≤ 5)
    (φ : LA (Wpt R.Ro R.ri R.ri_pos R.ri_le a) →ₐ[ℝ] LA (Wpt R.Ro R.ri R.ri_pos R.ri_le b)) (K : ℝ) (hK : 0 ≤ K) (hφ : ∀ f, ‖φ f‖ ≤ K * ‖f‖)
    (hφ' : ∀ f j, (φ f).co j = f.co j) (x : ℝ) (F : Mu Fld) :
    pr φ c hN (EK (⟨R, ϖ', ν', N', h1', h2', h3', h4', h5'⟩ : Par fx) u a ha x F) = EK (⟨R, ϖ, ν, N, h1, h2, h3, h4, h5⟩ : Par fx) u' b hb x F := by
  set p' : Par fx := ⟨R, ϖ', ν', N', h1', h2', h3', h4', h5'⟩ with hp'
  set p : Par fx := ⟨R, ϖ, ν, N, h1, h2, h3, h4, h5⟩ with hp
  have es : ∀ d d' : ℕ → R.LP, (∀ k < N, d' k = d k) → pr φ c hN (Tr.ser N' fun k => ν' ^ k • p'.toPT a ha (d k)) = Tr.ser N fun k => ν ^ k • p.toPT b hb (d' k) :=
    fun d d' hd => by
    refine Tr.ext' fun q _ => ?_
    rw [pr_co]
    show (if K00 N q then c ^ q.2.2 • φ (if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N' then ν' ^ q.2.2 • p'.toPT a ha (d q.2.2) else 0) else 0)
      = if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N then ν ^ q.2.2 • p.toPT b hb (d' q.2.2) else 0
    by_cases h : K00 N q
    · rw [if_pos h, if_pos ⟨h.1, h.2.1, h.2.2.trans_le hN⟩, if_pos ⟨h.1, h.2.1, h.2.2⟩, map_smul, smul_smul, ← mul_pow, ← hν, hd _ h.2.2]
      congr 1; exact LA.ext' fun j => by rw [hφ', toPT_co, toPT_co]
    · rw [if_neg h, if_neg (show ¬ (q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N) from h)]
  have ec : ∀ i : ℤ, pr φ c hN (Tr.cst N' (LA.sgl i 1)) = Tr.cst N (LA.sgl i 1) := fun i => by
    refine Tr.ext' fun q hq => ?_
    rw [pr_co]
    show (if K00 N q then c ^ q.2.2 • φ (if q = (0, 0, 0) ∧ live N' q then LA.sgl i 1 else 0) else 0) = if q = (0, 0, 0) ∧ live N q then LA.sgl i 1 else 0
    by_cases h : q = (0, 0, 0)
    · subst h
      rw [if_pos ⟨rfl, rfl, hq.2⟩, if_pos ⟨rfl, by norm_num, hq.2.trans_le hN⟩, if_pos ⟨rfl, hq⟩, pow_zero, one_smul]
      exact LA.ext' fun j => by rw [hφ', sgl_co, sgl_co]
    · rw [if_neg (show ¬ (q = (0, 0, 0) ∧ live N' q) from fun h' => h h'.1), if_neg (show ¬ (q = (0, 0, 0) ∧ live N q) from fun h' => h h'.1),
        map_zero, smul_zero, ite_self]
  have em : pr φ c hN (Tr.km N' ν') = Tr.km N ν := by
    refine Tr.ext' fun q hq => ?_
    rw [pr_co]
    show (if K00 N q then c ^ q.2.2 • φ (if q = (0, 0, 1) ∧ live N' q then algebraMap ℝ _ ν' else 0) else 0) = if q = (0, 0, 1) ∧ live N q then algebraMap ℝ _ ν else 0
    by_cases h : q = (0, 0, 1)
    · subst h
      rw [if_pos ⟨rfl, rfl, hq.2⟩, if_pos ⟨rfl, by norm_num, hq.2.trans_le hN⟩, if_pos ⟨rfl, hq⟩, pow_one, AlgHom.commutes, hν, map_mul, ← Algebra.smul_def]
    · rw [if_neg (show ¬ (q = (0, 0, 1) ∧ live N' q) from fun h' => h h'.1), if_neg (show ¬ (q = (0, 0, 1) ∧ live N q) from fun h' => h h'.1),
        map_zero, smul_zero, ite_self]
  have h := evN_map (pr φ c hN) K (pr_norm φ c hN hc K hK hφ) (Zk p' u a ha) (Nk p' u a ha x) hN (Tr.km N' ν') (Tr.km_pow _ _) (Tr.km N ν) (Tr.km_pow _ _) em F
  have ez : pr φ c hN (Zk p' u a ha) = Zk p u' b hb := by
    unfold Zk
    rw [map_mul, map_add, map_one]
    exact congrArg₂ _ (ec (-1)) (congrArg _ (es _ _ fun k hk => (hs k hk).2.2))
  have en : pr φ c hN (Nk p' u a ha x) = Nk p u' b hb x := by
    unfold Nk rk
    rw [map_mul, map_mul, map_add, map_add, map_one, map_smul, AlgHom.commutes]
    exact congrArg₂ _ (congrArg₂ _ (congrArg _ (congrArg _ (es _ _ fun k hk => (hs k hk).1))) (ec 1)) (congrArg _ (es _ _ fun k hk => (hs k hk).2.1))
  rw [ez, en] at h
  exact h

end FoldT

end

end ExA

end KerrPerfectFluid
