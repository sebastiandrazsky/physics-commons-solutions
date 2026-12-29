import KerrSource.Core.Setup.NormLemmas

/-! # Homomorphisms between the algebras of the family.

`dg α β γ`: `κ₁ ↦ α κ₁`, `κ₂ ↦ β κ₂`, `μ ↦ γ μ`. `tmap φ`: change of the coefficients. Both commute with the evaluation of fields. -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Homs

section ev

variable {B B' : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormedCommRing B'] [NormedAlgebra ℝ B'] [CompleteSpace B']

theorem hom_evF (Ψ : B →ₐ[ℝ] B') (K : ℝ) (hK : ∀ f, ‖Ψ f‖ ≤ K * ‖f‖) (z n : B) (F : Fld) : Ψ (evF z n F) = evF (Ψ z) (Ψ n) F := by
  let Ψc : B →L[ℝ] B' := Ψ.toLinearMap.mkContinuous K hK
  have hs : Summable fun q : ℕ × ℕ => cf F.1 q.1 q.2 • (z ^ q.1 * n ^ q.2) := ((evR_laws z n).2.2.2 F.1 F.2).of_norm
  show Ψc (∑' q : ℕ × ℕ, cf F.1 q.1 q.2 • (z ^ q.1 * n ^ q.2)) = ∑' q : ℕ × ℕ, cf F.1 q.1 q.2 • ((Ψ z) ^ q.1 * (Ψ n) ^ q.2)
  rw [Ψc.map_tsum hs]
  refine tsum_congr fun q => ?_
  show Ψ _ = _
  rw [map_smul, map_mul, map_pow, map_pow]
theorem hom_evN (Ψ : B →ₐ[ℝ] B') (K : ℝ) (hK : ∀ f, ‖Ψ f‖ ≤ K * ‖f‖) (z n m : B) (z' n' m' : B') (N : ℕ) (hm : m ^ N = 0) (hm' : m' ^ N = 0)
    (hz : Ψ z = z') (hn : Ψ n = n') (hmm : Ψ m = m') (F : Mu Fld) : Ψ (evN (evF z n) N m hm F) = evN (evF z' n') N m' hm' F := by
  rw [evN_apply, evN_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, hom_evF Ψ K hK, hz, hn, hmm]

end ev

theorem anti {q : Ix} {x : Ix × Ix} : x ∈ Finset.HasAntidiagonal.antidiagonal q ↔
    x.1.1 + x.2.1 = q.1 ∧ x.1.2.1 + x.2.2.1 = q.2.1 ∧ x.1.2.2 + x.2.2.2 = q.2.2 := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal, Prod.ext_iff, Prod.ext_iff]; rfl

section dg

variable {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E]

def dF (α β γ : ℝ) (q : Ix) : ℝ := α ^ q.1 * β ^ q.2.1 * γ ^ q.2.2
def dgL (α β γ : ℝ) : Tr N E →ₗ[ℝ] Tr N E where
  toFun f := ⟨fun q => dF α β γ q • f.co q, fun q h => by rw [f.van q h, smul_zero]⟩
  map_add' f g := Tr.ext' fun q _ => smul_add _ _ _
  map_smul' c f := Tr.ext' fun q _ => smul_comm _ _ _
theorem dgL_sgl (α β γ : ℝ) (i : Ix) (c : E) : dgL α β γ (Tr.sgl i c : Tr N E) = Tr.sgl i (dF α β γ i • c) := by
  refine Tr.ext' fun q hq => ?_
  show dF α β γ q • (Tr.sgl i c : Tr N E).co q = _
  by_cases h : q = i
  · subst h; simp [Tr.sgl, hq]
  · simp [Tr.sgl, h]
/-- The scaling homomorphism. -/
def dg (α β γ : ℝ) : Tr N E →ₐ[ℝ] Tr N E := AlgHom.ofLinearMap (dgL α β γ)
  (by show dgL α β γ (Tr.sgl (0, 0, 0) 1) = Tr.sgl (0, 0, 0) 1; rw [dgL_sgl]; simp [dF])
  (fun f g => Tr.ext' fun q hq => by
    show dF α β γ q • (f * g).co q = (dgL α β γ f * dgL α β γ g).co q
    rw [Tr.co_mul _ _ _ hq, Tr.co_mul _ _ _ hq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := anti.1 hx
    show _ = (dF α β γ x.1 • f.co x.1) * (dF α β γ x.2 • g.co x.2)
    rw [smul_mul_smul_comm]
    congr 1
    simp only [dF, ← h1, ← h2, ← h3, pow_add]; ring)
theorem dg_co (α β γ : ℝ) (f : Tr N E) (q : Ix) : (dg α β γ f).co q = (α ^ q.1 * β ^ q.2.1 * γ ^ q.2.2) • f.co q := rfl
theorem dg_sgl (α β γ : ℝ) (i : Ix) (c : E) : dg α β γ (Tr.sgl i c : Tr N E) = Tr.sgl i ((α ^ i.1 * β ^ i.2.1 * γ ^ i.2.2) • c) := dgL_sgl α β γ i c
theorem dg_cst (α β γ : ℝ) (c : E) : dg α β γ (Tr.cst N c) = Tr.cst N c := by unfold Tr.cst; rw [dg_sgl]; simp
theorem dg_ser (α β γ : ℝ) (c : ℕ → E) : dg α β γ (Tr.ser N c) = Tr.ser N fun k => γ ^ k • c k := by
  refine Tr.ext' fun q hq => ?_
  rw [dg_co]
  obtain ⟨a, b, k⟩ := q
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h; simp [Tr.ser, hq.2]
  · have : ¬ (a = 0 ∧ b = 0 ∧ k < N) := fun h' => h ⟨h'.1, h'.2.1⟩
    simp only [Tr.ser]; rw [ite_eq_right this, ite_eq_right this, smul_zero]
theorem dg_k1 (α β γ ϖ : ℝ) : dg α β γ (Tr.k1 N ϖ : Tr N E) = Tr.k1 N (α * ϖ) := by
  unfold Tr.k1; rw [dg_sgl]; simp [Algebra.smul_def]
theorem dg_k2 (α β γ ϖ : ℝ) : dg α β γ (Tr.k2 N ϖ : Tr N E) = Tr.k2 N (β * ϖ) := by
  unfold Tr.k2; rw [dg_sgl]; simp [Algebra.smul_def]
theorem dg_km (α β γ ν : ℝ) : dg α β γ (Tr.km N ν : Tr N E) = Tr.km N (γ * ν) := by
  unfold Tr.km; rw [dg_sgl]; simp [Algebra.smul_def]
theorem dg_norm {α β γ : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) (f : Tr N E) : ‖dg α β γ f‖ ≤ ‖f‖ := by
  refine Finset.sum_le_sum fun q _ => ?_
  rw [dg_co, norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) hα) (by positivity) (pow_le_one₀ (abs_nonneg _) hβ)) (by positivity)
    (pow_le_one₀ (abs_nonneg _) hγ)

end dg

section tmap

variable {N : ℕ} {E E' : Type} [NormedCommRing E] [NormedAlgebra ℝ E] [NormedCommRing E'] [NormedAlgebra ℝ E']

/-- Change of the coefficients. -/
def tmap (N : ℕ) (φ : E →ₐ[ℝ] E') (K : ℝ) (h : ∀ a, ‖φ a‖ ≤ K * ‖a‖) : Tr N E →ₐ[ℝ] Tr N E' := (Tr.map_laws φ K h).choose

variable (φ : E →ₐ[ℝ] E') (K : ℝ) (h : ∀ a, ‖φ a‖ ≤ K * ‖a‖)

theorem tmap_co (f : Tr N E) (q : Ix) : (tmap N φ K h f).co q = φ (f.co q) := (Tr.map_laws φ K h).choose_spec.1 f q
theorem tmap_norm (f : Tr N E) : ‖tmap N φ K h f‖ ≤ K * ‖f‖ := (Tr.map_laws φ K h).choose_spec.2 f
theorem tmap_sgl (i : Ix) (c : E) : tmap N φ K h (Tr.sgl i c : Tr N E) = (Tr.sgl i (φ c) : Tr N E') := by
  refine Tr.ext' fun q hq => ?_
  rw [tmap_co]
  by_cases h' : q = i
  · subst h'; simp [Tr.sgl, hq]
  · simp [Tr.sgl, h']
theorem tmap_cst (c : E) : tmap N φ K h (Tr.cst N c : Tr N E) = (Tr.cst N (φ c) : Tr N E') := tmap_sgl φ K h _ _
theorem tmap_ser (c : ℕ → E) : tmap N φ K h (Tr.ser N c : Tr N E) = (Tr.ser N fun k => φ (c k) : Tr N E') := by
  refine Tr.ext' fun q hq => ?_
  rw [tmap_co]
  simp only [Tr.ser]
  split_ifs
  · rfl
  · exact map_zero φ
theorem tmap_k1 (ϖ : ℝ) : tmap N φ K h (Tr.k1 N ϖ : Tr N E) = (Tr.k1 N ϖ : Tr N E') := by unfold Tr.k1; rw [tmap_sgl, AlgHom.commutes]
theorem tmap_k2 (ϖ : ℝ) : tmap N φ K h (Tr.k2 N ϖ : Tr N E) = (Tr.k2 N ϖ : Tr N E') := by unfold Tr.k2; rw [tmap_sgl, AlgHom.commutes]
theorem tmap_km (ν : ℝ) : tmap N φ K h (Tr.km N ν : Tr N E) = (Tr.km N ν : Tr N E') := by unfold Tr.km; rw [tmap_sgl, AlgHom.commutes]

end tmap

section evP

variable {D D' : Type} [NormedCommRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [NormedCommRing D'] [NormedAlgebra ℝ D'] [CompleteSpace D']

/-- Evaluation of a field on a path: `ph` and `at_` are special cases by `rfl`. -/
def evP (N : ℕ) (ϖ ν : ℝ) (x sg sgi : D) (l g gi : ℕ → D) : Mu Fld →ₐ[ℝ] Tr N D :=
  evN (evF (Tr.zP N ϖ sgi fun k => ν ^ k • gi k) (Tr.nP N ϖ x sg (fun k => ν ^ k • l k) fun k => ν ^ k • g k)) N (Tr.km N ν) (Tr.km_pow _ _)
/-- `κ ↦ s κ`, `μ ↦ c μ`. -/
theorem dg_evP (N : ℕ) (ϖ ν : ℝ) (x sg sgi : D) (l g gi : ℕ → D) (s c : ℝ) (hs : |s| ≤ 1) (hc : |c| ≤ 1) (F : Mu Fld) :
    dg s s c (evP N ϖ ν x sg sgi l g gi F) = evP N (s * ϖ) (c * ν) x sg sgi l g gi F := by
  refine hom_evN (dg s s c : Tr N D →ₐ[ℝ] Tr N D) 1 (fun f : Tr N D => by rw [one_mul]; exact dg_norm hs hs hc f) _ _ _ _ _ _ N _ _ ?_ ?_ (dg_km _ _ _ _) F
  · simp only [Tr.zP, map_mul, map_add, map_sub, map_pow, map_one, dg_cst, dg_k2, dg_ser, smul_smul, mul_pow]
  · simp only [Tr.nP, Tr.rP, map_mul, map_add, map_sub, map_pow, map_one, dg_cst, dg_k1, dg_k2, dg_ser, smul_smul, mul_pow]
theorem tmap_evP (φ : D →ₐ[ℝ] D') (K : ℝ) (h : ∀ a, ‖φ a‖ ≤ K * ‖a‖) (N : ℕ) (ϖ ν : ℝ) (x sg sgi : D) (l g gi : ℕ → D) (F : Mu Fld) :
    tmap N φ K h (evP N ϖ ν x sg sgi l g gi F) = evP N ϖ ν (φ x) (φ sg) (φ sgi) (fun k => φ (l k)) (fun k => φ (g k)) (fun k => φ (gi k)) F := by
  refine hom_evN (tmap N φ K h) K (tmap_norm φ K h) _ _ _ _ _ _ N _ _ ?_ ?_ (tmap_km _ _ _ _) F
  · simp only [Tr.zP, map_mul, map_add, map_sub, map_pow, map_one, tmap_cst, tmap_k2, tmap_ser, map_smul]
  · simp only [Tr.nP, Tr.rP, map_mul, map_add, map_sub, map_pow, map_one, tmap_cst, tmap_k1, tmap_k2, tmap_ser, map_smul]

end evP

end Homs

end

end ExA

end KerrPerfectFluid
