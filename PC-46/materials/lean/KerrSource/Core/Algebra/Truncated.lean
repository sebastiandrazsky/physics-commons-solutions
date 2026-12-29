import Mathlib

/-! # Truncated polynomials `E[κ₁,κ₂,μ]/((κ)³, μ^N)`

`κ₁, κ₂` carry the first two derivatives of the state across the path; `μ` is the square root of the parameter. The norm is the sum
of the norms of the coefficients; radii are put into the elements (`ϖ κ`, `ν μ`). -/

namespace KerrPerfectFluid

namespace ExA

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

abbrev Ix := ℕ × ℕ × ℕ
/-- Indices that are not zero in the quotient. -/
def live (N : ℕ) (q : Ix) : Prop := q.1 + q.2.1 < 3 ∧ q.2.2 < N
instance (N : ℕ) (q : Ix) : Decidable (live N q) := by unfold live; infer_instance
def liveS (N : ℕ) : Finset Ix := (Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range N).filter (live N)

structure Tr (N : ℕ) (E : Type) [Zero E] where
  co : Ix → E
  van : ∀ q, ¬ live N q → co q = 0

namespace Tr

variable {N : ℕ} {E : Type}

theorem ext' [Zero E] {f g : Tr N E} (h : ∀ q, live N q → f.co q = g.co q) : f = g := by
  cases f with | mk a ha => cases g with | mk b hb =>
  congr; funext q; by_cases hq : live N q
  · exact h q hq
  · rw [ha q hq, hb q hq]

variable [NormedCommRing E]

instance : Zero (Tr N E) := ⟨⟨fun _ => 0, fun _ _ => rfl⟩⟩
instance : Add (Tr N E) := ⟨fun f g => ⟨fun q => f.co q + g.co q, fun q h => by rw [f.van q h, g.van q h, add_zero]⟩⟩
instance : Neg (Tr N E) := ⟨fun f => ⟨fun q => -f.co q, fun q h => by rw [f.van q h, neg_zero]⟩⟩
instance : Mul (Tr N E) := ⟨fun f g => ⟨fun q => if live N q then ∑ p ∈ Finset.HasAntidiagonal.antidiagonal q, f.co p.1 * g.co p.2 else 0,
  fun q h => if_neg h⟩⟩
/-- `c κ₁^i κ₂^j μ^k`. -/
def sgl (i : Ix) (c : E) : Tr N E := ⟨fun q => if q = i ∧ live N q then c else 0, fun q h => if_neg fun h' => h h'.2⟩
instance : One (Tr N E) := ⟨sgl (0, 0, 0) 1⟩
instance [NormedAlgebra ℝ E] : SMul ℝ (Tr N E) := ⟨fun c f => ⟨fun q => c • f.co q, fun q h => by rw [f.van q h, smul_zero]⟩⟩
instance : Norm (Tr N E) := ⟨fun f => ∑ q ∈ liveS N, ‖f.co q‖⟩

@[simp] theorem co_zero (q : Ix) : (0 : Tr N E).co q = 0 := rfl
@[simp] theorem co_add (f g : Tr N E) (q : Ix) : (f + g).co q = f.co q + g.co q := rfl
@[simp] theorem co_neg (f : Tr N E) (q : Ix) : (-f).co q = -f.co q := rfl
theorem co_mul (f g : Tr N E) (q : Ix) (h : live N q) :
    (f * g).co q = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal q, f.co p.1 * g.co p.2 := if_pos h

theorem norm_smul' [NormedAlgebra ℝ E] (c : ℝ) (f : Tr N E) : ‖c • f‖ = |c| * ‖f‖ := by
  have h : ∀ q, ‖(c • f).co q‖ = |c| * ‖f.co q‖ := fun q => by
    rw [show (c • f).co q = c • f.co q from rfl, norm_smul, Real.norm_eq_abs]
  show ∑ q ∈ liveS N, ‖(c • f).co q‖ = |c| * ∑ q ∈ liveS N, ‖f.co q‖
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => h q

private theorem mem_liveS {q : Ix} : q ∈ liveS N ↔ live N q := by
  rw [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range]
  unfold live
  omega

private theorem live_anti {q : Ix} {p : Ix × Ix} (hq : live N q) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal q) :
    live N p.1 ∧ live N p.2 := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  subst hp
  unfold live at *
  simp only [Prod.fst_add, Prod.snd_add] at hq
  omega

/-- Ring axioms. -/
theorem ring_laws : (∀ f g h : Tr N E, f * g * h = f * (g * h)) ∧ (∀ f g : Tr N E, f * g = g * f) ∧
    (∀ f : Tr N E, 1 * f = f) ∧ (∀ f g h : Tr N E, f * (g + h) = f * g + f * h) := by
  refine ⟨fun f g h => ext' fun q hq => ?_, fun f g => ext' fun q hq => ?_, fun f => ext' fun q hq => ?_,
    fun f g h => ext' fun q hq => ?_⟩
  · rw [co_mul _ _ _ hq, co_mul _ _ _ hq]
    have h1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal q, (f * g).co p.1 * h.co p.2 =
        ∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.1, f.co r.1 * g.co r.2 * h.co p.2 := fun p hp => by
      rw [co_mul _ _ _ (live_anti hq hp).1, Finset.sum_mul]
    have h2 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal q, f.co p.1 * (g * h).co p.2 =
        ∑ r ∈ Finset.HasAntidiagonal.antidiagonal p.2, f.co p.1 * (g.co r.1 * h.co r.2) := fun p hp => by
      rw [co_mul _ _ _ (live_anti hq hp).2, Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
      (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, c, d⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
      exact ⟨by rw [← h.1, ← h.2, add_assoc], trivial⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
      exact ⟨by rw [← h.1, ← h.2, add_assoc], trivial⟩
    · rintro ⟨⟨a, b⟩, c, d⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
      obtain ⟨-, rfl⟩ := h; rfl
    · rintro ⟨⟨a, b⟩, c, d⟩ h
      simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
      obtain ⟨-, rfl⟩ := h; rfl
    · rintro ⟨⟨a, b⟩, c, d⟩ h
      exact mul_assoc _ _ _
  · rw [co_mul _ _ _ hq, co_mul _ _ _ hq]
    refine Finset.sum_equiv (Equiv.prodComm _ _) (fun p => ?_) fun p _ => mul_comm _ _
    rw [Finset.HasAntidiagonal.mem_antidiagonal, Finset.HasAntidiagonal.mem_antidiagonal, add_comm]; rfl
  · rw [co_mul _ _ _ hq, Finset.sum_eq_single ((0, 0, 0), q)]
    · show (if (0, 0, 0) = ((0, 0, 0) : Ix) ∧ live N (0, 0, 0) then (1:E) else 0) * _ = _
      have h0 : live N (0, 0, 0) := by unfold live at *; simp only; omega
      rw [if_pos ⟨rfl, h0⟩, one_mul]
    · rintro ⟨a, b⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      show (if a = ((0, 0, 0) : Ix) ∧ live N a then (1:E) else 0) * _ = _
      rw [if_neg, zero_mul]
      rintro ⟨rfl, -⟩
      exact hne (Prod.ext rfl ((zero_add b).symm.trans hp))
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add q)) h
  · rw [co_add, co_mul _ _ _ hq, co_mul _ _ _ hq, co_mul _ _ _ hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [co_add, mul_add]

instance : CommRing (Tr N E) where
  add_assoc f g h := ext' fun j _ => add_assoc _ _ _
  zero_add f := ext' fun j _ => zero_add _
  add_zero f := ext' fun j _ => add_zero _
  add_comm f g := ext' fun j _ => add_comm _ _
  neg_add_cancel f := ext' fun j _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := ring_laws.1
  mul_comm := ring_laws.2.1
  one_mul := ring_laws.2.2.1
  mul_one f := by rw [ring_laws.2.1]; exact ring_laws.2.2.1 f
  left_distrib := ring_laws.2.2.2
  right_distrib f g h := by rw [ring_laws.2.1, ring_laws.2.2.2, ring_laws.2.1 h f, ring_laws.2.1 h g]
  zero_mul f := ext' fun j hj => by simp [co_mul _ _ _ hj]
  mul_zero f := ext' fun j hj => by simp [co_mul _ _ _ hj]

/-- Norm axioms. (`‖1‖ = 1` needs `0 < N`.) -/
theorem norm_laws : (‖(0 : Tr N E)‖ = 0) ∧ (∀ f g : Tr N E, ‖f + g‖ ≤ ‖f‖ + ‖g‖) ∧ (∀ f : Tr N E, ‖-f‖ = ‖f‖) ∧
    (∀ f : Tr N E, ‖f‖ = 0 → f = 0) ∧ (∀ f g : Tr N E, ‖f * g‖ ≤ ‖f‖ * ‖g‖) := by
  have hd : ∀ f : Tr N E, ‖f‖ = ∑ q ∈ liveS N, ‖f.co q‖ := fun f => rfl
  refine ⟨?_, fun f g => ?_, fun f => ?_, fun f h => ext' fun q hq => ?_, fun f g => ?_⟩
  · rw [hd]; exact Finset.sum_eq_zero fun q _ => by rw [co_zero, norm_zero]
  · rw [hd, hd, hd, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => norm_add_le _ _
  · rw [hd, hd]; exact Finset.sum_congr rfl fun q _ => norm_neg _
  · rw [hd] at h
    exact norm_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => norm_nonneg _).1 h q (mem_liveS.2 hq))
  · classical
    rw [hd, hd, hd, Finset.sum_mul_sum, ← Finset.sum_product']
    have h1 : ∀ q ∈ liveS N, ‖(f * g).co q‖ ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal q, ‖f.co p.1‖ * ‖g.co p.2‖ := fun q hq => by
      rw [co_mul _ _ _ (mem_liveS.1 hq)]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_mul_le _ _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      obtain ⟨q, hq, hp⟩ := Finset.mem_biUnion.1 hp
      have h2 := live_anti (mem_liveS.1 hq) hp
      exact Finset.mem_product.2 ⟨mem_liveS.2 h2.1, mem_liveS.2 h2.2⟩
    · intro q _ r _ hqr
      refine Finset.disjoint_left.2 fun p hp hp' => hqr ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hp'
      exact hp.symm.trans hp'

instance : NormedAddCommGroup (Tr N E) := AddGroupNorm.toNormedAddCommGroup
  { toFun := fun f => ‖f‖
    map_zero' := norm_laws.1
    add_le' := norm_laws.2.1
    neg' := norm_laws.2.2.1
    eq_zero_of_map_eq_zero' := norm_laws.2.2.2.1 }

instance : NormedCommRing (Tr N E) where
  dist_eq f g := by rw [dist_eq_norm, ← norm_neg]; exact congrArg norm (by abel)
  norm_mul_le := norm_laws.2.2.2.2
  mul_comm := ring_laws.2.1

variable [NormedAlgebra ℝ E]

@[simp] theorem co_smul (c : ℝ) (f : Tr N E) (q : Ix) : (c • f).co q = c • f.co q := rfl

instance : Module ℝ (Tr N E) where
  one_smul f := ext' fun j _ => one_smul ℝ _
  mul_smul a b f := ext' fun j _ => mul_smul a b _
  smul_zero a := ext' fun j _ => smul_zero a
  smul_add a f g := ext' fun j _ => smul_add a _ _
  add_smul a b f := ext' fun j _ => add_smul a b _
  zero_smul f := ext' fun j _ => zero_smul ℝ _

theorem smul_mul (c : ℝ) (f g : Tr N E) : c • f * g = c • (f * g) :=
  ext' fun j hj => by
    rw [co_mul _ _ _ hj, co_smul, co_mul _ _ _ hj, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [co_smul, smul_mul_assoc]

theorem mul_smul_ (c : ℝ) (f g : Tr N E) : f * c • g = c • (f * g) := by
  rw [ring_laws.2.1 f, smul_mul, ring_laws.2.1 g]

instance : Algebra ℝ (Tr N E) := Algebra.ofModule smul_mul mul_smul_

theorem norm_smul_le' (c : ℝ) (f : Tr N E) : ‖c • f‖ ≤ ‖c‖ * ‖f‖ := (norm_smul' c f).le

instance : NormedAlgebra ℝ (Tr N E) := { norm_smul_le := norm_smul_le' }

instance [CompleteSpace E] : CompleteSpace (Tr N E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hle : ∀ (f : Tr N E) (q : Ix), ‖f.co q‖ ≤ ‖f‖ := fun f q => by
    by_cases hq : live N q
    · exact Finset.single_le_sum (f := fun q => ‖f.co q‖) (fun q _ => norm_nonneg _) (mem_liveS.2 hq)
    · rw [f.van q hq, norm_zero]; exact norm_nonneg f
  have h1 : ∀ q, ∃ a, Filter.Tendsto (fun m => (u m).co q) Filter.atTop (nhds a) := fun q => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨M, fun m hm k hk => ?_⟩
    have h2 := hM m hm k hk
    have h3 := hle (u m - u k) q
    rw [dist_eq_norm] at h2 ⊢
    rw [sub_eq_add_neg] at h3 ⊢
    rw [sub_eq_add_neg] at h2
    exact h3.trans_lt h2
  choose a ha using h1
  have hv : ∀ q, ¬ live N q → a q = 0 := fun q hq =>
    tendsto_nhds_unique (ha q) (by simp only [fun m => (u m).van q hq]; exact tendsto_const_nhds)
  refine ⟨⟨a, hv⟩, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have h2 : Filter.Tendsto (fun m => ∑ q ∈ liveS N, ‖(u m).co q - a q‖) Filter.atTop (nhds (∑ q ∈ liveS N, 0)) :=
    tendsto_finset_sum _ fun q _ => tendsto_iff_norm_sub_tendsto_zero.1 (ha q)
  rw [Finset.sum_const_zero] at h2
  refine h2.congr fun m => Finset.sum_congr rfl fun q _ => ?_
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl

instance [NormOneClass E] [NeZero N] : NormOneClass (Tr N E) := ⟨by
  change ∑ q ∈ liveS N, ‖(if q = (0, 0, 0) ∧ live N q then (1:E) else 0)‖ = 1
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h0 : live N (0, 0, 0) := ⟨by norm_num, hN⟩
  rw [Finset.sum_eq_single (0, 0, 0)]
  · simp [h0]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (by simp [liveS, h0, hN]) h⟩

/-- Change of the coefficients. -/
theorem map_laws {E' : Type} [NormedCommRing E'] [NormedAlgebra ℝ E'] (φ : E →ₐ[ℝ] E') (K : ℝ) (h : ∀ a, ‖φ a‖ ≤ K * ‖a‖) :
    ∃ Φ : Tr N E →ₐ[ℝ] Tr N E', (∀ f q, (Φ f).co q = φ (f.co q)) ∧ ∀ f, ‖Φ f‖ ≤ K * ‖f‖ := by
  let F : Tr N E → Tr N E' := fun f => ⟨fun q => φ (f.co q), fun q hq => by rw [f.van q hq, map_zero]⟩
  have hm : ∀ f g, F (f * g) = F f * F g := fun f g => ext' fun q hq => by
    show φ ((f * g).co q) = _
    rw [co_mul _ _ _ hq, co_mul _ _ _ hq, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_mul φ _ _
  have ha : ∀ f g, F (f + g) = F f + F g := fun f g => ext' fun q _ => map_add φ _ _
  have hc : ∀ (c : ℝ) f, F (c • f) = c • F f := fun c f => ext' fun q _ => map_smul φ _ _
  have h1 : F 1 = 1 := ext' fun q _ => by
    show φ (if q = (0, 0, 0) ∧ live N q then 1 else 0) = if q = (0, 0, 0) ∧ live N q then 1 else 0
    split_ifs <;> simp
  refine ⟨AlgHom.ofLinearMap ⟨⟨F, ha⟩, hc⟩ h1 hm, fun f q => rfl, fun f => ?_⟩
  show ∑ q ∈ liveS N, ‖φ (f.co q)‖ ≤ K * ∑ q ∈ liveS N, ‖f.co q‖
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => h _

/-- `e κ₁^a κ₂^b μ^c`; a coefficient of `E` as a constant is `sgl (0,0,0) e`. -/
theorem sgl_mul (i j : Ix) (a b : E) : (sgl i a * sgl j b : Tr N E) = sgl (i + j) (a * b) := by
  refine ext' fun q hq => ?_
  rw [co_mul _ _ _ hq]
  show ∑ p ∈ Finset.HasAntidiagonal.antidiagonal q, (if p.1 = i ∧ live N p.1 then a else 0) *
    (if p.2 = j ∧ live N p.2 then b else 0) = if q = i + j ∧ live N q then a * b else 0
  by_cases h : q = i + j
  · have h2 : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal q := Finset.HasAntidiagonal.mem_antidiagonal.2 h.symm
    have h3 := live_anti hq h2
    rw [if_pos ⟨h, hq⟩, Finset.sum_eq_single (i, j)]
    · rw [if_pos ⟨rfl, h3.1⟩, if_pos ⟨rfl, h3.2⟩]
    · rintro ⟨x, y⟩ _ hne
      by_cases hx : x = i
      · rw [if_neg (c := y = j ∧ live N y), mul_zero]
        rintro ⟨hy, -⟩; exact hne (Prod.ext hx hy)
      · rw [if_neg (fun h => hx h.1), zero_mul]
    · exact fun h => absurd h2 h
  · rw [if_neg fun h' => h h'.1]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hx : p.1 = i
    · rw [if_neg (c := p.2 = j ∧ live N p.2), mul_zero]
      rintro ⟨hy, -⟩; exact h (by rw [← hp, hx, hy])
    · rw [if_neg (fun h => hx h.1), zero_mul]

end Tr

end

end ExA

end KerrPerfectFluid
