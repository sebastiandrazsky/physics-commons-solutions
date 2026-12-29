import Mathlib

/-! # Two Banach algebras

* `LA W`: families `f : G → E` with `∑ W.n j (f j) < ∞` and the convolution product. `W` is a submultiplicative family of norms.
  With `G = ℤ`: Laurent series in `ς = σ^{1/2}`. With `G = ℤ × ℤ`: double series in `ζ, η`. -/

namespace KerrPerfectFluid

namespace ExA

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

/-- A submultiplicative family of norms on `E`, indexed by the group `G`. -/
structure Wgt (G E : Type) [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E] where
  n : G → E → ℝ
  c : G → ℝ
  C : G → ℝ
  c_pos : ∀ j, 0 < c j
  lo : ∀ j a, c j * ‖a‖ ≤ n j a
  hi : ∀ j a, n j a ≤ C j * ‖a‖
  add : ∀ j a b, n j (a + b) ≤ n j a + n j b
  smul : ∀ j (r : ℝ) a, n j (r • a) = |r| * n j a
  mul : ∀ i j a b, n (i + j) (a * b) ≤ n i a * n j b

section wgt

variable {G E : Type} [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E] (W : Wgt G E)

theorem Wgt.zero (j : G) : W.n j 0 = 0 := by
  have h := W.smul j 0 0
  simpa using h
theorem Wgt.nonneg (j : G) (a : E) : 0 ≤ W.n j a :=
  (mul_nonneg (W.c_pos j).le (norm_nonneg a)).trans (W.lo j a)
theorem Wgt.neg (j : G) (a : E) : W.n j (-a) = W.n j a := by
  have h := W.smul j (-1) a
  simpa using h

private theorem Wgt.norm_le (j : G) (a : E) : ‖a‖ ≤ (W.c j)⁻¹ * W.n j a := by
  rw [← div_eq_inv_mul, le_div_iff₀ (W.c_pos j), mul_comm]; exact W.lo j a
private theorem Wgt.sub_le (j : G) (a b : E) : W.n j a - W.n j b ≤ W.n j (a - b) := by
  have h := W.add j (a - b) b
  rw [sub_add_cancel] at h; linarith
private theorem Wgt.cont (j : G) : Continuous (W.n j) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  have h0 : Filter.Tendsto (fun x => |W.C j| * ‖x - a‖) (nhds a) (nhds 0) := by
    have : Continuous fun x => |W.C j| * ‖x - a‖ := by fun_prop
    simpa using this.tendsto a
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun x => dist_nonneg) (fun x => ?_) h0)
  have hb : ∀ y, W.n j y ≤ |W.C j| * ‖y‖ := fun y =>
    (W.hi j y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  rw [Real.dist_eq, abs_le]
  have h1 := W.sub_le j x a
  have h2 := W.sub_le j a x
  have h3 := hb (x - a)
  have h4 := hb (a - x)
  rw [norm_sub_rev] at h4
  constructor <;> linarith
private theorem Wgt.sum_le {ι : Type*} (j : G) (s : Finset ι) (a : ι → E) :
    W.n j (∑ i ∈ s, a i) ≤ ∑ i ∈ s, W.n j (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; linarith [W.add j (a i) (∑ i ∈ s, a i)]
private theorem Wgt.summable [CompleteSpace E] {ι : Type*} (j : G) {a : ι → E} (h : Summable fun i => W.n j (a i)) :
    Summable a :=
  Summable.of_norm_bounded (h.mul_left (W.c j)⁻¹) fun i => W.norm_le j (a i)
private theorem Wgt.tsum_le [CompleteSpace E] {ι : Type*} (j : G) {a : ι → E} (h : Summable fun i => W.n j (a i)) :
    W.n j (∑' i, a i) ≤ ∑' i, W.n j (a i) :=
  le_of_tendsto_of_tendsto (((W.cont j).tendsto _).comp (W.summable j h).hasSum) h.hasSum
    (Filter.Eventually.of_forall fun s => W.sum_le j s a)

/-- `(j, i) ↦ (i, j - i)`. -/
private def eqv (G : Type) [AddCommGroup G] : G × G ≃ G × G where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp

structure LA where
  co : G → E
  sm : Summable fun j => W.n j (co j)

end wgt

namespace LA

section ring

variable {G E : Type} [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] {W : Wgt G E}

theorem ext' {f g : LA W} (h : ∀ j, f.co j = g.co j) : f = g := by
  cases f; cases g; congr; exact funext h

/-- The convolution converges, and the norm of the result is at most the product. -/
theorem conv (f g : LA W) : (∀ j, Summable fun i => f.co i * g.co (j - i)) ∧
    Summable (fun j => W.n j (∑' i, f.co i * g.co (j - i))) ∧
    ∑' j, W.n j (∑' i, f.co i * g.co (j - i)) ≤ (∑' j, W.n j (f.co j)) * ∑' j, W.n j (g.co j) := by
  have hF : Summable fun p : G × G => W.n p.1 (f.co p.1) * W.n p.2 (g.co p.2) :=
    f.sm.mul_of_nonneg g.sm (fun i => W.nonneg _ _) (fun i => W.nonneg _ _)
  have hF' : Summable fun p : G × G => W.n p.2 (f.co p.2) * W.n (p.1 - p.2) (g.co (p.1 - p.2)) :=
    (eqv G).summable_iff.2 hF
  have hb : ∀ j i, W.n j (f.co i * g.co (j - i)) ≤ W.n i (f.co i) * W.n (j - i) (g.co (j - i)) := fun j i => by
    have h := W.mul i (j - i) (f.co i) (g.co (j - i))
    rwa [add_sub_cancel] at h
  have h1 : ∀ j, Summable fun i => W.n i (f.co i) * W.n (j - i) (g.co (j - i)) := fun j => hF'.prod_factor j
  have h2 : ∀ j, Summable fun i => W.n j (f.co i * g.co (j - i)) := fun j =>
    Summable.of_nonneg_of_le (fun i => W.nonneg _ _) (hb j) (h1 j)
  have h3 : ∀ j, W.n j (∑' i, f.co i * g.co (j - i)) ≤ ∑' i, W.n i (f.co i) * W.n (j - i) (g.co (j - i)) := fun j =>
    (W.tsum_le j (h2 j)).trans ((h2 j).tsum_le_tsum (hb j) (h1 j))
  have h4 : Summable fun j => ∑' i, W.n i (f.co i) * W.n (j - i) (g.co (j - i)) := hF'.prod
  have h5 : Summable fun j => W.n j (∑' i, f.co i * g.co (j - i)) :=
    Summable.of_nonneg_of_le (fun i => W.nonneg _ _) h3 h4
  refine ⟨fun j => W.summable j (h2 j), h5, (h5.tsum_le_tsum h3 h4).trans (le_of_eq ?_)⟩
  rw [f.sm.tsum_mul_tsum g.sm hF, ← (eqv G).tsum_eq]
  exact (hF'.tsum_prod).symm

instance : Zero (LA W) := ⟨⟨fun _ => 0, by simp only [W.zero]; exact summable_zero⟩⟩
instance : Add (LA W) := ⟨fun f g => ⟨fun j => f.co j + g.co j,
  Summable.of_nonneg_of_le (fun j => W.nonneg j _) (fun j => W.add j _ _) (f.sm.add g.sm)⟩⟩
instance : Neg (LA W) := ⟨fun f => ⟨fun j => -f.co j, by simp only [W.neg]; exact f.sm⟩⟩
instance : SMul ℝ (LA W) := ⟨fun c f => ⟨fun j => c • f.co j, by simp only [W.smul]; exact f.sm.mul_left _⟩⟩
instance : Mul (LA W) := ⟨fun f g => ⟨fun j => ∑' i, f.co i * g.co (j - i), (conv f g).2.1⟩⟩
open Classical in
/-- `c` times the basis element `i`. -/
def sgl (i : G) (c : E) : LA W :=
  ⟨fun j => if j = i then c else 0, summable_of_ne_finset_zero (s := {i}) fun j hj => by
    rw [Finset.mem_singleton] at hj; simp only [hj, if_false, W.zero]⟩
instance : One (LA W) := ⟨sgl 0 1⟩

@[simp] theorem co_zero (j : G) : (0 : LA W).co j = 0 := rfl
@[simp] theorem co_add (f g : LA W) (j : G) : (f + g).co j = f.co j + g.co j := rfl
@[simp] theorem co_neg (f : LA W) (j : G) : (-f).co j = -f.co j := rfl
@[simp] theorem co_smul (c : ℝ) (f : LA W) (j : G) : (c • f).co j = c • f.co j := rfl
theorem co_mul (f g : LA W) (j : G) : (f * g).co j = ∑' i, f.co i * g.co (j - i) := rfl

/-- Ring axioms. -/
theorem ring_laws : (∀ f g h : LA W, f * g * h = f * (g * h)) ∧ (∀ f g : LA W, f * g = g * f) ∧
    (∀ f : LA W, 1 * f = f) ∧ (∀ f g h : LA W, f * (g + h) = f * g + f * h) := by
  refine ⟨fun f g h => ext' fun j => ?_, fun f g => ext' fun j => ?_, fun f => ext' fun j => ?_, fun f g h => ext' fun j => ?_⟩
  · have hT : Summable fun p : G × G => f.co p.1 * g.co p.2 * h.co (j - p.1 - p.2) := by
      refine W.summable j (Summable.of_nonneg_of_le (fun p => W.nonneg _ _) (fun p => ?_)
        (((f.sm.mul_of_nonneg g.sm (fun i => W.nonneg _ _) (fun i => W.nonneg _ _)).mul_of_nonneg h.sm
          (fun p => mul_nonneg (W.nonneg _ _) (W.nonneg _ _)) (fun i => W.nonneg _ _)).comp_injective
          (i := fun p : G × G => (p, j - p.1 - p.2)) fun p q h => (Prod.ext_iff.1 h).1))
      have h1 := W.mul (p.1 + p.2) (j - p.1 - p.2) (f.co p.1 * g.co p.2) (h.co (j - p.1 - p.2))
      rw [show p.1 + p.2 + (j - p.1 - p.2) = j by abel] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (W.mul _ _ _ _) (W.nonneg _ _))
    have hT' : Summable fun p : G × G => f.co p.2 * g.co (p.1 - p.2) * h.co (j - p.2 - (p.1 - p.2)) :=
      (eqv G).summable_iff.2 hT
    have hR : (f * (g * h)).co j = ∑' p : G × G, f.co p.1 * g.co p.2 * h.co (j - p.1 - p.2) := by
      rw [hT.tsum_prod, co_mul]
      refine tsum_congr fun i => ?_
      rw [co_mul, ← ((conv g h).1 (j - i)).tsum_mul_left]
      exact tsum_congr fun k => (mul_assoc _ _ _).symm
    have hL : (f * g * h).co j = ∑' p : G × G, f.co p.2 * g.co (p.1 - p.2) * h.co (j - p.2 - (p.1 - p.2)) := by
      rw [hT'.tsum_prod, co_mul]
      refine tsum_congr fun i => ?_
      rw [co_mul, ← ((conv f g).1 i).tsum_mul_right]
      exact tsum_congr fun k => by rw [sub_sub_sub_cancel_right]
    rw [hL, hR]
    exact (eqv G).tsum_eq fun p : G × G => f.co p.1 * g.co p.2 * h.co (j - p.1 - p.2)
  · rw [co_mul, co_mul, ← (Equiv.subLeft j).tsum_eq]
    exact tsum_congr fun i => by simp [mul_comm]
  · classical
    rw [co_mul, tsum_eq_single 0]
    · show (if (0:G) = 0 then (1:E) else 0) * _ = _
      simp
    · intro i hi
      show (if i = 0 then (1:E) else 0) * _ = _
      simp [hi]
  · rw [co_add, co_mul, co_mul, co_mul, ← ((conv f g).1 j).tsum_add ((conv f h).1 j)]
    exact tsum_congr fun i => by rw [co_add, mul_add]

instance : CommRing (LA W) where
  add_assoc f g h := ext' fun j => add_assoc _ _ _
  zero_add f := ext' fun j => zero_add _
  add_zero f := ext' fun j => add_zero _
  add_comm f g := ext' fun j => add_comm _ _
  neg_add_cancel f := ext' fun j => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := ring_laws.1
  mul_comm := ring_laws.2.1
  one_mul := ring_laws.2.2.1
  mul_one f := by rw [ring_laws.2.1]; exact ring_laws.2.2.1 f
  left_distrib := ring_laws.2.2.2
  right_distrib f g h := by rw [ring_laws.2.1, ring_laws.2.2.2, ring_laws.2.1 h f, ring_laws.2.1 h g]
  zero_mul f := ext' fun j => by simp [co_mul]
  mul_zero f := ext' fun j => by simp [co_mul]

instance : Norm (LA W) := ⟨fun f => ∑' j, W.n j (f.co j)⟩
theorem norm_def (f : LA W) : ‖f‖ = ∑' j, W.n j (f.co j) := rfl

/-- Norm axioms. -/
theorem norm_laws : (‖(0 : LA W)‖ = 0) ∧ (∀ f g : LA W, ‖f + g‖ ≤ ‖f‖ + ‖g‖) ∧ (∀ f : LA W, ‖-f‖ = ‖f‖) ∧
    (∀ f : LA W, ‖f‖ = 0 → f = 0) ∧ (∀ (c : ℝ) (f : LA W), ‖c • f‖ = |c| * ‖f‖) := by
  refine ⟨?_, fun f g => ?_, fun f => ?_, fun f h => ext' fun j => ?_, fun c f => ?_⟩
  · simp [norm_def, W.zero]
  · rw [norm_def, norm_def, norm_def, ← f.sm.tsum_add g.sm]
    exact (f + g).sm.tsum_le_tsum (fun j => W.add j _ _) (f.sm.add g.sm)
  · simp only [norm_def, co_neg, W.neg]
  · have h1 := (hasSum_zero_iff_of_nonneg fun j => W.nonneg j (f.co j)).1 (by rw [← h]; exact f.sm.hasSum)
    have h2 := W.norm_le j (f.co j)
    rw [show W.n j (f.co j) = 0 from congrFun h1 j, mul_zero] at h2
    exact norm_le_zero_iff.1 h2
  · simp only [norm_def, co_smul, W.smul, tsum_mul_left]

instance : NormedAddCommGroup (LA W) := AddGroupNorm.toNormedAddCommGroup
  { toFun := fun f => ‖f‖
    map_zero' := norm_laws.1
    add_le' := norm_laws.2.1
    neg' := norm_laws.2.2.1
    eq_zero_of_map_eq_zero' := norm_laws.2.2.2.1 }

instance : NormedCommRing (LA W) where
  dist_eq f g := by rw [dist_eq_norm, ← norm_neg]; exact congrArg norm (by abel)
  norm_mul_le f g := (conv f g).2.2
  mul_comm := ring_laws.2.1

instance : Module ℝ (LA W) where
  one_smul f := ext' fun j => one_smul ℝ _
  mul_smul a b f := ext' fun j => mul_smul a b _
  smul_zero a := ext' fun j => smul_zero a
  smul_add a f g := ext' fun j => smul_add a _ _
  add_smul a b f := ext' fun j => add_smul a b _
  zero_smul f := ext' fun j => zero_smul ℝ _

theorem smul_mul (c : ℝ) (f g : LA W) : c • f * g = c • (f * g) :=
  ext' fun j => by simp only [co_mul, co_smul, smul_mul_assoc]; exact tsum_const_smul'' c

instance : NormedAlgebra ℝ (LA W) :=
  { Algebra.ofModule smul_mul (fun c f g => by rw [mul_comm, smul_mul, mul_comm]) with
    norm_smul_le := fun c f => by rw [norm_laws.2.2.2.2, Real.norm_eq_abs] }

instance : CompleteSpace (LA W) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hle : ∀ (f : LA W) (s : Finset G), ∑ j ∈ s, W.n j (f.co j) ≤ ‖f‖ := fun f s =>
    f.sm.sum_le_tsum s fun j _ => W.nonneg _ _
  have h1 : ∀ j, ∃ a, Filter.Tendsto (fun m => (u m).co j) Filter.atTop (nhds a) := fun j => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu (W.c j * ε) (mul_pos (W.c_pos j) hε)
    refine ⟨M, fun m hm k hk => ?_⟩
    have h2 := hM m hm k hk
    have h3 := hle (u m - u k) {j}
    rw [Finset.sum_singleton] at h3
    have h4 := W.lo j ((u m - u k).co j)
    rw [dist_eq_norm] at h2 ⊢
    have h5 : W.c j * ‖(u m).co j - (u k).co j‖ < W.c j * ε := by
      rw [sub_eq_add_neg]; exact (h4.trans h3).trans_lt h2
    exact lt_of_mul_lt_mul_left h5 (W.c_pos j).le
  choose a ha using h1
  have h2 : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ s : Finset G, ∑ j ∈ s, W.n j ((u m).co j - a j) ≤ ε := fun ε hε => by
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨M, fun m hm s => ?_⟩
    have ht : Filter.Tendsto (fun k => ∑ j ∈ s, W.n j ((u m).co j - (u k).co j)) Filter.atTop
        (nhds (∑ j ∈ s, W.n j ((u m).co j - a j))) :=
      tendsto_finset_sum _ fun j _ => ((W.cont j).tendsto _).comp (tendsto_const_nhds.sub (ha j))
    refine le_of_tendsto ht (Filter.eventually_atTop.2 ⟨M, fun k hk => ?_⟩)
    have h3 := hle (u m - u k) s
    have h4 := hM m hm k hk
    rw [dist_eq_norm] at h4
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h3.trans h4.le)
    rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
  have h3 : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∃ g : LA W, (∀ j, g.co j = (u m).co j - a j) ∧ ‖g‖ ≤ ε := fun ε hε => by
    obtain ⟨M, hM⟩ := h2 ε hε
    refine ⟨M, fun m hm => ?_⟩
    have hs := summable_of_sum_le (fun j => W.nonneg j ((u m).co j - a j)) (hM m hm)
    exact ⟨⟨fun j => (u m).co j - a j, hs⟩, fun j => rfl, hs.tsum_le_of_sum_le (hM m hm)⟩
  obtain ⟨M, hM⟩ := h3 1 one_pos
  obtain ⟨g, hg, -⟩ := hM M le_rfl
  refine ⟨u M - g, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := h3 (ε / 2) (half_pos hε)
  refine ⟨K, fun m hm => ?_⟩
  obtain ⟨d, hd, hd'⟩ := hK m hm
  have h4 : u m - (u M - g) = d := ext' fun j => by
    rw [hd, sub_eq_add_neg, sub_eq_add_neg, co_add, co_neg, co_add, co_neg, hg]; abel
  rw [dist_eq_norm, h4]; linarith

theorem sgl_mul (i j : G) (a b : E) : (sgl i a * sgl j b : LA W) = sgl (i + j) (a * b) := by
  classical
  refine ext' fun k => ?_
  have hs : ∀ (i : G) (c : E) (k : G), (sgl i c : LA W).co k = if k = i then c else 0 := fun i c k => by
    unfold sgl; congr
  rw [co_mul, tsum_eq_single i]
  · rw [hs, hs, hs, if_pos rfl]
    by_cases h : k = i + j
    · rw [if_pos h, if_pos (by rw [h]; abel)]
    · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; abel)), mul_zero]
  · intro m hm; rw [hs, if_neg hm, zero_mul]

/-- The Kronecker symbol does not enter the norm: `‖sgl i a‖ = W.n i a`. -/
theorem norm_sgl (i : G) (a : E) : ‖(sgl i a : LA W)‖ = W.n i a := by
  classical
  rw [norm_def, tsum_eq_single i]
  · show W.n i (if i = i then a else 0) = _
    rw [if_pos rfl]
  · intro m hm
    show W.n m (if m = i then a else 0) = _
    rw [if_neg hm, W.zero]

end ring

/-- A bounded change of the coefficients is a continuous homomorphism. -/
theorem map_laws {G E E' : Type} [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    [NormedCommRing E'] [NormedAlgebra ℝ E'] [CompleteSpace E'] {W : Wgt G E} {W' : Wgt G E'} (φ : E →ₐ[ℝ] E') (K : ℝ)
    (h : ∀ j a, W'.n j (φ a) ≤ K * W.n j a) :
    ∃ Φ : LA W →ₐ[ℝ] LA W', (∀ f j, (Φ f).co j = φ (f.co j)) ∧ ∀ f, ‖Φ f‖ ≤ K * ‖f‖ := by
  classical
  have hsm : ∀ f : LA W, Summable fun j => W'.n j (φ (f.co j)) := fun f =>
    Summable.of_nonneg_of_le (fun j => W'.nonneg j _) (fun j => h j _) (f.sm.mul_left K)
  have hφ : Continuous φ := by
    refine AddMonoidHomClass.continuous_of_bound φ ((W'.c 0)⁻¹ * (|K| * |W.C 0|)) fun a => ?_
    refine (W'.norm_le 0 _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((h 0 a).trans ?_) (inv_nonneg.2 (W'.c_pos 0).le)
    calc K * W.n 0 a ≤ |K| * W.n 0 a := mul_le_mul_of_nonneg_right (le_abs_self _) (W.nonneg _ _)
      _ ≤ |K| * (|W.C 0| * ‖a‖) := mul_le_mul_of_nonneg_left
          ((W.hi 0 a).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) (abs_nonneg _)
      _ = _ := by ring
  let F : LA W → LA W' := fun f => ⟨fun j => φ (f.co j), hsm f⟩
  have hF : ∀ f j, (F f).co j = φ (f.co j) := fun f j => rfl
  have hm : ∀ f g, F (f * g) = F f * F g := fun f g => ext' fun j => by
    rw [hF, co_mul, co_mul, (conv f g).1 j |>.map_tsum φ hφ]
    exact tsum_congr fun i => map_mul φ _ _
  have ha : ∀ f g, F (f + g) = F f + F g := fun f g => ext' fun j => map_add φ _ _
  have hc : ∀ (c : ℝ) f, F (c • f) = c • F f := fun c f => ext' fun j => map_smul φ _ _
  have h1 : F 1 = 1 := ext' fun j => by
    show φ (if j = 0 then 1 else 0) = if j = 0 then 1 else 0
    split_ifs <;> simp
  refine ⟨AlgHom.ofLinearMap ⟨⟨F, ha⟩, hc⟩ h1 hm, fun f j => rfl, fun f => ?_⟩
  show ∑' j, W'.n j (φ (f.co j)) ≤ K * ∑' j, W.n j (f.co j)
  rw [← tsum_mul_left]
  exact (hsm f).tsum_le_tsum (fun j => h j _) (f.sm.mul_left K)

def map {G E E' : Type} [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    [NormedCommRing E'] [NormedAlgebra ℝ E'] [CompleteSpace E'] {W : Wgt G E} {W' : Wgt G E'} (φ : E →ₐ[ℝ] E') (K : ℝ)
    (h : ∀ j a, W'.n j (φ a) ≤ K * W.n j a) : LA W →ₐ[ℝ] LA W' := (map_laws φ K h).choose

end LA

end

end ExA

end KerrPerfectFluid
