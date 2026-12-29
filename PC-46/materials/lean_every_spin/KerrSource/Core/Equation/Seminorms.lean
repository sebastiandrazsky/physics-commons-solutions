import KerrSource.Core.Setup.NormLemmas

/-! # Seminorms on the algebras of the path

`gN w s f = Σ_{q,j} w_j s(f_{q,j})` for a weight `w` and a seminorm `s` on the coefficients. -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

/-- A seminorm below the norm. -/
structure Sn (E : Type) [NormedCommRing E] [NormedAlgebra ℝ E] where
  s : E → ℝ
  nonneg : ∀ a, 0 ≤ s a
  add : ∀ a b, s (a + b) ≤ s a + s b
  smul : ∀ (r : ℝ) a, s (r • a) = |r| * s a
  le : ∀ a, s a ≤ ‖a‖

section gen

variable {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E]

def nn (w : ℤ → ℝ) (s : Sn E) (j : ℤ) (a : E) : ℝ≥0∞ := ENNReal.ofReal (w j * s.s a)

variable {w : ℤ → ℝ} {s : Sn E}

theorem Sn.zero (s : Sn E) : s.s 0 = 0 := by have h := s.smul 0 0; simpa using h
theorem nn_zero (j : ℤ) : nn w s j 0 = 0 := by simp [nn, s.zero]
theorem nn_add (hw : ∀ j, 0 ≤ w j) (j : ℤ) (a b : E) : nn w s j (a + b) ≤ nn w s j a + nn w s j b := by
  unfold nn
  rw [← ENNReal.ofReal_add (mul_nonneg (hw j) (s.nonneg _)) (mul_nonneg (hw j) (s.nonneg _)), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (s.add _ _) (hw j))
theorem nn_smul (j : ℤ) (r : ℝ) (a : E) : nn w s j (r • a) = ENNReal.ofReal |r| * nn w s j a := by
  unfold nn
  rw [← ENNReal.ofReal_mul (abs_nonneg r), s.smul]; congr 1; ring
theorem nn_le (hw : ∀ j, 0 ≤ w j) (j : ℤ) (a : E) : nn w s j a ≤ ENNReal.ofReal (w j) * ‖a‖ₑ := by
  unfold nn
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (hw j)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (s.le _) (hw j))
theorem nn_sum (hw : ∀ j, 0 ≤ w j) (j : ℤ) {ι : Type*} (t : Finset ι) (f : ι → E) :
    nn w s j (∑ i ∈ t, f i) ≤ ∑ i ∈ t, nn w s j (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [nn_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (nn_add hw j _ _).trans (by gcongr)
/-- Countable subadditivity. -/
theorem nn_tsum (hw : ∀ j, 0 ≤ w j) (j : ℤ) {ι : Type*} (f : ι → E) (hf : Summable f) :
    nn w s j (∑' i, f i) ≤ ∑' i, nn w s j (f i) := by
  have h1 : ∀ t : Finset ι, nn w s j (∑' i, f i) ≤
      (∑' i, nn w s j (f i)) + ENNReal.ofReal (w j) * ‖(∑' i, f i) - ∑ i ∈ t, f i‖ₑ := fun t => by
    calc nn w s j (∑' i, f i) = nn w s j ((∑ i ∈ t, f i) + ((∑' i, f i) - ∑ i ∈ t, f i)) := by rw [add_sub_cancel]
      _ ≤ _ := (nn_add hw j _ _).trans (add_le_add ((nn_sum hw j t f).trans (ENNReal.sum_le_tsum t)) (nn_le hw j _))
  have h2 : Filter.Tendsto (fun t : Finset ι => (∑' i, nn w s j (f i)) +
      ENNReal.ofReal (w j) * ‖(∑' i, f i) - ∑ i ∈ t, f i‖ₑ) Filter.atTop (nhds ((∑' i, nn w s j (f i)) + ENNReal.ofReal (w j) * 0)) := by
    refine Filter.Tendsto.add tendsto_const_nhds (ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top))
    have h3 : Filter.Tendsto (fun t : Finset ι => (∑' i, f i) - ∑ i ∈ t, f i) Filter.atTop (nhds 0) := by
      have h4 := (tendsto_const_nhds (x := ∑' i, f i)).sub hf.hasSum
      simpa using h4
    have h5 := (continuous_enorm.tendsto (0:E)).comp h3
    simpa [Function.comp_def] using h5
  have h3 := ge_of_tendsto' h2 h1
  simpa using h3

variable {W : Wgt ℤ E}

def gL (w : ℤ → ℝ) (s : Sn E) (f : LA W) : ℝ≥0∞ := ∑' j, nn w s j (f.co j)

theorem gL_zero : gL w s (0 : LA W) = 0 := by
  unfold gL; rw [ENNReal.tsum_eq_zero]; exact fun j => nn_zero j
theorem gL_add (hw : ∀ j, 0 ≤ w j) (f g : LA W) : gL w s (f + g) ≤ gL w s f + gL w s g := by
  unfold gL; rw [← ENNReal.tsum_add]; exact ENNReal.tsum_le_tsum fun j => nn_add hw j _ _
theorem gL_smul (r : ℝ) (f : LA W) : gL w s (r • f) = ENNReal.ofReal |r| * gL w s f := by
  unfold gL; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun j => nn_smul j r _
theorem gL_sgl (i : ℤ) (a : E) : gL w s (LA.sgl i a : LA W) = nn w s i a := by
  unfold gL
  rw [tsum_eq_single i]
  · simp [LA.sgl]
  · intro j hj; simp [LA.sgl, hj, nn_zero]

variable [CompleteSpace E]

theorem gL_sum (hw : ∀ j, 0 ≤ w j) {ι : Type*} (t : Finset ι) (f : ι → LA W) :
    gL w s (∑ i ∈ t, f i) ≤ ∑ i ∈ t, gL w s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [gL_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (gL_add hw _ _).trans (by gcongr)

/-- Submultiplicativity, for three seminorms. -/
theorem gL_mul {s1 s2 s3 : Sn E} (hw : ∀ j, 0 ≤ w j) (hm : ∀ i j, w (i + j) ≤ w i * w j)
    (hs : ∀ a b, s3.s (a * b) ≤ s1.s a * s2.s b) (f g : LA W) : gL w s3 (f * g) ≤ gL w s1 f * gL w s2 g := by
  have h0 : ∀ i j a b, nn w s3 (i + j) (a * b) ≤ nn w s1 i a * nn w s2 j b := fun i j a b => by
    unfold nn
    rw [← ENNReal.ofReal_mul (mul_nonneg (hw i) (s1.nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc w (i + j) * s3.s (a * b) ≤ (w i * w j) * (s1.s a * s2.s b) :=
          mul_le_mul (hm i j) (hs a b) (s3.nonneg _) (mul_nonneg (hw i) (hw j))
      _ = _ := by ring
  calc gL w s3 (f * g) ≤ ∑' j, ∑' i, nn w s1 i (f.co i) * nn w s2 (j - i) (g.co (j - i)) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [LA.co_mul]
        refine (nn_tsum hw j _ ((LA.conv f g).1 j)).trans (ENNReal.tsum_le_tsum fun i => ?_)
        have h1 := h0 i (j - i) (f.co i) (g.co (j - i))
        rwa [add_sub_cancel] at h1
    _ = ∑' i, ∑' j, nn w s1 i (f.co i) * nn w s2 (j - i) (g.co (j - i)) := ENNReal.tsum_comm
    _ = ∑' i, nn w s1 i (f.co i) * gL w s2 g := by
        refine tsum_congr fun i => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (Equiv.subRight i).tsum_eq fun j => nn w s2 j (g.co j)
    _ = _ := ENNReal.tsum_mul_right

variable {N : ℕ}

def gN (w : ℤ → ℝ) (s : Sn E) (f : Tr N (LA W)) : ℝ≥0∞ := ∑' (q : Ix) (j : ℤ), nn w s j ((f.co q).co j)
omit [CompleteSpace E] in
theorem gN_eq (f : Tr N (LA W)) : gN w s f = ∑' q, gL w s (f.co q) := rfl

theorem gN_zero : gN w s (0 : Tr N (LA W)) = 0 := by
  unfold gN; rw [ENNReal.tsum_eq_zero]; intro q; rw [ENNReal.tsum_eq_zero]; exact fun j => nn_zero j
theorem gN_add (hw : ∀ j, 0 ≤ w j) (f g : Tr N (LA W)) : gN w s (f + g) ≤ gN w s f + gN w s g := by
  simp only [gN_eq]; rw [← ENNReal.tsum_add]; exact ENNReal.tsum_le_tsum fun q => gL_add hw _ _
theorem gN_smul (r : ℝ) (f : Tr N (LA W)) : gN w s (r • f) = ENNReal.ofReal |r| * gN w s f := by
  simp only [gN_eq]; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun j => gL_smul r _
theorem gN_neg (f : Tr N (LA W)) : gN w s (-f) = gN w s f := by
  refine tsum_congr fun q => tsum_congr fun j => ?_
  show nn w s j (-((f.co q).co j)) = _
  rw [← neg_one_smul ℝ, nn_smul]; simp
theorem gN_sub (hw : ∀ j, 0 ≤ w j) (f g : Tr N (LA W)) : gN w s (f - g) ≤ gN w s f + gN w s g := by
  rw [sub_eq_add_neg]; exact (gN_add hw _ _).trans_eq (by rw [gN_neg])
theorem gN_sum (hw : ∀ j, 0 ≤ w j) {ι : Type*} (t : Finset ι) (f : ι → Tr N (LA W)) :
    gN w s (∑ i ∈ t, f i) ≤ ∑ i ∈ t, gN w s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [gN_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (gN_add hw _ _).trans (by gcongr)

theorem gN_mul {s1 s2 s3 : Sn E} (hw : ∀ j, 0 ≤ w j) (hm : ∀ i j, w (i + j) ≤ w i * w j)
    (hs : ∀ a b, s3.s (a * b) ≤ s1.s a * s2.s b) (f g : Tr N (LA W)) : gN w s3 (f * g) ≤ gN w s1 f * gN w s2 g := by
  simp only [gN_eq]
  calc ∑' q, gL w s3 ((f * g).co q)
      ≤ ∑' q : Ix, ∑' p : Finset.HasAntidiagonal.antidiagonal q, gL w s1 (f.co p.1.1) * gL w s2 (g.co p.1.2) := by
        refine ENNReal.tsum_le_tsum fun q => ?_
        by_cases hq : live N q
        · rw [Tr.co_mul _ _ _ hq, Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal q)
            (fun p : Ix × Ix => gL w s1 (f.co p.1) * gL w s2 (g.co p.2))]
          exact (gL_sum hw _ _).trans (Finset.sum_le_sum fun p _ => gL_mul hw hm hs _ _)
        · rw [(f * g).van q hq, gL_zero]; exact zero_le
    _ = ∑' p : Ix × Ix, gL w s1 (f.co p.1) * gL w s2 (g.co p.2) := by
        rw [← ENNReal.tsum_sigma' (fun x : (Σ q : Ix, Finset.HasAntidiagonal.antidiagonal q) =>
          gL w s1 (f.co x.2.1.1) * gL w s2 (g.co x.2.1.2))]
        exact Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun p : Ix × Ix => gL w s1 (f.co p.1) * gL w s2 (g.co p.2))
    _ = _ := by
        rw [ENNReal.tsum_prod (f := fun a b => gL w s1 (f.co a) * gL w s2 (g.co b))]
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem gN_sgl (i : Ix) (d : LA W) : gN w s (Tr.sgl i d : Tr N (LA W)) ≤ gL w s d := by
  rw [gN_eq, tsum_eq_single i]
  · simp only [Tr.sgl]; split
    · exact le_rfl
    · rw [gL_zero]; exact zero_le
  · intro q hq; simp [Tr.sgl, hq, gL_zero]
theorem gN_one_le (h : w 0 * s.s 1 ≤ 1) : gN w s (1 : Tr N (LA W)) ≤ 1 := by
  refine (gN_sgl (0, 0, 0) (1 : LA W)).trans ?_
  rw [show (1 : LA W) = LA.sgl 0 1 from rfl, gL_sgl]
  exact ENNReal.ofReal_le_one.2 h
theorem gN_ser (c : ℕ → LA W) : gN w s (Tr.ser N c) ≤ ∑ k ∈ Finset.range N, gL w s (c k) := by
  rw [gN_eq, ENNReal.tsum_prod', tsum_eq_single 0, ENNReal.tsum_prod', tsum_eq_single 0, tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_le_sum fun k _ => ?_
    simp only [Tr.ser]; split
    · exact le_rfl
    · rw [gL_zero]; exact zero_le
  · intro k hk; rw [Finset.mem_range] at hk; simp [Tr.ser, hk, gL_zero]
  · intro b hb; simp [Tr.ser, hb, gL_zero]
  · intro b hb; simp [Tr.ser, hb, gL_zero]
theorem gN_pow (hw : ∀ j, 0 ≤ w j) (hm : ∀ i j, w (i + j) ≤ w i * w j) (h1 : w 0 * s.s 1 ≤ 1)
    (hs : ∀ a b, s.s (a * b) ≤ s.s a * s.s b) (f : Tr N (LA W)) (k : ℕ) : gN w s (f ^ k) ≤ gN w s f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact gN_one_le h1
  | succ k ih => rw [pow_succ, pow_succ]; exact (gN_mul hw hm hs _ _).trans (by gcongr)

/-- One coefficient as a continuous functional. -/
def coL (q : Ix) (j : ℤ) : Tr N (LA W) →L[ℝ] E :=
  LinearMap.mkContinuous { toFun := fun f => (f.co q).co j, map_add' := fun f g => rfl, map_smul' := fun c f => rfl } (W.c j)⁻¹ fun f => by
    have h1 : W.n j ((f.co q).co j) ≤ ‖f.co q‖ := by
      rw [LA.norm_def]; exact (f.co q).sm.le_tsum j fun i _ => W.nonneg i _
    have h2 : ‖f.co q‖ ≤ ‖f‖ := by
      by_cases hq : live N q
      · refine Finset.single_le_sum (f := fun q => ‖f.co q‖) (fun q _ => norm_nonneg _) ?_
        obtain ⟨h1, h2⟩ := hq
        simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega, h2⟩, h1, h2⟩
      · rw [f.van q hq, norm_zero]; exact norm_nonneg _
    have h3 := W.lo j ((f.co q).co j)
    show ‖(f.co q).co j‖ ≤ _
    rw [inv_mul_eq_div, le_div_iff₀ (W.c_pos j), mul_comm]
    exact h3.trans (h1.trans h2)
@[simp] theorem coL_apply (q : Ix) (j : ℤ) (f : Tr N (LA W)) : coL q j f = (f.co q).co j := rfl

theorem gN_tsum (hw : ∀ j, 0 ≤ w j) {ι : Type*} (f : ι → Tr N (LA W)) (hf : Summable f) :
    gN w s (∑' i, f i) ≤ ∑' i, gN w s (f i) := by
  have e : ∑' i, gN w s (f i) = ∑' (q : Ix) (j : ℤ), ∑' i, nn w s j (((f i).co q).co j) := by
    unfold gN; rw [ENNReal.tsum_comm]; exact tsum_congr fun q => ENNReal.tsum_comm
  rw [e]
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun j => ?_
  have h1 : ((∑' i, f i).co q).co j = ∑' i, ((f i).co q).co j := (coL q j).map_tsum hf
  rw [h1]
  exact nn_tsum hw j _ (hf.map (coL q j) (coL q j).continuous)

omit [CompleteSpace E] in
/-- A bigger weight and a bigger seminorm give a bigger value. -/
theorem gL_mono {w' : ℤ → ℝ} {s' : Sn E} (hw : ∀ j, 0 ≤ w j) (h : ∀ j, w j ≤ w' j) (hs : ∀ a, s.s a ≤ s'.s a) (f : LA W) :
    gL w s f ≤ gL w' s' f :=
  ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (mul_le_mul (h j) (hs _) (s.nonneg _) ((hw j).trans (h j)))
omit [CompleteSpace E] in
theorem gN_mono {w' : ℤ → ℝ} {s' : Sn E} (hw : ∀ j, 0 ≤ w j) (h : ∀ j, w j ≤ w' j) (hs : ∀ a, s.s a ≤ s'.s a) (f : Tr N (LA W)) :
    gN w s f ≤ gN w' s' f := ENNReal.tsum_le_tsum fun _ => gL_mono hw h hs _

/-- The value of a formal field: sum over the monomials. -/
theorem gN_evN (hw : ∀ j, 0 ≤ w j) (hm : ∀ i j, w (i + j) ≤ w i * w j) (h1 : w 0 * s.s 1 ≤ 1)
    (hs : ∀ a b, s.s (a * b) ≤ s.s a * s.s b) (z n : Tr N (LA W)) {ν : ℝ} (hν : 0 ≤ ν) (F : Mu Fld) :
    gN w s (evN (evF z n) N (Tr.km N ν) (Tr.km_pow _ _) F) ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (ν ^ k) *
      ∑' q : ℕ × ℕ, ENNReal.ofReal |cf (PowerSeries.coeff k F).1 q.1 q.2| * gN w s (z ^ q.1 * n ^ q.2) := by
  have h2 : gN w s (Tr.km N ν : Tr N (LA W)) ≤ ENNReal.ofReal ν := by
    refine (gN_sgl _ _).trans ?_
    rw [Algebra.algebraMap_eq_smul_one, gL_smul, abs_of_nonneg hν, show (1 : LA W) = LA.sgl 0 1 from rfl, gL_sgl]
    exact mul_le_of_le_one_right (zero_le) (ENNReal.ofReal_le_one.2 h1)
  rw [evN_apply]
  refine (gN_sum hw _ _).trans (Finset.sum_le_sum fun k _ => (gN_mul hw hm hs _ _).trans (mul_le_mul' ?_ ?_))
  · refine (gN_pow hw hm h1 hs _ k).trans ?_
    rw [ENNReal.ofReal_pow hν]; gcongr
  · refine (gN_tsum hw _ ((evR_laws z n).2.2.2 _ (PowerSeries.coeff k F).2).of_norm).trans_eq ?_
    exact tsum_congr fun q => gN_smul _ _

end gen

end RestrAux

end

end ExA

end KerrPerfectFluid
