import Jellium.Defs

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-! ### Finite-sum bookkeeping -/

/-- Twice the pair energy of a finite set. -/
private noncomputable def pairSum (X : Finset E4) : ℝ := ∑ p ∈ X.offDiag, 1 / dist p.1 p.2

private lemma pairSum_eq (X : Finset E4) :
    pairSum X = ∑ x ∈ X, ∑ y ∈ X, 1 / dist x y := by
  classical
  unfold pairSum
  rw [← Finset.sum_product' (f := fun x y : E4 => 1 / dist x y)]
  refine Finset.sum_subset (fun p hp => ?_) (fun p hp hp' => ?_)
  · rw [Finset.mem_offDiag] at hp
    exact Finset.mem_product.2 ⟨hp.1, hp.2.1⟩
  · rw [Finset.mem_product] at hp
    have : p.1 = p.2 := by
      by_contra hne
      exact hp' (Finset.mem_offDiag.2 ⟨hp.1, hp.2, hne⟩)
    simp [this]

private lemma sphereEnergy_eq (n : ℝ) (X : Finset E4) :
    sphereEnergy n X = pairSum X / 2 - muS n * X.card := rfl

private lemma pairSum_nonneg (X : Finset E4) : 0 ≤ pairSum X :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Pair energy of a disjoint union. -/
private lemma pairSum_union {A B : Finset E4} (h : Disjoint A B) :
    pairSum (A ∪ B) = pairSum A + pairSum B + 2 * ∑ b ∈ B, ∑ a ∈ A, 1 / dist b a := by
  classical
  have hc : ∑ a ∈ A, ∑ b ∈ B, 1 / dist a b = ∑ b ∈ B, ∑ a ∈ A, 1 / dist b a := by
    rw [Finset.sum_comm]
    simp only [dist_comm]
  simp only [pairSum_eq, Finset.sum_union h, Finset.sum_add_distrib]
  rw [hc]; ring

/-- The self term is zero with the convention `1 / 0 = 0`. -/
private lemma sum_erase_dist (X : Finset E4) (x : E4) :
    ∑ y ∈ X.erase x, 1 / dist x y = ∑ y ∈ X, 1 / dist x y :=
  Finset.sum_erase _ (by simp)

private lemma potS_eq (n : ℝ) (X : Finset E4) (x : E4) :
    potS n X x = ∑ y ∈ X, 1 / dist x y - muS n := by
  rw [potS, sum_erase_dist]

/-- Potential of the charges outside `P`. -/
private lemma potS_sub (n : ℝ) {X P : Finset E4} (hP : P ⊆ X) (x : E4) :
    potS n X x - ∑ z ∈ P.erase x, 1 / dist x z = ∑ y ∈ X \ P, 1 / dist x y - muS n := by
  classical
  rw [potS_eq, sum_erase_dist, ← Finset.sum_sdiff hP]; ring

/-- Energy of a disjoint union. -/
private lemma sphereEnergy_union (n : ℝ) {A B : Finset E4} (h : Disjoint A B) :
    sphereEnergy n (A ∪ B) = sphereEnergy n A
      + (pairSum B / 2 + ∑ b ∈ B, (∑ a ∈ A, 1 / dist b a - muS n)) := by
  classical
  rw [sphereEnergy_eq, sphereEnergy_eq, pairSum_union h, Finset.card_union_of_disjoint h,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  push_cast; ring

/-! ### Existence -/

private lemma muS_pos {n : ℝ} (hn : 1 ≤ n) : 0 < muS n := by
  have : 0 < n := by linarith
  unfold muS; positivity

private lemma sphereEnergy_empty (n : ℝ) : sphereEnergy n ∅ = 0 := by simp [sphereEnergy]

private lemma sphereEnergy_singleton (n : ℝ) (x : E4) : sphereEnergy n {x} = -muS n := by
  simp [sphereEnergy]

private lemma exists_norm_eq {n : ℝ} (hn : 1 ≤ n) : ∃ x : E4, ‖x‖ = n := by
  refine ⟨EuclideanSpace.single 0 n, ?_⟩
  have h : (0 : ℝ) ≤ n := by linarith
  simp [abs_of_nonneg h]

/-- All distances are at most `2n`. -/
private lemma pairSum_ge {n : ℝ} {X : Finset E4} (hX : ∀ x ∈ X, ‖x‖ = n) :
    (X.card * X.card - X.card : ℝ) * (1 / (2 * n)) ≤ pairSum X := by
  classical
  have h1 : ∀ p ∈ X.offDiag, 1 / (2 * n) ≤ 1 / dist p.1 p.2 := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    have h0 : 0 < dist p.1 p.2 := dist_pos.2 hp.2.2
    refine one_div_le_one_div_of_le h0 ?_
    calc dist p.1 p.2 ≤ ‖p.1‖ + ‖p.2‖ := dist_le_norm_add_norm _ _
      _ = 2 * n := by rw [hX _ hp.1, hX _ hp.2.1]; ring
  have h2 := Finset.card_nsmul_le_sum _ _ _ h1
  rw [Finset.offDiag_card, nsmul_eq_mul, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul] at h2
  exact h2

/-- Many charges have nonnegative energy. -/
private lemma sphereEnergy_nonneg {n : ℝ} (hn : 1 ≤ n) {X : Finset E4} (hX : ∀ x ∈ X, ‖x‖ = n)
    (hc : 4 * n * muS n + 1 ≤ X.card) : 0 ≤ sphereEnergy n X := by
  have h1 := pairSum_ge hX
  have hn0 : 0 < n := by linarith
  have h2 : (X.card : ℝ) * muS n * 2 ≤ (X.card * X.card - X.card : ℝ) * (1 / (2 * n)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ X.card := by positivity
    nlinarith
  rw [sphereEnergy_eq]
  linarith

/-- Pair energy of the image of an injective tuple. -/
private lemma pairSum_image {N : ℕ} {x : Fin N → E4} (hx : Function.Injective x) :
    pairSum (Finset.univ.image x) = ∑ i, ∑ j, 1 / dist (x i) (x j) := by
  classical
  rw [pairSum_eq, Finset.sum_image (fun _ _ _ _ h => hx h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => hx h)]

private lemma exists_tuple (Y : Finset E4) :
    ∃ x : Fin Y.card → E4, Function.Injective x ∧ Finset.univ.image x = Y := by
  classical
  refine ⟨fun i => (Y.equivFin.symm i : E4), fun i j h => ?_, ?_⟩
  · exact Y.equivFin.symm.injective (Subtype.ext h)
  · ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (Y.equivFin.symm i).2
    · intro hy; exact ⟨Y.equivFin ⟨y, hy⟩, by simp⟩

/-- Tuples on the sphere with mutual distances at least `δ`. -/
private def sepTuples (n δ : ℝ) (N : ℕ) : Set (Fin N → E4) :=
  {x | (∀ i, x i ∈ sphere (0 : E4) n) ∧ ∀ i j, i ≠ j → δ ≤ dist (x i) (x j)}

private lemma isCompact_sepTuples (n δ : ℝ) (N : ℕ) : IsCompact (sepTuples n δ N) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Fin N => sphere (0 : E4) n) :=
    isCompact_univ_pi fun _ => isCompact_sphere _ _
  have h2 : IsClosed {x : Fin N → E4 | ∀ i j, i ≠ j → δ ≤ dist (x i) (x j)} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
  convert h1.inter_right h2 using 1
  ext x; simp [sepTuples]

private lemma continuousOn_tupleEnergy (n : ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ContinuousOn (fun x : Fin N → E4 => ∑ i, ∑ j, 1 / dist (x i) (x j)) (sepTuples n δ N) := by
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simpa using continuousOn_const
  · refine continuousOn_const.div
      ((continuous_apply i).dist (continuous_apply j)).continuousOn fun x hx => ?_
    exact (hδ.trans_le (hx.2 i j hij)).ne'

private lemma dist_ge_of_pairSum_le {C : ℝ} (hC : 0 ≤ C) {Y : Finset E4} (hY : pairSum Y ≤ C) {x y : E4}
    (hx : x ∈ Y) (hy : y ∈ Y) (hxy : x ≠ y) : 1 / (C + 1) ≤ dist x y := by
  classical
  have h1 : 1 / dist x y ≤ ∑ b ∈ Y, 1 / dist x b :=
    Finset.single_le_sum (f := fun b => 1 / dist x b) (fun b _ => by positivity) hy
  have h2 : ∑ b ∈ Y, 1 / dist x b ≤ ∑ a ∈ Y, ∑ b ∈ Y, 1 / dist a b :=
    Finset.single_le_sum (f := fun a => ∑ b ∈ Y, 1 / dist a b)
      (fun a _ => Finset.sum_nonneg fun b _ => by positivity) hx
  rw [← pairSum_eq] at h2
  have h3 : 0 < dist x y := dist_pos.2 hxy
  have h4 : 0 < C + 1 := by linarith
  have h5 : 1 / dist x y ≤ C + 1 := by linarith
  exact (one_div_le h4 h3).2 h5

/-- Among the sets of `N` points on the sphere, if there are any, one has the least pair energy. -/
private lemma exists_min_card (n : ℝ) (Z : Finset E4) (hZ : ∀ z ∈ Z, ‖z‖ = n) :
    ∃ X : Finset E4, (∀ x ∈ X, ‖x‖ = n) ∧ X.card = Z.card ∧
      ∀ Y : Finset E4, (∀ y ∈ Y, ‖y‖ = n) → Y.card = Z.card → pairSum X ≤ pairSum Y := by
  classical
  have hC := pairSum_nonneg Z
  have hδ : 0 < 1 / (pairSum Z + 1) := by positivity
  -- every competitor that is at least as good as `Z` is a tuple of the compact set
  have key : ∀ Y : Finset E4, (∀ y ∈ Y, ‖y‖ = n) → Y.card = Z.card → pairSum Y ≤ pairSum Z →
      ∃ x ∈ sepTuples n (1 / (pairSum Z + 1)) Z.card,
        ∑ i, ∑ j, 1 / dist (x i) (x j) = pairSum Y := by
    intro Y hY hc hle
    obtain ⟨x, hx, hxY⟩ := exists_tuple Y
    rw [← hc]
    have hm : ∀ i, x i ∈ Y := fun i => by
      rw [← hxY]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨x, ⟨fun i => by simpa using hY _ (hm i), fun i j hij => ?_⟩, ?_⟩
    · exact dist_ge_of_pairSum_le hC hle (hm i) (hm j) (hx.ne hij)
    · rw [← pairSum_image hx, hxY]
  obtain ⟨z, hz, hzE⟩ := key Z hZ rfl le_rfl
  obtain ⟨x, hx, hmin⟩ := (isCompact_sepTuples n _ Z.card).exists_isMinOn ⟨z, hz⟩
    (continuousOn_tupleEnergy n hδ Z.card)
  have hinj : Function.Injective x := by
    intro i j h
    by_contra hij
    have := hx.2 i j hij
    rw [h, dist_self] at this
    linarith
  refine ⟨Finset.univ.image x, ?_, ?_, fun Y hY hc => ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
    simpa using hx.1 i
  · rw [Finset.card_image_of_injective _ hinj]; simp
  · rw [pairSum_image hinj]
    rcases le_total (pairSum Y) (pairSum Z) with h | h
    · obtain ⟨y, hy, hyE⟩ := key Y hY hc h
      rw [← hyE]; exact hmin hy
    · refine le_trans ?_ h
      rw [← hzE]; exact hmin hz

/-- A minimizer among the sets of at most `K` points. -/
private lemma exists_min_card_le (n : ℝ) (K : ℕ) :
    ∃ X : Finset E4, (∀ x ∈ X, ‖x‖ = n) ∧
      ∀ Y : Finset E4, (∀ y ∈ Y, ‖y‖ = n) → Y.card ≤ K → sphereEnergy n X ≤ sphereEnergy n Y := by
  induction K with
  | zero =>
    refine ⟨∅, by simp, fun Y _ hc => ?_⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)]
  | succ K ih =>
    obtain ⟨X, hX, hXm⟩ := ih
    by_cases hex : ∃ Z : Finset E4, (∀ z ∈ Z, ‖z‖ = n) ∧ Z.card = K + 1
    · obtain ⟨Z, hZ, hZc⟩ := hex
      obtain ⟨W, hW, hWc, hWm⟩ := exists_min_card n Z hZ
      have hW' : ∀ Y : Finset E4, (∀ y ∈ Y, ‖y‖ = n) → Y.card = K + 1 →
          sphereEnergy n W ≤ sphereEnergy n Y := by
        intro Y hY hc
        have := hWm Y hY (hc.trans hZc.symm)
        rw [sphereEnergy_eq, sphereEnergy_eq, hWc, hZc, hc]
        linarith
      rcases le_total (sphereEnergy n X) (sphereEnergy n W) with h | h
      · refine ⟨X, hX, fun Y hY hc => ?_⟩
        rcases Nat.le_succ_iff.1 hc with h' | h'
        · exact hXm Y hY h'
        · exact h.trans (hW' Y hY h')
      · refine ⟨W, hW, fun Y hY hc => ?_⟩
        rcases Nat.le_succ_iff.1 hc with h' | h'
        · exact h.trans (hXm Y hY h')
        · exact hW' Y hY h'
    · refine ⟨X, hX, fun Y hY hc => ?_⟩
      rcases Nat.le_succ_iff.1 hc with h' | h'
      · exact hXm Y hY h'
      · exact absurd ⟨Y, hY, h'⟩ hex

theorem IsGround.nonempty {n : ℝ} (hn : 1 ≤ n) {X : Finset E4} (h : IsGround n X) :
    X.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  obtain ⟨x, hx⟩ := exists_norm_eq hn
  have := h.2 {x} (by simpa using hx)
  rw [sphereEnergy_empty, sphereEnergy_singleton] at this
  linarith [muS_pos hn]

/-- Existence of minimizers. -/
theorem exists_isGround (n : ℝ) (hn : 1 ≤ n) : ∃ X : Finset E4, X.Nonempty ∧ IsGround n X := by
  obtain ⟨K, hK⟩ := exists_nat_ge (4 * n * muS n + 1)
  obtain ⟨X, hX, hXm⟩ := exists_min_card_le n K
  have hG : IsGround n X := by
    refine ⟨hX, fun Y hY => ?_⟩
    rcases le_total Y.card K with h | h
    · exact hXm Y hY h
    · have h0 : sphereEnergy n X ≤ 0 := by
        rw [← sphereEnergy_empty n]
        exact hXm ∅ (by simp) (by simp)
      exact h0.trans (sphereEnergy_nonneg hn hY (hK.trans (by exact_mod_cast h)))
  exact ⟨X, hG.nonempty hn, hG⟩

/-! ### The exchange inequality -/

/-- Exchanging the charges `P ⊆ X` for new charges `Y` does not lower the energy. -/
theorem IsGround.exchange {n : ℝ} (hn : 1 ≤ n) {X : Finset E4} (h : IsGround n X)
    (P Y : Finset E4) (hP : P ⊆ X) (hY : ∀ y ∈ Y, ‖y‖ = n) (hd : Disjoint Y (X \ P)) :
    (∑ p ∈ P.offDiag, 1 / dist p.1 p.2) / 2
        + ∑ x ∈ P, (potS n X x - ∑ z ∈ P.erase x, 1 / dist x z)
      ≤ (∑ p ∈ Y.offDiag, 1 / dist p.1 p.2) / 2
        + ∑ y ∈ Y, (potS n X y - ∑ z ∈ P.erase y, 1 / dist y z) := by
  classical
  simp only [potS_sub n hP]
  have h1 := h.2 ((X \ P) ∪ Y) (by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact h.1 y (Finset.mem_sdiff.1 hy).1
    · exact hY y hy)
  have h2 := sphereEnergy_union n (Finset.sdiff_disjoint (s := P) (t := X))
  rw [Finset.sdiff_union_of_subset hP] at h2
  rw [sphereEnergy_union n hd.symm, h2] at h1
  exact le_of_add_le_add_left h1

/-- Adding a charge does not lower the energy. -/
theorem IsGround.potS_nonneg {n : ℝ} (hn : 1 ≤ n) {X : Finset E4} (h : IsGround n X) {x : E4}
    (hx : ‖x‖ = n) (hxX : x ∉ X) : 0 ≤ potS n X x := by
  have := h.exchange hn ∅ {x} (by simp) (by simpa using hx) (by simpa using hxX)
  simpa using this

/-- Removing a charge does not lower the energy. -/
theorem IsGround.potS_nonpos {n : ℝ} (hn : 1 ≤ n) {X : Finset E4} (h : IsGround n X) {x : E4}
    (hxX : x ∈ X) : potS n X x ≤ 0 := by
  have := h.exchange hn {x} ∅ (by simpa using hxX) (by simp) (by simp)
  simpa using this

end Jellium
