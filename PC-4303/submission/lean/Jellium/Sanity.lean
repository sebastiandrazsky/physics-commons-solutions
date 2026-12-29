import Jellium.Main

/-!
# Tests of the definitions in `Defs.lean`

The proof of `MainStatement` does not use this file. Item 7 of `FinalStatement` uses the facts
about the body-centred cubic lattice, through `LewinBCC.lean`. This file checks
`IsLatticeCopy`, `IsEquilibrium` and `MainStatement` against cases whose answer is known.

1. `IsLatticeCopy`: true for BCC with explicit primitive vectors, translated and rotated; false after
   one point is removed or added, and for finite sets.
2. `IsEquilibrium`: false for finite sets, for the empty set, for sets with pairs of points at
   arbitrarily small distance, and for an equilibrium potential shifted by a large constant at fixed
   chemical potential; true if both are shifted together.
3. Two potentials of the same configuration differ by a harmonic function, and by a constant if
   their difference is bounded close to the charges.
4. `MainStatement` contradicts part (b) of PC-4303: every equilibrium configuration is an isometric
   copy of the unit-density BCC lattice.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium
namespace Sanity

/-! ## 1. `IsLatticeCopy` -/

/-- Edge of the cubic cell of the BCC lattice with one point per unit volume: `a³ = 2`. -/
noncomputable def a : ℝ := 2 ^ (1 / 3 : ℝ)

lemma a_pos : 0 < a := by unfold a; positivity

lemma a_cube : a ^ 3 = 2 := by
  unfold a
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- The three primitive vectors of BCC: from a corner of the cube to three body centres. -/
noncomputable def bccVec : Fin 3 → E3 :=
  ![!₂[-a / 2, a / 2, a / 2], !₂[a / 2, -a / 2, a / 2], !₂[a / 2, a / 2, -a / 2]]

lemma comb_apply (v : Fin 3 → E3) (g : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i, g i • v i) j = g 0 * v 0 j + g 1 * v 1 j + g 2 * v 2 j := by
  simp [Fin.sum_univ_three]

lemma linearIndependent_bccVec : LinearIndependent ℝ bccVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h (j : Fin 3) : g 0 * bccVec 0 j + g 1 * bccVec 1 j + g 2 * bccVec 2 j = 0 := by
    rw [← comb_apply, hg]; rfl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [bccVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, PiLp.toLp_apply] at h0 h1 h2
  have ha := a_pos.ne'
  have e0 : a * g 0 = 0 := by linarith
  have e1 : a * g 1 = 0 := by linarith
  have e2 : a * g 2 = 0 := by linarith
  intro i
  fin_cases i
  · exact (mul_eq_zero.1 e0).resolve_left ha
  · exact (mul_eq_zero.1 e1).resolve_left ha
  · exact (mul_eq_zero.1 e2).resolve_left ha

/-- The primitive vectors as a basis. -/
noncomputable def bccBasis : Module.Basis (Fin 3) ℝ E3 :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_bccVec (by simp)

lemma coe_bccBasis : ⇑bccBasis = bccVec := by simp [bccBasis]

/-- The BCC lattice with one point per unit volume. -/
noncomputable def bcc : Submodule ℤ E3 := Submodule.span ℤ (range bccVec)

lemma mem_bcc {v : E3} : v ∈ bcc ↔ ∃ n : Fin 3 → ℤ, ∑ i, n i • bccVec i = v :=
  Submodule.mem_span_range_iff_exists_fun ℤ

/-- `bcc` is the usual BCC lattice: corners and centres of the cubes of edge `a`. -/
theorem mem_bcc_iff {v : E3} : v ∈ bcc ↔
    ∃ m : Fin 3 → ℤ, (∃ e : ℤ, (e = 0 ∨ e = 1) ∧ ∀ i, v i = a * (m i + e / 2)) := by
  rw [mem_bcc]
  constructor
  · rintro ⟨n, rfl⟩
    have key (j : Fin 3) : (∑ i, n i • bccVec i) j
        = n 0 * bccVec 0 j + n 1 * bccVec 1 j + n 2 * bccVec 2 j := by
      simp [Fin.sum_univ_three]
    rcases Int.emod_two_eq_zero_or_one (n 0 + n 1 + n 2) with h | h
    · obtain ⟨k, hk⟩ : ∃ k, n 0 + n 1 + n 2 = 2 * k := ⟨(n 0 + n 1 + n 2) / 2, by omega⟩
      refine ⟨fun i => k - n i, 0, Or.inl rfl, fun i => ?_⟩
      have hk' : (n 0 + n 1 + n 2 : ℝ) = 2 * k := by exact_mod_cast hk
      rw [key]
      fin_cases i <;> simp [bccVec] <;> linear_combination (a / 2) * hk'
    · obtain ⟨k, hk⟩ : ∃ k, n 0 + n 1 + n 2 = 2 * k + 1 := ⟨(n 0 + n 1 + n 2) / 2, by omega⟩
      refine ⟨fun i => k - n i, 1, Or.inr rfl, fun i => ?_⟩
      have hk' : (n 0 + n 1 + n 2 : ℝ) = 2 * k + 1 := by exact_mod_cast hk
      rw [key]
      fin_cases i <;> simp [bccVec] <;> linear_combination (a / 2) * hk'
  · rintro ⟨m, e, -, h⟩
    refine ⟨![m 1 + m 2 + e, m 0 + m 2 + e, m 0 + m 1 + e], ?_⟩
    ext j
    rw [h j]
    fin_cases j <;> simp [Fin.sum_univ_three, bccVec] <;> ring

instance : DiscreteTopology bcc := by
  have : bcc = Submodule.span ℤ (range bccBasis) := by rw [coe_bccBasis]; rfl
  rw [this]; infer_instance

instance : IsZLattice ℝ bcc := by
  have : bcc = Submodule.span ℤ (range bccBasis) := by rw [coe_bccBasis]; rfl
  constructor
  rw [this]
  exact ZSpan.span_top bccBasis

/-- `bcc` has one point per unit volume. -/
theorem covolume_bcc : ZLattice.covolume bcc = 1 := by
  let b₀ := EuclideanSpace.basisFun (Fin 3) ℝ
  have h1 : (volume : Measure E3).real (ZSpan.fundamentalDomain b₀.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b₀.toBasis volume)]
    simp [Measure.real, OrthonormalBasis.coe_toBasis, b₀.volume_parallelepiped]
  have hspan : Submodule.span ℤ (range bccBasis) = bcc := by rw [coe_bccBasis]; rfl
  let b : Module.Basis (Fin 3) ℤ bcc :=
    (bccBasis.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ hspan)
  have hb : ((↑) : bcc → E3) ∘ b = bccVec := by
    ext i : 1
    simp [b, coe_bccBasis]
  rw [ZLattice.covolume_eq_det_mul_measureReal bcc volume b b₀.toBasis, h1, hb, mul_one,
    Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, b₀,
    EuclideanSpace.basisFun_repr]
  simp only [bccVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, PiLp.toLp_apply]
  have h3 := a_cube
  rw [show (-a / 2 * (-a / 2) * (-a / 2) - -a / 2 * (a / 2) * (a / 2) - a / 2 * (a / 2) * (-a / 2)
    + a / 2 * (a / 2) * (a / 2) + a / 2 * (a / 2) * (a / 2) - a / 2 * (-a / 2) * (a / 2)) = a ^ 3 / 2 by ring,
    h3]
  norm_num

/-- Known good: the image of the BCC lattice under any isometry. -/
theorem isLatticeCopy_isometry_bcc (f : E3 ≃ᵢ E3) : IsLatticeCopy (f '' (bcc : Set E3)) :=
  ⟨bcc, inferInstance, IsZLattice.span_top, f, rfl⟩

/-- Known good: the BCC lattice, rotated by `A` and translated by `t`. -/
theorem isLatticeCopy_bcc (A : E3 ≃ₗᵢ[ℝ] E3) (t : E3) :
    IsLatticeCopy ((fun v => t + A v) '' (bcc : Set E3)) :=
  isLatticeCopy_isometry_bcc (A.toIsometryEquiv.trans (IsometryEquiv.addLeft t))

/-- Known good: all integer combinations of three independent vectors, translated. -/
theorem isLatticeCopy_of_linearIndependent {w : Fin 3 → E3} (hw : LinearIndependent ℝ w) (t : E3) :
    IsLatticeCopy {x : E3 | ∃ i j k : ℤ,
      x = t + ((i : ℝ) • w 0 + (j : ℝ) • w 1 + (k : ℝ) • w 2)} := by
  let b : Module.Basis (Fin 3) ℝ E3 := basisOfLinearIndependentOfCardEqFinrank hw (by simp)
  have hb : ⇑b = w := by simp [b]
  refine ⟨Submodule.span ℤ (range b), inferInstance, ZSpan.span_top b, IsometryEquiv.addLeft t, ?_⟩
  ext x
  constructor
  · rintro ⟨i, j, k, rfl⟩
    refine ⟨_, (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨![i, j, k], rfl⟩, ?_⟩
    simp [hb, Fin.sum_univ_three, Int.cast_smul_eq_zsmul]
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hv
    refine ⟨n 0, n 1, n 2, ?_⟩
    simp [hb, Fin.sum_univ_three, Int.cast_smul_eq_zsmul]

/-- The three primitive vectors of BCC rotated about the third axis (cosine `3/5`, sine `4/5`). -/
noncomputable def rotVec : Fin 3 → E3 :=
  ![!₂[-7 * a / 10, -a / 10, a / 2], !₂[7 * a / 10, a / 10, a / 2],
    !₂[-a / 10, 7 * a / 10, -a / 2]]

/-- `rotVec` has the lengths and angles of `bccVec`. -/
lemma inner_rotVec (i j : Fin 3) :
    inner ℝ (rotVec i) (rotVec j) = inner ℝ (bccVec i) (bccVec j) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [rotVec, bccVec, abs_of_pos a_pos] <;> ring

lemma linearIndependent_rotVec : LinearIndependent ℝ rotVec := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h (j : Fin 3) : g 0 * rotVec 0 j + g 1 * rotVec 1 j + g 2 * rotVec 2 j = 0 := by
    rw [← comb_apply, hg]; rfl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [rotVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, PiLp.toLp_apply] at h0 h1 h2
  have ha := a_pos.ne'
  have e0 : a * g 0 = 0 := by linarith
  have e1 : a * g 1 = 0 := by linarith
  have e2 : a * g 2 = 0 := by linarith
  intro i
  fin_cases i
  · exact (mul_eq_zero.1 e0).resolve_left ha
  · exact (mul_eq_zero.1 e1).resolve_left ha
  · exact (mul_eq_zero.1 e2).resolve_left ha

/-- Known good, with numbers: BCC rotated by the angle with cosine `3/5` and sine `4/5` about the
third axis and moved by `(1, 2, 3)`. -/
theorem isLatticeCopy_explicit :
    IsLatticeCopy {x : E3 | ∃ i j k : ℤ, x = !₂[1, 2, 3] + ((i : ℝ) • !₂[-7 * a / 10, -a / 10, a / 2]
      + (j : ℝ) • !₂[7 * a / 10, a / 10, a / 2] + (k : ℝ) • !₂[-a / 10, 7 * a / 10, -a / 2])} := by
  have h := isLatticeCopy_of_linearIndependent linearIndependent_rotVec !₂[1, 2, 3]
  simpa [rotVec] using h

/-- A lattice copy is symmetric about each of its points. -/
lemma _root_.Jellium.IsLatticeCopy.reflect {X : Set E3} (h : IsLatticeCopy X) {x y : E3}
    (hx : x ∈ X) (hy : y ∈ X) : (2 : ℝ) • x - y ∈ X := by
  obtain ⟨L, -, -, f, rfl⟩ := h
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨m, hm, rfl⟩ := hy
  have hmem : (2 : ℤ) • l - m ∈ L := L.sub_mem (L.smul_mem _ hl) hm
  refine ⟨_, hmem, ?_⟩
  have h1 := f.map_midpoint ((2 : ℤ) • l - m) m
  have h2 : midpoint ℝ ((2 : ℤ) • l - m) m = l := by
    rw [midpoint_eq_smul_add]
    simp [two_smul]
    module
  rw [h2, midpoint_eq_smul_add] at h1
  rw [h1]
  simp only [invOf_eq_inv]
  module

lemma _root_.Jellium.IsLatticeCopy.exists_ne {X : Set E3} (h : IsLatticeCopy X) (p : E3) :
    ∃ q ∈ X, q ≠ p := by
  obtain ⟨L, -, hs, f, rfl⟩ := h
  by_contra hcon
  push Not at hcon
  have h0 := hcon (f 0) ⟨0, L.zero_mem, rfl⟩
  have hL : (L : Set E3) ⊆ {0} := fun l hl => by
    have := hcon (f l) ⟨l, hl, rfl⟩
    exact f.injective (this.trans h0.symm)
  have h1 : Submodule.span ℝ (L : Set E3) ≤ ⊥ := by
    rw [Submodule.span_le]; exact hL
  rw [hs, top_le_iff] at h1
  have h2 : (EuclideanSpace.single 0 1 : E3) ∈ (⊥ : Submodule ℝ E3) := h1 ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at h2
  simpa using congrArg norm h2

/-- Known bad: a lattice copy with one point removed (a vacancy) is not a lattice copy. -/
theorem not_isLatticeCopy_diff_singleton {X : Set E3} (h : IsLatticeCopy X) {p : E3} (hp : p ∈ X) :
    ¬ IsLatticeCopy (X \ {p}) := by
  intro h'
  obtain ⟨q, hq, hqp⟩ := h.exists_ne p
  have h1 : (2 : ℝ) • q - p ∈ X := h.reflect hq hp
  have h2 : (2 : ℝ) • q - p ≠ p := by
    intro h3
    apply hqp
    have h4 : (2 : ℝ) • q = (2 : ℝ) • p := by rw [two_smul ℝ p]; exact sub_eq_iff_eq_add.1 h3
    exact smul_right_injective E3 (two_ne_zero (α := ℝ)) h4
  have h3 := h'.reflect (x := q) (y := (2 : ℝ) • q - p) ⟨hq, hqp⟩ ⟨h1, h2⟩
  rw [sub_sub_cancel] at h3
  exact h3.2 rfl

/-- Known bad: a lattice copy with one point added (an interstitial) is not a lattice copy. -/
theorem not_isLatticeCopy_insert {X : Set E3} (h : IsLatticeCopy X) {p : E3} (hp : p ∉ X) :
    ¬ IsLatticeCopy (insert p X) := by
  intro h'
  apply not_isLatticeCopy_diff_singleton h' (mem_insert p X)
  rwa [insert_sdiff_of_mem _ (mem_singleton p), sdiff_singleton_eq_self hp]

/-- Known bad: the rotated and translated BCC lattice with one point removed. -/
theorem not_isLatticeCopy_bcc_diff (A : E3 ≃ₗᵢ[ℝ] E3) (t : E3) {p : E3}
    (hp : p ∈ (fun v => t + A v) '' (bcc : Set E3)) :
    ¬ IsLatticeCopy ((fun v => t + A v) '' (bcc : Set E3) \ {p}) :=
  not_isLatticeCopy_diff_singleton (isLatticeCopy_bcc A t) hp

/-- Known bad: a finite set, in particular the empty set. -/
theorem not_isLatticeCopy_finite {X : Set E3} (h : X.Finite) : ¬ IsLatticeCopy X := by
  intro h'
  obtain ⟨p, hp, -⟩ := h'.exists_ne 0
  obtain ⟨q, hq, hqp⟩ := h'.exists_ne p
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := Set.exists_max_image (X ×ˢ X) (fun z => dist z.1 z.2)
    (h.prod h) ⟨(p, q), hp, hq⟩
  have h1 := hmax (p, q) ⟨hp, hq⟩
  have h2 := hmax ((2 : ℝ) • x - y, y) ⟨h'.reflect hx hy, hy⟩
  have h3 : dist ((2 : ℝ) • x - y) y = 2 * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, show (2 : ℝ) • x - y - y = (2 : ℝ) • (x - y) by module,
      norm_smul]
    norm_num
  have h4 : 0 < dist p q := dist_pos.2 hqp.symm
  simp only at h1 h2
  linarith

theorem not_isLatticeCopy_empty : ¬ IsLatticeCopy ∅ := not_isLatticeCopy_finite finite_empty

/-! ## 2. `IsEquilibrium` -/

section Equilibrium

variable {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ}

/-- Known bad: a finite set. -/
theorem not_isEquilibrium_finite (h : X.Finite) : ¬ IsEquilibrium X Φ μ := fun h' => h'.infinite h

/-- Known bad: the empty set. -/
theorem not_isEquilibrium_empty : ¬ IsEquilibrium ∅ Φ μ := not_isEquilibrium_finite finite_empty

/-- Known bad: pairs of points at arbitrarily small distance. -/
theorem not_isEquilibrium_close (h : ∀ ε > 0, ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ dist x y < ε) :
    ¬ IsEquilibrium X Φ μ := by
  intro h'
  obtain ⟨δ, hδ, hsep⟩ := h'.separated
  obtain ⟨x, hx, y, hy, hxy, hd⟩ := h δ hδ
  exact absurd (hsep x hx y hy hxy) (not_le.2 hd)

/-- No charge can be added at `x`: the potential off the charges is at least `μ`. -/
lemma le_of_notMem (h : IsEquilibrium X Φ μ) {x : E3} (hx : x ∉ X) : μ ≤ Φ x := by
  have h1 := h.stable {x} Bornology.isBounded_singleton ∅ {x}
    (by rw [inter_singleton_eq_empty.2 hx, Finset.coe_empty]) (by simp)
  have h2 : outerPotential X Φ {x} x = Φ x := by
    simp [outerPotential, inter_sdiff_assoc]
  simp only [energy, Finset.offDiag_empty, Finset.sum_empty, Finset.card_empty,
    Finset.offDiag_singleton, Finset.sum_singleton, Finset.card_singleton, h2] at h1
  push_cast at h1
  linarith

/-- No charge can be removed: the potential of the others at a charge is at most `μ`. -/
lemma le_of_mem (h : IsEquilibrium X Φ μ) {z : E3} (hz : z ∈ X) : Φ z ≤ μ := by
  have h1 := h.stable {z} Bornology.isBounded_singleton {z} ∅ (by simpa using hz) (by simp)
  have h2 : outerPotential X Φ {z} z = Φ z := by
    simp [outerPotential, inter_sdiff_assoc]
  simp only [energy, Finset.offDiag_empty, Finset.sum_empty, Finset.card_empty,
    Finset.offDiag_singleton, Finset.sum_singleton, Finset.card_singleton, h2] at h1
  push_cast at h1
  linarith

lemma exists_notMem (h : IsEquilibrium X Φ μ) : ∃ x, x ∉ X := by
  obtain ⟨z, hz⟩ := h.infinite.nonempty
  obtain ⟨δ, hδ, hsep⟩ := h.separated
  refine ⟨z + EuclideanSpace.single 0 (δ / 2), fun hx => ?_⟩
  have hd : dist z (z + EuclideanSpace.single 0 (δ / 2)) = δ / 2 := by
    rw [dist_self_add_right]; simp [abs_of_pos hδ]
  have hne : z ≠ z + EuclideanSpace.single 0 (δ / 2) := fun e => by
    rw [← e, dist_self] at hd; linarith
  have := hsep z hz _ hx hne
  linarith

/-- Known bad: at the same chemical potential the potential may not be shifted down by more than
its excess over `μ` at some point off the charges, nor up by more than its deficit at some charge. -/
theorem shift_mem_Icc {c : ℝ} (h : IsEquilibrium X (fun x => Φ x + c) μ) {x z : E3} (hx : x ∉ X)
    (hz : z ∈ X) : c ∈ Icc (μ - Φ x) (μ - Φ z) := by
  have h1 := le_of_notMem h hx
  have h2 := le_of_mem h hz
  exact ⟨by linarith, by linarith⟩

/-- Known bad: an equilibrium potential shifted by a constant of large modulus, positive or
negative, with the same chemical potential. -/
theorem not_isEquilibrium_shift (h : IsEquilibrium X Φ μ) :
    ∃ K : ℝ, ∀ c : ℝ, K < |c| → ¬ IsEquilibrium X (fun x => Φ x + c) μ := by
  obtain ⟨z, hz⟩ := h.infinite.nonempty
  obtain ⟨x, hx⟩ := exists_notMem h
  refine ⟨max (Φ x - μ) (μ - Φ z), fun c hc h' => ?_⟩
  obtain ⟨h1, h2⟩ := shift_mem_Icc h' hx hz
  have h3 : |c| ≤ max (Φ x - μ) (μ - Φ z) := by
    rw [abs_le]
    constructor
    · have := le_max_left (Φ x - μ) (μ - Φ z)
      linarith
    · exact h2.trans (le_max_right _ _)
  linarith

/-- The shift down, with the constant `C` of `MainStatement`, if there is a hole of radius one. -/
theorem not_isEquilibrium_shift_down {C c : ℝ} (hC : ∀ x, (∀ z ∈ X, 1 ≤ dist x z) → Φ x ≤ C)
    (hhole : ∃ x, ∀ z ∈ X, 1 ≤ dist x z) (hc : c < μ - C) :
    ¬ IsEquilibrium X (fun x => Φ x + c) μ := by
  intro h
  obtain ⟨x, hx⟩ := hhole
  have hxX : x ∉ X := fun hxX => by
    have := hx x hxX
    rw [dist_self] at this
    linarith
  have h1 := le_of_notMem h hxX
  have h2 := hC x hx
  linarith

lemma energy_shift (V : E3 → ℝ) (μ c : ℝ) (Y : Finset E3) :
    energy (fun y => V y + c) (μ + c) Y = energy V μ Y := by
  simp only [energy, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

lemma outerPotential_shift (X : Set E3) (Φ : E3 → ℝ) (c : ℝ) (D : Set E3) :
    outerPotential X (fun x => Φ x + c) D = fun y => outerPotential X Φ D y + c := by
  ext y
  simp only [outerPotential]
  ring

/-- Known good: the potential and the chemical potential may be shifted together. -/
theorem isEquilibrium_shift_both (h : IsEquilibrium X Φ μ) (c : ℝ) :
    IsEquilibrium X (fun x => Φ x + c) (μ + c) where
  infinite := h.infinite
  separated := h.separated
  continuousOn := h.continuousOn.add continuousOn_const
  finitePart := fun z hz => by
    have := (h.finitePart z hz).add_const c
    refine this.congr fun x => ?_
    ring
  locallyIntegrable := h.locallyIntegrable.add (locallyIntegrable_const c)
  poisson := fun φ hφ hc => by
    rw [← h.poisson φ hφ hc]
    have h1 := limit_integrable_mul h.locallyIntegrable hφ hc
    have h2 := limit_integrable_mul (locallyIntegrable_const (μ := volume) c) hφ hc
    simp only [add_mul]
    rw [integral_add h1 h2, integral_const_mul, lp_integral_laplacian hφ hc]
    ring
  stable := fun D hD P Y hP hY => by
    rw [outerPotential_shift, energy_shift, energy_shift]
    exact h.stable D hD P Y hP hY

/-- The clause `infinite` cannot be left out: with `Φ = (2π/3)|x|²` the empty set satisfies all the
other clauses at `μ = 0`. (Background without charges; the potential grows at infinity.) -/
theorem empty_satisfies_other_clauses :
    let X : Set E3 := ∅
    let Φ : E3 → ℝ := fun x => 2 * π / 3 * ‖x‖ ^ 2
    (∃ δ > 0, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) ∧ ContinuousOn Φ Xᶜ ∧
      (∀ z ∈ X, Tendsto (fun x => Φ x - 1 / dist x z) (𝓝[≠] z) (𝓝 (Φ z))) ∧
      LocallyIntegrable Φ ∧
      (∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        -∫ x, Φ x * Δ φ x = 4 * π * (∑ᶠ x ∈ X, φ x - ∫ x, φ x)) ∧
      ∀ D : Set E3, Bornology.IsBounded D → ∀ P Y : Finset E3,
        (P : Set E3) = X ∩ D → (Y : Set E3) ⊆ D →
        energy (outerPotential X Φ D) 0 P ≤ energy (outerPotential X Φ D) 0 Y := by
  intro X Φ
  have hΦ : Continuous Φ := by fun_prop
  refine ⟨⟨1, one_pos, by simp [X]⟩, hΦ.continuousOn, by simp [X], hΦ.locallyIntegrable, ?_, ?_⟩
  · intro φ hφ hc
    have h1 : ∀ x : E3, Φ x * Δ φ x = 2 * π / 3 * (‖x‖ ^ 2 * Δ φ x) := fun x => by
      simp only [Φ]; ring
    simp only [h1]
    rw [integral_const_mul, integral_normSq_mul_laplacian φ hφ hc]
    simp only [X, mem_empty_iff_false, finsum_false, finsum_zero]
    ring
  · intro D _ P Y hP _
    have hP0 : P = ∅ := by simpa [X] using hP
    have hV : outerPotential X Φ D = Φ := by
      ext y; simp [outerPotential, X]
    rw [hP0, hV]
    have h1 : 0 ≤ ∑ p ∈ Y.offDiag, 1 / dist p.1 p.2 := Finset.sum_nonneg fun p _ => by positivity
    have h2 : 0 ≤ ∑ y ∈ Y, Φ y := Finset.sum_nonneg fun p _ => by positivity
    simp only [energy, Finset.offDiag_empty, Finset.sum_empty, Finset.card_empty]
    push_cast
    linarith

/-- The finite-part convention fits `outerPotential`: the potential of everything outside `D` is
continuous at the charges inside `D`. -/
theorem outerPotential_tendsto {X D : Set E3} {Φ : E3 → ℝ} {μ : ℝ} (h : IsEquilibrium X Φ μ)
    {P : Finset E3} (hP : (P : Set E3) = X ∩ D) {z : E3} (hz : z ∈ P) :
    Tendsto (outerPotential X Φ D) (𝓝[≠] z) (𝓝 (outerPotential X Φ D z)) := by
  classical
  have hzX : z ∈ X := (hP ▸ (Finset.mem_coe.2 hz) : z ∈ X ∩ D).1
  rw [outerPotential_eq hP]
  have h1 : Tendsto (fun y => ∑ w ∈ P.erase z, 1 / dist y w) (𝓝[≠] z)
      (𝓝 (∑ w ∈ P.erase z, 1 / dist z w)) := by
    refine tendsto_finsetSum _ fun w hw => ?_
    have hne : dist z w ≠ 0 := dist_ne_zero.2 (Finset.ne_of_mem_erase hw).symm
    have : ContinuousAt (fun y => 1 / dist y w) z :=
      continuousAt_const.div (by fun_prop) hne
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  refine ((h.finitePart z hzX).sub h1).congr' ?_
  have h2 : ((P.erase z : Finset E3) : Set E3)ᶜ ∈ 𝓝 z :=
    (P.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2] with y hy1 hy2
  have hyP : y ∉ P := fun hh => hy2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hy1, hh⟩))
  rw [outerPotential_eq hP, Finset.erase_eq_of_notMem hyP, ← Finset.add_sum_erase P _ hz]
  ring

end Equilibrium

/-! ## 3. Potentials of the same configuration -/

/-- A smooth function on `ℝ³` that vanishes near `0` and equals `1/|x|` for `|x| ≥ 1`. -/
noncomputable def ker (x : E3) : ℝ := Real.smoothTransition (2 * ‖x‖ ^ 2 - 1) * ‖x‖⁻¹

lemma ker_zero {x : E3} (h : ‖x‖ ^ 2 ≤ 1 / 2) : ker x = 0 := by
  rw [ker, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma ker_eq {x : E3} (h : 1 ≤ ‖x‖) : ker x = ‖x‖⁻¹ := by
  rw [ker, Real.smoothTransition.one_of_one_le (by nlinarith), one_mul]

lemma isOpen_inner : IsOpen {x : E3 | ‖x‖ ^ 2 < 1 / 2} :=
  isOpen_lt (by fun_prop) continuous_const

lemma ker_contDiff : ContDiff ℝ ∞ ker := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have : ker =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_inner.mem_nhds (show (0 : E3) ∈ _ by simp)] with y hy
      exact ker_zero (le_of_lt hy)
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : ContDiff ℝ ∞ fun x : E3 => Real.smoothTransition (2 * ‖x‖ ^ 2 - 1) :=
      Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
    exact h1.contDiffAt.mul ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx))

/-- The Laplacian of a smooth function is smooth. -/
lemma lap_contDiff {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (Δ u) := by
  rw [show Δ u = fun x => ∑ i, Fund.pd (Fund.pd u i) i x from funext (Fund.lap_apply hu)]
  exact ContDiff.sum fun i _ => Fund.pd_contDiff (Fund.pd_contDiff hu i) i

lemma green_smooth {u φ : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : ∫ x, u x * Δ φ x = ∫ x, Δ u x * φ x := by
  rw [Fund.green (u' := fun i => Fund.pd u i) (u'' := fun i => Fund.pd (Fund.pd u i) i)
    hu.continuous (fun i => (Fund.pd_contDiff hu i).continuous)
    (fun i => (Fund.pd_contDiff (Fund.pd_contDiff hu i) i).continuous)
    (fun i x => Fund.pd_hasLineDerivAt hu i x)
    (fun i x => Fund.pd_hasLineDerivAt (Fund.pd_contDiff hu i) i x) hφ hc]
  simp only [Fund.lap_apply hu]

lemma pd_affine {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (c k : ℝ) (b : E3) (i : Fin 3) :
    Fund.pd (fun y => k * u (c • y + b)) i = fun y => k * c * Fund.pd u i (c • y + b) := by
  ext y
  have h1 : HasFDerivAt (fun y : E3 => c • y + b) (c • ContinuousLinearMap.id ℝ E3) y :=
    ((hasFDerivAt_id y).const_smul c).add_const b
  have h2 := (((hu.differentiable (by simp)) (c • y + b)).hasFDerivAt.comp y h1).const_mul k
  unfold Fund.pd
  rw [show (fun y => k * u (c • y + b)) = fun y => k * (u ∘ fun y : E3 => c • y + b) y from rfl,
    h2.fderiv]
  simp
  ring

lemma affine_contDiff {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (c k : ℝ) (b : E3) :
    ContDiff ℝ ∞ fun y => k * u (c • y + b) :=
  contDiff_const.mul (hu.comp ((contDiff_const_smul c).add contDiff_const))

lemma lap_affine {u : E3 → ℝ} (hu : ContDiff ℝ ∞ u) (c k : ℝ) (b y : E3) :
    Δ (fun y => k * u (c • y + b)) y = k * c ^ 2 * Δ u (c • y + b) := by
  rw [Fund.lap_apply (affine_contDiff hu c k b), Fund.lap_apply hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_affine hu, pd_affine (Fund.pd_contDiff hu i)]
  ring

/-- The smooth charge distribution that generates `ker`, up to the factor `-4π`. -/
noncomputable def rho : E3 → ℝ := Δ ker

lemma rho_contDiff : ContDiff ℝ ∞ rho := lap_contDiff ker_contDiff

lemma rho_inner {x : E3} (h : ‖x‖ ^ 2 < 1 / 2) : rho x = 0 := by
  have : ker =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_inner.mem_nhds h] with y hy
    exact ker_zero (le_of_lt hy)
  rw [rho, (InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds]
  simp

lemma rho_test {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h : ∀ x, ‖x‖ ≤ 1 → Δ φ x = 0) : ∫ x, rho x * φ x = -(4 * π) * φ 0 := by
  rw [rho, ← green_smooth ker_contDiff hφ hc, ← integral_inv_dist_mul_laplacian φ hφ hc 0]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rcases le_total ‖x‖ 1 with hx | hx
  · simp [h x hx]
  · simp only [ker_eq hx, dist_zero_right, one_div]

lemma rho_outer {x : E3} (h : 1 < ‖x‖) : rho x = 0 := by
  have hU : IsOpen {x : E3 | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have h1 : ∀ᵐ x : E3, x ∈ {x : E3 | 1 < ‖x‖} → rho x = 0 := by
    refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hU
      (rho_contDiff.continuous.locallyIntegrable.locallyIntegrableOn _) fun g hg hgc hgs => ?_
    have h0 (x : E3) (hx : ‖x‖ ≤ 1) : x ∉ tsupport g := fun hh => absurd (hgs hh) (not_lt.2 hx)
    have h2 := rho_test hg hgc fun x hx => lp_laplacian_zero (h0 x hx)
    rw [image_eq_zero_of_notMem_tsupport (h0 0 (by simp)), mul_zero] at h2
    simpa only [smul_eq_mul, mul_comm] using h2
  have h2 : rho =ᵐ[volume.restrict {x : E3 | 1 < ‖x‖}] fun _ => 0 :=
    (ae_restrict_iff' hU.measurableSet).2 h1
  exact Measure.eqOn_open_of_ae_eq h2 hU rho_contDiff.continuous.continuousOn continuousOn_const h

lemma rho_compact : HasCompactSupport rho :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) 1) fun x hx =>
    rho_outer (by simpa using hx)

lemma rho_integral : ∫ x, rho x = -(4 * π) := by
  let g : ContDiffBump (0 : E3) := ⟨2, 3, by norm_num, by norm_num⟩
  have h1 (x : E3) (hx : ‖x‖ ≤ 1) : g x = 1 := g.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]; exact hx.trans (by norm_num [g]))
  have h2 : ∀ x : E3, ‖x‖ ≤ 1 → Δ (g : E3 → ℝ) x = 0 := fun x hx => by
    have : (g : E3 → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0 : E3) 2 by
        rw [mem_ball_zero_iff]; linarith)] with y hy
      exact g.one_of_mem_closedBall (ball_subset_closedBall hy)
    rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds]
    simp
  have h3 := rho_test g.contDiff g.hasCompactSupport h2
  rw [h1 0 (by simp), mul_one] at h3
  rw [← h3]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · simp [h1 x hx]
  · simp [rho_outer hx]

/-- `Δ h = 0` in the sense of distributions. -/
def WeaklyHarmonic (h : E3 → ℝ) : Prop :=
  ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, h x * Δ φ x = 0

lemma mean_scale {h : E3 → ℝ} (hh : Continuous h) (hw : WeaklyHarmonic h) (x : E3) {ε : ℝ}
    (hε : 0 < ε) : ∫ z, h (x - ε • z) * rho z = ∫ z, h (x - z) * rho z := by
  set f : ℝ → E3 → ℝ := fun e y => e⁻¹ * ker ((-e⁻¹) • y + e⁻¹ • x) with hf
  have hfs (e : ℝ) : ContDiff ℝ ∞ (f e) := affine_contDiff ker_contDiff _ _ _
  have hfl (e : ℝ) (y : E3) : Δ (f e) y = e⁻¹ * e⁻¹ ^ 2 * rho (e⁻¹ • (x - y)) := by
    simp only [hf]
    rw [lap_affine ker_contDiff, neg_sq, smul_sub, neg_smul, neg_add_eq_sub, rho]
  have hfo {e : ℝ} (he : 0 < e) {y : E3} (hy : e ≤ ‖x - y‖) : f e y = ‖x - y‖⁻¹ := by
    have h1 : (-e⁻¹) • y + e⁻¹ • x = e⁻¹ • (x - y) := by rw [smul_sub, neg_smul, neg_add_eq_sub]
    have h2 : ‖e⁻¹ • (x - y)‖ = e⁻¹ * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 he.le)]
    simp only [hf]
    rw [h1, ker_eq, h2, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ he.ne', one_mul]
    rw [h2, inv_mul_eq_div, le_div_iff₀ he, one_mul]
    exact hy
  -- the test function
  have hφ : ContDiff ℝ ∞ (f ε - f 1) := (hfs ε).sub (hfs 1)
  have hc : HasCompactSupport (f ε - f 1) := by
    refine HasCompactSupport.intro (isCompact_closedBall x (max ε 1)) fun y hy => ?_
    rw [mem_closedBall, not_le, dist_comm, dist_eq_norm] at hy
    rw [Pi.sub_apply, hfo hε ((le_max_left _ _).trans hy.le),
      hfo one_pos ((le_max_right _ _).trans hy.le), sub_self]
  have hl (y : E3) : Δ (f ε - f 1) y = Δ (f ε) y - Δ (f 1) y :=
    ContDiffAt.laplacian_sub ((hfs ε).contDiffAt.of_le (by simp)) ((hfs 1).contDiffAt.of_le (by simp))
  have key : ∀ e : ℝ, 0 < e → Integrable (fun y => h y * Δ (f e) y) ∧
      ∫ y, h y * Δ (f e) y = ∫ z, h (x - e • z) * rho z := by
    intro e he
    have e1 : (fun y => h y * Δ (f e) y) =
        fun y => (fun w => h (x - w) * (e⁻¹ * e⁻¹ ^ 2 * rho (e⁻¹ • w))) (x - y) := by
      ext y; simp only [hfl, sub_sub_cancel]
    have hcs : HasCompactSupport fun w : E3 => rho (e⁻¹ • w) :=
      rho_compact.comp_smul (inv_ne_zero he.ne')
    have hrc := rho_contDiff.continuous
    constructor
    · rw [e1]
      refine Integrable.comp_sub_left (f := fun w => h (x - w) * (e⁻¹ * e⁻¹ ^ 2 * rho (e⁻¹ • w)))
        ?_ x
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
      exact (hcs.mul_left (f := fun _ => e⁻¹ * e⁻¹ ^ 2)).mul_left (f := fun w => h (x - w))
    · rw [e1, integral_sub_left_eq_self (fun w => h (x - w) * (e⁻¹ * e⁻¹ ^ 2 * rho (e⁻¹ • w)))
        volume x]
      have e2 : (fun w => h (x - w) * (e⁻¹ * e⁻¹ ^ 2 * rho (e⁻¹ • w))) =
          fun w => (fun z => e⁻¹ ^ 3 * (h (x - e • z) * rho z)) (e⁻¹ • w) := by
        ext w
        simp only [smul_smul, mul_inv_cancel₀ he.ne', one_smul]
        ring
      rw [e2, Measure.integral_comp_smul volume (fun z => e⁻¹ ^ 3 * (h (x - e • z) * rho z)) e⁻¹,
        integral_const_mul, finrank_euclideanSpace_fin,
        smul_eq_mul, ← mul_assoc, abs_of_pos (by positivity)]
      rw [inv_mul_cancel₀ (by positivity), one_mul]
  have h0 := hw _ hφ hc
  simp only [hl, mul_sub] at h0
  rw [integral_sub (key ε hε).1 (key 1 one_pos).1, (key ε hε).2, (key 1 one_pos).2, sub_eq_zero] at h0
  simpa using h0

/-- Mean value formula: `h` is reproduced by averaging with the kernel `rho` at every scale. -/
theorem mean_value {h : E3 → ℝ} (hh : Continuous h) (hw : WeaklyHarmonic h) (x : E3) {ε : ℝ}
    (hε : 0 < ε) : ∫ z, h (x - ε • z) * rho z = -(4 * π) * h x := by
  have hrc := rho_contDiff.continuous
  have h1 (e : ℝ) : ∫ z in closedBall (0 : E3) 1, h (x - e • z) * rho z =
      ∫ z, h (x - e • z) * rho z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [rho_outer (by simpa using hz), mul_zero]
  have h2 : Continuous fun e : ℝ => ∫ z in closedBall (0 : E3) 1, h (x - e • z) * rho z :=
    continuous_parametric_integral_of_continuous (f := fun (e : ℝ) (z : E3) => h (x - e • z) * rho z)
      (by simp only [Function.uncurry_def]; fun_prop) (isCompact_closedBall _ _)
  simp only [h1] at h2
  have h3 : Tendsto (fun e : ℝ => ∫ z, h (x - e • z) * rho z) (𝓝[>] 0)
      (𝓝 (∫ z, h (x - (0 : ℝ) • z) * rho z)) := (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun e : ℝ => ∫ z, h (x - e • z) * rho z) (𝓝[>] 0)
      (𝓝 (∫ z, h (x - z) * rho z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (mean_scale hh hw x he).symm
  have h5 := tendsto_nhds_unique h3 h4
  rw [mean_scale hh hw x hε, ← h5]
  simp only [zero_smul, sub_zero]
  rw [integral_const_mul, rho_integral, mul_comm]

/-- Weyl's lemma for continuous functions on `ℝ³`. -/
theorem WeaklyHarmonic.contDiff {h : E3 → ℝ} (hw : WeaklyHarmonic h) (hh : Continuous h) :
    ContDiff ℝ ∞ h := by
  have h1 : ContDiff ℝ ∞ (convolution rho h (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    rho_compact.contDiff_convolution_left _ rho_contDiff hh.locallyIntegrable
  have h2 : h = fun x => (-(4 * π))⁻¹ * convolution rho h (ContinuousLinearMap.mul ℝ ℝ) volume x := by
    ext x
    have h3 := mean_value hh hw x one_pos
    have h4 : convolution rho h (ContinuousLinearMap.mul ℝ ℝ) volume x = -(4 * π) * h x := by
      rw [← h3]
      simp only [convolution_def, ContinuousLinearMap.mul_apply', one_smul, mul_comm]
    rw [h4, inv_mul_cancel_left₀ (by have := Real.pi_pos; linarith [this] : -(4 * π) ≠ 0)]
  rw [h2]
  exact contDiff_const.mul h1

theorem WeaklyHarmonic.laplacian_eq_zero {h : E3 → ℝ} (hw : WeaklyHarmonic h) (hh : Continuous h) :
    Δ h = 0 := by
  have hs := hw.contDiff hh
  have h1 : ∀ᵐ x, Δ h x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (lap_contDiff hs).continuous.locallyIntegrable fun g hg hgc => ?_
    have := hw g hg hgc
    rw [green_smooth hs hg hgc] at this
    simpa only [smul_eq_mul, mul_comm] using this
  exact ((lap_contDiff hs).continuous.ae_eq_iff_eq volume continuous_const).1 h1

theorem WeaklyHarmonic.harmonic {h : E3 → ℝ} (hw : WeaklyHarmonic h) (hh : Continuous h) :
    InnerProductSpace.HarmonicOnNhd h univ := fun x _ =>
  ⟨(hw.contDiff hh).contDiffAt.of_le (by simp),
    Eventually.of_forall fun y => congrFun (hw.laplacian_eq_zero hh) y⟩

/-- Liouville's theorem for bounded, continuous, weakly harmonic functions on `ℝ³`. -/
theorem WeaklyHarmonic.eq_of_bounded {h : E3 → ℝ} (hw : WeaklyHarmonic h) (hh : Continuous h)
    {M : ℝ} (hM : ∀ x, |h x| ≤ M) (x y : E3) : h x = h y := by
  have hrc := rho_contDiff.continuous
  set v := y - x with hv
  set K := closedBall (0 : E3) (1 + ‖v‖) with hK
  set G : ℝ → ℝ := fun t => ∫ w in K, |rho w - rho (w + t • v)| with hG
  have hGc : Continuous G :=
    continuous_parametric_integral_of_continuous
      (f := fun (t : ℝ) (w : E3) => |rho w - rho (w + t • v)|)
      (by simp only [Function.uncurry_def]; fun_prop) (isCompact_closedBall _ _)
  have hG0 : G 0 = 0 := by simp [hG]
  have hci (z : E3) (e : ℝ) (t : ℝ) : Integrable fun w => h (z - e • w) * rho (w + t • v) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact (rho_compact.comp_homeomorph (Homeomorph.addRight (t • v))).mul_left
      (f := fun w => h (z - e • w))
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 4 * π * |h x - h y| ≤ M * G t := by
    intro t ht ht1
    have h1 := mean_value hh hw x (inv_pos.2 ht)
    have h2 := mean_value hh hw y (inv_pos.2 ht)
    have h3 : ∫ z, h (y - t⁻¹ • z) * rho z = ∫ w, h (x - t⁻¹ • w) * rho (w + t • v) := by
      rw [← integral_add_right_eq_self (fun z => h (y - t⁻¹ • z) * rho z) (t • v)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, hv]
      congr 2
      abel
    rw [h3] at h2
    have i1 := hci x t⁻¹ 0
    simp only [zero_smul, add_zero] at i1
    have h4 : -(4 * π) * (h x - h y) = ∫ w, h (x - t⁻¹ • w) * (rho w - rho (w + t • v)) := by
      simp only [mul_sub]
      rw [integral_sub i1 (hci x t⁻¹ t), h1, h2]
    have h5 : ∫ w, h (x - t⁻¹ • w) * (rho w - rho (w + t • v)) =
        ∫ w in K, h (x - t⁻¹ • w) * (rho w - rho (w + t • v)) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw' => ?_).symm
      have hw1 : 1 + ‖v‖ < ‖w‖ := by simpa [hK] using hw'
      have hw2 : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        exact mul_le_of_le_one_left (norm_nonneg _) ht1
      have hw3 : ‖w‖ ≤ ‖w + t • v‖ + ‖t • v‖ := by
        simpa using norm_sub_le (w + t • v) (t • v)
      rw [rho_outer (by linarith [norm_nonneg v]), rho_outer (by linarith), sub_zero, mul_zero]
    have h6 : ‖∫ w in K, h (x - t⁻¹ • w) * (rho w - rho (w + t • v))‖ ≤
        ∫ w in K, M * |rho w - rho (w + t • v)| := by
      refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun w => ?_)
      · exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
          (Continuous.continuousOn (by fun_prop))
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
    rw [integral_const_mul, ← h5, ← h4, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs] at h6
    exact h6
  have h7 : 4 * π * |h x - h y| ≤ M * G 0 := by
    have h8 : Tendsto (fun t => M * G t) (𝓝[>] 0) (𝓝 (M * G 0)) :=
      ((hGc.const_mul M).tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h8 ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact key t ht.1 ht.2
  rw [hG0, mul_zero] at h7
  have h9 : |h x - h y| ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := Real.pi_pos
    have : 0 < 4 * π * |h x - h y| := by positivity
    linarith
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h9)

/-- The clauses of `IsEquilibrium` that say that `Φ` is the potential of `X` with the background. -/
structure IsPotential (X : Set E3) (Φ : E3 → ℝ) : Prop where
  continuousOn : ContinuousOn Φ Xᶜ
  finitePart : ∀ z ∈ X, Tendsto (fun x => Φ x - 1 / dist x z) (𝓝[≠] z) (𝓝 (Φ z))
  locallyIntegrable : LocallyIntegrable Φ
  poisson : ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    -∫ x, Φ x * Δ φ x = 4 * π * (∑ᶠ x ∈ X, φ x - ∫ x, φ x)

lemma _root_.Jellium.IsEquilibrium.isPotential {X : Set E3} {Φ : E3 → ℝ} {μ : ℝ}
    (h : IsEquilibrium X Φ μ) : IsPotential X Φ :=
  ⟨h.continuousOn, h.finitePart, h.locallyIntegrable, h.poisson⟩

section Potentials

variable {X : Set E3} {Φ₁ Φ₂ : E3 → ℝ} {δ : ℝ}

lemma IsPotential.sub_continuous (h1 : IsPotential X Φ₁) (h2 : IsPotential X Φ₂) (hX : IsClosed X) :
    Continuous fun x => Φ₁ x - Φ₂ x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ X
  · rw [continuousAt_iff_punctured_nhds]
    refine ((h1.finitePart x hx).sub (h2.finitePart x hx)).congr fun y => ?_
    ring
  · have hn : Xᶜ ∈ 𝓝 x := hX.isOpen_compl.mem_nhds hx
    exact (h1.continuousOn.continuousAt hn).sub (h2.continuousOn.continuousAt hn)

lemma IsPotential.sub_weaklyHarmonic (h1 : IsPotential X Φ₁) (h2 : IsPotential X Φ₂) :
    WeaklyHarmonic fun x => Φ₁ x - Φ₂ x := by
  intro φ hφ hc
  simp only [sub_mul]
  rw [integral_sub (limit_integrable_mul h1.locallyIntegrable hφ hc)
    (limit_integrable_mul h2.locallyIntegrable hφ hc)]
  linarith [h1.poisson φ hφ hc, h2.poisson φ hφ hc]

/-- **Two potentials of the same configuration differ by a harmonic function**, on all of `ℝ³`
(also at the charges, by the finite-part convention). -/
theorem IsPotential.sub_harmonic (h1 : IsPotential X Φ₁) (h2 : IsPotential X Φ₂) (hX : IsClosed X) :
    InnerProductSpace.HarmonicOnNhd (fun x => Φ₁ x - Φ₂ x) univ :=
  (h1.sub_weaklyHarmonic h2).harmonic (h1.sub_continuous h2 hX)

/-- Conversely a smooth harmonic function may be added to a potential. So the Poisson clause alone
fixes `Φ` up to a harmonic function and no further. -/
theorem IsPotential.add_harmonic {Φ h : E3 → ℝ} (h1 : IsPotential X Φ) (hs : ContDiff ℝ ∞ h)
    (hh : Δ h = 0) : IsPotential X fun x => Φ x + h x where
  continuousOn := h1.continuousOn.add hs.continuous.continuousOn
  finitePart := fun z hz => by
    refine ((h1.finitePart z hz).add
      ((hs.continuous.tendsto z).mono_left nhdsWithin_le_nhds)).congr fun x => ?_
    ring
  locallyIntegrable := h1.locallyIntegrable.add hs.continuous.locallyIntegrable
  poisson := fun φ hφ hc => by
    rw [← h1.poisson φ hφ hc]
    simp only [add_mul]
    rw [integral_add (limit_integrable_mul h1.locallyIntegrable hφ hc)
      (limit_integrable_mul hs.continuous.locallyIntegrable hφ hc), green_smooth hs hφ hc, hh]
    simp

/-- If the difference of two potentials is bounded at distance `r` from the charges, where `5 r` is
at most the separation of the charges, then it is constant. -/
theorem IsPotential.sub_const (h1 : IsPotential X Φ₁) (h2 : IsPotential X Φ₂)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) {r M : ℝ} (hr : 0 < r) (hrδ : 5 * r ≤ δ)
    (hM : ∀ x, (∀ z ∈ X, r ≤ dist x z) → |Φ₁ x - Φ₂ x| ≤ M) :
    ∃ c : ℝ, ∀ x, Φ₁ x = Φ₂ x + c := by
  have hX : IsClosed X := isClosed_of_pairwise_le_dist (show 0 < δ by linarith)
    fun x hx y hy hxy => hsep x hx y hy hxy
  have hh := h1.sub_continuous h2 hX
  have hw := h1.sub_weaklyHarmonic h2
  set h : E3 → ℝ := fun x => Φ₁ x - Φ₂ x with hdef
  have hrc := rho_contDiff.continuous
  have hri : Integrable fun z => |rho z| :=
    (hrc.integrable_of_hasCompactSupport rho_compact).abs
  -- a bound at every point, by the mean value formula on an annulus of radius about `3 r`
  have hb : ∀ x, |h x| ≤ max M ((4 * π)⁻¹ * (M * ∫ z, |rho z|)) := by
    intro x
    by_cases hx : ∀ z ∈ X, r ≤ dist x z
    · exact (hM x hx).trans (le_max_left _ _)
    · push Not at hx
      obtain ⟨z, hz, hxz⟩ := hx
      refine le_trans ?_ (le_max_right _ _)
      have h3 := mean_value hh hw x (ε := 3 * r) (by linarith)
      have h4 : ‖∫ w, h (x - (3 * r) • w) * rho w‖ ≤ ∫ w, M * |rho w| := by
        refine norm_integral_le_of_norm_le (hri.const_mul M) (Eventually.of_forall fun w => ?_)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hw0 : rho w = 0
        · simp [hw0]
        refine mul_le_mul_of_nonneg_right (hM _ ?_) (abs_nonneg _)
        have w1 : ‖w‖ ≤ 1 := by
          by_contra hcon
          exact hw0 (rho_outer (not_le.1 hcon))
        have w2 : 0.7 ≤ ‖w‖ := by
          by_contra hcon
          push Not at hcon
          exact hw0 (rho_inner (by nlinarith [norm_nonneg w]))
        have w3 : dist x (x - (3 * r) • w) = 3 * r * ‖w‖ := by
          rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by linarith)]
        have w4 : 2.1 * r ≤ 3 * r * ‖w‖ := by nlinarith
        have w5 : 3 * r * ‖w‖ ≤ 3 * r := by nlinarith
        intro y hy
        rcases eq_or_ne y z with rfl | hyz
        · have := dist_triangle x y (x - (3 * r) • w)
          rw [dist_comm y] at this
          linarith
        · have t1 := hsep y hy z hz hyz
          have t2 := dist_triangle y (x - (3 * r) • w) z
          have t3 := dist_triangle (x - (3 * r) • w) x z
          rw [dist_comm y (x - (3 * r) • w)] at t2
          rw [dist_comm (x - (3 * r) • w) x] at t3
          linarith
      rw [h3, integral_const_mul, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
        Real.norm_eq_abs] at h4
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      exact h4
  refine ⟨h 0, fun x => ?_⟩
  have := hw.eq_of_bounded hh hb x 0
  simp only [hdef] at this ⊢
  linarith

/-- For equilibria of the same `X` whose potentials lie in `[0, C]` at distance `r` from the
charges, `X` determines the potential up to a constant. -/
theorem equilibrium_potential_unique {μ₁ μ₂ : ℝ} (h1 : IsEquilibrium X Φ₁ μ₁)
    (h2 : IsEquilibrium X Φ₂ μ₂) (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y) {r C : ℝ}
    (hr : 0 < r) (hrδ : 5 * r ≤ δ)
    (hC1 : ∀ x, (∀ z ∈ X, r ≤ dist x z) → 0 ≤ Φ₁ x ∧ Φ₁ x ≤ C)
    (hC2 : ∀ x, (∀ z ∈ X, r ≤ dist x z) → 0 ≤ Φ₂ x ∧ Φ₂ x ≤ C) :
    ∃ c : ℝ, ∀ x, Φ₁ x = Φ₂ x + c :=
  h1.isPotential.sub_const h2.isPotential hsep hr hrδ (M := C) fun x hx => by
    obtain ⟨a1, a2⟩ := hC1 x hx
    obtain ⟨b1, b2⟩ := hC2 x hx
    rw [abs_le]
    constructor <;> linarith

end Potentials

/-! ### The upper bound in `MainStatement` says nothing about the unit-density BCC lattice -/

lemma a_lt : a < 1.3 := by
  by_contra h
  push Not at h
  have h1 : (1.3 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
  rw [a_cube] at h1
  norm_num at h1

/-- Every point of space is within distance less than one of the unit-density BCC lattice. -/
theorem bcc_covering (p : E3) : ∃ v ∈ bcc, dist v p < 1 := by
  have ha := a_pos
  set m : Fin 3 → ℤ := fun i => round (p i / a) with hm
  set d : Fin 3 → ℝ := fun i => p i - a * m i with hd
  have hd1 (i : Fin 3) : |d i| ≤ a / 2 := by
    have h1 := abs_sub_round (p i / a)
    have h2 : d i = a * (p i / a - m i) := by simp only [hd]; field_simp
    rw [h2, abs_mul, abs_of_pos ha]
    calc a * |p i / a - m i| ≤ a * (1 / 2) := by gcongr
      _ = a / 2 := by ring
  have hdist (v : E3) (h : (v 0 - p 0) ^ 2 + (v 1 - p 1) ^ 2 + (v 2 - p 2) ^ 2 < 1) :
      dist v p < 1 := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' one_pos, Fin.sum_univ_three]
    simpa [Real.dist_eq, sq_abs] using h
  have hsmall : 3 / 8 * a ^ 2 < 1 := by nlinarith [a_lt]
  have h0 := abs_nonneg (d 0)
  have h1 := abs_nonneg (d 1)
  have h2 := abs_nonneg (d 2)
  rcases le_total (|d 0| + |d 1| + |d 2|) (3 * a / 4) with h | h
  · refine ⟨!₂[a * m 0, a * m 1, a * m 2], mem_bcc_iff.2 ⟨m, 0, Or.inl rfl, fun i => ?_⟩,
      hdist _ ?_⟩
    · fin_cases i <;> simp
    · have e (i : Fin 3) : (a * m i - p i) ^ 2 = |d i| ^ 2 := by rw [sq_abs]; simp only [hd]; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, e]
      nlinarith [hd1 0, hd1 1, hd1 2]
  · choose s hs using fun i : Fin 3 => (show ∃ s : ℤ, |a * (s + 1 / 2) - d i| = a / 2 - |d i| from by
      rcases le_total 0 (d i) with h | h
      · refine ⟨0, ?_⟩
        have := hd1 i
        rw [abs_of_nonneg h] at this ⊢
        rw [abs_of_nonneg] <;> push_cast <;> linarith
      · refine ⟨-1, ?_⟩
        have := hd1 i
        rw [abs_of_nonpos h] at this ⊢
        rw [abs_of_nonpos] <;> push_cast <;> linarith)
    have e (i : Fin 3) : (a * ((m i + s i : ℤ) + 1 / 2) - p i) ^ 2 = (a / 2 - |d i|) ^ 2 := by
      rw [← hs i, sq_abs]; simp only [hd]; push_cast; ring
    refine ⟨!₂[a * ((m 0 + s 0 : ℤ) + 1 / 2), a * ((m 1 + s 1 : ℤ) + 1 / 2),
      a * ((m 2 + s 2 : ℤ) + 1 / 2)], mem_bcc_iff.2 ⟨fun i => m i + s i, 1, Or.inr rfl,
        fun i => ?_⟩, hdist _ ?_⟩
    · fin_cases i <;> simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, e]
      nlinarith [hd1 0, hd1 1, hd1 2]

/-- For the unit-density BCC lattice the upper bound in `MainStatement` holds for every function
and every constant, because no point has distance at least one from all charges. -/
theorem upper_bound_void_bcc (Φ : E3 → ℝ) (C : ℝ) :
    ∀ x, (∀ z ∈ (bcc : Set E3), 1 ≤ dist x z) → Φ x ≤ C := by
  intro x hx
  obtain ⟨v, hv, hvx⟩ := bcc_covering x
  have := hx v hv
  rw [dist_comm] at this
  linarith

/-! ## 4. `MainStatement` and part (b) of PC-4303 -/

/-- Part (b) of PC-4303: every infinite equilibrium configuration is an isometric copy of the BCC
lattice with one point per unit volume. -/
def PartB : Prop := ∀ (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ), IsEquilibrium X Φ μ →
  ∃ f : E3 ≃ᵢ E3, X = f '' (bcc : Set E3)

/-- The same with a linear isometry `A` and a translation `t` written out. -/
def PartB' : Prop := ∀ (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ), IsEquilibrium X Φ μ →
  ∃ (A : E3 ≃ₗᵢ[ℝ] E3) (t : E3), X = (fun v => t + A v) '' (bcc : Set E3)

/-- The two forms agree. -/
theorem partB_iff : PartB ↔ PartB' := by
  constructor
  · intro h X Φ μ hX
    obtain ⟨f, hf⟩ := h X Φ μ hX
    have hg0 : (f.trans (IsometryEquiv.addRight (-(f 0)))) 0 = 0 := by simp
    refine ⟨(f.trans (IsometryEquiv.addRight (-(f 0)))).toRealLinearIsometryEquivOfMapZero hg0,
      f 0, ?_⟩
    rw [hf]
    refine image_congr fun v _ => ?_
    change f v = f 0 + (f v + -(f 0))
    abel
  · intro h X Φ μ hX
    obtain ⟨A, t, hA⟩ := h X Φ μ hX
    exact ⟨A.toIsometryEquiv.trans (IsometryEquiv.addLeft t), hA⟩

/-- **`MainStatement` implies the negation of part (b).** -/
theorem not_partB_of_mainStatement (h : MainStatement) : ¬ PartB := by
  intro hb
  obtain ⟨X, Φ, hX, -, -, -, hn⟩ := h
  obtain ⟨f, rfl⟩ := hb X Φ 0 hX
  exact hn (isLatticeCopy_isometry_bcc f)

/-- `MainStatement` also excludes that every equilibrium configuration is some Bravais lattice. -/
theorem not_all_lattice_of_mainStatement (h : MainStatement) :
    ¬ ∀ (X : Set E3) (Φ : E3 → ℝ) (μ : ℝ), IsEquilibrium X Φ μ → IsLatticeCopy X := by
  intro hb
  obtain ⟨X, Φ, hX, -, -, -, hn⟩ := h
  exact hn (hb X Φ 0 hX)

theorem not_partB : ¬ PartB := not_partB_of_mainStatement exists_noncrystalline_equilibrium

end Sanity
end Jellium
