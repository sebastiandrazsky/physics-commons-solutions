import Jellium.Minimizer

/-!
Stability passes to the limit: the exchange inequality for minimizers on spheres converges to the
stability inequality of the limit configuration.
-/

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-- Energy of the charges `A`, placed at `w`, in the field of everything outside `P`. -/
noncomputable def exEnergy (n : ℝ) (X : Finset E4) (w : E3 → E4) (P A : Finset E3) : ℝ :=
  (∑ p ∈ A.offDiag, 1 / dist (w p.1) (w p.2)) / 2
    + ∑ x ∈ A, (potS n X (w x) - ∑ z ∈ P.erase x, 1 / dist (w x) (w z))

theorem outerPotential_eq {S D : Set E3} {P : Finset E3} (hP : (P : Set E3) = S ∩ D)
    (Φ : E3 → ℝ) (y : E3) :
    outerPotential S Φ D y = Φ y - ∑ z ∈ P.erase y, 1 / dist y z := by
  unfold outerPotential
  rw [← hP, ← Finset.coe_erase, finsum_mem_coe_finset]

theorem tendsto_exEnergy {l : Filter ℕ} {n : ℕ → ℝ} {X : ℕ → Finset E4} {w : ℕ → E3 → E4}
    {S D : Set E3} {Φ : E3 → ℝ} {P : Finset E3} (hP : (P : Set E3) = S ∩ D)
    (hdist : ∀ x y, Tendsto (fun k => dist (w k x) (w k y)) l (𝓝 (dist x y)))
    (hpot : ∀ x, Tendsto (fun k => potS (n k) (X k) (w k x)) l (𝓝 (Φ x))) (A : Finset E3) :
    Tendsto (fun k => exEnergy (n k) (X k) (w k) P A) l
      (𝓝 (energy (outerPotential S Φ D) 0 A)) := by
  have hinv : ∀ x y, x ≠ y →
      Tendsto (fun k => 1 / dist (w k x) (w k y)) l (𝓝 (1 / dist x y)) := fun x y hxy =>
    tendsto_const_nhds.div (hdist x y) (dist_ne_zero.2 hxy)
  unfold energy exEnergy
  rw [zero_mul, sub_zero]
  refine ((tendsto_finsetSum _ fun p hp => ?_).div_const 2).add
    (tendsto_finsetSum _ fun x _ => ?_)
  · exact hinv _ _ (Finset.mem_offDiag.1 hp).2.2
  · rw [outerPotential_eq hP]
    exact (hpot x).sub (tendsto_finsetSum _ fun z hz => hinv x z (Finset.ne_of_mem_erase hz).symm)

theorem sum_offDiag_image {w : E3 → E4} {A : Finset E3} (hw : Set.InjOn w A)
    (f : E4 → E4 → ℝ) :
    ∑ p ∈ (A.image w).offDiag, f p.1 p.2 = ∑ p ∈ A.offDiag, f (w p.1) (w p.2) := by
  symm
  refine Finset.sum_bij (fun p _ => (w p.1, w p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hp
    exact Finset.mem_offDiag.2 ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2,
      fun h => h3 (hw h1 h2 h)⟩
  · intro p hp q hq h
    obtain ⟨h1, h2, -⟩ := Finset.mem_offDiag.1 hp
    obtain ⟨h3, h4, -⟩ := Finset.mem_offDiag.1 hq
    obtain ⟨h5, h6⟩ := Prod.mk.inj h
    exact Prod.ext (hw h1 h3 h5) (hw h2 h4 h6)
  · rintro ⟨x, y⟩ h
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h2
    exact ⟨(x, y), Finset.mem_offDiag.2 ⟨hx, hy, fun h => h3 (congrArg w h)⟩, rfl⟩
  · intro p _
    rfl

theorem sum_erase_image {w : E3 → E4} {U P : Finset E3} (hw : Set.InjOn w U) (hPU : P ⊆ U)
    {x : E3} (hx : x ∈ U) (f : E4 → ℝ) :
    ∑ z ∈ (P.image w).erase (w x), f z = ∑ z ∈ P.erase x, f (w z) := by
  have h : (P.image w).erase (w x) = (P.erase x).image w := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨h1, y, hy, rfl⟩
      exact ⟨y, ⟨fun h => h1 (by rw [h]), hy⟩, rfl⟩
    · rintro ⟨y, ⟨h1, hy⟩, rfl⟩
      exact ⟨fun h => h1 (hw (hPU hy) hx h), y, hy, rfl⟩
  rw [h, Finset.sum_image]
  exact hw.mono fun z hz => hPU (Finset.mem_of_mem_erase hz)

theorem exEnergy_image {n : ℝ} {X : Finset E4} {w : E3 → E4} {U P A : Finset E3}
    (hw : Set.InjOn w U) (hPU : P ⊆ U) (hAU : A ⊆ U) :
    (∑ p ∈ (A.image w).offDiag, 1 / dist p.1 p.2) / 2
        + ∑ x ∈ A.image w, (potS n X x - ∑ z ∈ (P.image w).erase x, 1 / dist x z)
      = exEnergy n X w P A := by
  have hA : Set.InjOn w A := hw.mono hAU
  unfold exEnergy
  rw [sum_offDiag_image hA fun x y => 1 / dist x y, Finset.sum_image hA]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [sum_erase_image hw hPU (hAU hx) fun z => 1 / dist (w x) z]

/-- Exchange inequality in the chart. -/
theorem exEnergy_le {n : ℝ} (hn : 1 ≤ n) {X : Finset E4} (h : IsGround n X) {w : E3 → E4}
    {P Q : Finset E3} (hw : Set.InjOn w (P ∪ Q : Finset E3)) (hnorm : ∀ x, ‖w x‖ = n)
    (hPX : ∀ x ∈ P, w x ∈ X) (hQX : ∀ x ∈ Q, x ∉ P → w x ∉ X) :
    exEnergy n X w P P ≤ exEnergy n X w P Q := by
  have h1 := h.exchange hn (P.image w) (Q.image w) (Finset.image_subset_iff.2 hPX)
    (by
      intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      exact hnorm x)
    (by
      rw [Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 hy'
      exact hQX x hx (fun h4 => h3 (Finset.mem_image_of_mem _ h4)) h2)
  rwa [exEnergy_image hw Finset.subset_union_left Finset.subset_union_left,
    exEnergy_image hw Finset.subset_union_left Finset.subset_union_right] at h1

theorem eventually_injOn {l : Filter ℕ} {w : ℕ → E3 → E4}
    (hdist : ∀ x y, Tendsto (fun k => dist (w k x) (w k y)) l (𝓝 (dist x y))) (U : Finset E3) :
    ∀ᶠ k in l, Set.InjOn (w k) U := by
  have h : ∀ᶠ k in l, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 0 < dist (w k x) (w k y) := by
    refine (Filter.eventually_all_finset U).2 fun x _ => (Filter.eventually_all_finset U).2
      fun y _ => ?_
    by_cases hxy : x = y
    · exact .of_forall fun k h => absurd hxy h
    · filter_upwards [(hdist x y).eventually_const_lt (dist_pos.2 hxy)] with k hk _
      exact hk
  filter_upwards [h] with k hk x hx y hy hxy
  by_contra hne
  have := hk x hx y hy hne
  rw [hxy, dist_self] at this
  exact lt_irrefl _ this

/-- The stability inequality of the limit. -/
theorem stable_of_tendsto {l : Filter ℕ} [l.NeBot] {n : ℕ → ℝ} (hn : ∀ᶠ k in l, 1 ≤ n k)
    {X : ℕ → Finset E4} (hX : ∀ k, IsGround (n k) (X k)) {w : ℕ → E3 → E4}
    (hnorm : ∀ᶠ k in l, ∀ x, ‖w k x‖ = n k) {S D : Set E3} {Φ : E3 → ℝ} {P Q : Finset E3}
    (hP : (P : Set E3) = S ∩ D) (hQ : (Q : Set E3) ⊆ D)
    (hdist : ∀ x y, Tendsto (fun k => dist (w k x) (w k y)) l (𝓝 (dist x y)))
    (hpot : ∀ x, Tendsto (fun k => potS (n k) (X k) (w k x)) l (𝓝 (Φ x)))
    (hS : ∀ x ∈ S, ∀ᶠ k in l, w k x ∈ X k) (hSc : ∀ x ∉ S, ∀ᶠ k in l, w k x ∉ X k) :
    energy (outerPotential S Φ D) 0 P ≤ energy (outerPotential S Φ D) 0 Q := by
  have hPS : ∀ x, x ∈ P ↔ x ∈ S ∧ x ∈ D := fun x => by
    rw [← Finset.mem_coe, hP, mem_inter_iff]
  have h1 : ∀ᶠ k in l, ∀ x ∈ P, w k x ∈ X k :=
    (Filter.eventually_all_finset P).2 fun x hx => hS x ((hPS x).1 hx).1
  have h2 : ∀ᶠ k in l, ∀ x ∈ Q, x ∉ P → w k x ∉ X k := by
    refine (Filter.eventually_all_finset Q).2 fun x hx => ?_
    by_cases hxS : x ∈ S
    · exact .of_forall fun k h => absurd ((hPS x).2 ⟨hxS, hQ hx⟩) h
    · exact (hSc x hxS).mono fun k hk _ => hk
  refine le_of_tendsto_of_tendsto (tendsto_exEnergy (n := n) (X := X) hP hdist hpot P)
    (tendsto_exEnergy (n := n) (X := X) hP hdist hpot Q) ?_
  filter_upwards [hn, hnorm, h1, h2, eventually_injOn hdist (P ∪ Q)] with k k1 k2 k3 k4 k5
  exact exEnergy_le k1 (hX k) k5 k2 k3 k4

end Jellium
