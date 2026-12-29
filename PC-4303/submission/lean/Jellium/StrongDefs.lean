import Jellium.StrongMean
import Jellium.LimitSet

/-!
# Crystals with a basis

`IsCrystal N X`: the set `X` is periodic with at most `N` points per primitive cell.
-/

open Set Filter Metric

namespace Jellium

/-- `X` is a periodic crystal with at most `N` points per primitive cell: it is invariant under
the translations of a lattice `L` (discrete, spanning), and at most `N` points represent all points
of `X` modulo `L`. -/
def IsCrystal (N : ℕ) (X : Set E3) : Prop :=
  ∃ L : Submodule ℤ E3, DiscreteTopology L ∧ Submodule.span ℝ (L : Set E3) = ⊤ ∧
    (∀ v ∈ L, ∀ x ∈ X, x + v ∈ X) ∧
    ∃ F : Finset E3, F.card ≤ N ∧ ∀ x ∈ X, ∃ y ∈ F, x - y ∈ L

/-- `IsCrystal N X` says that `X` has at most `N` classes modulo a lattice of periods. -/
lemma isCrystal_iff {N : ℕ} {X : Set E3} : IsCrystal N X ↔
    ∃ L : Submodule ℤ E3, DiscreteTopology L ∧ Submodule.span ℝ (L : Set E3) = ⊤ ∧
      (∀ v ∈ L, ∀ x ∈ X, x + v ∈ X) ∧ ((Submodule.Quotient.mk (p := L)) '' X).encard ≤ N := by
  classical
  refine exists_congr fun L => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  constructor
  · rintro ⟨F, hF, h⟩
    have h1 : (Submodule.Quotient.mk (p := L)) '' X ⊆
        ((F.image (Submodule.Quotient.mk (p := L)) : Finset (E3 ⧸ L)) : Set (E3 ⧸ L)) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := h x hx
      rw [Finset.coe_image]
      exact ⟨y, hy, ((Submodule.Quotient.eq L).2 hxy).symm⟩
    refine (encard_le_encard h1).trans ?_
    rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le.trans hF
  · intro h
    have hfin : ((Submodule.Quotient.mk (p := L)) '' X).Finite :=
      finite_of_encard_le_coe h
    refine ⟨hfin.toFinset.image Quotient.out, ?_, fun x hx => ?_⟩
    · rw [hfin.encard_eq_coe_toFinset_card] at h
      exact Finset.card_image_le.trans (by exact_mod_cast h)
    · refine ⟨(Submodule.Quotient.mk (p := L) x).out,
        Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨x, hx, rfl⟩), ?_⟩
      rw [← Submodule.Quotient.eq L]
      exact (Quotient.out_eq (Submodule.Quotient.mk (p := L) x)).symm

/-- For every `N` there is an equilibrium configuration, with all the properties listed in
`MainStatement`, that is not a periodic crystal with at most `N` charges per primitive cell. -/
def StrongStatement : Prop :=
  ∀ N : ℕ, ∃ (X : Set E3) (Φ : E3 → ℝ), IsEquilibrium X Φ 0 ∧
    (∃ R : ℝ, ∀ p : E3, ∃ x ∈ X, dist x p ≤ R) ∧
    (∀ x ∉ X, 0 ≤ Φ x) ∧
    (∃ C : ℝ, ∀ x, (∀ z ∈ X, 1 ≤ dist x z) → Φ x ≤ C) ∧
    ¬ IsCrystal N X

lemma IsCrystal.mono {N N' : ℕ} (h : N ≤ N') {X : Set E3} (hX : IsCrystal N X) :
    IsCrystal N' X := by
  obtain ⟨L, h1, h2, h3, F, hF, h4⟩ := hX
  exact ⟨L, h1, h2, h3, F, hF.trans h, h4⟩

/-- A copy of a Bravais lattice is a crystal with one point per cell. -/
lemma IsLatticeCopy.isCrystal {X : Set E3} (h : IsLatticeCopy X) : IsCrystal 1 X := by
  obtain ⟨L, hd, hs, f, rfl⟩ := h
  -- the linear part of the isometry `f`
  have hg0 : (f.trans (IsometryEquiv.addRight (-(f 0)))) 0 = 0 := by simp
  let g : E3 ≃ₗᵢ[ℝ] E3 :=
    (f.trans (IsometryEquiv.addRight (-(f 0)))).toRealLinearIsometryEquivOfMapZero hg0
  have hg : ∀ x, g x = f x + -(f 0) := fun x => rfl
  have hf : ∀ x, f x = g x + f 0 := fun x => by rw [hg]; abel
  let L' : Submodule ℤ E3 := L.map (g.toLinearEquiv.toLinearMap.restrictScalars ℤ)
  have hL' : (L' : Set E3) = g '' (L : Set E3) := by
    ext y; simp [L']
  have hm : ∀ v, v ∈ L' ↔ ∃ x ∈ L, g x = v := by
    intro v
    rw [← SetLike.mem_coe, hL']; rfl
  refine ⟨L', ?_, ?_, ?_, {f 0}, by simp, ?_⟩
  · have : DiscreteTopology ((L' : Set E3)) := by
      rw [hL']
      have h1 : IsDiscrete (L : Set E3) := ⟨hd⟩
      exact (h1.image g.toHomeomorph.isInducing).to_subtype
    exact this
  · rw [hL', show (g '' (L : Set E3)) = g.toLinearEquiv.toLinearMap '' (L : Set E3) from rfl,
      Submodule.span_image, hs, Submodule.map_top, LinearEquiv.range]
  · rintro v hv _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (hm v).1 hv
    refine ⟨x + w, L.add_mem hx hw, ?_⟩
    rw [hf, hf x, map_add]; abel
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨f 0, by simp, (hm _).2 ⟨x, hx, ?_⟩⟩
    rw [hg]; abel

section Lattice

variable {Y : Set E3} {L : Submodule ℤ E3} {N : ℕ} {R δ : ℝ}

/-- Among `N + 1` points of a crystal two are in the same class. -/
lemma pigeon {F : Finset E3} (hF : F.card ≤ N) (hF' : ∀ y ∈ Y, ∃ z ∈ F, y - z ∈ L) (y : ℕ → E3)
    (hy : ∀ i, i ≤ N → y i ∈ Y) : ∃ i j, i < j ∧ j ≤ N ∧ y j - y i ∈ L := by
  choose! c hc hc' using hF'
  obtain ⟨i, hi, j, hj, hij, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (N + 1)) (t := F) (f := fun i => c (y i)) (by simpa using by omega)
    (fun i hi => hc _ (hy i (by simpa [Nat.lt_succ_iff] using hi)))
  rw [Finset.mem_range] at hi hj
  have key : ∀ i j, i < N + 1 → j < N + 1 → c (y i) = c (y j) → y j - y i ∈ L := by
    intro i j hi hj h
    have h1 := hc' _ (hy i (by omega))
    have h2 := hc' _ (hy j (by omega))
    rw [h] at h1
    have := L.sub_mem h2 h1
    rwa [sub_sub_sub_cancel_right] at this
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact ⟨i, j, h1, by omega, key i j hi hj h⟩
  · exact ⟨j, i, h1, by omega, key j i hj hi h.symm⟩

/-- The lattice of a relatively dense crystal is relatively dense. -/
lemma lattice_cov (hR : 0 < R) (hcov : ∀ p : E3, ∃ y ∈ Y, dist y p ≤ R)
    (horb : ∃ F : Finset E3, F.card ≤ N ∧ ∀ y ∈ Y, ∃ z ∈ F, y - z ∈ L) (p : E3) :
    ∃ v ∈ L, dist v p ≤ 4 * N * R := by
  obtain ⟨F, hF, hF'⟩ := horb
  have step : ∀ p : E3, 4 * N * R < ‖p‖ → ∃ l ∈ L, ‖p - l‖ ≤ ‖p‖ - 2 * R := by
    intro p hp
    have hN0 : (0 : ℝ) ≤ 4 * N * R := by positivity
    have hp0 : 0 < ‖p‖ := lt_of_le_of_lt hN0 hp
    choose y hy hyd using fun i : ℕ => hcov ((4 * R * i / ‖p‖) • p)
    obtain ⟨i, j, hij, hj, hl⟩ := pigeon hF hF' y fun i _ => hy i
    refine ⟨_, hl, ?_⟩
    have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hi' : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hs : 4 * R * (j - i) / ‖p‖ ≤ 1 := by
      rw [div_le_one hp0]
      nlinarith
    have e : p - (y j - y i) = (1 - 4 * R * (j - i) / ‖p‖) • p
        - (y j - (4 * R * j / ‖p‖) • p) + (y i - (4 * R * i / ‖p‖) • p) := by
      have : 4 * R * ((j : ℝ) - i) / ‖p‖ = 4 * R * j / ‖p‖ - 4 * R * i / ‖p‖ := by ring
      rw [this]
      module
    have h1 := hyd i
    have h2 := hyd j
    rw [dist_eq_norm] at h1 h2
    have h3 : ‖(1 - 4 * R * (j - i) / ‖p‖) • p‖ = ‖p‖ - 4 * R * (j - i) := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
        div_mul_cancel₀ _ hp0.ne']
    rw [e]
    have h4 := norm_add_le ((1 - 4 * R * (j - i) / ‖p‖) • p - (y j - (4 * R * j / ‖p‖) • p))
      (y i - (4 * R * i / ‖p‖) • p)
    have h5 := norm_sub_le ((1 - 4 * R * (j - i) / ‖p‖) • p) (y j - (4 * R * j / ‖p‖) • p)
    nlinarith
  have key : ∀ k : ℕ, ∀ p : E3, ‖p‖ ≤ 4 * N * R + k * (2 * R) → ∃ v ∈ L, dist v p ≤ 4 * N * R := by
    intro k
    induction k with
    | zero =>
      intro p hp
      exact ⟨0, L.zero_mem, by simpa [dist_eq_norm] using hp⟩
    | succ k ih =>
      intro p hp
      rcases le_or_gt ‖p‖ (4 * N * R) with h | h
      · exact ⟨0, L.zero_mem, by simpa [dist_eq_norm] using h⟩
      · obtain ⟨l, hl, hd⟩ := step p h
        push_cast at hp
        obtain ⟨v, hv, hvd⟩ := ih (p - l) (by linarith)
        refine ⟨v + l, L.add_mem hv hl, ?_⟩
        rw [dist_eq_norm] at hvd ⊢
        rwa [show v + l - p = v - (p - l) by abel]
  obtain ⟨k, hk⟩ := exists_nat_ge (‖p‖ / (2 * R))
  rw [div_le_iff₀ (by positivity)] at hk
  have : (0 : ℝ) ≤ 4 * N * R := by positivity
  exact key k p (by linarith)

lemma lattice_disc (hδ : 0 < δ) (hsep : ∀ v ∈ L, v ≠ 0 → δ ≤ ‖v‖) : DiscreteTopology L := by
  refine DiscreteTopology.of_forall_le_dist hδ ?_
  intro x y hxy
  rw [Subtype.dist_eq, dist_eq_norm]
  exact hsep _ (L.sub_mem x.2 y.2) (sub_ne_zero.2 fun h => hxy (Subtype.ext h))

lemma lattice_span (hcov : ∀ p : E3, ∃ v ∈ L, dist v p ≤ R) :
    Submodule.span ℝ (L : Set E3) = ⊤ := by
  by_contra hne
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.1 hne)
  have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu0
  obtain ⟨v, hv, hd⟩ := hcov (((|R| + 1) / ‖u‖) • u)
  have horth : inner ℝ v (((|R| + 1) / ‖u‖) • u) = (0 : ℝ) := by
    rw [inner_smul_right, hu v (Submodule.subset_span hv), mul_zero]
  have hn : ‖((|R| + 1) / ‖u‖) • u‖ = |R| + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hupos.ne']
  have h1 := norm_sub_sq_real v (((|R| + 1) / ‖u‖) • u)
  rw [horth, hn] at h1
  rw [dist_eq_norm] at hd
  have h2 : ‖v - ((|R| + 1) / ‖u‖) • u‖ ≤ |R| := hd.trans (le_abs_self R)
  nlinarith [norm_nonneg (v - ((|R| + 1) / ‖u‖) • u), abs_nonneg R, sq_nonneg ‖v‖]

end Lattice

end Jellium
