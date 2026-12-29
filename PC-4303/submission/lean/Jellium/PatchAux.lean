import Jellium.Defs

/-!
# Lattices: generation by short vectors, extension of partial homomorphisms, coordinates
-/

open Set Filter Metric

namespace Jellium

section Extension

variable {L : Submodule ℤ E3} {R : ℝ} {N : Type*} [AddCommGroup N]

/-- A subgroup containing all short vectors of a relatively dense lattice is everything. -/
lemma short_generate (hR : 0 < R) (hcov : ∀ p : E3, ∃ v ∈ L, dist v p ≤ R) {s : ℝ}
    (hs : 3 * R ≤ s) (H : AddSubgroup L) (hH : ∀ v : L, ‖(v : E3)‖ ≤ s → v ∈ H) (v : L) :
    v ∈ H := by
  have key : ∀ k : ℕ, ∀ v : L, ‖(v : E3)‖ ≤ s + k * R → v ∈ H := by
    intro k
    induction k with
    | zero => intro v hv; exact hH v (by simpa using hv)
    | succ k ih =>
      intro v hv
      push_cast at hv
      obtain ⟨m, hm, hmd⟩ := hcov ((1 / 2 : ℝ) • (v : E3))
      rw [dist_eq_norm] at hmd
      have hk : (0 : ℝ) ≤ k * R := by positivity
      have h2 : ‖(1 / 2 : ℝ) • (v : E3)‖ = ‖(v : E3)‖ / 2 := by
        rw [norm_smul]; norm_num; ring
      have h1 : ‖m‖ ≤ ‖(v : E3)‖ / 2 + R := by
        have := norm_add_le (m - (1 / 2 : ℝ) • (v : E3)) ((1 / 2 : ℝ) • (v : E3))
        rw [sub_add_cancel, h2] at this
        linarith
      have h3 : ‖(v : E3) - m‖ ≤ ‖(v : E3)‖ / 2 + R := by
        have e : (v : E3) - m = (1 / 2 : ℝ) • (v : E3) - (m - (1 / 2 : ℝ) • (v : E3)) := by
          module
        have := norm_sub_le ((1 / 2 : ℝ) • (v : E3)) (m - (1 / 2 : ℝ) • (v : E3))
        rw [← e, h2] at this
        linarith
      have hm' := ih ⟨m, hm⟩ (by simp only; nlinarith)
      have hm'' := ih (v - ⟨m, hm⟩) (by simp only [Submodule.coe_sub]; nlinarith)
      have := H.add_mem hm' hm''
      rwa [add_sub_cancel] at this
  obtain ⟨k, hk⟩ := exists_nat_ge ((‖(v : E3)‖ - s) / R)
  rw [div_le_iff₀ hR] at hk
  exact key k v (by linarith)

/-- Homomorphisms agreeing on short vectors agree. -/
lemma hom_ext_short (hR : 0 < R) (hcov : ∀ p : E3, ∃ v ∈ L, dist v p ≤ R) {s : ℝ}
    (hs : 3 * R ≤ s) (f g : L →+ N) (h : ∀ v : L, ‖(v : E3)‖ ≤ s → f v = g v) : f = g := by
  ext v
  exact short_generate hR hcov hs (f.eqLocus g) h v

/-- Additivity as long as all vectors are shorter than `s`. -/
def PartHom (L : Submodule ℤ E3) (s : ℝ) (f : L → N) : Prop :=
  ∀ v w : L, ‖(v : E3)‖ ≤ s → ‖(w : E3)‖ ≤ s → ‖((v + w : L) : E3)‖ ≤ s → f (v + w) = f v + f w

/-- `f m + f (v - m)` does not depend on `m` near `v / 2`. -/
lemma half_indep {s : ℝ} (hs : 5 * R ≤ s) {f : L → N} (hf : PartHom L s f) (hR : 0 < R)
    (v m m' : L) (hv : ‖(v : E3)‖ ≤ s + R) (hm : ‖(m : E3) - (1 / 2 : ℝ) • (v : E3)‖ ≤ 2 * R)
    (hm' : ‖(m' : E3) - (1 / 2 : ℝ) • (v : E3)‖ ≤ 2 * R) :
    f m + f (v - m) = f m' + f (v - m') := by
  have h2 : ‖(1 / 2 : ℝ) • (v : E3)‖ = ‖(v : E3)‖ / 2 := by
    rw [norm_smul]; norm_num; ring
  have small : ∀ q : L, ‖(q : E3) - (1 / 2 : ℝ) • (v : E3)‖ ≤ 2 * R →
      ‖(q : E3)‖ ≤ s ∧ ‖((v - q : L) : E3)‖ ≤ s := by
    intro q hq
    constructor
    · have := norm_add_le ((q : E3) - (1 / 2 : ℝ) • (v : E3)) ((1 / 2 : ℝ) • (v : E3))
      rw [sub_add_cancel, h2] at this
      linarith
    · have e : ((v - q : L) : E3) = (1 / 2 : ℝ) • (v : E3) - ((q : E3) - (1 / 2 : ℝ) • (v : E3)) := by
        rw [Submodule.coe_sub]; module
      have := norm_sub_le ((1 / 2 : ℝ) • (v : E3)) ((q : E3) - (1 / 2 : ℝ) • (v : E3))
      rw [← e, h2] at this
      linarith
  have hd : ‖((m' - m : L) : E3)‖ ≤ s := by
    have e : ((m' - m : L) : E3) = ((m' : E3) - (1 / 2 : ℝ) • (v : E3)) -
        ((m : E3) - (1 / 2 : ℝ) • (v : E3)) := by
      rw [Submodule.coe_sub]; module
    have := norm_sub_le ((m' : E3) - (1 / 2 : ℝ) • (v : E3)) ((m : E3) - (1 / 2 : ℝ) • (v : E3))
    rw [← e] at this
    linarith
  have e1 : m + (m' - m) = m' := by abel
  have e2 : (v - m') + (m' - m) = v - m := by abel
  have a1 := hf m (m' - m) (small m hm).1 hd (by rw [e1]; exact (small m' hm').1)
  have a2 := hf (v - m') (m' - m) (small m' hm').2 hd (by rw [e2]; exact (small m hm).2)
  rw [e1] at a1
  rw [e2] at a2
  rw [a1, a2]
  abel

lemma ext_step (hR : 0 < R) (hcov : ∀ p : E3, ∃ v ∈ L, dist v p ≤ R) (s : ℝ) (f : L → N)
    (hs : 5 * R ≤ s) (hf : PartHom L s f) :
    ∃ g : L → N, PartHom L (s + R) g ∧ ∀ v : L, ‖(v : E3)‖ ≤ s → g v = f v := by
  have hc : ∀ v : L, ∃ m : L, ‖(m : E3) - (1 / 2 : ℝ) • (v : E3)‖ ≤ R := by
    intro v
    obtain ⟨m, hm, h⟩ := hcov ((1 / 2 : ℝ) • (v : E3))
    exact ⟨⟨m, hm⟩, by rwa [dist_eq_norm] at h⟩
  choose q hq using hc
  have h2 : ∀ v : L, ‖(1 / 2 : ℝ) • (v : E3)‖ = ‖(v : E3)‖ / 2 := by
    intro v; rw [norm_smul]; norm_num; ring
  have q1 : ∀ v : L, ‖(q v : E3)‖ ≤ ‖(v : E3)‖ / 2 + R := by
    intro v
    have := norm_add_le ((q v : E3) - (1 / 2 : ℝ) • (v : E3)) ((1 / 2 : ℝ) • (v : E3))
    rw [sub_add_cancel, h2] at this
    linarith [hq v]
  have q2 : ∀ v : L, ‖((v - q v : L) : E3)‖ ≤ ‖(v : E3)‖ / 2 + R := by
    intro v
    have e : ((v - q v : L) : E3) =
        (1 / 2 : ℝ) • (v : E3) - ((q v : E3) - (1 / 2 : ℝ) • (v : E3)) := by
      rw [Submodule.coe_sub]; module
    have := norm_sub_le ((1 / 2 : ℝ) • (v : E3)) ((q v : E3) - (1 / 2 : ℝ) • (v : E3))
    rw [← e, h2] at this
    linarith [hq v]
  refine ⟨fun v => f (q v) + f (v - q v), ?_, ?_⟩
  · intro v w hv hw hvw
    have hmid : ‖((q v + q w : L) : E3) - (1 / 2 : ℝ) • ((v + w : L) : E3)‖ ≤ 2 * R := by
      have e : ((q v + q w : L) : E3) - (1 / 2 : ℝ) • ((v + w : L) : E3) =
          ((q v : E3) - (1 / 2 : ℝ) • (v : E3)) + ((q w : E3) - (1 / 2 : ℝ) • (w : E3)) := by
        rw [Submodule.coe_add, Submodule.coe_add]; module
      rw [e]
      have := norm_add_le ((q v : E3) - (1 / 2 : ℝ) • (v : E3))
        ((q w : E3) - (1 / 2 : ℝ) • (w : E3))
      linarith [hq v, hq w]
    have n1 : ‖((q v + q w : L) : E3)‖ ≤ s := by
      have := norm_add_le (((q v + q w : L) : E3) - (1 / 2 : ℝ) • ((v + w : L) : E3))
        ((1 / 2 : ℝ) • ((v + w : L) : E3))
      rw [sub_add_cancel, h2] at this
      linarith
    have n2 : ‖(((v - q v) + (w - q w) : L) : E3)‖ ≤ s := by
      have e : (((v - q v) + (w - q w) : L) : E3) = (1 / 2 : ℝ) • ((v + w : L) : E3) -
          (((q v + q w : L) : E3) - (1 / 2 : ℝ) • ((v + w : L) : E3)) := by
        simp only [Submodule.coe_add, Submodule.coe_sub]; module
      have := norm_sub_le ((1 / 2 : ℝ) • ((v + w : L) : E3))
        (((q v + q w : L) : E3) - (1 / 2 : ℝ) • ((v + w : L) : E3))
      rw [← e, h2] at this
      linarith
    have key := half_indep hs hf hR (v + w) (q (v + w)) (q v + q w) hvw
      (by linarith [hq (v + w)]) hmid
    have e3 : v + w - (q v + q w) = (v - q v) + (w - q w) := by abel
    simp only
    rw [key, e3, hf _ _ (by linarith [q1 v]) (by linarith [q1 w]) n1,
      hf _ _ (by linarith [q2 v]) (by linarith [q2 w]) n2]
    abel
  · intro v hv
    have e : q v + (v - q v) = v := by abel
    have := hf (q v) (v - q v) (by linarith [q1 v]) (by linarith [q2 v]) (by rwa [e])
    rw [e] at this
    exact this.symm

/-- A map additive on short vectors extends to a homomorphism. -/
lemma partHom_extend (hR : 0 < R) (hcov : ∀ p : E3, ∃ v ∈ L, dist v p ≤ R) (s : ℝ) (f : L → N)
    (hs : 5 * R ≤ s) (hf : PartHom L s f) :
    ∃ F : L →+ N, ∀ v : L, ‖(v : E3)‖ ≤ s → F v = f v := by
  choose! G hG1 hG2 using fun (s : ℝ) (f : L → N) => ext_step (N := N) hR hcov s f
  let F : ℕ → L → N := fun k => Nat.rec f (fun k g => G (s + k * R) g) k
  have F0 : F 0 = f := rfl
  have Fs : ∀ k, F (k + 1) = G (s + k * R) (F k) := fun k => rfl
  have hsk : ∀ k : ℕ, 5 * R ≤ s + k * R := fun k => by
    have : (0 : ℝ) ≤ k * R := by positivity
    linarith
  have hF : ∀ k : ℕ, PartHom L (s + k * R) (F k) := by
    intro k
    induction k with
    | zero => rw [F0]; simpa using hf
    | succ k ih =>
      have := hG1 _ _ (hsk k) ih
      rw [Fs]
      push_cast
      rwa [show s + ((k : ℝ) + 1) * R = s + k * R + R by ring]
  have mono : ∀ (k j : ℕ), k ≤ j → ∀ v : L, ‖(v : E3)‖ ≤ s + k * R → F j v = F k v := by
    intro k j hkj v hv
    induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ j hkj ih =>
      have h1 : (k : ℝ) * R ≤ j * R := by
        have : (k : ℝ) ≤ j := by exact_mod_cast hkj
        nlinarith
      rw [Fs, hG2 _ _ (hsk j) (hF j) v (by linarith), ih]
  have hk : ∀ v : L, ∃ k : ℕ, ‖(v : E3)‖ ≤ s + k * R := by
    intro v
    obtain ⟨k, hk⟩ := exists_nat_ge ((‖(v : E3)‖ - s) / R)
    rw [div_le_iff₀ hR] at hk
    exact ⟨k, by linarith⟩
  choose κ hκ using hk
  have up : ∀ (v : L) (j : ℕ), κ v ≤ j → ‖(v : E3)‖ ≤ s + j * R := by
    intro v j hj
    have : (κ v : ℝ) ≤ j := by exact_mod_cast hj
    have := hκ v
    nlinarith
  refine ⟨AddMonoidHom.mk' (fun v => F (κ v) v) ?_, ?_⟩
  · intro v w
    let j := max (κ (v + w)) (max (κ v) (κ w))
    have j1 : κ (v + w) ≤ j := le_max_left _ _
    have j2 : κ v ≤ j := (le_max_left _ _).trans (le_max_right _ _)
    have j3 : κ w ≤ j := (le_max_right _ _).trans (le_max_right _ _)
    rw [← mono _ j j1 _ (hκ _), ← mono _ j j2 _ (hκ _), ← mono _ j j3 _ (hκ _)]
    exact hF j v w (up _ _ j2) (up _ _ j3) (up _ _ j1)
  · intro v hv
    simp only [AddMonoidHom.mk'_apply]
    exact mono 0 _ (Nat.zero_le _) v (by simpa using hv)

end Extension

/-- A separated and relatively dense lattice in `ℝ³` is isomorphic to `ℤ³`. -/
lemma lattice_coord {L : Submodule ℤ E3} {δ R : ℝ} (hδ : 0 < δ)
    (hsep : ∀ v ∈ L, v ≠ 0 → δ ≤ ‖v‖) (hcov : ∀ p : E3, ∃ v ∈ L, dist v p ≤ R) :
    Nonempty (L ≃ₗ[ℤ] (Fin 3 → ℤ)) := by
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_forall_le_dist hδ ?_
    intro x y hxy
    rw [Subtype.dist_eq, dist_eq_norm]
    exact hsep _ (L.sub_mem x.2 y.2) (sub_ne_zero.2 fun h => hxy (Subtype.ext h))
  have hspan : Submodule.span ℝ (L : Set E3) = ⊤ := by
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
  have : IsZLattice ℝ L := ⟨hspan⟩
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  have hr : Module.finrank ℤ L = 3 := by
    rw [ZLattice.rank ℝ L]; simp
  exact ⟨(Module.finBasisOfFinrankEq ℤ L hr).equivFun⟩

end Jellium
