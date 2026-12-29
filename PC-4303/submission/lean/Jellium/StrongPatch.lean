import Jellium.Bundle
import Jellium.StrongDefs

/-!
# A sphere is not locally crystalline, crystals with a basis
-/

open Set Filter Metric

namespace Jellium

/-- The patch of radius `r` of `X` around `a` is `ε`-close to a crystal with at most `N` points per
cell that contains the origin, is `δ`-separated and meets every ball of radius `R`. -/
def GoodCrysPatch (N : ℕ) (δ R r ε : ℝ) (X : Finset E4) (a : E4) : Prop :=
  ∃ (Y : Set E3) (L : Submodule ℤ E3), 0 ∈ Y ∧ (∀ v ∈ L, ∀ y ∈ Y, y + v ∈ Y) ∧
    (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → δ ≤ dist x y) ∧ (∀ p : E3, ∃ y ∈ Y, dist y p ≤ R) ∧
    (∃ F : Finset E3, F.card ≤ N ∧ ∀ y ∈ Y, ∃ z ∈ F, y - z ∈ L) ∧
    ∃ A : E3 →ₗᵢ[ℝ] E4,
      (∀ v ∈ Y, ‖v‖ ≤ r → ∃ x ∈ X, ‖x - a - A v‖ < ε) ∧
      (∀ x ∈ X, ‖x - a‖ ≤ r → ∃ v ∈ Y, ‖x - a - A v‖ < ε)

/-- A choice of crystal and frame at every charge. The covering radius of the lattices is `R₁`. -/
structure CrysSys (N M : ℕ) (δ R R₁ ε : ℝ) (X : Finset E4) where
  Y : X → Set E3
  L : X → Submodule ℤ E3
  A : X → (E3 →ₗᵢ[ℝ] E4)
  zero : ∀ a, 0 ∈ Y a
  per : ∀ a, ∀ v ∈ L a, ∀ y ∈ Y a, y + v ∈ Y a
  sep : ∀ a, ∀ x ∈ Y a, ∀ y ∈ Y a, x ≠ y → δ ≤ dist x y
  cov : ∀ a, ∀ p : E3, ∃ y ∈ Y a, dist y p ≤ R
  orb : ∀ a, ∃ F : Finset E3, F.card ≤ N ∧ ∀ y ∈ Y a, ∃ z ∈ F, y - z ∈ L a
  covL : ∀ a, ∀ p : E3, ∃ v ∈ L a, dist v p ≤ R₁
  near : ∀ a, ∀ v ∈ Y a, ‖v‖ ≤ 20 * (N * (M * (M * R₁))) → ∃ x ∈ X, ‖x - a - A a v‖ < ε
  back : ∀ a : X, ∀ x ∈ X, ‖x - a‖ ≤ 20 * (N * (M * (M * R₁))) →
    ∃ v ∈ Y a, ‖x - a - A a v‖ < ε
  hM : M = N.factorial
  hN : 1 ≤ N
  hR : 0 < R
  hδ : 0 < δ
  hε : 0 < ε
  hR₁ : 4 * R ≤ R₁
  hεR : 1000 * (M * (M * ε)) ≤ R
  hεδ : 1000 * (M * (M * ε)) ≤ δ

namespace CrysSys

variable {N M : ℕ} {δ R R₁ ε : ℝ} {X : Finset E4} (S : CrysSys N M δ R R₁ ε X)

include S

lemma M_pos : 0 < M := S.hM ▸ N.factorial_pos

lemma M_one : (1 : ℝ) ≤ M := by exact_mod_cast S.M_pos

/-- Elementary inequalities between the constants. -/
lemma consts : 0 < R₁ ∧ R₁ ≤ M * R₁ ∧ M * R₁ ≤ M * (M * R₁) ∧
    M * (M * R₁) ≤ N * (M * (M * R₁)) ∧ N * (M * R₁) ≤ N * (M * (M * R₁)) ∧
    ε ≤ M * ε ∧ M * ε ≤ M * (M * ε) := by
  have h1 := S.M_one
  have h2 : (1 : ℝ) ≤ N := by exact_mod_cast S.hN
  have h3 : 0 < R₁ := by linarith [S.hR, S.hR₁]
  have h4 := S.hε
  have h5 : R₁ ≤ M * R₁ := le_mul_of_one_le_left h3.le h1
  have h6 : M * R₁ ≤ M * (M * R₁) := le_mul_of_one_le_left (by positivity) h1
  have h7 : ε ≤ M * ε := le_mul_of_one_le_left h4.le h1
  exact ⟨h3, h5, h6, le_mul_of_one_le_left (by positivity) h2,
    mul_le_mul_of_nonneg_left h6 (by positivity), h7,
    le_mul_of_one_le_left (by positivity) h1⟩

lemma sepL (a : X) (v : E3) (hv : v ∈ S.L a) (hv0 : v ≠ 0) : δ ≤ ‖v‖ := by
  have := S.sep a _ (S.per a v hv 0 (S.zero a)) 0 (S.zero a) (by simpa using hv0)
  simpa using this

/-- The crystal at `a` as an abstract periodic set. -/
def C (a : X) : Crys where
  Y := S.Y a
  L := S.L a
  disc := lattice_disc S.hδ (S.sepL a)
  span := lattice_span (S.covL a)
  ne := ⟨0, S.zero a⟩
  per := S.per a
  fin := by
    intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    refine ⟨S.Y a ∩ closedBall 0 (k * R₁),
      finite_inter_closedBall_of_separated S.hδ (S.sep a) _, fun y hy => ?_⟩
    obtain ⟨v, hv, hd⟩ := S.covL a ((k : ℝ)⁻¹ • y)
    have h1 : y + k • (-v) ∈ S.Y a :=
      S.per a _ ((S.L a).smul_of_tower_mem k ((S.L a).neg_mem hv)) y hy
    refine ⟨_, ⟨h1, ?_⟩, h1, v, hv, by simp⟩
    rw [mem_closedBall, dist_zero_right]
    have e : y + k • (-v) = -((k : ℝ) • (v - (k : ℝ)⁻¹ • y)) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hk'.ne', one_smul, smul_neg,
        ← Nat.cast_smul_eq_nsmul ℝ]
      abel
    rw [e, norm_neg, norm_smul, Real.norm_of_nonneg hk'.le]
    rw [dist_eq_norm] at hd
    exact mul_le_mul_of_nonneg_left hd hk'.le

lemma covC (a : X) (p : E3) : ∃ v ∈ (S.C a).L, dist v p ≤ R₁ := S.covL a p

/-- Close points of a crystal are equal. -/
lemma eqY (a : X) (u v : (S.C a).Y) (h : ‖S.A a u - S.A a v‖ < δ) : u = v := by
  by_contra hne
  have := S.sep a u u.2 v v.2 fun h => hne (Subtype.ext h)
  rw [dist_eq_norm, ← (S.A a).norm_map, map_sub] at this
  linarith

lemma eqL (a : X) (u v : (S.C a).L) (h : ‖S.A a u - S.A a v‖ < δ) : u = v := by
  by_contra hne
  have h0 : (u : E3) - v ≠ 0 := sub_ne_zero.2 fun h => hne (Subtype.ext h)
  have := S.sepL a _ ((S.L a).sub_mem u.2 v.2) h0
  rw [← (S.A a).norm_map, map_sub] at this
  linarith

/-- The same charge seen from `a` and from `b`. -/
lemma exists_partner (a b : X) (hab : ‖(b : E4) - a‖ < 8 * R) (y : (S.C a).Y)
    (hy : ‖(y : E3)‖ ≤ 10 * (N * (M * (M * R₁)))) :
    ∃ z : (S.C b).Y, ‖(b + S.A b z) - (a + S.A a y)‖ < 2 * ε := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := S.consts
  have := S.hR; have := S.hR₁; have := S.hε; have := S.hεR
  obtain ⟨x, hx, hxe⟩ := S.near a y y.2 (by linarith)
  have h1 : ‖x - b‖ ≤ 20 * (N * (M * (M * R₁))) := by
    have e : x - b = (x - a - S.A a y) + S.A a y - ((b : E4) - a) := by abel
    rw [e]
    have h2 := norm_sub_le ((x - a - S.A a y) + S.A a y) ((b : E4) - a)
    have h3 := norm_add_le (x - a - S.A a y) (S.A a y)
    rw [(S.A a).norm_map] at h3
    linarith
  obtain ⟨z, hz, hze⟩ := S.back b x hx h1
  refine ⟨⟨z, hz⟩, ?_⟩
  have e : ((b : E4) + S.A b z) - (a + S.A a y) = (x - a - S.A a y) - (x - b - S.A b z) := by abel
  simp only
  rw [e]
  have := norm_sub_le (x - a - S.A a y) (x - b - S.A b z)
  linarith

/-- `M` times a short period at `a` is close to a period at `b`. -/
lemma exists_period (a b : X) (hab : ‖(b : E4) - a‖ < 8 * R) (v : (S.C a).L)
    (hv : ‖(v : E3)‖ ≤ 10 * (M * R₁)) :
    ∃ u : (S.C b).L, ‖S.A b u - (M : ℝ) • S.A a v‖ < 4 * (M * ε) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := S.consts
  have hε := S.hε
  have hmem : ∀ i : ℕ, (i : ℝ) • (v : E3) ∈ S.Y a := by
    intro i
    have := S.per a _ ((S.L a).smul_of_tower_mem i v.2) 0 (S.zero a)
    rwa [zero_add, ← Nat.cast_smul_eq_nsmul ℝ] at this
  have hex : ∀ i : ℕ, ∃ z : (S.C b).Y, i ≤ N →
      ‖(b + S.A b z) - (a + S.A a ((i : ℝ) • (v : E3)))‖ < 2 * ε := by
    intro i
    by_cases hi : i ≤ N
    · have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
      obtain ⟨z, hz⟩ := S.exists_partner a b hab ⟨_, hmem i⟩ (by
        simp only
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg i)]
        have := mul_le_mul hi' hv (norm_nonneg _) (Nat.cast_nonneg N)
        linarith)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨⟨0, S.zero b⟩, fun h => absurd h hi⟩
  choose z hz using hex
  obtain ⟨F, hF, hF'⟩ := S.orb b
  obtain ⟨i, j, hij, hj, hl⟩ := pigeon hF hF' (fun i => (z i : E3)) fun i _ => (z i).2
  obtain ⟨q, hq⟩ : (j - i) ∣ M := S.hM ▸ Nat.dvd_factorial (by omega) (by omega)
  have hqM : (M : ℝ) = ((j : ℝ) - i) * q := by
    rw [hq]; push_cast [Nat.cast_sub hij.le]; ring
  have hq0 : (0 : ℝ) < q := by
    have : q ≠ 0 := fun h => by have := S.M_pos; simp [h] at hq; omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have hij' : (1 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  refine ⟨⟨q • ((z j : E3) - z i), (S.L b).smul_of_tower_mem q hl⟩, ?_⟩
  have h1 := hz i (by omega)
  have h2 := hz j hj
  have e : S.A b (q • ((z j : E3) - z i)) - (M : ℝ) • S.A a v =
      (q : ℝ) • ((((b : E4) + S.A b (z j)) - (a + S.A a ((j : ℝ) • (v : E3)))) -
        ((b + S.A b (z i)) - (a + S.A a ((i : ℝ) • (v : E3))))) := by
    rw [hqM, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [map_smul, map_sub]
    module
  simp only
  rw [e, norm_smul, Real.norm_of_nonneg hq0.le]
  have h3 := norm_sub_le (((b : E4) + S.A b (z j)) - (a + S.A a ((j : ℝ) • (v : E3))))
    ((b + S.A b (z i)) - (a + S.A a ((i : ℝ) • (v : E3))))
  have h4 : (q : ℝ) ≤ M := by rw [hqM]; nlinarith
  calc _ < (q : ℝ) * (4 * ε) := mul_lt_mul_of_pos_left (by linarith) hq0
    _ ≤ M * (4 * ε) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 4 * (M * ε) := by ring

/-- `h` is a transition from `a` to `b`: it follows the charges. -/
def IsTr (a b : X) (h : CrysHom M (S.C a) (S.C b)) : Prop :=
  (∀ v : (S.C a).L, ‖(v : E3)‖ ≤ 10 * (M * R₁) →
    ‖S.A b (h.T v) - (M : ℝ) • S.A a v‖ < 4 * (M * ε)) ∧
  ∀ y : (S.C a).Y, ‖(y : E3)‖ ≤ 5 * (M * (M * R₁)) →
    ‖(b + S.A b (h.B y)) - (a + S.A a y)‖ < 6 * (M * ε)

lemma exists_hom (a b : X) (hab : ‖(b : E4) - a‖ < 8 * R) :
    ∃ T : (S.C a).L →+ (S.C b).L, ∀ v : (S.C a).L, ‖(v : E3)‖ ≤ 10 * (M * R₁) →
      ‖S.A b (T v) - (M : ℝ) • S.A a v‖ < 4 * (M * ε) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := S.consts
  have := S.hε; have := S.hεδ
  choose! f hf using S.exists_period a b hab
  have hp : PartHom (S.C a).L (10 * (M * R₁)) f := by
    intro v w hv hw hvw
    apply S.eqL b
    have h1 := hf v hv
    have h2 := hf w hw
    have h3 := hf (v + w) hvw
    have e : S.A b (f (v + w)) - S.A b ((f v + f w : (S.C b).L) : E3) =
        (S.A b (f (v + w)) - (M : ℝ) • S.A a ((v + w : (S.C a).L) : E3))
          - (S.A b (f v) - (M : ℝ) • S.A a v) - (S.A b (f w) - (M : ℝ) • S.A a w) := by
      rw [Submodule.coe_add, Submodule.coe_add, map_add, map_add]; module
    rw [e]
    have h4 := norm_sub_le ((S.A b (f (v + w)) - (M : ℝ) • S.A a ((v + w : (S.C a).L) : E3)) -
      (S.A b (f v) - (M : ℝ) • S.A a v)) (S.A b (f w) - (M : ℝ) • S.A a w)
    have h5 := norm_sub_le (S.A b (f (v + w)) - (M : ℝ) • S.A a ((v + w : (S.C a).L) : E3))
      (S.A b (f v) - (M : ℝ) • S.A a v)
    linarith
  obtain ⟨F, hF⟩ := partHom_extend c1 (S.covC a) (10 * (M * R₁)) f (by linarith) hp
  exact ⟨F, fun v hv => by rw [hF v hv]; exact hf v hv⟩

/-- A point of the crystal is a short one plus `M` times a period. -/
lemma exists_reduce (a : X) (k : ℕ) (hk : 0 < k) (y : (S.C a).Y) :
    ∃ (v : (S.C a).L) (y₀ : (S.C a).Y), y = (S.C a).shift y₀ (k • v) ∧
      ‖(y₀ : E3)‖ ≤ k * R₁ ∧ k * ‖(v : E3)‖ ≤ ‖(y : E3)‖ + k * R₁ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨v, hv, hd⟩ := S.covL a ((k : ℝ)⁻¹ • (y : E3))
  let w : (S.C a).L := ⟨v, hv⟩
  have hy0 : ‖(y : E3) - (k : ℝ) • v‖ ≤ k * R₁ := by
    have e : (y : E3) - (k : ℝ) • v = -((k : ℝ) • (v - (k : ℝ)⁻¹ • (y : E3))) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hk'.ne', one_smul]; abel
    rw [e, norm_neg, norm_smul, Real.norm_of_nonneg hk'.le]
    rw [dist_eq_norm] at hd
    exact mul_le_mul_of_nonneg_left hd hk'.le
  refine ⟨w, (S.C a).shift y (k • (-w)), ?_, ?_, ?_⟩
  · ext1
    simp only [Crys.shift_coe, coe_nsmul_lattice, Submodule.coe_neg]
    module
  · have e : (((S.C a).shift y (k • (-w)) : (S.C a).Y) : E3) = (y : E3) - (k : ℝ) • v := by
      simp only [Crys.shift_coe, coe_nsmul_lattice, Submodule.coe_neg, w]
      module
    rw [e]; exact hy0
  · have h1 := norm_sub_le (y : E3) ((y : E3) - (k : ℝ) • v)
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hk'.le] at h1
    change k * ‖v‖ ≤ _
    linarith

lemma exists_tr (a b : X) (hab : ‖(b : E4) - a‖ < 8 * R) :
    ∃ h : CrysHom M (S.C a) (S.C b), S.IsTr a b h := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := S.consts
  have hε := S.hε; have hεδ := S.hεδ; have hM := S.M_one
  obtain ⟨T, hT⟩ := S.exists_hom a b hab
  have hex : ∀ y : (S.C a).Y, ∃ z : (S.C b).Y, ‖(y : E3)‖ ≤ M * R₁ →
      ‖(b + S.A b z) - (a + S.A a y)‖ < 2 * ε := by
    intro y
    by_cases hy : ‖(y : E3)‖ ≤ M * R₁
    · obtain ⟨z, hz⟩ := S.exists_partner a b hab y (by linarith)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨⟨0, S.zero b⟩, fun h => absurd h hy⟩
  choose z hz using hex
  choose v y₀ h1 h2 h3 using S.exists_reduce a M S.M_pos
  -- partners of short points in the same class
  have key : ∀ (p q : (S.C a).Y) (w : (S.C a).L), ‖(p : E3)‖ ≤ M * R₁ → ‖(q : E3)‖ ≤ M * R₁ →
      q = (S.C a).shift p (M • w) → z q = (S.C b).shift (z p) (T w) := by
    rintro p q w hp hq rfl
    have hw : ‖(w : E3)‖ ≤ 10 * (M * R₁) := by
      have k1 := norm_sub_le (((S.C a).shift p (M • w) : (S.C a).Y) : E3) p
      rw [Crys.shift_coe, add_sub_cancel_left, coe_nsmul_lattice, norm_smul,
        Real.norm_of_nonneg (by linarith)] at k1
      rw [Crys.shift_coe, coe_nsmul_lattice] at hq
      have k2 : M * ‖(w : E3)‖ ≤ M * (2 * R₁) := by linarith
      have := le_of_mul_le_mul_left k2 (by linarith)
      linarith
    apply S.eqY b
    have k1 := hz _ hp
    have k2 := hz _ hq
    have k3 := hT w hw
    have e : S.A b (z ((S.C a).shift p (M • w))) - S.A b ((S.C b).shift (z p) (T w)) =
        (((b : E4) + S.A b (z ((S.C a).shift p (M • w)))) -
          (a + S.A a ((S.C a).shift p (M • w)))) - ((b + S.A b (z p)) - (a + S.A a p)) -
          (S.A b (T w) - (M : ℝ) • S.A a w) := by
      rw [Crys.shift_coe, Crys.shift_coe, coe_nsmul_lattice, map_add, map_add, map_smul]
      module
    rw [e]
    have k4 := norm_sub_le ((((b : E4) + S.A b (z ((S.C a).shift p (M • w)))) -
      (a + S.A a ((S.C a).shift p (M • w)))) - ((b + S.A b (z p)) - (a + S.A a p)))
      (S.A b (T w) - (M : ℝ) • S.A a w)
    have k5 := norm_sub_le (((b : E4) + S.A b (z ((S.C a).shift p (M • w)))) -
      (a + S.A a ((S.C a).shift p (M • w)))) ((b + S.A b (z p)) - (a + S.A a p))
    linarith
  refine ⟨⟨T, fun y => (S.C b).shift (z (y₀ y)) (T (v y)), ?_⟩, hT, ?_⟩
  · intro y w
    have k1 := key (y₀ y) (y₀ ((S.C a).shift y (M • w)))
      (v y + w - v ((S.C a).shift y (M • w))) (h2 _) (h2 _) (by
        have k2 := congrArg Subtype.val (h1 ((S.C a).shift y (M • w)))
        have k3 := congrArg Subtype.val (h1 y)
        ext1
        simp only [Crys.shift_coe, coe_nsmul_lattice, Submodule.coe_add, Submodule.coe_sub]
          at k2 k3 ⊢
        rw [← sub_eq_iff_eq_add] at k2
        rw [← k2]
        conv_lhs => rw [k3]
        module)
    rw [k1]
    ext1
    simp only [Crys.shift_coe, map_add, map_sub, Submodule.coe_add, Submodule.coe_sub]
    abel
  · intro y hy
    have k1 := hz (y₀ y) (h2 y)
    have k2 : ‖(v y : E3)‖ ≤ 10 * (M * R₁) := by
      have k3 := h3 y
      have k4 : M * ‖(v y : E3)‖ ≤ M * (5 * (M * R₁) + R₁) := by linarith
      have := le_of_mul_le_mul_left k4 (by linarith)
      linarith
    have k3 := hT (v y) k2
    have k4 := congrArg Subtype.val (h1 y)
    simp only [Crys.shift_coe, coe_nsmul_lattice] at k4
    have e : ((b : E4) + S.A b ((S.C b).shift (z (y₀ y)) (T (v y)))) - (a + S.A a y) =
        ((b + S.A b (z (y₀ y))) - (a + S.A a (y₀ y))) +
          (S.A b (T (v y)) - (M : ℝ) • S.A a (v y)) := by
      conv_lhs => rw [k4]
      rw [Crys.shift_coe, map_add, map_add, map_smul]
      module
    simp only
    rw [e]
    have k5 := norm_add_le (((b : E4) + S.A b (z (y₀ y))) - (a + S.A a (y₀ y)))
      (S.A b (T (v y)) - (M : ℝ) • S.A a (v y))
    linarith

/-- Transitions compose. -/
lemma tr_comp {a b c : X} (hab : ‖(b : E4) - a‖ < 8 * R) {h₁ : CrysHom M (S.C a) (S.C b)}
    {h₂ : CrysHom M (S.C b) (S.C c)} {h₃ : CrysHom M (S.C a) (S.C c)} (t₁ : S.IsTr a b h₁)
    (t₂ : S.IsTr b c h₂) (t₃ : S.IsTr a c h₃) (y : (S.C a).Y) : h₂.B (h₁.B y) = h₃.B y := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := S.consts
  have hε := S.hε; have hεδ := S.hεδ; have hεR := S.hεR; have hM := S.M_one
  have hR := S.hR; have hR₁ := S.hR₁
  have hT : h₂.T.comp h₁.T = M • h₃.T := by
    refine hom_ext_short c1 (S.covC a) (s := 3 * R₁) le_rfl _ _ ?_
    intro v hv
    apply S.eqL c
    have k1 := t₁.1 v (by linarith)
    have k3 := t₃.1 v (by linarith)
    have k0 : ‖(h₁.T v : E3)‖ ≤ 10 * (M * R₁) := by
      have k4 := norm_add_le (S.A b (h₁.T v) - (M : ℝ) • S.A a v) ((M : ℝ) • S.A a v)
      rw [sub_add_cancel, (S.A b).norm_map, norm_smul, (S.A a).norm_map,
        Real.norm_of_nonneg (by linarith)] at k4
      have k5 : M * ‖(v : E3)‖ ≤ M * (3 * R₁) := mul_le_mul_of_nonneg_left hv (by linarith)
      linarith
    have k2 := t₂.1 (h₁.T v) k0
    have e : S.A c ((h₂.T.comp h₁.T) v) - S.A c ((M • h₃.T) v : (S.C c).L) =
        (S.A c (h₂.T (h₁.T v)) - (M : ℝ) • S.A b (h₁.T v)) +
          (M : ℝ) • (S.A b (h₁.T v) - (M : ℝ) • S.A a v) -
          (M : ℝ) • (S.A c (h₃.T v) - (M : ℝ) • S.A a v) := by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.nsmul_apply, coe_nsmul_lattice, map_smul]
      module
    rw [e]
    have k4 := norm_sub_le ((S.A c (h₂.T (h₁.T v)) - (M : ℝ) • S.A b (h₁.T v)) +
          (M : ℝ) • (S.A b (h₁.T v) - (M : ℝ) • S.A a v))
          ((M : ℝ) • (S.A c (h₃.T v) - (M : ℝ) • S.A a v))
    have k5 := norm_add_le (S.A c (h₂.T (h₁.T v)) - (M : ℝ) • S.A b (h₁.T v))
          ((M : ℝ) • (S.A b (h₁.T v) - (M : ℝ) • S.A a v))
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at k4 k5
    have k6 := mul_le_mul_of_nonneg_left k1.le (by linarith : (0 : ℝ) ≤ M)
    have k7 := mul_le_mul_of_nonneg_left k3.le (by linarith : (0 : ℝ) ≤ M)
    linarith
  have hT' : ∀ v, h₂.T (h₁.T v) = M • h₃.T v := fun v => DFunLike.congr_fun hT v
  have short : ∀ y : (S.C a).Y, ‖(y : E3)‖ ≤ M * (M * R₁) → h₂.B (h₁.B y) = h₃.B y := by
    intro y hy
    apply S.eqY c
    have k1 := t₁.2 y (by linarith)
    have k3 := t₃.2 y (by linarith)
    have k0 : ‖(h₁.B y : E3)‖ ≤ 5 * (M * (M * R₁)) := by
      have e : S.A b (h₁.B y) = ((b + S.A b (h₁.B y)) - (a + S.A a y)) + S.A a y
          - ((b : E4) - a) := by abel
      rw [← (S.A b).norm_map, e]
      have k4 := norm_sub_le (((b : E4) + S.A b (h₁.B y)) - (a + S.A a y) + S.A a y) ((b : E4) - a)
      have k5 := norm_add_le (((b : E4) + S.A b (h₁.B y)) - (a + S.A a y)) (S.A a y)
      rw [(S.A a).norm_map] at k5
      linarith
    have k2 := t₂.2 (h₁.B y) k0
    have e : S.A c (h₂.B (h₁.B y)) - S.A c (h₃.B y) =
        ((c + S.A c (h₂.B (h₁.B y))) - (b + S.A b (h₁.B y))) +
          ((b + S.A b (h₁.B y)) - (a + S.A a y)) - (((c : E4) + S.A c (h₃.B y)) - (a + S.A a y)) := by
      abel
    rw [e]
    have k4 := norm_sub_le (((c + S.A c (h₂.B (h₁.B y))) - (b + S.A b (h₁.B y))) +
          ((b + S.A b (h₁.B y)) - (a + S.A a y))) (((c : E4) + S.A c (h₃.B y)) - (a + S.A a y))
    have k5 := norm_add_le (((c : E4) + S.A c (h₂.B (h₁.B y))) - (b + S.A b (h₁.B y)))
          ((b + S.A b (h₁.B y)) - (a + S.A a y))
    linarith
  obtain ⟨v, y₀, rfl, h2, -⟩ := S.exists_reduce a (M * M) (Nat.mul_pos S.M_pos S.M_pos) y
  push_cast at h2
  rw [mul_assoc] at h2
  rw [h₁.eqv_mul, h₂.eqv, h₃.eqv_mul, short _ h2, hT']

lemma tr_refl (a : X) : S.IsTr a a (CrysHom.refl M (S.C a)) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := S.consts
  have hε := S.hε
  constructor
  · intro v _
    have : (((CrysHom.refl M (S.C a)).T v : (S.C a).L) : E3) = (M : ℝ) • (v : E3) :=
      coe_nsmul_lattice M v
    rw [this, map_smul, sub_self, norm_zero]
    linarith
  · intro y _
    change ‖((a : E4) + S.A a y) - (a + S.A a y)‖ < _
    rw [sub_self, norm_zero]
    linarith

lemma tr_bij {a b : X} (hab : ‖(b : E4) - a‖ < 8 * R) {h : CrysHom M (S.C a) (S.C b)}
    (t : S.IsTr a b h) : Function.Bijective h.B := by
  have hba : ‖(a : E4) - b‖ < 8 * R := by rwa [norm_sub_rev]
  obtain ⟨h', t'⟩ := S.exists_tr b a hba
  exact Function.bijective_iff_has_inverse.2 ⟨h'.B,
    fun y => S.tr_comp hab t t' (S.tr_refl a) y, fun y => S.tr_comp hba t' t (S.tr_refl b) y⟩

end CrysSys

end Jellium
