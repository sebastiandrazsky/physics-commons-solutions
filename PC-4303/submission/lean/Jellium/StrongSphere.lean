import Jellium.StrongPatch

/-!
# No finite set on the 3-sphere is locally close to crystals with a bounded number of points per cell
-/

open Set Filter Metric

namespace Jellium

namespace CrysSys

variable {N M : ℕ} {δ R R₁ ε : ℝ} {X : Finset E4} (S : CrysSys N M δ R R₁ ε X)

include S

/-- The linear part of a transition is close to the change of frame. -/
lemma lin_close {a b : X} {h : CrysHom M (S.C a) (S.C b)} (t : S.IsTr a b h) (p : E3) :
    R₁ * ‖S.A b (h.lin p) - S.A a p‖ ≤ 4 * ε * ‖p‖ := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := S.consts
  have hε := S.hε; have hM := S.M_one
  have hM0 : (0 : ℝ) < M := by linarith
  let D : E3 →L[ℝ] E4 :=
    LinearMap.toContinuousLinearMap ((S.A b).toLinearMap ∘ₗ h.lin - (S.A a).toLinearMap)
  have hD : ∀ p, D p = S.A b (h.lin p) - S.A a p := fun p => rfl
  have hDv : ∀ v : (S.C a).L, ‖(v : E3)‖ ≤ 3 * R₁ → ‖D v‖ ≤ 4 * ε := by
    intro v hv
    have k1 := t.1 v (by linarith)
    have e : S.A b (h.T v) - (M : ℝ) • S.A a v = (M : ℝ) • D v := by
      rw [hD, h.lin_apply, map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hM0.ne', one_smul]
    rw [e, norm_smul, Real.norm_of_nonneg hM0.le] at k1
    have k2 : M * ‖D v‖ ≤ M * (4 * ε) := by linarith
    exact le_of_mul_le_mul_left k2 hM0
  have hop : ‖D‖ ≤ (4 * ε + ‖D‖ * R₁) / (2 * R₁) := by
    refine D.opNorm_le_bound (by positivity) fun p => ?_
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    have hp0 : 0 < ‖p‖ := norm_pos_iff.2 hp
    obtain ⟨v, hv, hd⟩ := S.covC a ((2 * R₁ / ‖p‖) • p)
    have hn : ‖(2 * R₁ / ‖p‖) • p‖ = 2 * R₁ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp0.ne']
    rw [dist_eq_norm] at hd
    have k1 : ‖v‖ ≤ 3 * R₁ := by
      have := norm_add_le (v - (2 * R₁ / ‖p‖) • p) ((2 * R₁ / ‖p‖) • p)
      rw [sub_add_cancel, hn] at this
      linarith
    have k2 := hDv ⟨v, hv⟩ k1
    have k3 := (D.le_opNorm (v - (2 * R₁ / ‖p‖) • p)).trans
      (mul_le_mul_of_nonneg_left hd (norm_nonneg D))
    have k4 : ‖D ((2 * R₁ / ‖p‖) • p)‖ ≤ 4 * ε + ‖D‖ * R₁ := by
      have e : D ((2 * R₁ / ‖p‖) • p) = D v - D (v - (2 * R₁ / ‖p‖) • p) := by
        rw [map_sub, sub_sub_cancel]
      rw [e]
      have := norm_sub_le (D v) (D (v - (2 * R₁ / ‖p‖) • p))
      simp only at k2
      linarith
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ hp0] at k4
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [le_div_iff₀ (by positivity)] at hop
  have k1 : R₁ * ‖D‖ ≤ 4 * ε := by linarith
  have k2 := D.le_opNorm p
  rw [hD] at k2
  calc R₁ * ‖S.A b (h.lin p) - S.A a p‖ ≤ R₁ * (‖D‖ * ‖p‖) :=
        mul_le_mul_of_nonneg_left k2 c1.le
    _ = R₁ * ‖D‖ * ‖p‖ := by ring
    _ ≤ 4 * ε * ‖p‖ := mul_le_mul_of_nonneg_right k1 (norm_nonneg _)

/-- All displacements of a transition are close to each other. -/
lemma dis_close {a b : X} {h : CrysHom M (S.C a) (S.C b)} (t : S.IsTr a b h) (y : (S.C a).Y) :
    ‖S.A b (h.dis y) - ((a : E4) - b)‖ ≤ 10 * (M * ε) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := S.consts
  obtain ⟨v, y₀, rfl, h2, -⟩ := S.exists_reduce a M S.M_pos y
  rw [h.dis_per S.M_pos]
  have k1 := t.2 y₀ (by linarith)
  have k2 : ‖S.A b (h.lin y₀) - S.A a y₀‖ ≤ 4 * (M * ε) := by
    refine le_of_mul_le_mul_left ((S.lin_close t y₀).trans ?_) c1
    calc 4 * ε * ‖(y₀ : E3)‖ ≤ 4 * ε * (M * R₁) :=
          mul_le_mul_of_nonneg_left h2 (by linarith [S.hε])
      _ = R₁ * (4 * (M * ε)) := by ring
  have e : S.A b (h.dis y₀) - ((a : E4) - b) =
      ((b + S.A b (h.B y₀)) - (a + S.A a y₀)) - (S.A b (h.lin y₀) - S.A a y₀) := by
    rw [CrysHom.dis, map_sub]; abel
  rw [e]
  have := norm_sub_le (((b : E4) + S.A b (h.B y₀)) - (a + S.A a y₀))
    (S.A b (h.lin y₀) - S.A a y₀)
  linarith

/-- The averaged change of coordinates almost maps the position of `b` to the origin. -/
lemma aff_small {a b : X} {h : CrysHom M (S.C a) (S.C b)} (t : S.IsTr a b h) (y : (S.C a).Y)
    (hy : (h.B y : E3) = 0) : ‖h.aff y‖ ≤ 20 * (M * ε) := by
  have k1 : ‖h.tr - h.dis y‖ ≤ 20 * (M * ε) := by
    refine (S.C a).norm_mean_sub_le S.M_pos _ _ _ fun z => ?_
    rw [← (S.A b).norm_map, map_sub]
    have e : S.A b (h.dis z) - S.A b (h.dis y) =
        (S.A b (h.dis z) - ((a : E4) - b)) - (S.A b (h.dis y) - ((a : E4) - b)) := by abel
    rw [e]
    have := norm_sub_le (S.A b (h.dis z) - ((a : E4) - b)) (S.A b (h.dis y) - ((a : E4) - b))
    linarith [S.dis_close t z, S.dis_close t y]
  have e : h.aff y = h.tr - h.dis y := by
    rw [h.aff_apply, CrysHom.dis, hy]; abel
  rwa [e]

/-- `g` is an averaged change of coordinates from `a` to `b`. -/
def IsChange (a b : X) (g : (E3 →ᵃ[ℝ] E3)ˣ) : Prop :=
  ∃ h : CrysHom M (S.C a) (S.C b), S.IsTr a b h ∧ (g : E3 →ᵃ[ℝ] E3) = h.aff

lemma exists_change (a b : X) (hab : ‖(b : E4) - a‖ < 8 * R) : ∃ g, S.IsChange a b g := by
  have hba : ‖(a : E4) - b‖ < 8 * R := by rwa [norm_sub_rev]
  obtain ⟨h, t⟩ := S.exists_tr a b hab
  obtain ⟨h', t'⟩ := S.exists_tr b a hba
  have id1 : (CrysHom.refl M (S.C a)).aff = AffineMap.id ℝ E3 :=
    CrysHom.aff_id S.M_pos _ fun _ => rfl
  have id2 : (CrysHom.refl M (S.C b)).aff = AffineMap.id ℝ E3 :=
    CrysHom.aff_id S.M_pos _ fun _ => rfl
  refine ⟨⟨h.aff, h'.aff, ?_, ?_⟩, h, t, rfl⟩
  · exact (CrysHom.aff_comp S.M_pos h' h (CrysHom.refl M (S.C b)) (S.tr_bij hba t')
      (S.tr_comp hba t' t (S.tr_refl b))).trans id2
  · exact (CrysHom.aff_comp S.M_pos h h' (CrysHom.refl M (S.C a)) (S.tr_bij hab t)
      (S.tr_comp hab t t' (S.tr_refl a))).trans id1

lemma change_comp {a b c : X} (hab : ‖(b : E4) - a‖ < 8 * R) {g₁ g₂ g₃ : (E3 →ᵃ[ℝ] E3)ˣ}
    (h1 : S.IsChange a b g₁) (h2 : S.IsChange b c g₂) (h3 : S.IsChange a c g₃) :
    g₂ * g₁ = g₃ := by
  obtain ⟨h₁, t₁, e₁⟩ := h1
  obtain ⟨h₂, t₂, e₂⟩ := h2
  obtain ⟨h₃, t₃, e₃⟩ := h3
  ext1
  rw [Units.val_mul, e₁, e₂, e₃]
  exact CrysHom.aff_comp S.M_pos h₁ h₂ h₃ (S.tr_bij hab t₁) (S.tr_comp hab t₁ t₂ t₃)

/-- A charge whose label has maximal first coordinate gives a contradiction. -/
lemma no_labelling (hX : X.Nonempty) (h : X → X → (E3 →ᵃ[ℝ] E3)ˣ)
    (hh : ∀ a b : X, ‖(b : E4) - a‖ < 8 * R → S.IsChange a b (h a b))
    (f : X → (E3 →ᵃ[ℝ] E3)ˣ)
    (hf : ∀ a b : X, ‖(b : E4) - a‖ < 4 * R → h a b = (f b)⁻¹ * f a) : False := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := S.consts
  have hε := S.hε; have hεδ := S.hεδ; have hεR := S.hεR; have hR := S.hR; have hR₁ := S.hR₁
  have : Nonempty X := hX.to_subtype
  obtain ⟨a, ha⟩ := Finite.exists_max fun a : X => ((f a : E3 →ᵃ[ℝ] E3) 0) 0
  let F : E3 →ᵃ[ℝ] E3 := f a
  let φ : E3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).toLinearMap ∘ₗ F.linear
  have hφ : ∀ p, F p 0 = φ p + F 0 0 := by
    intro p
    have := F.map_vadd 0 p
    rw [vadd_eq_add, vadd_eq_add, add_zero] at this
    rw [this]; rfl
  let w : E3 := (InnerProductSpace.toDual ℝ E3).symm (LinearMap.toContinuousLinearMap φ)
  have hw : ∀ p, inner ℝ w p = φ p := fun p => by
    simp only [w, InnerProductSpace.toDual_symm_apply]; rfl
  have hw0 : 0 < ‖w‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    let p : E3 := ((f a)⁻¹ : (E3 →ᵃ[ℝ] E3)ˣ).1 (F 0 + EuclideanSpace.single 0 1)
    have h1 : F p = F 0 + EuclideanSpace.single 0 1 :=
      DFunLike.congr_fun (f a).mul_inv (F 0 + EuclideanSpace.single 0 1)
    have h2 := hφ p
    rw [h1, ← hw, h0, inner_zero_left] at h2
    simp at h2
  -- a charge in the direction of `w`
  obtain ⟨y, hy, hyd⟩ := S.cov a ((2 * R / ‖w‖) • w)
  have hn : ‖(2 * R / ‖w‖) • w‖ = 2 * R := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw0.ne']
  rw [dist_eq_norm] at hyd
  have hyn : ‖y‖ ≤ 3 * R := by
    have := norm_add_le (y - (2 * R / ‖w‖) • w) ((2 * R / ‖w‖) • w)
    rw [sub_add_cancel, hn] at this
    linarith
  obtain ⟨x, hx, hxe⟩ := S.near a y hy (by linarith)
  let b : X := ⟨x, hx⟩
  have hab : ‖(b : E4) - a‖ < 4 * R := by
    have := norm_add_le (x - a - S.A a y) (S.A a y)
    rw [sub_add_cancel, (S.A a).norm_map] at this
    change ‖x - a‖ < _
    linarith
  obtain ⟨k, t, hk⟩ := hh a b (by linarith)
  let y' : (S.C a).Y := ⟨y, hy⟩
  have hB : k.B y' = ⟨0, S.zero b⟩ := by
    apply S.eqY b
    have k1 := t.2 y' (by change ‖y‖ ≤ _; linarith)
    have e : S.A b (k.B y') - S.A b (0 : E3) =
        ((b + S.A b (k.B y')) - (a + S.A a y')) - (x - a - S.A a y) := by
      rw [map_zero]
      change S.A b (k.B y') - 0 = ((x + S.A b (k.B y')) - (a + S.A a y)) - (x - a - S.A a y)
      abel
    rw [e]
    have := norm_sub_le (((b : E4) + S.A b (k.B y')) - (a + S.A a y')) (x - a - S.A a y)
    linarith
  have hsmall : ‖k.aff y‖ ≤ 20 * (M * ε) := S.aff_small t y' (congrArg Subtype.val hB)
  -- the exact zero of the change of coordinates
  let q : E3 := ((h a b)⁻¹ : (E3 →ᵃ[ℝ] E3)ˣ).1 0
  have hq : k.aff q = 0 := by
    rw [← hk]
    exact DFunLike.congr_fun (h a b).mul_inv 0
  have hyq : ‖y - q‖ ≤ R / 2 := by
    have k1 : k.lin (y - q) = k.aff y := by
      rw [← sub_zero (k.aff y), ← hq, k.aff_apply, k.aff_apply, map_sub]; abel
    have k2 := S.lin_close t (y - q)
    rw [k1] at k2
    have k3 := norm_sub_norm_le (S.A a (y - q)) (S.A b (k.aff y))
    rw [(S.A a).norm_map, (S.A b).norm_map, norm_sub_rev (S.A a (y - q))] at k3
    have k4 : R₁ * ‖S.A b (k.aff y) - S.A a (y - q)‖ ≤ R₁ * (‖y - q‖ / 2) := by
      refine k2.trans ?_
      have : 8 * ε ≤ R₁ := by linarith
      nlinarith [norm_nonneg (y - q)]
    have k5 := le_of_mul_le_mul_left k4 c1
    linarith
  have hfq : F q = (f b : E3 →ᵃ[ℝ] E3) 0 := by
    have k1 : f b * h a b = f a := by rw [hf a b hab, mul_inv_cancel_left]
    have k2 : F q = (f b : E3 →ᵃ[ℝ] E3) ((h a b : E3 →ᵃ[ℝ] E3) q) :=
      (DFunLike.congr_fun (congrArg Units.val k1) q).symm
    rw [k2, hk, hq]
  have hmax := ha b
  simp only at hmax
  rw [← hfq] at hmax
  have h3 := hφ q
  have h4 : φ q ≤ 0 := by
    change F q 0 ≤ F 0 0 at hmax
    linarith
  rw [← hw] at h4
  have e : q = (2 * R / ‖w‖) • w + (y - (2 * R / ‖w‖) • w) - (y - q) := by abel
  have h5 : inner ℝ w ((2 * R / ‖w‖) • w) = ‖w‖ * (2 * R) := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have h6 := abs_real_inner_le_norm w (y - (2 * R / ‖w‖) • w)
  have h7 := abs_real_inner_le_norm w (y - q)
  rw [e, inner_sub_right, inner_add_right, h5] at h4
  have h8 := (abs_le.1 h6).1
  have h9 := (abs_le.1 h7).2
  have h10 := mul_le_mul_of_nonneg_left hyd hw0.le
  have h11 := mul_le_mul_of_nonneg_left hyq hw0.le
  have h12 : 0 < ‖w‖ * R := by positivity
  linarith

/-- A system of good patches does not exist. -/
theorem false {n : ℝ} (hn : 1 ≤ n) (hX : X.Nonempty) (hXn : ∀ x ∈ X, ‖x‖ = n)
    (hcov : ∀ z : E4, ‖z‖ = n → ∃ x ∈ X, dist x z ≤ R) : False := by
  have hR := S.hR
  have hex : ∀ a b : X, ∃ g, ‖(b : E4) - a‖ < 8 * R → S.IsChange a b g := by
    intro a b
    by_cases hab : ‖(b : E4) - a‖ < 8 * R
    · obtain ⟨g, hg⟩ := S.exists_change a b hab
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hab⟩
  choose h hh using hex
  have close : ∀ (a b : X) (z : E4), z ∈ ball (a : E4) (4 * R) → z ∈ ball (b : E4) (4 * R) →
      ‖(b : E4) - a‖ < 8 * R := by
    intro a b z hz hz'
    rw [← dist_eq_norm]
    rw [mem_ball] at hz hz'
    have := dist_triangle_left (b : E4) a z
    linarith
  obtain ⟨f, hf⟩ := sphere_cocycle_trivial n (by linarith) (fun a : X => ball (a : E4) (4 * R))
    (fun _ => isOpen_ball) (fun a => isPreconnected_cap n a (hXn a a.2) _)
    (by
      intro z hz
      obtain ⟨x, hx, hxz⟩ := hcov z (by simpa using hz)
      refine mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
      rw [mem_ball, dist_comm]
      simp only
      linarith) h
    (by
      rintro a b c ⟨z, ⟨⟨_, ha⟩, hb⟩, hc⟩
      exact S.change_comp (close a b z ha hb) (hh a b (close a b z ha hb))
        (hh b c (close b c z hb hc)) (hh a c (close a c z ha hc)))
  refine S.no_labelling hX h hh f fun a b hab => hf a b ⟨b, ⟨?_, ?_⟩, ?_⟩
  · simpa using hXn b b.2
  · rwa [mem_ball, dist_eq_norm]
  · exact mem_ball_self (by linarith)

end CrysSys

/-- A finite set on a 3-sphere cannot be close, around each of its points, to a crystal with at
most `N` points per cell. The radius and the accuracy depend only on `N`, `δ` and `R`. -/
theorem not_all_goodCrysPatch (N : ℕ) (hN : 1 ≤ N) (δ R : ℝ) (hδ : 0 < δ) (hR : 0 < R) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∀ (n : ℝ) (X : Finset E4), 1 ≤ n → X.Nonempty →
      (∀ x ∈ X, ‖x‖ = n) → (∀ z : E4, ‖z‖ = n → ∃ x ∈ X, dist x z ≤ R) →
      ∃ a ∈ X, ¬ GoodCrysPatch N δ R r ε X a := by
  have hM : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set M : ℕ := N.factorial with hMdef
  have hmin : 0 < min R δ := lt_min hR hδ
  have he : 1000 * (M * (M * (min R δ / (1000 * (M * M))))) = min R δ := by field_simp
  refine ⟨20 * (N * (M * (M * (4 * N * R)))), min R δ / (1000 * (M * M)), by positivity,
    by positivity, ?_⟩
  intro n X hn hX hXn hcov
  by_contra hcon
  push Not at hcon
  choose Y L h0 h1 h2 h3 h4 A h5 h6 using fun a : X => hcon a a.2
  let S : CrysSys N M δ R (4 * N * R) (min R δ / (1000 * (M * M))) X :=
    { Y := Y, L := L, A := A, zero := h0, per := h1, sep := h2, cov := h3, orb := h4
      covL := fun a => lattice_cov hR (h3 a) (h4 a)
      near := h5, back := h6, hM := hMdef, hN := hN, hR := hR, hδ := hδ
      hε := by positivity
      hR₁ := by nlinarith
      hεR := he.trans_le (min_le_left _ _)
      hεδ := he.trans_le (min_le_right _ _) }
  exact S.false hn hX hXn hcov

end Jellium
