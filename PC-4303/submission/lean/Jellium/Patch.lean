import Jellium.Bundle
import Jellium.PatchAux

open MeasureTheory Set Filter Metric
open scoped Topology Real ContDiff
open Laplacian

namespace Jellium

/-- A finite set of charges all of whose patches are good, with one choice of lattice and frame
at every charge. -/
structure PatchSys (δ R ε : ℝ) (X : Finset E4) where
  L : X → Submodule ℤ E3
  A : X → (E3 →ₗᵢ[ℝ] E4)
  sep : ∀ a, ∀ v ∈ L a, v ≠ 0 → δ ≤ ‖v‖
  cov : ∀ a, ∀ p : E3, ∃ v ∈ L a, dist v p ≤ R
  near : ∀ a, ∀ v ∈ L a, ‖v‖ ≤ 40 * R → ∃ x ∈ X, ‖x - a - A a v‖ < ε
  back : ∀ a : X, ∀ x ∈ X, ‖x - a‖ ≤ 40 * R → ∃ v ∈ L a, ‖x - a - A a v‖ < ε

namespace PatchSys

variable {δ R ε : ℝ} {X : Finset E4} (S : PatchSys δ R ε X)

/-- Close lattice vectors are equal. -/
lemma eq_of_near (a : X) (u v : S.L a) (h : ‖S.A a u - S.A a v‖ < δ) : u = v := by
  by_contra hne
  have h0 : (u : E3) - v ≠ 0 := sub_ne_zero.2 fun h => hne (Subtype.ext h)
  have := S.sep a _ ((S.L a).sub_mem u.2 v.2) h0
  rw [← (S.A a).norm_map, map_sub] at this
  linarith

/-- The vector from `a` to a neighbouring charge `b`. -/
lemma exists_vec (a b : X) (hR : 0 < R) (hab : ‖(b : E4) - a‖ < 8 * R) :
    ∃ w : S.L a, ‖(b : E4) - a - S.A a w‖ < ε := by
  obtain ⟨v, hv, h⟩ := S.back a b b.2 (by linarith)
  exact ⟨⟨v, hv⟩, h⟩

lemma vec_norm (a b : X) (hab : ‖(b : E4) - a‖ < 8 * R) (w : S.L a)
    (hw : ‖(b : E4) - a - S.A a w‖ < ε) : ‖(w : E3)‖ ≤ 8 * R + ε := by
  have := norm_sub_le ((b : E4) - a) ((b : E4) - a - S.A a w)
  rw [sub_sub_cancel, (S.A a).norm_map] at this
  linarith

/-- Partner in `L b` of a short vector of `L a`. -/
lemma exists_partner (hR : 0 < R) (hε : ε ≤ R / 10) (a b : X)
    (hab : ‖(b : E4) - a‖ < 8 * R) (v : S.L a) (hv : ‖(v : E3)‖ ≤ 20 * R) :
    ∃ u : S.L b, ‖S.A b u - S.A a v‖ < 3 * ε := by
  obtain ⟨w, hw⟩ := S.exists_vec a b hR hab
  have hwn := S.vec_norm a b hab w hw
  obtain ⟨x, hx, hxe⟩ := S.near a (w + v : E3) ((S.L a).add_mem w.2 v.2)
    (by have := norm_add_le (w : E3) v; linarith)
  rw [map_add] at hxe
  have e1 : x - b = (x - a - (S.A a w + S.A a v)) - ((b : E4) - a - S.A a w) + S.A a v := by abel
  have h1 : ‖x - b‖ ≤ 40 * R := by
    rw [e1]
    have h2 := norm_add_le ((x - a - (S.A a w + S.A a v)) - ((b : E4) - a - S.A a w)) (S.A a v)
    have h3 := norm_sub_le (x - a - (S.A a w + S.A a v)) ((b : E4) - a - S.A a w)
    rw [(S.A a).norm_map] at h2
    linarith
  obtain ⟨u, hu, hue⟩ := S.back b x hx h1
  refine ⟨⟨u, hu⟩, ?_⟩
  have e2 : S.A b u - S.A a v = (x - a - (S.A a w + S.A a v)) - ((b : E4) - a - S.A a w)
      - (x - b - S.A b u) := by abel
  simp only
  rw [e2]
  have h2 := norm_sub_le ((x - a - (S.A a w + S.A a v)) - ((b : E4) - a - S.A a w))
    (x - b - S.A b u)
  have h3 := norm_sub_le (x - a - (S.A a w + S.A a v)) ((b : E4) - a - S.A a w)
  linarith

/-- `τ` is the transition map from `L a` to `L b`. -/
def IsTrans (a b : X) (τ : S.L a →+ S.L b) : Prop :=
  ∀ v : S.L a, ‖(v : E3)‖ ≤ 20 * R → ‖S.A b (τ v) - S.A a v‖ < 3 * ε

lemma exists_trans (hR : 0 < R) (hε : ε ≤ R / 10) (hεδ : ε ≤ δ / 10) (hε0 : 0 < ε) (a b : X)
    (hab : ‖(b : E4) - a‖ < 8 * R) : ∃ τ : S.L a →+ S.L b, S.IsTrans a b τ := by
  choose! f hf using S.exists_partner hR hε a b hab
  have hp : PartHom (S.L a) (20 * R) f := by
    intro v w hv hw hvw
    apply S.eq_of_near b
    have h1 := hf v hv
    have h2 := hf w hw
    have h3 := hf (v + w) hvw
    have e : S.A b (f (v + w)) - S.A b ((f v + f w : S.L b) : E3) =
        (S.A b (f (v + w)) - S.A a ((v + w : S.L a) : E3)) - (S.A b (f v) - S.A a v)
          - (S.A b (f w) - S.A a w) := by
      rw [Submodule.coe_add, Submodule.coe_add, map_add, map_add]; abel
    rw [e]
    have h4 := norm_sub_le ((S.A b (f (v + w)) - S.A a ((v + w : S.L a) : E3)) -
      (S.A b (f v) - S.A a v)) (S.A b (f w) - S.A a w)
    have h5 := norm_sub_le (S.A b (f (v + w)) - S.A a ((v + w : S.L a) : E3))
      (S.A b (f v) - S.A a v)
    linarith
  obtain ⟨F, hF⟩ := partHom_extend hR (S.cov a) (20 * R) f (by linarith) hp
  exact ⟨F, fun v hv => by rw [hF v hv]; exact hf v hv⟩

lemma trans_norm {a b : X} {τ : S.L a →+ S.L b} (h : S.IsTrans a b τ) (v : S.L a)
    (hv : ‖(v : E3)‖ ≤ 20 * R) : ‖(τ v : E3)‖ ≤ ‖(v : E3)‖ + 3 * ε := by
  have h1 := h v hv
  have h2 := norm_add_le (S.A b (τ v) - S.A a v) (S.A a v)
  rw [sub_add_cancel, (S.A b).norm_map, (S.A a).norm_map] at h2
  linarith

/-- Cocycle rule for the transition maps. -/
lemma trans_comp (hR : 0 < R) (hε : ε ≤ R / 10) (hεδ : ε ≤ δ / 10) (hε0 : 0 < ε) {a b c : X}
    {τ : S.L a →+ S.L b} {σ : S.L b →+ S.L c} {ρ : S.L a →+ S.L c} (hτ : S.IsTrans a b τ)
    (hσ : S.IsTrans b c σ) (hρ : S.IsTrans a c ρ) : σ.comp τ = ρ := by
  refine hom_ext_short hR (S.cov a) (s := 19 * R) (by linarith) _ _ ?_
  intro v hv
  apply S.eq_of_near c
  have h1 := hτ v (by linarith)
  have h2 := hσ (τ v) (by linarith [S.trans_norm hτ v (by linarith)])
  have h3 := hρ v (by linarith)
  have e : S.A c ((σ.comp τ) v) - S.A c (ρ v) = (S.A c (σ (τ v)) - S.A b (τ v)) +
      (S.A b (τ v) - S.A a v) - (S.A c (ρ v) - S.A a v) := by
    rw [AddMonoidHom.comp_apply]; abel
  rw [e]
  have h4 := norm_sub_le ((S.A c (σ (τ v)) - S.A b (τ v)) + (S.A b (τ v) - S.A a v))
    (S.A c (ρ v) - S.A a v)
  have h5 := norm_add_le (S.A c (σ (τ v)) - S.A b (τ v)) (S.A b (τ v) - S.A a v)
  linarith

lemma trans_id (hε0 : 0 < ε) (a : X) : S.IsTrans a a (AddMonoidHom.id _) := by
  intro v _
  simpa using hε0

lemma exists_trans_equiv (hR : 0 < R) (hε : ε ≤ R / 10) (hεδ : ε ≤ δ / 10) (hε0 : 0 < ε)
    (a b : X) (hab : ‖(b : E4) - a‖ < 8 * R) :
    ∃ τ : S.L a ≃+ S.L b, S.IsTrans a b τ.toAddMonoidHom := by
  obtain ⟨τ, hτ⟩ := S.exists_trans hR hε hεδ hε0 a b hab
  obtain ⟨σ, hσ⟩ := S.exists_trans hR hε hεδ hε0 b a (by rwa [norm_sub_rev])
  exact ⟨AddMonoidHom.toAddEquiv τ σ
    (S.trans_comp hR hε hεδ hε0 hτ hσ (S.trans_id hε0 a))
    (S.trans_comp hR hε hεδ hε0 hσ hτ (S.trans_id hε0 b)), hτ⟩

/-- Second consistency identity: the vectors between three charges add up. -/
lemma vec_add (hε : ε ≤ R / 10) (hεδ : ε ≤ δ / 10) (hε0 : 0 < ε) {a b c : X}
    (hab : ‖(b : E4) - a‖ < 8 * R) (hac : ‖(c : E4) - a‖ < 8 * R)
    {τ : S.L a →+ S.L b} (hτ : S.IsTrans a b τ) {wab wac : S.L a} {wbc : S.L b}
    (h1 : ‖(b : E4) - a - S.A a wab‖ < ε) (h2 : ‖(c : E4) - a - S.A a wac‖ < ε)
    (h3 : ‖(c : E4) - b - S.A b wbc‖ < ε) : τ (wac - wab) = wbc := by
  apply S.eq_of_near b
  have n1 := S.vec_norm a b hab wab h1
  have n2 := S.vec_norm a c hac wac h2
  have n3 : ‖((wac - wab : S.L a) : E3)‖ ≤ 20 * R := by
    rw [Submodule.coe_sub]
    have := norm_sub_le (wac : E3) wab
    linarith
  have h4 := hτ _ n3
  have e : S.A b (τ (wac - wab)) - S.A b wbc =
      (S.A b (τ (wac - wab)) - S.A a ((wac - wab : S.L a) : E3)) - ((c : E4) - a - S.A a wac)
        + ((b : E4) - a - S.A a wab) + ((c : E4) - b - S.A b wbc) := by
    have e0 : S.A a ((wac - wab : S.L a) : E3) = S.A a wac - S.A a wab := by
      rw [Submodule.coe_sub, map_sub]
    rw [e0]; abel
  rw [e]
  have k1 := norm_add_le ((S.A b (τ (wac - wab)) - S.A a ((wac - wab : S.L a) : E3)) -
    ((c : E4) - a - S.A a wac) + ((b : E4) - a - S.A a wab)) ((c : E4) - b - S.A b wbc)
  have k2 := norm_add_le ((S.A b (τ (wac - wab)) - S.A a ((wac - wab : S.L a) : E3)) -
    ((c : E4) - a - S.A a wac)) ((b : E4) - a - S.A a wab)
  have k3 := norm_sub_le (S.A b (τ (wac - wab)) - S.A a ((wac - wab : S.L a) : E3))
    ((c : E4) - a - S.A a wac)
  linarith

end PatchSys

/-- The affine group of `ℤ³`. -/
abbrev AffZ := (Fin 3 → ℤ) ≃ᵃ[ℤ] (Fin 3 → ℤ)

namespace PatchSys

variable {δ R ε : ℝ} {X : Finset E4} (S : PatchSys δ R ε X)

/-- `g` is the change of coordinates from `a` to `b`. -/
def IsChange (e : ∀ a, S.L a ≃ₗ[ℤ] (Fin 3 → ℤ)) (a b : X) (g : AffZ) : Prop :=
  ∃ τ : S.L a →+ S.L b, S.IsTrans a b τ ∧ ∃ w : S.L a, ‖(b : E4) - a - S.A a w‖ < ε ∧
    ∀ v, g (e a v) = e b (τ (v - w))

lemma exists_change (hR : 0 < R) (hε : ε ≤ R / 10) (hεδ : ε ≤ δ / 10) (hε0 : 0 < ε)
    (e : ∀ a, S.L a ≃ₗ[ℤ] (Fin 3 → ℤ)) (a b : X) (hab : ‖(b : E4) - a‖ < 8 * R) :
    ∃ g : AffZ, S.IsChange e a b g := by
  obtain ⟨τ, hτ⟩ := S.exists_trans_equiv hR hε hεδ hε0 a b hab
  obtain ⟨w, hw⟩ := S.exists_vec a b hR hab
  let l : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) :=
    ((e a).symm.trans τ.toIntLinearEquiv).trans (e b)
  have hl : ∀ v, l (e a v) = e b (τ v) := fun v => by simp [l]
  refine ⟨(AffineEquiv.constVAdd ℤ (Fin 3 → ℤ) (-(e a w))).trans l.toAffineEquiv,
    τ.toAddMonoidHom, hτ, w, hw, fun v => ?_⟩
  have h1 : -(e a w) +ᵥ e a v = e a (v - w) := by
    rw [vadd_eq_add, map_sub]; abel
  rw [AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, h1]
  exact hl _

lemma change_comp (hR : 0 < R) (hε : ε ≤ R / 10) (hεδ : ε ≤ δ / 10) (hε0 : 0 < ε)
    (e : ∀ a, S.L a ≃ₗ[ℤ] (Fin 3 → ℤ)) {a b c : X} (hab : ‖(b : E4) - a‖ < 8 * R)
    (hac : ‖(c : E4) - a‖ < 8 * R) {g₁ g₂ g₃ : AffZ} (h1 : S.IsChange e a b g₁)
    (h2 : S.IsChange e b c g₂) (h3 : S.IsChange e a c g₃) : g₂ * g₁ = g₃ := by
  obtain ⟨τ, hτ, w1, hw1, k1⟩ := h1
  obtain ⟨σ, hσ, w2, hw2, k2⟩ := h2
  obtain ⟨ρ, hρ, w3, hw3, k3⟩ := h3
  ext1 x
  obtain ⟨v, rfl⟩ := (e a).surjective x
  rw [AffineEquiv.mul_def, AffineEquiv.trans_apply, k1, k2, k3,
    ← S.vec_add hε hεδ hε0 hab hac hτ hw1 hw3 hw2, ← map_sub,
    ← S.trans_comp hR hε hεδ hε0 hτ hσ hρ, AddMonoidHom.comp_apply]
  congr 3
  abel

/-- If all changes of coordinates are trivialized, a maximal label gives a contradiction. -/
lemma no_labelling (hR : 0 < R) (hε : ε ≤ R / 10) (hεδ : ε ≤ δ / 10) (hε0 : 0 < ε)
    (hX : X.Nonempty) (e : ∀ a, S.L a ≃ₗ[ℤ] (Fin 3 → ℤ)) (h : X → X → AffZ)
    (hh : ∀ a b : X, ‖(b : E4) - a‖ < 8 * R → S.IsChange e a b (h a b)) (f : X → AffZ)
    (hf : ∀ a b : X, ‖(b : E4) - a‖ < 4 * R → h a b = (f b)⁻¹ * f a) : False := by
  have : Nonempty X := hX.to_subtype
  obtain ⟨a, ha⟩ := Finite.exists_max fun a : X => (f a 0) 0
  -- the linear part of the labelling at `a`, first coordinate
  let lin : S.L a →+ ℤ :=
    (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 0).comp
      ((f a).linear.toLinearMap.toAddMonoidHom.comp (e a).toLinearMap.toAddMonoidHom)
  have hlin : ∀ v, lin v = (f a).linear (e a v) 0 := fun v => rfl
  have hval : ∀ v, (f a (e a v)) 0 = lin v + (f a 0) 0 := by
    intro v
    have := (f a).map_vadd 0 (e a v)
    rw [vadd_eq_add, vadd_eq_add, add_zero] at this
    rw [this, hlin]; rfl
  have hle : ∀ v : S.L a, ‖(v : E3)‖ ≤ 3 * R → lin v ≤ 0 := by
    intro v hv
    obtain ⟨x, hx, hxe⟩ := S.near a v v.2 (by linarith)
    have hd : ‖x - a‖ < 4 * R := by
      have := norm_add_le (x - a - S.A a v) (S.A a v)
      rw [sub_add_cancel, (S.A a).norm_map] at this
      linarith
    obtain ⟨τ, hτ, w, hw, k⟩ := hh a ⟨x, hx⟩ (by simp only; linarith)
    have hwv : w = v := by
      apply S.eq_of_near a
      have e1 : S.A a w - S.A a v = (x - a - S.A a v) - (x - a - S.A a w) := by abel
      rw [e1]
      have := norm_sub_le (x - a - S.A a v) (x - a - S.A a w)
      simp only at hw
      linarith
    have k' := k v
    rw [hwv, sub_self, map_zero, map_zero, hf a ⟨x, hx⟩ hd, AffineEquiv.mul_def,
      AffineEquiv.trans_apply] at k'
    have k'' : f a (e a v) = f ⟨x, hx⟩ 0 := by
      rw [← k']
      exact ((f ⟨x, hx⟩).apply_symm_apply _).symm
    have := ha ⟨x, hx⟩
    rw [← k'', hval] at this
    linarith
  have hzero : lin = 0 := by
    refine hom_ext_short hR (S.cov a) (s := 3 * R) le_rfl _ _ ?_
    intro v hv
    have h1 := hle v hv
    have h2 := hle (-v) (by rw [Submodule.coe_neg, norm_neg]; exact hv)
    rw [map_neg] at h2
    rw [AddMonoidHom.zero_apply]
    linarith
  obtain ⟨u, hu⟩ := (f a).linear.surjective (Pi.single 0 1)
  obtain ⟨v, hv⟩ := (e a).surjective u
  have := hlin v
  rw [hv, hu, hzero] at this
  simp at this

include S in
/-- A system of good patches does not exist. -/
theorem false (hR : 0 < R) (hδ : 0 < δ) (hε : ε ≤ R / 10) (hεδ : ε ≤ δ / 10) (hε0 : 0 < ε)
    {n : ℝ} (hn : 1 ≤ n) (hX : X.Nonempty) (hXn : ∀ x ∈ X, ‖x‖ = n)
    (hcov : ∀ z : E4, ‖z‖ = n → ∃ x ∈ X, dist x z ≤ R) : False := by
  have e : ∀ a, S.L a ≃ₗ[ℤ] (Fin 3 → ℤ) := fun a =>
    (lattice_coord hδ (S.sep a) (S.cov a)).some
  have hex : ∀ a b : X, ∃ g : AffZ, ‖(b : E4) - a‖ < 8 * R → S.IsChange e a b g := by
    intro a b
    by_cases hab : ‖(b : E4) - a‖ < 8 * R
    · obtain ⟨g, hg⟩ := S.exists_change hR hε hεδ hε0 e a b hab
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
      exact S.change_comp hR hε hεδ hε0 e (close a b z ha hb) (close a c z ha hc)
        (hh a b (close a b z ha hb)) (hh b c (close b c z hb hc)) (hh a c (close a c z ha hc)))
  refine S.no_labelling hR hε hεδ hε0 hX e h hh f fun a b hab => hf a b ⟨b, ⟨?_, ?_⟩, ?_⟩
  · simpa using hXn b b.2
  · rwa [mem_ball, dist_eq_norm]
  · exact mem_ball_self (by linarith)

end PatchSys

/-- A finite set on a 3-sphere cannot be close to a lattice around each of its points. -/
theorem not_all_goodPatch (δ R : ℝ) (hδ : 0 < δ) (hR : 0 < R) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ∀ (n : ℝ) (X : Finset E4), 1 ≤ n → X.Nonempty →
      (∀ x ∈ X, ‖x‖ = n) → (∀ z : E4, ‖z‖ = n → ∃ x ∈ X, dist x z ≤ R) →
      ∃ a ∈ X, ¬ GoodPatch δ R r ε X a := by
  refine ⟨40 * R, min (R / 10) (δ / 10), by positivity, by positivity, ?_⟩
  intro n X hn hX hXn hcov
  by_contra hcon
  push Not at hcon
  choose L h1 h2 A h3 h4 using fun a : X => hcon a a.2
  let S : PatchSys δ R (min (R / 10) (δ / 10)) X := ⟨L, A, h1, h2, h3, h4⟩
  exact S.false hR hδ (min_le_left _ _) (min_le_right _ _) (by positivity) hn hX hXn hcov

end Jellium
