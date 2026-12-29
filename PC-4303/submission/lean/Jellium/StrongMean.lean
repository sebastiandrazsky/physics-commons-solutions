import Jellium.PatchAux

/-!
# Periodic sets, transitions between them, and the averaged affine change of coordinates

Purely algebraic part of the extension to crystals with a basis: a transition between two periodic
sets induces an affine map of `ℝ³` (linear part from the lattices, translation part averaged over
the classes modulo the lattice), and these affine maps compose exactly.
-/

open Set

namespace Jellium

lemma coe_nsmul_lattice {L : Submodule ℤ E3} (k : ℕ) (v : L) :
    ((k • v : L) : E3) = (k : ℝ) • (v : E3) := by
  rw [Nat.cast_smul_eq_nsmul]
  exact map_nsmul L.subtype k v

/-- A periodic set `Y` with a lattice `L` of periods and finitely many classes. -/
structure Crys where
  Y : Set E3
  L : Submodule ℤ E3
  disc : DiscreteTopology L
  span : Submodule.span ℝ (L : Set E3) = ⊤
  ne : Y.Nonempty
  per : ∀ v ∈ L, ∀ y ∈ Y, y + v ∈ Y
  fin : ∀ k : ℕ, 0 < k → ∃ S : Set E3, S.Finite ∧
    ∀ y ∈ Y, ∃ s ∈ S, s ∈ Y ∧ ∃ v ∈ L, y = s + k • v

namespace Crys

/-- Translation of a point of `Y` by a period. -/
def shift (C : Crys) (y : C.Y) (v : C.L) : C.Y := ⟨y + v, C.per v v.2 y y.2⟩

@[simp] lemma shift_coe (C : Crys) (y : C.Y) (v : C.L) : (C.shift y v : E3) = y + v := rfl

/-- Two points are equivalent if they differ by `k` times a period. -/
def rel (C : Crys) (k : ℕ) : Setoid C.Y where
  r y z := ∃ v : C.L, z = C.shift y (k • v)
  iseqv :=
    { refl := fun y => ⟨0, by ext1; simp⟩
      symm := by
        rintro y z ⟨v, rfl⟩
        exact ⟨-v, by ext1; simp⟩
      trans := by
        rintro x y z ⟨v, rfl⟩ ⟨w, rfl⟩
        exact ⟨v + w, by ext1; simp [add_assoc]⟩ }

/-- Classes of `Y` modulo `k L`. -/
abbrev Cls (C : Crys) (k : ℕ) := Quotient (C.rel k)

lemma finite_cls (C : Crys) {k : ℕ} (hk : 0 < k) : Finite (C.Cls k) := by
  obtain ⟨S, hS, h⟩ := C.fin k hk
  have : Finite {y : C.Y // (y : E3) ∈ S} := by
    have := hS.to_subtype
    exact Finite.of_injective (fun y => (⟨y.1, y.2⟩ : S)) fun a b hab => by
      ext1; ext1; simpa using congrArg Subtype.val hab
  refine Finite.of_surjective
    (fun y : {y : C.Y // (y : E3) ∈ S} => (Quotient.mk (C.rel k) y.1 : C.Cls k)) ?_
  intro q
  induction q using Quotient.inductionOn with
  | h y =>
    obtain ⟨s, hs, hsY, v, hv, e⟩ := h y y.2
    refine ⟨⟨⟨s, hsY⟩, hs⟩, Quotient.sound ⟨⟨v, hv⟩, ?_⟩⟩
    ext1
    simpa using e

open Classical in
/-- Mean of a function over the classes modulo `k L`. -/
noncomputable def mean (C : Crys) (k : ℕ) (ψ : C.Y → E3) : E3 :=
  if h : 0 < k then
    have := C.finite_cls h
    have := Fintype.ofFinite (C.Cls k)
    ((Fintype.card (C.Cls k) : ℝ))⁻¹ • ∑ q : C.Cls k, ψ q.out
  else 0

/-- Periodicity under `k L`. -/
def Per (C : Crys) (k : ℕ) (ψ : C.Y → E3) : Prop := ∀ y v, ψ (C.shift y (k • v)) = ψ y

lemma Per.out {C : Crys} {k : ℕ} {ψ : C.Y → E3} (h : C.Per k ψ) (y : C.Y) :
    ψ (Quotient.mk (C.rel k) y).out = ψ y := by
  obtain ⟨v, hv⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (C.rel k) y))
  conv_rhs => rw [hv]
  exact (h _ _).symm

lemma mean_add (C : Crys) (k : ℕ) (ψ χ : C.Y → E3) :
    C.mean k (fun y => ψ y + χ y) = C.mean k ψ + C.mean k χ := by
  unfold mean
  split_ifs with h
  · simp only [Finset.sum_add_distrib, smul_add]
  · simp

lemma mean_map (C : Crys) (k : ℕ) (ψ : C.Y → E3) (f : E3 →ₗ[ℝ] E3) :
    C.mean k (fun y => f (ψ y)) = f (C.mean k ψ) := by
  unfold mean
  split_ifs with h
  · simp only [map_smul, map_sum]
  · simp

/-- If all values are close to `c`, so is the mean. -/
lemma norm_mean_sub_le (C : Crys) {k : ℕ} (hk : 0 < k) (ψ : C.Y → E3) (c : E3) (κ : ℝ)
    (h : ∀ y, ‖ψ y - c‖ ≤ κ) : ‖C.mean k ψ - c‖ ≤ κ := by
  classical
  have := C.finite_cls hk
  let i : Fintype (C.Cls k) := Fintype.ofFinite _
  have : Nonempty (C.Cls k) := ⟨Quotient.mk _ ⟨_, C.ne.some_mem⟩⟩
  have hc : (0 : ℝ) < Fintype.card (C.Cls k) := by exact_mod_cast Fintype.card_pos
  have e : ((Fintype.card (C.Cls k) : ℝ))⁻¹ • ∑ q : C.Cls k, ψ q.out - c =
      ((Fintype.card (C.Cls k) : ℝ))⁻¹ • ∑ q : C.Cls k, (ψ q.out - c) := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have h1 : ‖∑ q : C.Cls k, (ψ q.out - c)‖ ≤ Fintype.card (C.Cls k) * κ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun q _ => h q.out).trans ?_
    simp
  have h2 : ‖((Fintype.card (C.Cls k) : ℝ))⁻¹ • ∑ q : C.Cls k, (ψ q.out - c)‖ ≤ κ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
    exact h1
  rw [← e] at h2
  unfold mean
  rw [dite_eq_left hk]
  exact h2

end Crys

/-- Averages over a map with fibres of constant size. -/
lemma avg_comp {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q] [Nonempty P] (π : P → Q)
    (K : ℕ) (hK : ∀ q, (Finset.univ.filter fun p => π p = q).card = K) (f : Q → E3) :
    ((Fintype.card P : ℝ))⁻¹ • ∑ p, f (π p) = ((Fintype.card Q : ℝ))⁻¹ • ∑ q, f q := by
  have h1 : ∑ p, f (π p) = (K : ℝ) • ∑ q, f q := by
    rw [← Finset.sum_fiberwise Finset.univ π fun p => f (π p), Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f q) (by
      intro p hp
      rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const, hK, Nat.cast_smul_eq_nsmul]
  have h2 : Fintype.card P = Fintype.card Q * K := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)
      (fun _ _ => by simp), Finset.sum_congr rfl fun q _ => hK q]
    simp
  have h3 : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h2] at h3
  push_cast at h3
  rw [h1, h2, smul_smul]
  push_cast
  congr 1
  have := left_ne_zero_of_mul h3
  have := right_ne_zero_of_mul h3
  field_simp

/-- A transition between periodic sets: `B` moves points, `T` moves `M` times the periods. -/
structure CrysHom (M : ℕ) (C D : Crys) where
  T : C.L →+ D.L
  B : C.Y → D.Y
  eqv : ∀ y v, B (C.shift y (M • v)) = D.shift (B y) (T v)

namespace CrysHom

variable {M : ℕ} {C D E : Crys}

lemma eqv_mul (h : CrysHom M C D) (y : C.Y) (v : C.L) (k : ℕ) :
    h.B (C.shift y ((M * k) • v)) = D.shift (h.B y) (k • h.T v) := by
  rw [mul_smul, h.eqv, map_nsmul]

/-- Means do not depend on the lattice: pulling back along a bijective transition. -/
theorem mean_comp (hM : 0 < M) (h : CrysHom M C D) (hb : Function.Bijective h.B)
    (ψ : D.Y → E3) (hψ : D.Per M ψ) :
    C.mean (M * M) (fun y => ψ (h.B y)) = D.mean M ψ := by
  classical
  have hMM : 0 < M * M := Nat.mul_pos hM hM
  unfold Crys.mean
  rw [dite_eq_left hMM, dite_eq_left hM]
  have := C.finite_cls hMM
  have := D.finite_cls hM
  let i1 : Fintype (C.Cls (M * M)) := Fintype.ofFinite _
  let i2 : Fintype (D.Cls M) := Fintype.ofFinite _
  have : Nonempty (C.Cls (M * M)) := ⟨Quotient.mk _ ⟨_, C.ne.some_mem⟩⟩
  let π : C.Cls (M * M) → D.Cls M := Quotient.map' (s₁ := C.rel (M * M)) (s₂ := D.rel M) h.B (by
    rintro y z ⟨v, rfl⟩
    exact ⟨h.T v, h.eqv_mul y v M⟩)
  have hπ : ∀ y : C.Y, π (Quotient.mk _ y) = Quotient.mk _ (h.B y) := fun y => rfl
  have hfib : ∀ q : D.Cls M, (Finset.univ.filter fun p => π p = q).card =
      Nat.card (D.L ⧸ h.T.range) := by
    intro q
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    let g := Function.surjInv hb.2
    have hg : ∀ w, h.B (g w) = w := Function.surjInv_eq hb.2
    let F : D.L ⧸ h.T.range → {p // π p = Quotient.mk (D.rel M) z} :=
      Quotient.lift (s := QuotientAddGroup.leftRel h.T.range)
        (fun u => ⟨Quotient.mk _ (g (D.shift z (M • u))), by
          rw [hπ, hg]
          exact Quotient.sound (Setoid.symm' _ ⟨u, rfl⟩)⟩) (by
        intro u u' huu
        rw [← Quotient.eq_iff_equiv, Quotient.eq, QuotientAddGroup.leftRel_apply] at huu
        obtain ⟨v, hv⟩ := huu
        ext1
        refine Quotient.sound ⟨v, hb.1 ?_⟩
        rw [h.eqv_mul, hg, hg, hv]
        ext1
        simp only [Crys.shift_coe, coe_nsmul_lattice, Submodule.coe_add, Submodule.coe_neg]
        module)
    have hF : Function.Bijective F := by
      constructor
      · intro a b hab
        obtain ⟨u, rfl⟩ := Quotient.exists_rep a
        obtain ⟨u', rfl⟩ := Quotient.exists_rep b
        obtain ⟨v, hv⟩ := Quotient.exact (congrArg Subtype.val hab)
        have h1 := congrArg h.B hv
        rw [h.eqv_mul, hg, hg] at h1
        have h2 := congrArg Subtype.val h1
        simp only [Crys.shift_coe, coe_nsmul_lattice] at h2
        refine Quotient.sound ?_
        rw [← Quotient.eq_iff_equiv, Quotient.eq, QuotientAddGroup.leftRel_apply]
        refine ⟨v, ?_⟩
        ext1
        rw [Submodule.coe_add, Submodule.coe_neg]
        have h3 : (M : ℝ) • (u' : E3) = (M : ℝ) • ((u : E3) + (h.T v : E3)) := by
          rw [smul_add]
          rw [add_assoc] at h2
          exact add_left_cancel h2
        have h4 := smul_right_injective E3 (by exact_mod_cast hM.ne' : (M : ℝ) ≠ 0) h3
        rw [h4]; abel
      · rintro ⟨p, hp⟩
        obtain ⟨y, rfl⟩ := Quotient.exists_rep p
        obtain ⟨u, hu⟩ := Quotient.exact hp.symm
        refine ⟨Quotient.mk _ u, ?_⟩
        ext1
        change Quotient.mk _ (g (D.shift z (M • u))) = _
        rw [← hu]
        congr 1
        exact hb.1 (hg _)
    rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have key := avg_comp π _ hfib fun q => ψ q.out
  have e : ∀ p : C.Cls (M * M), ψ (π p).out = ψ (h.B p.out) := by
    intro p
    conv_lhs => rw [← Quotient.out_eq p]
    exact hψ.out _
  simp only [e] at key
  convert key using 2

/-- The identity as a transition. -/
def refl (M : ℕ) (C : Crys) : CrysHom M C C where
  T := M • AddMonoidHom.id _
  B := id
  eqv := fun _ _ => rfl

lemma mean_sq (hM : 0 < M) (ψ : C.Y → E3) (hψ : C.Per M ψ) :
    C.mean (M * M) ψ = C.mean M ψ :=
  mean_comp hM (refl M C) Function.bijective_id ψ hψ

/-- A homomorphism of lattices extends to a linear map. -/
lemma exists_linear (C : Crys) (T : C.L →+ E3) : ∃ F : E3 →ₗ[ℝ] E3, ∀ v : C.L, F v = T v := by
  have := C.disc
  have : IsZLattice ℝ C.L := ⟨C.span⟩
  have := ZLattice.module_free ℝ C.L
  have := ZLattice.module_finite ℝ C.L
  let b := Module.Free.chooseBasis ℤ C.L
  let F : E3 →ₗ[ℝ] E3 := (b.ofZLatticeBasis ℝ C.L).constr ℝ fun i => T (b i)
  refine ⟨F, fun v => ?_⟩
  have h : (F.toAddMonoidHom.comp C.L.subtype.toAddMonoidHom).toIntLinearMap =
      T.toIntLinearMap := by
    refine b.ext fun i => ?_
    change F (b i) = T (b i)
    rw [← b.ofZLatticeBasis_apply ℝ C.L i]
    exact (b.ofZLatticeBasis ℝ C.L).constr_basis ℝ _ i
  exact LinearMap.congr_fun h v

/-- Linear maps that agree on the lattice agree. -/
lemma linear_ext (C : Crys) (F G : E3 →ₗ[ℝ] E3) (h : ∀ v : C.L, F v = G v) : F = G :=
  LinearMap.ext_on C.span fun v hv => h ⟨v, hv⟩

/-- Linear part of the change of coordinates. -/
noncomputable def lin (h : CrysHom M C D) : E3 →ₗ[ℝ] E3 :=
  ((M : ℝ))⁻¹ • (exists_linear C (D.L.subtype.toAddMonoidHom.comp h.T)).choose

lemma lin_apply (h : CrysHom M C D) (v : C.L) : h.lin v = ((M : ℝ))⁻¹ • (h.T v : E3) := by
  rw [lin, LinearMap.smul_apply,
    (exists_linear C (D.L.subtype.toAddMonoidHom.comp h.T)).choose_spec v]
  rfl

lemma lin_smul (hM : 0 < M) (h : CrysHom M C D) (v : C.L) :
    h.lin ((M : ℝ) • (v : E3)) = h.T v := by
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [map_smul, lin_apply, smul_smul, mul_inv_cancel₀ this, one_smul]

/-- Displacement of the points against the linear part. -/
noncomputable def dis (h : CrysHom M C D) (y : C.Y) : E3 := (h.B y : E3) - h.lin y

lemma dis_per (hM : 0 < M) (h : CrysHom M C D) : C.Per M h.dis := by
  intro y v
  rw [dis, dis, h.eqv, Crys.shift_coe, Crys.shift_coe, map_add, coe_nsmul_lattice,
    lin_smul hM]
  abel

/-- Averaged translation part. -/
noncomputable def tr (h : CrysHom M C D) : E3 := C.mean M h.dis

/-- The averaged affine change of coordinates. -/
noncomputable def aff (h : CrysHom M C D) : E3 →ᵃ[ℝ] E3 :=
  h.lin.toAffineMap + AffineMap.const ℝ E3 h.tr

lemma aff_apply (h : CrysHom M C D) (p : E3) : h.aff p = h.lin p + h.tr := rfl

/-- The averaged changes of coordinates compose exactly. -/
theorem aff_comp (hM : 0 < M) (h₁ : CrysHom M C D) (h₂ : CrysHom M D E) (h₃ : CrysHom M C E)
    (hb : Function.Bijective h₁.B) (hB : ∀ y, h₂.B (h₁.B y) = h₃.B y) :
    h₂.aff.comp h₁.aff = h₃.aff := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hT : ∀ v : C.L, (h₂.T (h₁.T v) : E3) = (M : ℝ) • (h₃.T v : E3) := by
    intro v
    let y : C.Y := ⟨_, C.ne.some_mem⟩
    have e1 := hB (C.shift y ((M * M) • v))
    rw [h₁.eqv_mul, h₂.eqv, h₃.eqv_mul, hB y] at e1
    have e2 := add_left_cancel (congrArg Subtype.val e1)
    rw [e2, coe_nsmul_lattice]
  have hl : h₂.lin ∘ₗ h₁.lin = h₃.lin := by
    refine linear_ext C _ _ fun v => ?_
    rw [LinearMap.comp_apply, lin_apply, map_smul, lin_apply, lin_apply, hT, smul_smul,
      smul_smul, mul_assoc, inv_mul_cancel₀ hM', mul_one]
  have hl' : ∀ p, h₂.lin (h₁.lin p) = h₃.lin p := fun p => LinearMap.congr_fun hl p
  have ht : h₃.tr = h₂.tr + h₂.lin h₁.tr := by
    have e : h₃.dis = fun y => h₂.dis (h₁.B y) + h₂.lin (h₁.dis y) := by
      funext y
      rw [dis, dis, dis, map_sub, hl', hB]
      abel
    rw [tr, ← mean_sq hM _ (h₃.dis_per hM), e, Crys.mean_add,
      mean_comp hM h₁ hb _ (h₂.dis_per hM), Crys.mean_map, mean_sq hM _ (h₁.dis_per hM)]
    rfl
  ext1 p
  rw [AffineMap.comp_apply, aff_apply, aff_apply, aff_apply, map_add, hl', ht]
  abel

/-- A transition that does not move points gives the identity. -/
theorem aff_id (hM : 0 < M) (h : CrysHom M C C) (hB : ∀ y, h.B y = y) :
    h.aff = AffineMap.id ℝ E3 := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hT : ∀ v : C.L, (h.T v : E3) = (M : ℝ) • (v : E3) := by
    intro v
    let y : C.Y := ⟨_, C.ne.some_mem⟩
    have e1 := h.eqv y v
    rw [hB, hB] at e1
    have e2 := add_left_cancel (congrArg Subtype.val e1)
    rw [← e2, coe_nsmul_lattice]
  have hl : h.lin = LinearMap.id := by
    refine linear_ext C _ _ fun v => ?_
    rw [lin_apply, hT, smul_smul, inv_mul_cancel₀ hM', one_smul, LinearMap.id_apply]
  have ht : h.tr = 0 := by
    have e : ∀ y, ‖h.dis y - 0‖ ≤ 0 := by
      intro y
      rw [dis, hB, hl]
      simp
    have := C.norm_mean_sub_le hM h.dis 0 0 e
    rwa [sub_zero, norm_le_zero_iff] at this
  ext1 p
  rw [aff_apply, hl, ht]
  simp

end CrysHom

end Jellium
