import Mathlib
/-! The ring of smooth functions of two real variables on an open set, with its two commuting partial derivatives. -/
namespace Ring5
open scoped ContDiff Topology

variable {Ω : Set (ℝ × ℝ)}
/-- Smooth functions on `Ω`. -/
def Sm (Ω : Set (ℝ × ℝ)) : Subalgebra ℝ (Ω → ℝ) where
  carrier := {f | ∃ F : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ F Ω ∧ ∀ p : Ω, f p = F p}
  mul_mem' := by
    rintro f g ⟨F, hF, h1⟩ ⟨G, hG, h2⟩
    exact ⟨fun p => F p * G p, hF.mul hG, fun p => by simp [h1, h2]⟩
  add_mem' := by
    rintro f g ⟨F, hF, h1⟩ ⟨G, hG, h2⟩
    exact ⟨fun p => F p + G p, hF.add hG, fun p => by simp [h1, h2]⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiffOn_const, fun p => rfl⟩

namespace Sm
instance : CoeFun (Sm Ω) (fun _ => Ω → ℝ) := ⟨fun f => f.1⟩
@[ext] theorem ext {f g : Sm Ω} (h : ∀ p, f p = g p) : f = g := Subtype.ext (funext h)
@[simp] theorem add_ap (f g : Sm Ω) (p) : (f + g) p = f p + g p := rfl
@[simp] theorem mul_ap (f g : Sm Ω) (p) : (f * g) p = f p * g p := rfl
@[simp] theorem sub_ap (f g : Sm Ω) (p) : (f - g) p = f p - g p := rfl
@[simp] theorem neg_ap (f : Sm Ω) (p) : (-f) p = -f p := rfl
@[simp] theorem zero_ap (p) : (0 : Sm Ω) p = 0 := rfl
@[simp] theorem one_ap (p) : (1 : Sm Ω) p = 1 := rfl
@[simp] theorem pow_ap (f : Sm Ω) (n : ℕ) (p) : (f ^ n) p = f p ^ n := rfl
/-- Evaluation at a point. -/
def at' (p : Ω) : Sm Ω →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ : Ω => ℝ) p).comp (Sm Ω).val
theorem at'_ap (p : Ω) (f : Sm Ω) : at' p f = f p := rfl
@[simp] theorem alg_ap (r : ℝ) (p) : (algebraMap ℝ (Sm Ω) r) p = r := rfl
@[simp] theorem ofNat_ap (n : ℕ) [n.AtLeastTwo] (p) : (OfNat.ofNat n : Sm Ω) p = OfNat.ofNat n := by
  rw [← at'_ap]; exact map_ofNat _ n
@[simp] theorem intCast_ap (n : ℤ) (p) : (n : Sm Ω) p = n := by
  rw [← at'_ap]; exact map_intCast _ n
theorem sum_ap {ι : Type*} (S : Finset ι) (f : ι → Sm Ω) (p) : (∑ i ∈ S, f i : Sm Ω) p = ∑ i ∈ S, f i p := by
  simp only [← at'_ap, map_sum]

open Classical in
/-- Extension by zero. -/
noncomputable def ex (f : Sm Ω) : ℝ × ℝ → ℝ := fun p => if h : p ∈ Ω then f ⟨p, h⟩ else 0
theorem ex_ap (f : Sm Ω) {p} (h : p ∈ Ω) : ex f p = f ⟨p, h⟩ := by simp [ex, h]
theorem ex_smooth (f : Sm Ω) : ContDiffOn ℝ ∞ (ex f) Ω := by
  obtain ⟨F, hF, h⟩ := f.2
  exact hF.congr fun p hp => by rw [ex_ap f hp]; exact h ⟨p, hp⟩
theorem ex_diffAt (hΩ : IsOpen Ω) (f : Sm Ω) {p} (h : p ∈ Ω) : DifferentiableAt ℝ (ex f) p :=
  ((ex_smooth f).contDiffAt (hΩ.mem_nhds h)).differentiableAt (by simp)

/-- Directional derivative. -/
noncomputable def der (hΩ : IsOpen Ω) (e : ℝ × ℝ) : Derivation ℝ (Sm Ω) (Sm Ω) := by
  refine Derivation.mk' (R := ℝ) (A := Sm Ω) (M := Sm Ω)
    { toFun := fun f => ⟨fun p => fderiv ℝ (ex f) p e, fun p => fderiv ℝ (ex f) p e,
        ((ex_smooth f).fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const, fun _ => rfl⟩
      map_add' := ?_
      map_smul' := ?_ } ?_
  · intro f g; ext p
    have h : ex (f + g) =ᶠ[𝓝 p.1] fun x => ex f x + ex g x := by
      filter_upwards [hΩ.mem_nhds p.2] with x hx
      rw [ex_ap _ hx, ex_ap _ hx, ex_ap _ hx]; rfl
    show fderiv ℝ (ex (f + g)) p e = fderiv ℝ (ex f) p e + fderiv ℝ (ex g) p e
    rw [h.fderiv_eq, fderiv_fun_add (ex_diffAt hΩ f p.2) (ex_diffAt hΩ g p.2)]; rfl
  · intro r f; ext p
    have h : ex (r • f) =ᶠ[𝓝 p.1] fun x => r • ex f x := by
      filter_upwards [hΩ.mem_nhds p.2] with x hx
      rw [ex_ap _ hx, ex_ap _ hx]; rfl
    show fderiv ℝ (ex (r • f)) p e = r • fderiv ℝ (ex f) p e
    rw [h.fderiv_eq, fderiv_fun_const_smul (ex_diffAt hΩ f p.2)]; rfl
  · intro f g; ext p
    have h : ex (f * g) =ᶠ[𝓝 p.1] fun x => ex f x * ex g x := by
      filter_upwards [hΩ.mem_nhds p.2] with x hx
      rw [ex_ap _ hx, ex_ap _ hx, ex_ap _ hx]; rfl
    show fderiv ℝ (ex (f * g)) p e = f p * fderiv ℝ (ex g) p e + g p * fderiv ℝ (ex f) p e
    rw [h.fderiv_eq, fderiv_fun_mul (ex_diffAt hΩ f p.2) (ex_diffAt hΩ g p.2), ex_ap f p.2, ex_ap g p.2]; rfl
theorem der_ap (hΩ : IsOpen Ω) (e : ℝ × ℝ) (f : Sm Ω) (p : Ω) : der hΩ e f p = fderiv ℝ (ex f) p e := rfl

theorem der_comm (hΩ : IsOpen Ω) (e e' : ℝ × ℝ) (f : Sm Ω) : der hΩ e (der hΩ e' f) = der hΩ e' (der hΩ e f) := by
  ext p
  have key : ∀ a b : ℝ × ℝ, der hΩ a (der hΩ b f) p = fderiv ℝ (fderiv ℝ (ex f)) p a b := by
    intro a b
    have h : ex (der hΩ b f) =ᶠ[𝓝 p.1] fun x => fderiv ℝ (ex f) x b := by
      filter_upwards [hΩ.mem_nhds p.2] with x hx
      rw [ex_ap _ hx]; rfl
    have hd : DifferentiableAt ℝ (fderiv ℝ (ex f)) p.1 :=
      (((ex_smooth f).fderiv_of_isOpen hΩ (m := ∞) (by simp)).contDiffAt (hΩ.mem_nhds p.2)).differentiableAt (by simp)
    rw [der_ap, h.fderiv_eq, fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  rw [key, key]
  have := ((ex_smooth f).contDiffAt (hΩ.mem_nhds p.2)).isSymmSndFDerivAt (by simp)
  exact this.eq e e'

/-- Coordinates. -/
noncomputable def cu : Sm Ω := ⟨fun p => p.1.1, fun p => p.1, contDiff_fst.contDiffOn, fun _ => rfl⟩
noncomputable def cv : Sm Ω := ⟨fun p => p.1.2, fun p => p.2, contDiff_snd.contDiffOn, fun _ => rfl⟩
@[simp] theorem cu_ap (p : Ω) : (cu : Sm Ω) p = p.1.1 := rfl
@[simp] theorem cv_ap (p : Ω) : (cv : Sm Ω) p = p.1.2 := rfl
theorem der_cu (hΩ : IsOpen Ω) (e : ℝ × ℝ) : der hΩ e cu = algebraMap ℝ _ e.1 := by
  ext p
  have h : ex (cu : Sm Ω) =ᶠ[𝓝 p.1] Prod.fst := by
    filter_upwards [hΩ.mem_nhds p.2] with x hx
    rw [ex_ap _ hx]; rfl
  rw [der_ap, h.fderiv_eq, fderiv_fst]; rfl
theorem der_cv (hΩ : IsOpen Ω) (e : ℝ × ℝ) : der hΩ e cv = algebraMap ℝ _ e.2 := by
  ext p
  have h : ex (cv : Sm Ω) =ᶠ[𝓝 p.1] Prod.snd := by
    filter_upwards [hΩ.mem_nhds p.2] with x hx
    rw [ex_ap _ hx]; rfl
  rw [der_ap, h.fderiv_eq, fderiv_snd]; rfl
/-- Reciprocal of a function without zeros. -/
noncomputable def inv (f : Sm Ω) (h : ∀ p, f p ≠ 0) : Sm Ω :=
  ⟨fun p => (f p)⁻¹, fun p => (ex f p)⁻¹, (ex_smooth f).inv fun p hp => by rw [ex_ap f hp]; exact h _, fun p => by show (f p)⁻¹ = (ex f p)⁻¹; rw [ex_ap f p.2]⟩
@[simp] theorem inv_ap (f : Sm Ω) (h) (p) : inv f h p = (f p)⁻¹ := rfl
theorem mul_inv (f : Sm Ω) (h) : f * inv f h = 1 := by ext p; simp [h p]
end Sm

/-! ### Partial derivatives of functions of five variables that depend on two of them -/
/-- Partial derivative in direction `k`. -/
noncomputable def pd (k : Fin 5) (f : (Fin 5 → ℝ) → ℝ) (x : Fin 5 → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x k t)) (x k)
/-- `f` is given by `F` at all points whose last two coordinates are in `Ω`. -/
def Rep (f : (Fin 5 → ℝ) → ℝ) (F : Sm Ω) : Prop := ∀ (x : Fin 5 → ℝ) (h : (x 3, x 4) ∈ Ω), f x = F ⟨(x 3, x 4), h⟩
/-- The derivation of `Sm Ω` that corresponds to `pd k`. -/
noncomputable def dd (hΩ : IsOpen Ω) (k : Fin 5) : Derivation ℝ (Sm Ω) (Sm Ω) :=
  ![0, 0, 0, Sm.der hΩ (1, 0), Sm.der hΩ (0, 1)] k
theorem Rep.pd (hΩ : IsOpen Ω) {f : (Fin 5 → ℝ) → ℝ} {F : Sm Ω} (h : Rep f F) (k : Fin 5) : Rep (pd k f) (dd hΩ k F) := by
  intro x hx
  have hf : ∀ y : Fin 5 → ℝ, (y 3, y 4) ∈ Ω → f y = Sm.ex F (y 3, y 4) := fun y hy => by rw [h y hy, Sm.ex_ap F hy]
  have h0 : ∀ k : Fin 5, k ≠ 3 → k ≠ 4 → Ring5.pd k f x = 0 := by
    intro k h3 h4
    have : (fun t => f (Function.update x k t)) = fun _ => f x := by
      funext t
      rw [hf x hx, hf _ (by simpa [Function.update_of_ne h3.symm, Function.update_of_ne h4.symm] using hx)]
      simp [Function.update_of_ne h3.symm, Function.update_of_ne h4.symm]
    rw [Ring5.pd, this, deriv_const]
  have hd := (Sm.ex_diffAt hΩ F hx).hasFDerivAt
  fin_cases k
  · exact h0 0 (by decide) (by decide)
  · exact h0 1 (by decide) (by decide)
  · exact h0 2 (by decide) (by decide)
  · show Ring5.pd 3 f x = fderiv ℝ (Sm.ex F) (x 3, x 4) (1, 0)
    have hp : HasDerivAt (fun t : ℝ => (t, x 4)) ((1 : ℝ), (0 : ℝ)) (x 3) := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h1 := (hd.comp_hasDerivAt (x 3) hp).deriv
    rw [← h1]
    refine Filter.EventuallyEq.deriv_eq ?_
    have : ∀ᶠ t in 𝓝 (x 3), (t, x 4) ∈ Ω := hp.continuousAt.eventually_mem (hΩ.mem_nhds hx)
    filter_upwards [this] with t ht
    rw [hf _ (by simpa using ht)]; simp
  · show Ring5.pd 4 f x = fderiv ℝ (Sm.ex F) (x 3, x 4) (0, 1)
    have hp : HasDerivAt (fun t : ℝ => (x 3, t)) ((0 : ℝ), (1 : ℝ)) (x 4) := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h1 := (hd.comp_hasDerivAt (x 4) hp).deriv
    rw [← h1]
    refine Filter.EventuallyEq.deriv_eq ?_
    have : ∀ᶠ t in 𝓝 (x 4), (x 3, t) ∈ Ω := hp.continuousAt.eventually_mem (hΩ.mem_nhds hx)
    filter_upwards [this] with t ht
    rw [hf _ (by simpa using ht)]; simp
theorem Rep.add {f g : (Fin 5 → ℝ) → ℝ} {F G : Sm Ω} (h : Rep f F) (h' : Rep g G) : Rep (fun x => f x + g x) (F + G) :=
  fun x hx => by simp [h x hx, h' x hx]
theorem Rep.sub {f g : (Fin 5 → ℝ) → ℝ} {F G : Sm Ω} (h : Rep f F) (h' : Rep g G) : Rep (fun x => f x - g x) (F - G) :=
  fun x hx => by simp [h x hx, h' x hx]
theorem Rep.mul {f g : (Fin 5 → ℝ) → ℝ} {F G : Sm Ω} (h : Rep f F) (h' : Rep g G) : Rep (fun x => f x * g x) (F * G) :=
  fun x hx => by simp [h x hx, h' x hx]
theorem Rep.const (r : ℝ) : Rep (fun _ => r) (algebraMap ℝ (Sm Ω) r) := fun x hx => by simp
theorem Rep.sum {ι : Type*} (S : Finset ι) {f : ι → (Fin 5 → ℝ) → ℝ} {F : ι → Sm Ω} (h : ∀ i, Rep (f i) (F i)) :
    Rep (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, F i) := fun x hx => by
  rw [Sm.sum_ap]; exact Finset.sum_congr rfl fun i _ => h i x hx
end Ring5
