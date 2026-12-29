import Ring.Smooth
/-! The field equations of five-dimensional minimal supergravity in coordinates, and their transfer to `Sm Ω`. -/
namespace Ring5
/-- A `5 × 5` matrix of functions on `ℝ⁵`. -/
abbrev Mf := Fin 5 → Fin 5 → (Fin 5 → ℝ) → ℝ
/-- Inverse metric. -/
noncomputable def ginv (g : Mf) : Mf := fun a b x => (Matrix.of fun a b => g a b x)⁻¹ a b
/-- Christoffel symbols `Γ^a_{bc}`. -/
noncomputable def chris (g : Mf) (a b c : Fin 5) (x : Fin 5 → ℝ) : ℝ :=
  ∑ d, 1 / 2 * ginv g a d x * (pd b (g d c) x + pd c (g d b) x - pd d (g b c) x)
/-- Ricci tensor `R_{bc} = ∂_a Γ^a_{bc} - ∂_c Γ^a_{ba} + Γ^a_{ad} Γ^d_{bc} - Γ^a_{cd} Γ^d_{ba}`. -/
noncomputable def ricci (g : Mf) (b c : Fin 5) (x : Fin 5 → ℝ) : ℝ :=
  ∑ a, (pd a (chris g a b c) x - pd c (chris g a b a) x +
    ∑ d, (chris g a a d x * chris g d b c x - chris g a c d x * chris g d b a x))
/-- Field strength `F = dA`. -/
noncomputable def fs (A : Fin 5 → (Fin 5 → ℝ) → ℝ) (a b : Fin 5) (x : Fin 5 → ℝ) : ℝ := pd a (A b) x - pd b (A a) x
/-- `F^{ab}`. -/
noncomputable def fsUp (g : Mf) (A : Fin 5 → (Fin 5 → ℝ) → ℝ) (a b : Fin 5) (x : Fin 5 → ℝ) : ℝ :=
  ∑ c, ∑ d, ginv g a c x * ginv g b d x * fs A c d x
/-- `F² = F_{ab} F^{ab}`. -/
noncomputable def fsSq (g : Mf) (A : Fin 5 → (Fin 5 → ℝ) → ℝ) (x : Fin 5 → ℝ) : ℝ := ∑ a, ∑ b, fs A a b x * fsUp g A a b x
/-- Sign of the arrangement `(n,a,b,c,d)` of `0,…,4`, and `0` if two entries agree: the product of the signs of all
differences of a later and an earlier entry. In particular `eps 0 1 2 3 4 = 1`. -/
def eps (n a b c d : Fin 5) : ℤ :=
  let s : Fin 5 → Fin 5 → ℤ := fun i j => Int.sign ((j.val : ℤ) - (i.val : ℤ))
  s n a * s n b * s n c * s n d * s a b * s a c * s a d * s b c * s b d * s c d
/-- `√|det g|`. -/
noncomputable def vol (g : Mf) (x : Fin 5 → ℝ) : ℝ := Real.sqrt |(Matrix.of fun a b => g a b x).det|
/-- `R_{ab} = (3/2) (F_{ac} F_b{}^c - (1/6) g_{ab} F²)`. -/
def Einstein (g : Mf) (A : Fin 5 → (Fin 5 → ℝ) → ℝ) (x : Fin 5 → ℝ) : Prop := ∀ a b,
  ricci g a b x = 3 / 2 * (∑ c, ∑ d, ginv g c d x * fs A a c x * fs A b d x - 1 / 6 * g a b x * fsSq g A x)
/-- `∂_a (√|g| F^{na}) = (1/4) ε^{nabcd} F_{ab} F_{cd}`, that is `d*F + F ∧ F = 0`. -/
def Maxwell (g : Mf) (A : Fin 5 → (Fin 5 → ℝ) → ℝ) (x : Fin 5 → ℝ) : Prop := ∀ n,
  ∑ a, pd a (fun y => vol g y * fsUp g A n a y) x = 1 / 4 * ∑ a, ∑ b, ∑ c, ∑ d, (eps n a b c d : ℝ) * fs A a b x * fs A c d x

variable {Ω : Set (ℝ × ℝ)}
namespace Sm
/-- Matrix of smooth functions. -/
abbrev M5 (Ω : Set (ℝ × ℝ)) := Fin 5 → Fin 5 → Sm Ω
noncomputable def half : Sm Ω := algebraMap ℝ _ (1 / 2)
section
variable (hΩ : IsOpen Ω) (g k : M5 Ω) (A : Fin 5 → Sm Ω)
noncomputable def chris (a b c : Fin 5) : Sm Ω := ∑ d, half * k a d * (dd hΩ b (g d c) + dd hΩ c (g d b) - dd hΩ d (g b c))
noncomputable def ricci (b c : Fin 5) : Sm Ω :=
  ∑ a, (dd hΩ a (chris hΩ g k a b c) - dd hΩ c (chris hΩ g k a b a) +
    ∑ d, (chris hΩ g k a a d * chris hΩ g k d b c - chris hΩ g k a c d * chris hΩ g k d b a))
noncomputable def fs (a b : Fin 5) : Sm Ω := dd hΩ a (A b) - dd hΩ b (A a)
noncomputable def fsUp (a b : Fin 5) : Sm Ω := ∑ c, ∑ d, k a c * k b d * fs hΩ A c d
noncomputable def fsSq : Sm Ω := ∑ a, ∑ b, fs hΩ A a b * fsUp hΩ k A a b
end
end Sm
section
variable (hΩ : IsOpen Ω) {g : Mf} {A : Fin 5 → (Fin 5 → ℝ) → ℝ} {G K : Sm.M5 Ω} {a : Fin 5 → Sm Ω}
theorem rep_ginv (hg : ∀ i j, Rep (g i j) (G i j)) (hK : ∀ i j, ∑ l, G i l * K l j = if i = j then 1 else 0) (i j) :
    Rep (ginv g i j) (K i j) := by
  intro x hx
  have h : (Matrix.of fun a b => g a b x) * (Matrix.of fun a b => K a b ⟨(x 3, x 4), hx⟩) = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := congrArg (Sm.at' ⟨(x 3, x 4), hx⟩) (hK a b)
    simp only [map_sum, map_mul, Sm.at'_ap] at this
    simp only [Matrix.of_apply, hg _ _ x hx, this]
    split_ifs <;> rfl
  rw [ginv, Matrix.inv_eq_right_inv h]; rfl
include hΩ in
theorem rep_chris (hg : ∀ i j, Rep (g i j) (G i j)) (hK : ∀ i j, ∑ l, G i l * K l j = if i = j then 1 else 0) (i j l) :
    Rep (chris g i j l) (Sm.chris hΩ G K i j l) :=
  Rep.sum _ fun d => ((Rep.const _).mul (rep_ginv hg hK _ _)).mul ((((hg _ _).pd hΩ _).add ((hg _ _).pd hΩ _)).sub ((hg _ _).pd hΩ _))
theorem rep_ricci (hg : ∀ i j, Rep (g i j) (G i j)) (hK : ∀ i j, ∑ l, G i l * K l j = if i = j then 1 else 0) (i j) :
    Rep (ricci g i j) (Sm.ricci hΩ G K i j) := by
  have h := rep_chris hΩ hg hK
  exact Rep.sum _ fun a => (((h _ _ _).pd hΩ _).sub ((h _ _ _).pd hΩ _)).add
    (Rep.sum _ fun d => ((h _ _ _).mul (h _ _ _)).sub ((h _ _ _).mul (h _ _ _)))
theorem rep_fs (hA : ∀ i, Rep (A i) (a i)) (i j) : Rep (fs A i j) (Sm.fs hΩ a i j) := ((hA _).pd hΩ _).sub ((hA _).pd hΩ _)
theorem rep_fsUp (hg : ∀ i j, Rep (g i j) (G i j)) (hK : ∀ i j, ∑ l, G i l * K l j = if i = j then 1 else 0)
    (hA : ∀ i, Rep (A i) (a i)) (i j) : Rep (fsUp g A i j) (Sm.fsUp hΩ K a i j) :=
  Rep.sum _ fun _ => Rep.sum _ fun _ => ((rep_ginv hg hK _ _).mul (rep_ginv hg hK _ _)).mul (rep_fs hΩ hA _ _)
theorem Rep.int (r : ℤ) : Rep (fun _ => (r : ℝ)) (r : Sm Ω) := fun x hx => by simp
theorem rep_fsSq (hg : ∀ i j, Rep (g i j) (G i j)) (hK : ∀ i j, ∑ l, G i l * K l j = if i = j then 1 else 0)
    (hA : ∀ i, Rep (A i) (a i)) : Rep (fsSq g A) (Sm.fsSq hΩ K a) :=
  Rep.sum _ fun _ => Rep.sum _ fun _ => (rep_fs hΩ hA _ _).mul (rep_fsUp hΩ hg hK hA _ _)
end
end Ring5
