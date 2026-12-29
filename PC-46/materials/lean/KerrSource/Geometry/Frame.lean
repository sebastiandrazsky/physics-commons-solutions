import KerrSource.Statement

/-! Moving frames for the registered Christoffel symbols and Ricci tensor. -/

open scoped BigOperators Matrix

namespace KerrPerfectFluid

noncomputable abbrev sp := stationaryPartial

/-- Matrix of the stationary partial derivatives of the entries. -/
noncomputable def dM (i : Fin 4) (M : Space → Components) (x : Space) : Components :=
  Matrix.of fun a b => stationaryPartial i (fun y => M y a b) x

/-- Entrywise differentiability. -/
def DM (M : Space → Components) (x : Space) : Prop := ∀ a b, DifferentiableAt ℝ (fun y => M y a b) x

theorem sp_eq (i : Fin 4) (f : Space → ℝ) (x : Space) :
    stationaryPartial i f x = fderiv ℝ f x (Fin.cases 0 (fun j => Pi.single j 1) i) := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [stationaryPartial]

theorem sp_add {i : Fin 4} {f g : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : sp i (fun y => f y + g y) x = sp i f x + sp i g x := by
  simp only [sp, sp_eq]; rw [fderiv_fun_add hf hg]; rfl

theorem sp_mul {i : Fin 4} {f g : Space → ℝ} {x : Space} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    sp i (fun y => f y * g y) x = sp i f x * g x + f x * sp i g x := by
  simp only [sp, sp_eq]; rw [fderiv_fun_mul hf hg]; simp; ring

theorem sp_sum {ι : Type*} {i : Fin 4} {s : Finset ι} {f : ι → Space → ℝ} {x : Space}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    sp i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, sp i (f k) x := by
  simp only [sp, sp_eq]; rw [fderiv_fun_sum hf]; simp

theorem sp_congr {i : Fin 4} {f g : Space → ℝ} {x : Space} (h : f =ᶠ[nhds x] g) :
    sp i f x = sp i g x := by
  simp only [sp, sp_eq]; rw [h.fderiv_eq]

theorem DM.mul {M N : Space → Components} {x : Space} (hM : DM M x) (hN : DM N x) :
    DM (fun y => M y * N y) x := by
  intro a b
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hM a k).mul (hN k b)

theorem DM.add {M N : Space → Components} {x : Space} (hM : DM M x) (hN : DM N x) :
    DM (fun y => M y + N y) x := fun a b => (hM a b).add (hN a b)

theorem DM.transpose {M : Space → Components} {x : Space} (hM : DM M x) :
    DM (fun y => (M y)ᵀ) x := fun a b => hM b a

theorem dM_mul {i : Fin 4} {M N : Space → Components} {x : Space} (hM : DM M x) (hN : DM N x) :
    dM i (fun y => M y * N y) x = dM i M x * N x + M x * dM i N x := by
  ext a b
  simp only [dM, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply]
  rw [show stationaryPartial i (fun y => ∑ k, M y a k * N y k b) x
    = ∑ k, sp i (fun y => M y a k * N y k b) x from
      sp_sum fun k _ => (hM a k).mul (hN k b), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => sp_mul (hM a k) (hN k b)

theorem dM_add {i : Fin 4} {M N : Space → Components} {x : Space} (hM : DM M x) (hN : DM N x) :
    dM i (fun y => M y + N y) x = dM i M x + dM i N x := by
  ext a b; exact sp_add (hM a b) (hN a b)

theorem dM_transpose {i : Fin 4} {M : Space → Components} {x : Space} :
    dM i (fun y => (M y)ᵀ) x = (dM i M x)ᵀ := rfl

theorem dM_congr {i : Fin 4} {M N : Space → Components} {x : Space} (h : M =ᶠ[nhds x] N) :
    dM i M x = dM i N x := by
  ext a b; exact sp_congr (h.mono fun y hy => by simp only [hy])

/-- Uniqueness of the Levi-Civita connection, for the registered `christoffel`.
`C i` is the matrix `(k, j) ↦ Γᵏᵢⱼ`. -/
theorem christoffel_unique {g : Space → Components} {x : Space} {C : Fin 4 → Components}
    (hdet : IsUnit (g x).det) (hs : (g x)ᵀ = g x)
    (hC : ∀ i j k, C i k j = C j k i)
    (hg : ∀ i, dM i g x = (C i)ᵀ * g x + g x * C i) (k i j : Fin 4) :
    christoffel g x k i j = C i k j := by
  have hs' : ∀ a b, g x a b = g x b a := fun a b => by
    conv_lhs => rw [← hs]
    rfl
  have h : ∀ i a b, stationaryPartial i (fun y => g y a b) x
      = ∑ l, (C i l a * g x l b + g x a l * C i l b) := by
    intro i a b
    have := congrFun (congrFun (hg i) a) b
    simpa [dM, Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using this
  have key : ∀ l, (stationaryPartial i (fun y => g y l j) x +
      stationaryPartial j (fun y => g y i l) x - stationaryPartial l (fun y => g y i j) x)
      = 2 * (g x * C i) l j := by
    intro l
    rw [h, h, h, Matrix.mul_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hC i l a, hC j i a, hC l j a, hs' i a, hs' a l]
    ring
  simp only [christoffel, key]
  have h2 : ∑ l, (g x)⁻¹ k l * (2 * (g x * C i) l j) = 2 * ((g x)⁻¹ * (g x * C i)) k j := by
    rw [Matrix.mul_apply (M := (g x)⁻¹), Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  ring

/-- The registered Ricci tensor as a trace of the curvature matrices. -/
theorem ricci_eq_trace {g : Space → Components} {x : Space} {C : Fin 4 → Space → Components}
    (hC : ∀ᶠ y in nhds x, ∀ i j k, C i y k j = C j y k i)
    (h : ∀ᶠ y in nhds x, ∀ k i j, christoffel g y k i j = C i y k j) (i j : Fin 4) :
    ricci g x i j = ∑ k, (dM k (C j) x - dM j (C k) x + C k x * C j x - C j x * C k x) k i := by
  have h0 := h.self_of_nhds
  have hC0 := hC.self_of_nhds
  simp only [ricci]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : stationaryPartial k (fun y => christoffel g y k i j) x = dM k (C j) x k i :=
    sp_congr (by filter_upwards [h, hC] with y hy hc; rw [hy, hc])
  have e2 : stationaryPartial j (fun y => christoffel g y k i k) x = dM j (C k) x k i :=
    sp_congr (by filter_upwards [h, hC] with y hy hc; rw [hy, hc])
  rw [e1, e2]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, h0, Finset.sum_sub_distrib]
  have a1 : ∑ l, C k x k l * C i x l j = ∑ l, C k x k l * C j x l i :=
    Finset.sum_congr rfl fun l _ => by rw [hC0 i j l]
  have a2 : ∑ l, C j x k l * C i x l k = ∑ l, C j x k l * C k x l i :=
    Finset.sum_congr rfl fun l _ => by rw [hC0 i k l]
  rw [a1, a2]; ring

/-- Curvature under a change of frame: the algebra at one point. -/
theorem curvature_alg {E : Components} {dE : Fin 4 → Components} {ddE : Fin 4 → Fin 4 → Components}
    {A : Fin 4 → Components} {dA : Fin 4 → Fin 4 → Components}
    {C : Fin 4 → Components} {dC : Fin 4 → Fin 4 → Components}
    (hdd : ∀ i j, ddE i j = ddE j i)
    (h1 : ∀ i, E * C i = A i * E + dE i)
    (h2 : ∀ i j, dE i * C j + E * dC i j = (dA i j * E + A j * dE i) + ddE i j) (i j : Fin 4) :
    E * (dC i j - dC j i + C i * C j - C j * C i)
      = (dA i j - dA j i + A i * A j - A j * A i) * E := by
  have a := h2 i j
  have b := h2 j i
  have a' : E * dC i j = (dA i j * E + A j * dE i) + ddE i j - dE i * C j := by rw [← a]; abel
  have b' : E * dC j i = (dA j i * E + A i * dE j) + ddE i j - dE j * C i := by
    rw [hdd i j, ← b]; abel
  have c : E * (C i * C j) = A i * (A j * E + dE j) + dE i * C j := by
    rw [← Matrix.mul_assoc, h1 i, Matrix.add_mul, Matrix.mul_assoc, h1 j]
  have d : E * (C j * C i) = A j * (A i * E + dE i) + dE j * C i := by
    rw [← Matrix.mul_assoc, h1 j, Matrix.add_mul, Matrix.mul_assoc, h1 i]
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_sub, a', b', c, d]
  simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- **Frame lemma.** If near `x` the metric is `Eᵀ G E`, and the matrices `A i` satisfy metric compatibility and
the torsion-free condition, then `ricci g x` is the trace of the curvature of `A`, moved back by `E`. -/
theorem ricci_frame {g G E Ei : Space → Components} {A : Fin 4 → Space → Components} {x : Space}
    (hg : ∀ᶠ y in nhds x, g y = (E y)ᵀ * G y * E y)
    (hGs : ∀ᶠ y in nhds x, (G y)ᵀ = G y) (hGd : ∀ᶠ y in nhds x, IsUnit (G y).det)
    (hi : ∀ᶠ y in nhds x, Ei y * E y = 1)
    (hE1 : ∀ᶠ y in nhds x, DM E y) (hG1 : ∀ᶠ y in nhds x, DM G y)
    (hEi : DM Ei x) (hA : ∀ i, DM (A i) x) (hE2 : ∀ i, DM (fun y => dM i E y) x)
    (hdd : ∀ i j, dM i (fun y => dM j E y) x = dM j (fun y => dM i E y) x)
    (hcompat : ∀ᶠ y in nhds x, ∀ i, dM i G y = (A i y)ᵀ * G y + G y * A i y)
    (htor : ∀ᶠ y in nhds x, ∀ i j a, (A i y * E y + dM i E y) a j = (A j y * E y + dM j E y) a i)
    (i j : Fin 4) :
    ricci g x i j = ∑ k, (Ei x * (dM k (A j) x - dM j (A k) x + A k x * A j x - A j x * A k x) * E x) k i := by
  let C : Fin 4 → Space → Components := fun i y => Ei y * (A i y * E y + dM i E y)
  have hi' : ∀ᶠ y in nhds x, E y * Ei y = 1 := hi.mono fun y h => mul_eq_one_comm.mp h
  have hEC : ∀ᶠ y in nhds x, ∀ i, E y * C i y = A i y * E y + dM i E y :=
    hi'.mono fun y h i => by simp only [C]; rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  have hsym : ∀ᶠ y in nhds x, ∀ i j k, C i y k j = C j y k i := by
    filter_upwards [htor] with y ht i j k
    simp only [C, Matrix.mul_apply (M := Ei y)]
    exact Finset.sum_congr rfl fun a _ => by rw [ht i j a]
  have hchr : ∀ᶠ y in nhds x, ∀ k i j, christoffel g y k i j = C i y k j := by
    filter_upwards [hg.eventually_nhds, hGs, hGd, hi, hE1, hG1, hcompat, hsym, hEC]
      with y g1 g2 g3 g4 g5 g6 g7 g8 g9 k i j
    have gy := g1.self_of_nhds
    refine christoffel_unique (C := fun i => C i y) ?_ ?_ g8 ?_ k i j
    · rw [gy, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have : IsUnit (E y).det := by
        have h := congrArg Matrix.det g4
        rw [Matrix.det_mul, Matrix.det_one] at h
        exact IsUnit.of_mul_eq_one_right _ h
      exact (this.mul g3).mul this
    · rw [gy]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, g2, Matrix.mul_assoc]
    · intro i
      rw [dM_congr g1, dM_mul (DM.mul g5.transpose g6) g5, dM_mul g5.transpose g6, dM_transpose, g7,
        gy]
      have e := g9 i
      have e' : (C i y)ᵀ * (E y)ᵀ = (E y)ᵀ * (A i y)ᵀ + (dM i E y)ᵀ := by
        rw [← Matrix.transpose_mul, e, Matrix.transpose_add, Matrix.transpose_mul]
      calc _ = ((E y)ᵀ * (A i y)ᵀ + (dM i E y)ᵀ) * G y * E y
            + (E y)ᵀ * G y * (A i y * E y + dM i E y) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
        _ = _ := by rw [← e, ← e']; simp only [Matrix.mul_assoc]
  have hE0 := hE1.self_of_nhds
  have hAE : ∀ i, DM (fun y => A i y * E y) x := fun i => (hA i).mul hE0
  have hAEd : ∀ i, DM (fun y => A i y * E y + dM i E y) x := fun i => (hAE i).add (hE2 i)
  have hCd : ∀ i, DM (C i) x := fun i => hEi.mul (hAEd i)
  have hcurv := curvature_alg (E := E x) (dE := fun i => dM i E x)
    (ddE := fun i j => dM i (fun y => dM j E y) x) (A := fun i => A i x)
    (dA := fun i j => dM i (A j) x) (C := fun i => C i x) (dC := fun i j => dM i (C j) x)
    hdd (fun i => hEC.self_of_nhds i) (fun i j => by
      have := dM_congr (i := i) (hEC.mono fun y h => h j)
      rw [dM_mul hE0 (hCd j), dM_add (hAE j) (hE2 j), dM_mul (hA j) hE0] at this
      exact this)
  rw [ricci_eq_trace hsym hchr]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : Ei x * (dM k (A j) x - dM j (A k) x + A k x * A j x - A j x * A k x) * E x
      = dM k (C j) x - dM j (C k) x + C k x * C j x - C j x * C k x := by
    rw [Matrix.mul_assoc, ← hcurv k j, ← Matrix.mul_assoc, hi.self_of_nhds, Matrix.one_mul]
  rw [this]

end KerrPerfectFluid
