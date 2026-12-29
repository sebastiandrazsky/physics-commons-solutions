import KerrSource.Statement

/-! The reflection `y → -y` turns a source with spin `a` into one with spin `-a`. -/

open scoped BigOperators Matrix ContDiff Matrix.Norms.Elementwise

namespace KerrPerfectFluid

noncomputable section

namespace Reflect

def lam : Vector := ![1, 1, -1, 1]
def S (x : Space) : Space := ![x 0, -x 1, x 2]

theorem S_S (x : Space) : S (S x) = x := by
  funext i; fin_cases i <;> simp [S]

def SL : Space ≃L[ℝ] Space := LinearEquiv.toContinuousLinearEquiv
  { toFun := S
    map_add' := fun x y => by funext i; fin_cases i <;> simp [S]; ring
    map_smul' := fun c x => by funext i; fin_cases i <;> simp [S]
    invFun := S
    left_inv := S_S
    right_inv := S_S }

theorem SL_apply (x : Space) : SL x = S x := rfl

theorem S_smooth {n : WithTop ℕ∞} : ContDiff ℝ n S := SL.contDiff

theorem lam_sq (i : Fin 4) : lam i * lam i = 1 := by fin_cases i <;> simp [lam]

theorem S_coe (x : Space) (j : Fin 3) : S x j = lam j.succ * x j := by
  fin_cases j <;> simp [S, lam]

theorem SL_single (j : Fin 3) : SL (Pi.single j 1) = lam j.succ • (Pi.single j 1 : Space) := by
  funext i
  rw [SL_apply, S_coe, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · rw [h]
  · simp [Pi.single_eq_of_ne h]

theorem sp_S (f : Space → ℝ) (x : Space) (i : Fin 4) :
    stationaryPartial i (fun y => f (S y)) x = lam i * stationaryPartial i f (S x) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [stationaryPartial]
  · show fderiv ℝ (f ∘ SL) x (Pi.single j 1) = lam j.succ * fderiv ℝ f (S x) (Pi.single j 1)
    rw [SL.comp_right_fderiv]
    show fderiv ℝ f (SL x) (SL (Pi.single j 1)) = _
    rw [SL_single, map_smul, smul_eq_mul, SL_apply]

theorem sp_c (c : ℝ) (f : Space → ℝ) (x : Space) (i : Fin 4) :
    stationaryPartial i (fun y => c * f y) x = c * stationaryPartial i f x := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [stationaryPartial]
  · show fderiv ℝ (fun y => c * f y) x (Pi.single j 1) = c * fderiv ℝ f x (Pi.single j 1)
    by_cases hc : c = 0
    · subst hc; simp
    by_cases hf : DifferentiableAt ℝ f x
    · rw [fderiv_const_mul hf]; rfl
    · rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt fun h => hf ?_]
      · simp
      · have := h.const_mul c⁻¹
        simpa [← mul_assoc, inv_mul_cancel₀ hc] using this

def rg (g : Space → Components) (x : Space) : Components := Matrix.of fun i j => lam i * lam j * g (S x) i j
def rv (v : Vector) : Vector := fun i => lam i * v i

def D : Components := Matrix.diagonal lam
theorem D_D : D * D = 1 := by
  rw [D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; exact lam_sq i
theorem D_T : Dᵀ = D := Matrix.diagonal_transpose _
theorem D_inv : D⁻¹ = D := Matrix.inv_eq_left_inv D_D
theorem D_mul (A : Components) : D * A * D = Matrix.of fun i j => lam i * lam j * A i j := by
  ext i j; rw [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]; ring
theorem D_mulVec (v : Vector) : D *ᵥ v = rv v := by
  funext i; rw [D, Matrix.mulVec_diagonal]; rfl

theorem rg_eq (g : Space → Components) (x : Space) : rg g x = D * g (S x) * D := (D_mul _).symm

theorem rg_inv (g : Space → Components) (x : Space) (i j : Fin 4) :
    (rg g x)⁻¹ i j = lam i * lam j * (g (S x))⁻¹ i j := by
  rw [rg_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, D_inv, ← Matrix.mul_assoc, D_mul]; rfl

theorem chr (g : Space → Components) (x : Space) (k i j : Fin 4) :
    christoffel (rg g) x k i j = lam k * lam i * lam j * christoffel g (S x) k i j := by
  have d : ∀ a b c, stationaryPartial a (fun y => rg g y b c) x
      = lam b * lam c * (lam a * stationaryPartial a (fun y => g y b c) (S x)) := fun a b c => by
    rw [← sp_S (fun y => g y b c), ← sp_c]; rfl
  simp only [christoffel, d, rg_inv]
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  linear_combination lam k * lam i * lam j * (g (S x))⁻¹ k l * (stationaryPartial i (fun y => g y l j) (S x) +
     stationaryPartial j (fun y => g y i l) (S x) - stationaryPartial l (fun y => g y i j) (S x)) * lam_sq l

theorem ric (g : Space → Components) (x : Space) (i j : Fin 4) :
    ricci (rg g) x i j = lam i * lam j * ricci g (S x) i j := by
  have d : ∀ a k b c, stationaryPartial a (fun y => christoffel (rg g) y k b c) x
      = lam k * lam b * lam c * (lam a * stationaryPartial a (fun y => christoffel g y k b c) (S x)) := fun a k b c => by
    rw [← sp_S (fun y => christoffel g y k b c), ← sp_c]; simp only [chr]
  simp only [ricci, d]
  simp only [chr]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ l, lam k * lam k * lam l * christoffel g (S x) k k l * (lam l * lam i * lam j * christoffel g (S x) l i j) -
      lam k * lam j * lam l * christoffel g (S x) k j l * (lam l * lam i * lam k * christoffel g (S x) l i k)
      = lam i * lam j * (christoffel g (S x) k k l * christoffel g (S x) l i j -
          christoffel g (S x) k j l * christoffel g (S x) l i k) := fun l => by
    linear_combination lam i * lam j * (christoffel g (S x) k k l * christoffel g (S x) l i j -
          christoffel g (S x) k j l * christoffel g (S x) l i k) * (lam l * lam l * lam_sq k + lam_sq l)
  rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.mul_sum]
  linear_combination lam i * lam j * (stationaryPartial k (fun y => christoffel g y k i j) (S x) -
    stationaryPartial j (fun y => christoffel g y k i k) (S x)) * lam_sq k

theorem ein (g : Space → Components) (x : Space) (i j : Fin 4) :
    einsteinTensor (rg g) x i j = lam i * lam j * einsteinTensor g (S x) i j := by
  have e : ∑ a, ∑ b, (rg g x)⁻¹ a b * ricci (rg g) x a b = ∑ a, ∑ b, (g (S x))⁻¹ a b * ricci g (S x) a b := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [rg_inv, ric]
    linear_combination (g (S x))⁻¹ a b * ricci g (S x) a b * (lam b * lam b * lam_sq a + lam_sq b)
  show ricci (rg g) x i j - (∑ a, ∑ b, (rg g x)⁻¹ a b * ricci (rg g) x a b) * (lam i * lam j * g (S x) i j) / 2
    = lam i * lam j * (ricci g (S x) i j - (∑ a, ∑ b, (g (S x))⁻¹ a b * ricci g (S x) a b) * g (S x) i j / 2)
  rw [e, ric]; ring

theorem low (g : Space → Components) (v : Vector) (x : Space) : rg g x *ᵥ rv v = rv (g (S x) *ᵥ v) := by
  rw [rg_eq, ← D_mulVec, ← D_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, D_D, Matrix.mul_one]

theorem pair (g : Space → Components) (v w : Vector) (x : Space) :
    metricPair (rg g x) (rv v) (rv w) = metricPair (g (S x)) v w := by
  rw [metricPair, low, metricPair]
  refine Finset.sum_congr rfl fun i _ => ?_
  show lam i * v i * (lam i * _) = _
  linear_combination v i * (g (S x) *ᵥ w) i * lam_sq i

theorem rad_eq (a : ℝ) (x : Space) : kerrRadius (-a) x = kerrRadius a (S x) := by
  simp only [kerrRadius, S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq]

theorem ks (m a : ℝ) (x : Space) : kerrSchild m (-a) x = rg (kerrSchild m a) x := by
  ext i j
  simp only [rg, Matrix.of_apply, kerrSchild, rad_eq, neg_sq]
  generalize kerrRadius a (S x) = r
  fin_cases i <;> fin_cases j <;> simp [S, lam, minkowski] <;> ring

theorem rot (θ : ℝ) (x : Space) : S (rotate θ x) = rotate (-θ) (S x) := by
  funext i; fin_cases i <;> simp [S, rotate]; ring

theorem rotJ (θ : ℝ) : D * rotationJacobian θ = rotationJacobian (-θ) * D := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, lam, rotationJacobian]

theorem ax (x : Space) : axialGenerator x = -rv (axialGenerator (S x)) := by
  funext i; fin_cases i <;> simp [axialGenerator, S, rv, lam]

/-- The reflected source. -/
def _root_.KerrPerfectFluid.Source.reflect (s : Source) : Source where
  mass := s.mass
  spin := -s.spin
  surface x := s.surface (S x)
  metric := rg s.metric
  density x := s.density (S x)
  pressure x := s.pressure (S x)
  velocity x := rv (s.velocity (S x))
  eos := s.eos

theorem rg_smooth {g : Space → Components} {n : WithTop ℕ∞} {U : Set Space} (h : ContDiffOn ℝ n g U) :
    ContDiffOn ℝ n (rg g) (S ⁻¹' U) := by
  have h1 : ContDiffOn ℝ n (fun x => g (S x)) (S ⁻¹' U) := h.comp S_smooth.contDiffOn fun x hx => hx
  refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  exact contDiffOn_const.mul (contDiffOn_pi.mp (contDiffOn_pi.mp h1 i) j)

theorem _root_.KerrPerfectFluid.Source.IsKerrSource.reflect {s : Source} (h : s.IsKerrSource) : s.reflect.IsKerrSource where
  positiveMass := h.positiveMass
  nonzeroSpin := neg_ne_zero.mpr h.nonzeroSpin
  smoothSurface := h.smoothSurface.comp S_smooth
  regularSurface x hx h0 := by
    refine h.regularSurface (S x) hx ?_
    have e : fderiv ℝ (s.surface ∘ SL) x = 0 := h0
    rw [SL.comp_right_fderiv] at e
    ext v : 1
    have h2 : (fderiv ℝ s.surface (SL x)) (SL (SL.symm v)) = 0 := congrArg (fun L : Space →L[ℝ] ℝ => L (SL.symm v)) e
    rw [SL.apply_symm_apply] at h2; exact h2
  connectedInterior := SL.toHomeomorph.isConnected_preimage.mpr h.connectedInterior
  compactBody := SL.toHomeomorph.isCompact_preimage.mpr h.compactBody
  connectedExterior := SL.toHomeomorph.isConnected_preimage.mpr h.connectedExterior
  invariantSurface θ x := by
    show s.surface (S (rotate θ x)) = s.surface (S x)
    rw [rot, h.invariantSurface]
  lorentzSignature x := by
    obtain ⟨F, h1, h2⟩ := h.lorentzSignature (S x)
    refine ⟨F * D, ?_, ?_⟩
    · rw [Matrix.det_mul]
      refine mul_ne_zero h1 fun h0 => ?_
      have := congrArg Matrix.det D_D
      rw [Matrix.det_mul, h0, Matrix.det_one] at this; norm_num at this
    · show rg s.metric x = _
      rw [rg_eq, h2, Matrix.transpose_mul, D_T]; simp only [Matrix.mul_assoc]
  stationaryFieldTimelike x := by
    have := h.stationaryFieldTimelike (S x)
    show lam 0 * lam 0 * s.metric (S x) 0 0 < 0
    rw [lam_sq, one_mul]; exact this
  spacelikeTimeSlices x := by
    have := h.spacelikeTimeSlices (S x)
    show (rg s.metric x)⁻¹ 0 0 < 0
    rw [rg_inv, lam_sq, one_mul]; exact this
  metricAxial θ x := by
    show (rotationJacobian θ)ᵀ * rg s.metric (rotate θ x) * rotationJacobian θ = rg s.metric x
    rw [rg_eq, rg_eq, rot, ← h.metricAxial (-θ) (S x)]
    have e := rotJ θ
    have e' : (rotationJacobian θ)ᵀ * D = D * (rotationJacobian (-θ))ᵀ := by
      have := congrArg Matrix.transpose e
      rwa [Matrix.transpose_mul, Matrix.transpose_mul, D_T] at this
    simp only [Matrix.mul_assoc]
    rw [e]
    simp only [← Matrix.mul_assoc]
    rw [e']
  globalC1 := by
    have := rg_smooth h.globalC1.contDiffOn (U := Set.univ)
    rwa [Set.preimage_univ, contDiffOn_univ] at this
  interiorSmooth := rg_smooth h.interiorSmooth
  bodyC2 := rg_smooth h.bodyC2
  exteriorKerr x hx := by
    obtain ⟨h1, h2⟩ := h.exteriorKerr (S x) hx
    refine ⟨?_, ?_⟩
    · show exteriorRadiusLimit s.mass (-s.spin) < kerrRadius (-s.spin) x
      rw [rad_eq, exteriorRadiusLimit, neg_sq]; exact h1
    · show rg s.metric x = kerrSchild s.mass (-s.spin) x
      rw [ks, rg_eq, rg_eq, h2]
  densityC1 := h.densityC1.comp S_smooth.contDiffOn fun _ hx => hx
  pressureC1 := h.pressureC1.comp S_smooth.contDiffOn fun _ hx => hx
  velocityC1 := by
    have h1 : ContDiffOn ℝ 1 (fun x => s.velocity (S x)) (S ⁻¹' s.body) := h.velocityC1.comp S_smooth.contDiffOn fun _ hx => hx
    exact contDiffOn_pi.mpr fun i => contDiffOn_const.mul (contDiffOn_pi.mp h1 i)
  matterAxial θ x hx := by
    obtain ⟨h1, h2, h3⟩ := h.matterAxial (-θ) (S x) hx
    refine ⟨?_, ?_, ?_⟩
    · show s.density (S (rotate θ x)) = s.density (S x); rw [rot, h1]
    · show s.pressure (S (rotate θ x)) = s.pressure (S x); rw [rot, h2]
    · show rv (s.velocity (S (rotate θ x))) = rotationJacobian θ *ᵥ rv (s.velocity (S x))
      have e := rotJ (-θ)
      rw [neg_neg] at e
      rw [rot, h3, ← D_mulVec, ← D_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e]
  positiveDensity x hx := h.positiveDensity (S x) hx
  nonnegativePressure x hx := h.nonnegativePressure (S x) hx
  pressureFreeBoundary x hx := h.pressureFreeBoundary (S x) hx
  futureUnitVelocity x hx := by
    obtain ⟨h1, h2⟩ := h.futureUnitVelocity (S x) hx
    refine ⟨?_, ?_⟩
    · show 0 < 1 * s.velocity (S x) 0
      rw [one_mul]; exact h1
    · show metricPair (rg s.metric x) (rv _) (rv _) = -1
      rw [pair, h2]
  noBoundaryFlow x hx := by
    show fderiv ℝ (s.surface ∘ SL) x (fun j : Fin 3 => lam j.succ * s.velocity (S x) j.succ) = 0
    rw [SL.comp_right_fderiv]
    show fderiv ℝ s.surface (S x) (S (fun j : Fin 3 => lam j.succ * s.velocity (S x) j.succ)) = 0
    rw [← h.noBoundaryFlow (S x) hx]
    congr 1
    funext j
    rw [S_coe, ← mul_assoc, lam_sq, one_mul]
  fluidRotation := by
    obtain ⟨x, hx, h1⟩ := h.fluidRotation
    refine ⟨S x, ?_, ?_⟩
    · show s.surface (S (S x)) < 0
      rw [S_S]; exact hx
    · show metricPair (rg s.metric (S x)) (rv (s.velocity (S (S x)))) (axialGenerator (S x)) ≠ 0
      have e : metricPair (rg s.metric (S x)) (rv (s.velocity (S (S x)))) (-rv (axialGenerator (S (S x))))
          = -metricPair (rg s.metric (S x)) (rv (s.velocity (S (S x)))) (rv (axialGenerator (S (S x)))) := by
        simp only [metricPair, Matrix.mulVec_neg, dotProduct_neg]
      rw [ax (S x), e, pair, S_S]
      exact neg_ne_zero.mpr h1
  eosC1 := h.eosC1
  causalEos := h.causalEos
  pressureLaw x hx := h.pressureLaw (S x) hx
  einsteinEquation x hx := by
    ext i j
    set G := s.metric (S x) with hG
    set v := s.velocity (S x) with hv
    set ρ := s.density (S x) with hρ
    set p := s.pressure (S x) with hp
    have h1 : einsteinTensor s.metric (S x) i j =
        8 * Real.pi * ((ρ + p) * (G *ᵥ v) i * (G *ᵥ v) j + p * G i j) :=
      congrFun (congrFun (h.einsteinEquation (S x) hx) i) j
    show einsteinTensor (rg s.metric) x i j = 8 * Real.pi * ((ρ + p) * (rg s.metric x *ᵥ rv v) i *
      (rg s.metric x *ᵥ rv v) j + p * (lam i * lam j * G i j))
    rw [ein, h1, low]
    show _ = 8 * Real.pi * ((ρ + p) * (lam i * (G *ᵥ v) i) * (lam j * (G *ᵥ v) j) + p * (lam i * lam j * G i j))
    ring

end Reflect

end

end KerrPerfectFluid
