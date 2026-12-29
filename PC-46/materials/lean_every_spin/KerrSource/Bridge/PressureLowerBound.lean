import KerrSource.Bridge.Scaled

/-! # A lower bound of the pressure

`2p ≥ (3e/4π) e² (1 - y - z²)` inside, for all small `e`. The estimate is uniform in the solution. -/

open scoped ContDiff

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

/-! ### Families that are bounded and Lipschitz with constants independent of the index -/

private def FamPos_Q {ι : Type} (D : ι → ℝ) (f g : ι → ℝ) : Prop :=
  ∃ K, 0 ≤ K ∧ ∀ i, |f i| ≤ K ∧ |g i| ≤ K ∧ |f i - g i| ≤ K * D i

section Q

variable {ι : Type} {D f g f' g' : ι → ℝ}

private theorem FamPos_cst (hD : ∀ i, 0 ≤ D i) {K : ℝ} (hK : 0 ≤ K) (h : ∀ i, |f i| ≤ K) : FamPos_Q D f f :=
  ⟨K, hK, fun i => ⟨h i, h i, by simpa using mul_nonneg hK (hD i)⟩⟩

private theorem FamPos_add (h : FamPos_Q D f g) (h' : FamPos_Q D f' g') :
    FamPos_Q D (fun i => f i + f' i) (fun i => g i + g' i) := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨K', hK', h'⟩ := h'
  refine ⟨K + K', by positivity, fun i => ?_⟩
  obtain ⟨a, b, c⟩ := h i
  obtain ⟨a', b', c'⟩ := h' i
  refine ⟨(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith), ?_⟩
  calc |f i + f' i - (g i + g' i)| = |(f i - g i) + (f' i - g' i)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

private theorem FamPos_mul (hD : ∀ i, 0 ≤ D i) (h : FamPos_Q D f g) (h' : FamPos_Q D f' g') :
    FamPos_Q D (fun i => f i * f' i) (fun i => g i * g' i) := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨K', hK', h'⟩ := h'
  refine ⟨2 * (K * K'), by positivity, fun i => ?_⟩
  obtain ⟨a, b, c⟩ := h i
  obtain ⟨a', b', c'⟩ := h' i
  have hKK := mul_nonneg hK hK'
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]; exact (mul_le_mul a a' (abs_nonneg _) hK).trans (by linarith)
  · rw [abs_mul]; exact (mul_le_mul b b' (abs_nonneg _) hK).trans (by linarith)
  · calc |f i * f' i - g i * g' i| = |f i * (f' i - g' i) + (f i - g i) * g' i| := by ring_nf
      _ ≤ |f i| * |f' i - g' i| + |f i - g i| * |g' i| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ K * (K' * D i) + (K * D i) * K' := add_le_add (mul_le_mul a c' (abs_nonneg _) hK)
          (mul_le_mul c b' (abs_nonneg _) (mul_nonneg hK (hD i)))
      _ = _ := by ring

private theorem FamPos_sq (hD : ∀ i, 0 ≤ D i) (h : FamPos_Q D f g) :
    FamPos_Q D (fun i => f i ^ 2) (fun i => g i ^ 2) := by
  simpa only [sq] using FamPos_mul hD h h

private theorem FamPos_lip (hD : ∀ i, 0 ≤ D i) {φ : ι → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h1 : ∀ i x, |φ i x| ≤ C)
    (h2 : ∀ i x y, |φ i x - φ i y| ≤ C * |x - y|) (h : FamPos_Q D f g) :
    FamPos_Q D (fun i => φ i (f i)) (fun i => φ i (g i)) := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨max C (C * K), le_max_of_le_left hC, fun i =>
    ⟨(h1 _ _).trans (le_max_left _ _), (h1 _ _).trans (le_max_left _ _), ?_⟩⟩
  calc _ ≤ C * |f i - g i| := h2 _ _ _
    _ ≤ C * (K * D i) := mul_le_mul_of_nonneg_left (h i).2.2 hC
    _ = (C * K) * D i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hD i)

private theorem FamPos_exp (hD : ∀ i, 0 ≤ D i) (h : FamPos_Q D f g) :
    FamPos_Q D (fun i => Real.exp (f i)) (fun i => Real.exp (g i)) := by
  obtain ⟨K, hK, h⟩ := h
  have hE := Real.exp_pos K
  refine ⟨Real.exp K * (1 + K), by positivity, fun i => ?_⟩
  obtain ⟨a, b, c⟩ := h i
  have h3 := (abs_le.1 a).2
  have h4 := (abs_le.1 b).2
  have h5 : Real.exp K ≤ Real.exp K * (1 + K) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.abs_exp]; exact (Real.exp_le_exp.2 h3).trans h5
  · rw [Real.abs_exp]; exact (Real.exp_le_exp.2 h4).trans h5
  · have h6 := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (s := Set.Iic K) (x := g i) (y := f i)
      (C := Real.exp K) (fun x _ => Real.differentiableAt_exp)
      (fun x hx => by rw [Real.deriv_exp, Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_exp.2 hx)
      (convex_Iic K) h4 h3
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h6
    calc _ ≤ Real.exp K * (K * D i) := h6.trans (mul_le_mul_of_nonneg_left c hE.le)
      _ ≤ _ := by nlinarith [mul_nonneg hE.le (hD i)]

private theorem FamPos_inv (hD : ∀ i, 0 ≤ D i) (h : FamPos_Q D f g) (hf : ∀ i, 1 / 2 ≤ f i) (hg : ∀ i, 1 / 2 ≤ g i) :
    FamPos_Q D (fun i => (f i)⁻¹) (fun i => (g i)⁻¹) := by
  obtain ⟨K, hK, h⟩ := h
  have key : ∀ x : ℝ, 1 / 2 ≤ x → 0 < x⁻¹ ∧ x⁻¹ ≤ 2 := fun x hx =>
    ⟨inv_pos.2 (by linarith), by simpa using inv_anti₀ (by norm_num) hx⟩
  refine ⟨2 + 4 * K, by positivity, fun i => ?_⟩
  obtain ⟨p1, p2⟩ := key _ (hf i)
  obtain ⟨q1, q2⟩ := key _ (hg i)
  have h1 : f i ≠ 0 := by linarith [hf i]
  have h2 : g i ≠ 0 := by linarith [hg i]
  refine ⟨by rw [abs_of_pos p1]; linarith, by rw [abs_of_pos q1]; linarith, ?_⟩
  have h3 : (f i)⁻¹ - (g i)⁻¹ = -((f i)⁻¹ * (g i)⁻¹) * (f i - g i) := by field_simp; ring
  rw [h3, abs_mul, abs_neg, abs_of_pos (mul_pos p1 q1)]
  calc _ ≤ (2 * 2) * (K * D i) := mul_le_mul (mul_le_mul p2 q2 q1.le (by norm_num)) (h i).2.2 (abs_nonneg _) (by norm_num)
    _ ≤ _ := by nlinarith [hD i]

private theorem FamPos_sqrt (hD : ∀ i, 0 ≤ D i) (h : FamPos_Q D f g) (hf : ∀ i, 1 / 4 ≤ f i) (hg : ∀ i, 1 / 4 ≤ g i) :
    FamPos_Q D (fun i => Real.sqrt (f i)) (fun i => Real.sqrt (g i)) := by
  obtain ⟨K, hK, h⟩ := h
  have key : ∀ x : ℝ, 1 / 4 ≤ x → |x| ≤ K → 1 / 2 ≤ Real.sqrt x ∧ |Real.sqrt x| ≤ 1 + K := fun x hx h => by
    refine ⟨Real.le_sqrt_of_sq_le (by linarith), ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [(abs_le.1 h).2]⟩
  refine ⟨1 + K, by positivity, fun i => ?_⟩
  obtain ⟨a, b, c⟩ := h i
  obtain ⟨p1, p2⟩ := key _ (hf i) a
  obtain ⟨q1, q2⟩ := key _ (hg i) b
  refine ⟨p2, q2, ?_⟩
  have h3 : f i - g i = (Real.sqrt (f i) + Real.sqrt (g i)) * (Real.sqrt (f i) - Real.sqrt (g i)) := by
    have h1 := Real.sq_sqrt (show 0 ≤ f i by linarith [hf i])
    have h2 := Real.sq_sqrt (show 0 ≤ g i by linarith [hg i])
    linear_combination -h1 + h2
  rw [h3, abs_mul, abs_of_pos (by linarith)] at c
  nlinarith [abs_nonneg (Real.sqrt (f i) - Real.sqrt (g i)), hD i]

end Q

/-! ### The laws -/

/-- `L(s)/s`. -/
private def FamPos_l (L : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0:ℝ)..1, deriv L (t * s)

private theorem FamPos_l_eq {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (h0 : L 0 = 0) (s : ℝ) : L s = s * FamPos_l L s := by
  have h1 : Continuous (deriv L) := (contDiff_infty_iff_deriv.1 hL).2.continuous
  have h2 := intervalIntegral.integral_deriv_eq_sub (f := L) (a := 0) (b := s)
    (fun x _ => (hL.differentiable (by simp)) x) (h1.intervalIntegrable _ _)
  have h3 := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1) (f := deriv L) s
  rw [FamPos_l, h3, zero_mul, one_mul, h2, h0, sub_zero]

private theorem FamPos_l_bd {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) {C : ℝ} (hC : 0 ≤ C) (h1 : ∀ s, |deriv L s| ≤ C)
    (h2 : ∀ s, |deriv (deriv L) s| ≤ C) (s s' : ℝ) :
    |FamPos_l L s| ≤ C ∧ |FamPos_l L s - FamPos_l L s'| ≤ C * |s - s'| := by
  have hL' := (contDiff_infty_iff_deriv.1 hL).2
  have hc : ∀ s, IntervalIntegrable (fun t => deriv L (t * s)) MeasureTheory.volume 0 1 := fun s =>
    (hL'.continuous.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  constructor
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (f := fun t => deriv L (t * s))
      (C := C) (fun t _ => h1 _)
    simpa [FamPos_l] using this
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun t => deriv L (t * s) - deriv L (t * s')) (C := C * |s - s'|) (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have h3 := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv L) (s := Set.univ) (x := t * s') (y := t * s)
          (C := C) (fun x _ => (hL'.differentiable (by simp)) x) (fun x _ => h2 x) convex_univ trivial trivial
        refine h3.trans (mul_le_mul_of_nonneg_left ?_ hC)
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
        exact mul_le_of_le_one_left (abs_nonneg _) ht.2)
    rw [intervalIntegral.integral_sub (hc _) (hc _)] at this
    simpa [FamPos_l] using this

private theorem FamPos_prim {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c a : ℝ) :
    ContDiff ℝ ∞ (fun x => c * ∫ s in (0:ℝ)..(x / a), f s) ∧
      ∀ x, deriv (fun x => c * ∫ s in (0:ℝ)..(x / a), f s) x = c * (f (x / a) / a) := by
  have h : ∀ x, HasDerivAt (fun x => ∫ s in (0:ℝ)..x, f s) (f x) x := fun x =>
    (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have h1 : ContDiff ℝ ∞ (fun x => ∫ s in (0:ℝ)..x, f s) := by
    refine contDiff_infty_iff_deriv.2 ⟨fun x => (h x).differentiableAt, ?_⟩
    rwa [show deriv (fun x => ∫ s in (0:ℝ)..x, f s) = f from funext fun x => (h x).deriv]
  refine ⟨contDiff_const.mul (h1.comp (contDiff_id.div_const a)), fun x => ?_⟩
  have h2 := ((h (x / a)).comp x ((hasDerivAt_id x).div_const a)).const_mul c
  rw [show (fun x => c * ∫ s in (0:ℝ)..(x / a), f s) = fun y => c * ((fun x => ∫ s in (0:ℝ)..x, f s) ∘ fun x => id x / a) y
    from rfl, h2.deriv]
  ring

/-! ### Pressure -/

/-- `(1 - 16e/5)^{1/2}`. -/
private def FamPos_σ (e : ℝ) : ℝ := Real.sqrt (1 - 16 * e / 5)

private def FamPos_U (e : ℝ) (S : Scaled) (p : Pt) : ℝ := e * (p.1 + p.2 ^ 2 - 3) / 2 + e ^ 2 * S.u2 p

/-- The part of `-2p/κ` of order `e²`, divided by `e²`. -/
private def FamPos_G (e : ℝ) (S : Scaled) (p : Pt) : ℝ :=
  Real.exp (2 * FamPos_U e S p) * p.1 * (S.χ p * FamPos_l S.L (p.1 * S.χ p)
      + (-1) * (e * S.α p * (FamPos_σ e * Real.sqrt (S.q2 e (p.1 * S.χ p))))) ^ 2 * (1 + e ^ 2 * S.bh p)⁻¹ ^ 2
    + (4 * (S.χ p + p.1 * dy S.χ p) ^ 2 + p.1 * dz S.χ p ^ 2) *
      Real.exp (2 * FamPos_U e S p + (-2) * (e ^ 2 * S.kh p)) * (1 + e ^ 2 * S.bh p)⁻¹ ^ 2
    + (-2) * (FamPos_σ e ^ 2 * S.B (p.1 * S.χ p)) * Real.exp ((-2) * FamPos_U e S p)

private theorem FamPos_alg {r σ g y χ l α e F Fi mi R X T B cy cz : ℝ} (hy : y ≠ 0) (hR : R ≠ 0) (hF : F ≠ 0)
    (hmi : mi ≠ 0) (hFi : F * Fi = 1) (hg : g ^ 2 * Fi = X * T + 2 * e ^ 2 * B * Fi) :
    -(-(-(r * σ * g)) ^ 2 / F + F * (r * e * (y * χ * l) + y * (e ^ 2 * α) * -(r * σ * g)) ^ 2 / (y * R ^ 2))
      - (4 * y * (r * e * (χ + y * cy)) * (r * e * (χ + y * cy)) + r * e * (y * cz) * (r * e * (y * cz)))
        / (mi⁻¹ * (y * R ^ 2)) - r ^ 2 * σ ^ 2
    = r ^ 2 * (σ ^ 2 * (X * T - 1) - e ^ 2 * (F * y * (χ * l + (-1) * (e * α * (σ * g))) ^ 2 * R⁻¹ ^ 2
      + (4 * (χ + y * cy) ^ 2 + y * cz ^ 2) * mi * R⁻¹ ^ 2 + (-2) * (σ ^ 2 * B) * Fi)) := by
  have h : Fi = F⁻¹ := eq_inv_of_mul_eq_one_right hFi
  have h1 : -(-(-(r * σ * g)) ^ 2 / F + F * (r * e * (y * χ * l) + y * (e ^ 2 * α) * -(r * σ * g)) ^ 2 / (y * R ^ 2))
      = r ^ 2 * σ ^ 2 * (g ^ 2 * Fi) - r ^ 2 * e ^ 2 * (F * y * (χ * l + (-1) * (e * α * (σ * g))) ^ 2 * R⁻¹ ^ 2) := by
    rw [h]; field_simp; ring
  have h2 : (4 * y * (r * e * (χ + y * cy)) * (r * e * (χ + y * cy)) + r * e * (y * cz) * (r * e * (y * cz)))
        / (mi⁻¹ * (y * R ^ 2)) = r ^ 2 * e ^ 2 * ((4 * (χ + y * cy) ^ 2 + y * cz ^ 2) * mi * R⁻¹ ^ 2) := by
    field_simp
  rw [h1, h2, hg]; ring

private theorem FamPos_c0 {e : ℝ} (he : 0 < e) : 0 < Scaled.c0 e := by
  unfold Scaled.c0; positivity

private theorem FamPos_epss {e : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 100) :
    Scaled.epss e = Real.sqrt (3 * e / (4 * Real.pi)) ^ 2 * FamPos_σ e ^ 2 ∧
    Real.sqrt (Scaled.epss e) = Real.sqrt (3 * e / (4 * Real.pi)) * FamPos_σ e ∧ 0 < Scaled.epss e := by
  have h1 : 0 < 3 * e / (4 * Real.pi) := by positivity
  have h2 : 0 < 1 - 16 * e / 5 := by linarith
  refine ⟨?_, ?_, mul_pos h1 h2⟩
  · rw [FamPos_σ, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]; rfl
  · rw [Scaled.epss, Real.sqrt_mul h1.le]; rfl

private theorem FamPos_q2 {S : Scaled} {e K : ℝ} (he : 0 < e) (hK : 1 ≤ K) (heK : e * K ≤ 1 / 100) (hτ : |S.τ| ≤ K)
    (hB : ∀ s, |S.B s| ≤ K) (s : ℝ) : 1 / 4 ≤ S.q2 e s := by
  have e1 : e ≤ 1 / 100 := by nlinarith
  have h1 := Real.add_one_le_exp (-2 * e)
  have hK0 : 0 ≤ e * K := by positivity
  have h2 : -(1 / 100) ≤ e ^ 2 * S.B s := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 (hB s)).1 (sq_nonneg e)
    nlinarith
  have h3 : -(1 / 100) ≤ e ^ 3 * S.τ := by
    have h4 := mul_le_mul_of_nonneg_left (abs_le.1 hτ).1 (by positivity : 0 ≤ e ^ 3)
    have h5 : e ^ 2 ≤ 1 := by nlinarith
    have h7 : e ^ 2 * (e * K) ≤ 1 * (1 / 100) := mul_le_mul h5 heK hK0 zero_le_one
    linarith [show e ^ 3 * -K = -(e ^ 2 * (e * K)) by ring]
  have h7 : (98 / 100) * (99 / 100) ≤ Real.exp (-2 * e) * (1 + e ^ 3 * S.τ) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos _).le
  unfold Scaled.q2
  linarith

section Data

variable {S : Scaled} {e : ℝ}

private theorem FamPos_smq {S : Scaled} (hB : ContDiff ℝ ∞ S.B) (hq : ∀ s, 1 / 4 ≤ S.q2 e s) :
    ContDiff ℝ ∞ (fun s => Real.sqrt (S.q2 e s)) := by
  refine ContDiff.sqrt ?_ fun s => by linarith [hq s]
  unfold Scaled.q2
  fun_prop

private theorem FamPos_ψ (he : 0 < e) (p : Pt) : (S.toData e).ψ p / Scaled.c0 e = p.1 * S.χ p := by
  have := (FamPos_c0 he).ne'
  show p.1 * (Scaled.c0 e * S.χ p) / Scaled.c0 e = _
  field_simp

private theorem FamPos_wt (he : 0 < e) (hB : ContDiff ℝ ∞ S.B) (hq : ∀ s, 1 / 4 ≤ S.q2 e s) (p : Pt) :
    (S.toData e).wt p = -(Real.sqrt (Scaled.epss e) * Real.sqrt (S.q2 e (p.1 * S.χ p))) := by
  have := (FamPos_c0 he).ne'
  have h := (FamPos_prim (FamPos_smq hB hq) (-(Real.sqrt (Scaled.epss e) * Scaled.c0 e)) (Scaled.c0 e)).2
    ((S.toData e).ψ p)
  rw [FamPos_ψ he] at h
  exact h.trans (by field_simp)

private theorem FamPos_wp (he : 0 < e) (hL : ContDiff ℝ ∞ S.L) (p : Pt) :
    (S.toData e).wp p = Scaled.c0 e * S.L (p.1 * S.χ p) := by
  have := (FamPos_c0 he).ne'
  have h := (FamPos_prim hL (Scaled.c0 e ^ 2) (Scaled.c0 e)).2 ((S.toData e).ψ p)
  rw [FamPos_ψ he] at h
  exact h.trans (by field_simp)

private theorem FamPos_dψ (hχ : ContDiff ℝ ∞ S.χ) (p : Pt) :
    dy (S.toData e).ψ p = Scaled.c0 e * (S.χ p + p.1 * dy S.χ p) ∧
    dz (S.toData e).ψ p = Scaled.c0 e * (p.1 * dz S.χ p) := by
  have h : HasFDerivAt (fun p : Pt => p.1 * (Scaled.c0 e * S.χ p)) _ p :=
    hasFDerivAt_fst.mul (((hχ.differentiable (by simp)) p).hasFDerivAt.const_mul (Scaled.c0 e))
  have h1 : (S.toData e).ψ = fun p : Pt => p.1 * (Scaled.c0 e * S.χ p) := rfl
  constructor
  · rw [dy, h1, h.fderiv]; simp [dy]; ring
  · rw [dz, h1, h.fderiv]; simp [dz]; ring

private theorem FamPos_twoP (he : 0 < e) (he1 : e ≤ 1 / 100) (hB : ContDiff ℝ ∞ S.B) (hL : ContDiff ℝ ∞ S.L)
    (hχ : ContDiff ℝ ∞ S.χ) (hL0 : S.L 0 = 0) (hq : ∀ s, 1 / 4 ≤ S.q2 e s) {p : Pt} (hp : 0 < p.1)
    (hR : 1 + e ^ 2 * S.bh p ≠ 0) :
    (S.toData e).twoP p = Real.sqrt (3 * e / (4 * Real.pi)) ^ 2 * (FamPos_σ e ^ 2 *
      (Real.exp (e * (1 - (p.1 + p.2 ^ 2)) - 2 * (e ^ 2 * S.u2 p)) * (1 + e ^ 3 * S.τ) - 1) - e ^ 2 * FamPos_G e S p) := by
  have hF : (S.toData e).F p = Real.exp (2 * FamPos_U e S p) := rfl
  have hm : (S.toData e).m p = (Real.exp (2 * FamPos_U e S p + (-2) * (e ^ 2 * S.kh p)))⁻¹ := by
    rw [← Real.exp_neg]
    show Real.exp (2 * (e ^ 2 * S.kh p) - 2 * FamPos_U e S p) = _
    congr 1; ring
  have hY : (S.toData e).Ysq p = p.1 * (1 + e ^ 2 * S.bh p) ^ 2 := rfl
  have hv : (S.toData e).v p = (S.toData e).wp p + p.1 * (e ^ 2 * S.α p) * (S.toData e).wt p := rfl
  have heps : (S.toData e).eps = Scaled.epss e := rfl
  obtain ⟨E1, E2, -⟩ := FamPos_epss he he1
  have hg : Real.sqrt (S.q2 e (p.1 * S.χ p)) ^ 2 * Real.exp ((-2) * FamPos_U e S p) =
      Real.exp (e * (1 - (p.1 + p.2 ^ 2)) - 2 * (e ^ 2 * S.u2 p)) * (1 + e ^ 3 * S.τ)
        + 2 * e ^ 2 * S.B (p.1 * S.χ p) * Real.exp ((-2) * FamPos_U e S p) := by
    rw [Real.sq_sqrt (by linarith [hq (p.1 * S.χ p)])]
    have : Real.exp (e * (1 - (p.1 + p.2 ^ 2)) - 2 * (e ^ 2 * S.u2 p)) =
        Real.exp (-2 * e) * Real.exp ((-2) * FamPos_U e S p) := by
      rw [← Real.exp_add]; congr 1; unfold FamPos_U; ring
    rw [this, Scaled.q2]; ring
  have key := FamPos_alg (r := Real.sqrt (3 * e / (4 * Real.pi))) (σ := FamPos_σ e) (l := FamPos_l S.L (p.1 * S.χ p))
    (α := S.α p) (χ := S.χ p) (cy := dy S.χ p) (cz := dz S.χ p) hp.ne' hR (Real.exp_pos (2 * FamPos_U e S p)).ne'
    (Real.exp_pos (2 * FamPos_U e S p + (-2) * (e ^ 2 * S.kh p))).ne'
    (by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero) hg
  rw [FamPos_G, ← key, Data.twoP, Data.ww, hv, FamPos_wt he hB hq, FamPos_wp he hL, gdot, (FamPos_dψ hχ p).1,
    (FamPos_dψ hχ p).2, hF, hm, hY, heps, E2, E1, FamPos_l_eq hL hL0 (p.1 * S.χ p)]
  rfl

end Data

/-! ### Uniform estimate -/

/-- Two points `(a,z)` and `(b,z)`, the second one on the sphere. -/
private structure FamPos_I (C K δ : ℝ) where
  (e : ℝ) (S : Scaled) (z a b : ℝ)
  he : 0 < e
  heK : e * K ≤ 1 / 100
  hS : S.Bounded δ C
  ha : 0 < a
  hab : a ≤ b
  hb : b + z ^ 2 = 1

private theorem FamPos_mvt {f : ℝ → ℝ} {K : ℝ} (hf : ContDiff ℝ ∞ f) (h : ∀ s, |deriv f s| ≤ K) (x y : ℝ) :
    |f x - f y| ≤ K * |x - y| :=
  Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Set.univ) (x := y) (y := x) (C := K)
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => h x) convex_univ trivial trivial

section Est

variable {C K δ : ℝ}

private theorem FamPos_smd {f : Pt → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dy f) ∧ ContDiff ℝ ∞ (dz f) :=
  ⟨(h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩

private theorem FamPos_line {f : Pt → ℝ} {p : Pt} (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s => f (s, p.2)) (dy f p) p.1 := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, p.2) : Pt)) (1, 0) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact HasFDerivAt.comp_hasDerivAt p.1 (h.hasFDerivAt) h1

private theorem FamPos_fieldK (hCK : C ≤ K) {f : FamPos_I C K δ → Pt → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ i, ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 → Scaled.Bd1 C (f i) p) :
    ∀ i, |f i (i.a, i.z)| ≤ K ∧ |f i (i.b, i.z)| ≤ K ∧ |f i (i.a, i.z) - f i (i.b, i.z)| ≤ K * (i.b - i.a) := by
  refine fun i => ⟨?_, ?_, ?_⟩
  · exact (h i (i.a, i.z) i.ha.le (by simpa using (add_le_add_left i.hab _).trans i.hb.le)).1.trans hCK
  · exact (h i (i.b, i.z) (i.ha.le.trans i.hab) i.hb.le).1.trans hCK
  · have := (convex_Icc i.a i.b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => f i (s, i.z))
      (f' := fun s => dy (f i) (s, i.z)) (C := K) (x := i.a) (y := i.b)
      (fun s _ => (FamPos_line (p := (s, i.z)) ((hf i).differentiable (by simp) _)).hasDerivWithinAt)
      (fun s hs => (h i (s, i.z) (i.ha.le.trans hs.1) (by
        have := i.hb; have := hs.2; show s + i.z ^ 2 ≤ 1; linarith)).2.1.trans hCK)
      (Set.left_mem_Icc.2 i.hab) (Set.right_mem_Icc.2 i.hab)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 i.hab), abs_sub_comm] at this
    exact this

private theorem FamPos_field (hK : 1 ≤ K) (hCK : C ≤ K) {f : FamPos_I C K δ → Pt → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ i, ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 → Scaled.Bd1 C (f i) p) :
    FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a) (fun i => f i (i.a, i.z)) (fun i => f i (i.b, i.z)) :=
  ⟨K, by linarith, FamPos_fieldK hCK hf h⟩

private theorem FamPos_e1 (hK : 1 ≤ K) {e : ℝ} (he : 0 < e) (heK : e * K ≤ 1 / 100) : e ≤ 1 / 100 := by nlinarith

private theorem FamPos_R (hK : 1 ≤ K) (hCK : C ≤ K) {e x : ℝ} (he : 0 < e) (heK : e * K ≤ 1 / 100) (hx : |x| ≤ C) :
    1 / 2 ≤ 1 + e ^ 2 * x := by
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 (hx.trans hCK)).1 (sq_nonneg e)
  have := FamPos_e1 hK he heK
  nlinarith

private theorem FamPos_QG (hK : 1 ≤ K) (hCK : C ≤ K) :
    FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a) (fun i => FamPos_G i.e i.S (i.a, i.z))
      (fun i => FamPos_G i.e i.S (i.b, i.z)) := by
  have hD : ∀ i : FamPos_I C K δ, 0 ≤ i.b - i.a := fun i => sub_nonneg.2 i.hab
  have hK0 : 0 ≤ K := by linarith
  have num : ∀ c : ℝ, FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a) (fun _ => c) (fun _ => c) := fun c =>
    FamPos_cst hD (abs_nonneg c) fun _ => le_rfl
  have e1 : ∀ i : FamPos_I C K δ, i.e ≤ 1 / 100 := fun i => FamPos_e1 hK i.he i.heK
  have hz : ∀ i : FamPos_I C K δ, i.z ^ 2 ≤ 1 := fun i => by linarith [i.ha, i.hab, i.hb]
  have ce : FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a) (fun i => i.e) (fun i => i.e) :=
    FamPos_cst hD zero_le_one fun i => by rw [abs_of_pos i.he]; linarith [e1 i]
  have ce2 := FamPos_sq hD ce
  have cz : FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a) (fun i => i.z ^ 2) (fun i => i.z ^ 2) :=
    FamPos_cst hD zero_le_one fun i => by rw [abs_of_nonneg (sq_nonneg _)]; exact hz i
  have cτ : FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a) (fun i => i.S.τ) (fun i => i.S.τ) :=
    FamPos_cst hD hK0 fun i => i.hS.bτ.trans hCK
  have cσ : FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a) (fun i => FamPos_σ i.e) (fun i => FamPos_σ i.e) :=
    FamPos_cst hD zero_le_one fun i => by
      rw [FamPos_σ, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 (by linarith [i.he])
  have hy : FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a) (fun i => i.a) (fun i => i.b) :=
    ⟨1, zero_le_one, fun i => by
      have := i.ha; have := i.hab; have := i.hb; have := sq_nonneg i.z
      refine ⟨by rw [abs_of_pos i.ha]; linarith, by rw [abs_of_nonneg (by linarith)]; linarith, ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (hD i), one_mul]⟩
  have hu := FamPos_field (δ := δ) hK hCK (f := fun i => i.S.u2) (fun i => i.hS.smu) fun i p h h' => (i.hS.fields p h h').1
  have hα := FamPos_field (δ := δ) hK hCK (f := fun i => i.S.α) (fun i => i.hS.smα) fun i p h h' => (i.hS.fields p h h').2.1
  have hb := FamPos_field (δ := δ) hK hCK (f := fun i => i.S.bh) (fun i => i.hS.smb)
    fun i p h h' => (i.hS.fields p h h').2.2.1
  have hk := FamPos_field (δ := δ) hK hCK (f := fun i => i.S.kh) (fun i => i.hS.smk)
    fun i p h h' => (i.hS.fields p h h').2.2.2.1
  have hχ := FamPos_field (δ := δ) hK hCK (f := fun i => i.S.χ) (fun i => i.hS.smχ)
    fun i p h h' => (i.hS.fields p h h').2.2.2.2.1
  have hχy := FamPos_field (δ := δ) hK hCK (f := fun i => dy i.S.χ) (fun i => (FamPos_smd i.hS.smχ).1)
    fun i p h h' => (i.hS.fields p h h').2.2.2.2.2.1
  have hχz := FamPos_field (δ := δ) hK hCK (f := fun i => dz i.S.χ) (fun i => (FamPos_smd i.hS.smχ).2)
    fun i p h h' => (i.hS.fields p h h').2.2.2.2.2.2
  have hs := FamPos_mul hD hy hχ
  have hB := FamPos_lip hD (φ := fun i => i.S.B) hK0 (fun i x => (i.hS.laws x).2.2.2.1.trans hCK)
    (fun i x y => FamPos_mvt i.hS.smB (fun s => (i.hS.laws s).2.2.2.2.trans hCK) x y) hs
  have hl := FamPos_lip hD (φ := fun i => FamPos_l i.S.L) hK0
    (fun i x => (FamPos_l_bd i.hS.smL hK0 (fun s => (i.hS.laws s).2.1.trans hCK)
      (fun s => (i.hS.laws s).2.2.1.trans hCK) x x).1)
    (fun i x y => (FamPos_l_bd i.hS.smL hK0 (fun s => (i.hS.laws s).2.1.trans hCK)
      (fun s => (i.hS.laws s).2.2.1.trans hCK) x y).2) hs
  have hq : FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a)
      (fun i => Real.sqrt (i.S.q2 i.e (i.a * i.S.χ (i.a, i.z)))) (fun i => Real.sqrt (i.S.q2 i.e (i.b * i.S.χ (i.b, i.z)))) := by
    have c1 : FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a) (fun i => i.e ^ 3) (fun i => i.e ^ 3) :=
      FamPos_cst hD zero_le_one fun i => by
        rw [abs_of_pos (pow_pos i.he 3)]; exact pow_le_one₀ i.he.le (by linarith [e1 i])
    have h := FamPos_add (FamPos_mul hD (FamPos_exp hD (FamPos_mul hD (num (-2)) ce)) (FamPos_add (num 1) (FamPos_mul hD c1 cτ)))
      (FamPos_mul hD (FamPos_mul hD (num 2) ce2) hB)
    have low : ∀ (i : FamPos_I C K δ) s, 1 / 4 ≤ i.S.q2 i.e s := fun i s =>
      FamPos_q2 i.he hK i.heK (i.hS.bτ.trans hCK) (fun s => (i.hS.laws s).2.2.2.1.trans hCK) s
    exact FamPos_sqrt hD h (fun i => low i _) (fun i => low i _)
  have hU : FamPos_Q (fun i : FamPos_I C K δ => i.b - i.a)
      (fun i => FamPos_U i.e i.S (i.a, i.z)) (fun i => FamPos_U i.e i.S (i.b, i.z)) := by
    have h := FamPos_add (FamPos_mul hD (FamPos_mul hD (num (1 / 2)) ce) (FamPos_add hy (FamPos_add cz (num (-3)))))
      (FamPos_mul hD ce2 hu)
    have h1 : ∀ (i : FamPos_I C K δ) (y : ℝ), FamPos_U i.e i.S (y, i.z) =
        1 / 2 * i.e * (y + (i.z ^ 2 + -3)) + i.e ^ 2 * i.S.u2 (y, i.z) := fun i y => by unfold FamPos_U; ring
    simp only [h1]
    exact h
  have hR := FamPos_inv hD (FamPos_add (num 1) (FamPos_mul hD ce2 hb))
    (fun i => FamPos_R hK hCK i.he i.heK (i.hS.glob _)) (fun i => FamPos_R hK hCK i.he i.heK (i.hS.glob _))
  have hR2 := FamPos_sq hD hR
  have t1 := FamPos_mul hD (FamPos_mul hD (FamPos_mul hD (FamPos_exp hD (FamPos_mul hD (num 2) hU)) hy)
    (FamPos_sq hD (FamPos_add (FamPos_mul hD hχ hl)
      (FamPos_mul hD (num (-1)) (FamPos_mul hD (FamPos_mul hD ce hα) (FamPos_mul hD cσ hq)))))) hR2
  have t2 := FamPos_mul hD (FamPos_mul hD (FamPos_add
    (FamPos_mul hD (num 4) (FamPos_sq hD (FamPos_add hχ (FamPos_mul hD hy hχy)))) (FamPos_mul hD hy (FamPos_sq hD hχz)))
    (FamPos_exp hD (FamPos_add (FamPos_mul hD (num 2) hU) (FamPos_mul hD (num (-2)) (FamPos_mul hD ce2 hk))))) hR2
  have t3 := FamPos_mul hD (FamPos_mul hD (num (-2)) (FamPos_mul hD (FamPos_sq hD cσ) hB))
    (FamPos_exp hD (FamPos_mul hD (num (-2)) hU))
  exact FamPos_add (FamPos_add t1 t2) t3

end Est

private theorem FamPos_final {e K K' d ua ub xa xb s w Ga Gb : ℝ} (he : 0 < e) (hK : 1 ≤ K) (heK : e * K ≤ 1 / 100)
    (heK' : e * (8 * (K' + 1)) ≤ 1) (hd : 0 ≤ d) (hxa : xa = e * d - 2 * (e ^ 2 * ua))
    (hxb : xb = -(2 * (e ^ 2 * ub))) (hu : |ua - ub| ≤ K * d) (hub : |ub| ≤ K) (hsw : 1 / 2 ≤ s * w)
    (hG : |Ga - Gb| ≤ K' * d) (h0 : s * (Real.exp xb * w - 1) - e ^ 2 * Gb = 0) :
    e ^ 2 * d ≤ s * (Real.exp xa * w - 1) - e ^ 2 * Ga := by
  have e1 := FamPos_e1 hK he heK
  have hed : 0 ≤ e * d := mul_nonneg he.le hd
  have h1 : 1 / 2 ≤ Real.exp xb := by
    have := Real.add_one_le_exp xb
    have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hub).2 (sq_nonneg e)
    nlinarith
  have h2 : e * d / 2 ≤ xa - xb := by
    have h3 := mul_le_mul_of_nonneg_left (abs_le.1 hu).2 (sq_nonneg e)
    have h4 : (e * K) * (e * d) ≤ 1 / 100 * (e * d) := mul_le_mul_of_nonneg_right heK hed
    rw [hxa, hxb]
    linarith [show e ^ 2 * (K * d) = (e * K) * (e * d) by ring]
  have h3 : e * d / 4 ≤ Real.exp xa - Real.exp xb := by
    have h4 : Real.exp xa = Real.exp xb * Real.exp (xa - xb) := by rw [← Real.exp_add]; congr 1; ring
    have h5 := Real.add_one_le_exp (xa - xb)
    have h6 : 1 / 2 * (e * d / 2) ≤ Real.exp xb * (Real.exp (xa - xb) - 1) :=
      mul_le_mul h1 (by linarith) (by linarith) (by linarith)
    rw [h4]; linarith
  have h4 : 1 / 2 * (e * d / 4) ≤ (s * w) * (Real.exp xa - Real.exp xb) := mul_le_mul hsw h3 (by linarith) (by linarith)
  have h5 : e ^ 2 * (Ga - Gb) ≤ 1 / 8 * (e * d) - e ^ 2 * d := by
    have h6 := mul_le_mul_of_nonneg_left (abs_le.1 hG).2 (sq_nonneg e)
    have h7 : (e * K') * (e * d) ≤ (1 / 8 - e) * (e * d) := mul_le_mul_of_nonneg_right (by linarith) hed
    linarith [show e ^ 2 * (K' * d) = (e * K') * (e * d) by ring]
  linarith [show s * (Real.exp xa * w - 1) - e ^ 2 * Ga - (s * (Real.exp xb * w - 1) - e ^ 2 * Gb)
    = (s * w) * (Real.exp xa - Real.exp xb) - e ^ 2 * (Ga - Gb) by ring]

/-- Lower bound of twice the pressure, uniform in the solution, for all small `e`. -/
theorem Scaled.twoP_lower (C δ : ℝ) : ∃ e2 > 0, ∀ e, 0 < e → e < e2 → ∀ S : Scaled,
    S.Bounded δ C → (S.toData e).Solves δ → ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 1 →
      3 * e / (4 * Real.pi) * e ^ 2 * (1 - p.1 - p.2 ^ 2) ≤ (S.toData e).twoP p := by
  obtain ⟨K, hK, hCK⟩ : ∃ K : ℝ, 1 ≤ K ∧ C ≤ K := ⟨max 1 C, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K', hK', hG⟩ := FamPos_QG (δ := δ) hK hCK
  refine ⟨min (1 / (100 * K)) (1 / (8 * (K' + 1))), by positivity, fun e he he2 S hS H => ?_⟩
  have heK : e * K ≤ 1 / 100 := by
    have := (lt_div_iff₀ (by positivity)).1 (he2.trans_le (min_le_left _ _))
    linarith
  have heK' : e * (8 * (K' + 1)) ≤ 1 := ((lt_div_iff₀ (by positivity)).1 (he2.trans_le (min_le_right _ _))).le
  have e1 := FamPos_e1 hK he heK
  have hq := FamPos_q2 he hK heK (hS.bτ.trans hCK) fun s => (hS.laws s).2.2.2.1.trans hCK
  have hR : ∀ p, 1 / 2 ≤ 1 + e ^ 2 * S.bh p := fun p => FamPos_R hK hCK he heK (hS.glob p)
  have hc := FamPos_c0 he
  obtain ⟨E1, -, E3⟩ := FamPos_epss he e1
  rintro ⟨a, z⟩ ha hρ
  simp only at ha hρ
  let i : FamPos_I C K δ := ⟨e, S, z, a, 1 - z ^ 2, he, heK, hS, ha, by linarith, by ring⟩
  have hb : 0 < 1 - z ^ 2 := by linarith
  have T := fun (p : Pt) (hp : 0 < p.1) => FamPos_twoP he e1 hS.smB hS.smL hS.smχ hS.L0 hq hp (by linarith [hR p])
  have hb0 := H.bp (1 - z ^ 2, z) hb (by ring)
  have hκ : 0 < Real.sqrt (3 * e / (4 * Real.pi)) ^ 2 := by positivity
  rw [T _ hb] at hb0
  rw [T _ ha]
  have hu := FamPos_fieldK (δ := δ) hCK (f := fun i => i.S.u2) (fun i => i.hS.smu)
    (fun i p h h' => (i.hS.fields p h h').1) i
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (FamPos_final he hK heK heK' (sub_nonneg.2 i.hab) (ua := S.u2 (a, z))
    (ub := S.u2 (1 - z ^ 2, z)) ?_ ?_ hu.2.2 hu.2.1 ?_ (hG i).2.2 ((mul_eq_zero.1 hb0).resolve_left hκ.ne')) hκ.le)
  · rw [Real.sq_sqrt (by positivity)]
    show _ = 3 * e / (4 * Real.pi) * (e ^ 2 * (1 - z ^ 2 - a))
    ring
  · show _ = e * (1 - z ^ 2 - a) - _
    ring
  · show e * (1 - (1 - z ^ 2 + z ^ 2)) - 2 * (e ^ 2 * S.u2 (1 - z ^ 2, z)) = _
    ring
  · rw [FamPos_σ, Real.sq_sqrt (by linarith)]
    have h3 : -(1 / 100) ≤ e ^ 3 * S.τ := by
      have h4 := mul_le_mul_of_nonneg_left (abs_le.1 (hS.bτ.trans hCK)).1 (by positivity : 0 ≤ e ^ 3)
      have h5 : e ^ 2 ≤ 1 := by nlinarith
      have h7 : e ^ 2 * (e * K) ≤ 1 * (1 / 100) := mul_le_mul h5 heK (by positivity) zero_le_one
      linarith [show e ^ 3 * -K = -(e ^ 2 * (e * K)) by ring]
    have h6 : (9 / 10 : ℝ) * (9 / 10) ≤ (1 - 16 * e / 5) * (1 + e ^ 3 * S.τ) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith

end

end KerrPerfectFluid
