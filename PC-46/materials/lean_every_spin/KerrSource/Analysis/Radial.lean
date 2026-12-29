import KerrSource.Analysis.CoreStatement

/-! # The inverse of the radial operators `4 (ρ g'' + κ g') + Λ g = t` on power series, uniformly in the mode

`κ = 1 + 2m + ν`. `q ≥ 1` is the radius at which the coefficients in `ρ` are measured. -/

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace ExB

/-- Coefficients of `4 (ρ g'' + κ g') + Λ g`. -/
def radOp (κ Λ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ := fun i => 4 * (i + 1) * (i + κ) * g (i + 1) + Λ * g i
/-- Coefficients of `g'`. -/
def Dr (g : ℕ → ℝ) : ℕ → ℝ := fun i => (i + 1) * g (i + 1)
/-- The solution with `g 0 = g0`. -/
def radSol (κ Λ : ℝ) (t : ℕ → ℝ) (g0 : ℝ) : ℕ → ℝ
  | 0 => g0
  | i + 1 => (t i - Λ * radSol κ Λ t g0 i) / (4 * (i + 1) * (i + κ))

private theorem rad_abs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

private theorem rad_step {κ : ℝ} (hκ : 0 < κ) (Λ : ℝ) (t : ℕ → ℝ) (g0 : ℝ) (i : ℕ) :
    4 * ((i : ℝ) + 1) * (i + κ) * radSol κ Λ t g0 (i + 1) = t i - Λ * radSol κ Λ t g0 i := by
  have h1 : (0:ℝ) < i + κ := by positivity
  have h2 : (0:ℝ) < (i:ℝ) + 1 := by positivity
  rw [radSol]; field_simp

private theorem rad_exp_hasSum (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private theorem rad_cmp {f u : ℕ → ℝ} {q U : ℝ} (hq : 0 < q) (hu : HasSum u U) (h : ∀ i, |f i| * q ^ i ≤ u i) :
    WS1 q f ∧ wn1 q f ≤ U := by
  have hs : WS1 q f := Summable.of_nonneg_of_le (fun i => by positivity) h hu.summable
  exact ⟨hs, (Summable.tsum_le_tsum h hs hu.summable).trans_eq hu.tsum_eq⟩

private theorem rad_shift {f v : ℕ → ℝ} {q V : ℝ} (hq : 0 < q) (hu : HasSum v V) (h0 : f 0 = 0)
    (h : ∀ i, |f (i + 1)| * q ^ (i + 1) ≤ v i) : WS1 q f ∧ wn1 q f ≤ V := by
  have hs1 : Summable fun i => |f (i + 1)| * q ^ (i + 1) :=
    Summable.of_nonneg_of_le (fun i => by positivity) h hu.summable
  have hs : WS1 q f := (summable_nat_add_iff 1).mp hs1
  have h1 : wn1 q f = |f 0| * q ^ 0 + ∑' i, |f (i + 1)| * q ^ (i + 1) := hs.tsum_eq_zero_add
  refine ⟨hs, ?_⟩
  rw [h1, h0, abs_zero, zero_mul, zero_add]
  exact (Summable.tsum_le_tsum h hs1 hu.summable).trans_eq hu.tsum_eq

/-- One step of the recursion, in the weighted norm. -/
private theorem rad_abs_step {κ q Λ : ℝ} (hκ : 0 < κ) (hq : 0 < q) (hΛ : 0 ≤ Λ) (t : ℕ → ℝ) (g0 : ℝ) (i : ℕ) :
    |radSol κ Λ t g0 (i + 1)| * q ^ (i + 1) * (i + 1) ≤
      q / (4 * κ) * (|t i| * q ^ i + Λ * (|radSol κ Λ t g0 i| * q ^ i)) := by
  have h := congrArg abs (rad_step hκ Λ t g0 i)
  have h1 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * ((i:ℝ) + 1) * (i + κ))] at h
  have h2 : |t i - Λ * radSol κ Λ t g0 i| ≤ |t i| + Λ * |radSol κ Λ t g0 i| := by
    refine (rad_abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hΛ]
  set X := |radSol κ Λ t g0 (i + 1)| with hX
  have hX0 : 0 ≤ X := abs_nonneg _
  have h3 : 4 * κ * (((i:ℝ) + 1) * X) ≤ |t i| + Λ * |radSol κ Λ t g0 i| := by
    refine le_trans ?_ (h.le.trans h2)
    have : 0 ≤ (i:ℝ) * (((i:ℝ) + 1) * X) := by positivity
    nlinarith
  have h4 : ((i:ℝ) + 1) * X ≤ (|t i| + Λ * |radSol κ Λ t g0 i|) / (4 * κ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ q ^ (i + 1))
  calc _ = ((i:ℝ) + 1) * X * q ^ (i + 1) := by ring
    _ ≤ _ := h5
    _ = _ := by rw [pow_succ]; ring

theorem radOp_radSol {κ : ℝ} (hκ : 0 < κ) (Λ : ℝ) (t : ℕ → ℝ) (g0 : ℝ) : radOp κ Λ (radSol κ Λ t g0) = t := by
  funext i
  have h := rad_step hκ Λ t g0 i
  unfold radOp
  linarith

/-- Conversely the operator and `g 0` determine `g`. -/
theorem radSol_unique {κ : ℝ} (hκ : 0 < κ) (Λ : ℝ) (g : ℕ → ℝ) : g = radSol κ Λ (radOp κ Λ g) (g 0) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := rad_step hκ Λ (radOp κ Λ g) (g 0) i
    rw [← ih] at h
    have h1 : (0:ℝ) < i + κ := by positivity
    have h2 : (4 * ((i : ℝ) + 1) * (i + κ)) ≠ 0 := by positivity
    refine mul_left_cancel₀ h2 (Eq.trans ?_ h.symm)
    unfold radOp; ring

/-- `Λ = 0`: the derivative gains `1/κ`. -/
theorem Dr_le {κ q : ℝ} (hκ : 0 < κ) (hq : 0 < q) {g : ℕ → ℝ} (h : WS1 q (radOp κ 0 g)) :
    WS1 q (Dr g) ∧ wn1 q (Dr g) ≤ wn1 q (radOp κ 0 g) / (4 * κ) := by
  rw [div_eq_mul_inv]
  refine rad_cmp hq (h.hasSum.mul_right _) fun i => ?_
  have h1 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have h2 : radOp κ 0 g i = 4 * (i + κ) * Dr g i := by unfold radOp Dr; ring
  have h3 : |Dr g i| ≤ |radOp κ 0 g i| * (4 * κ)⁻¹ := by
    rw [h2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * (i + κ)), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg h1 (abs_nonneg (Dr g i))]
  calc _ ≤ |radOp κ 0 g i| * (4 * κ)⁻¹ * q ^ i := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-- The coefficients are controlled by the value at `ρ = 1` and the derivative. -/
theorem wn1_le_boundary {q : ℝ} (hq : 1 ≤ q) {g : ℕ → ℝ} (h : WS1 q (Dr g)) :
    WS1 q g ∧ wn1 q g ≤ |ev1 g 1| + 2 * q * wn1 q (Dr g) := by
  have hq0 : 0 < q := by linarith
  have hb : ∀ i, |g (i + 1)| * q ^ (i + 1) ≤ q * (|Dr g i| * q ^ i) := fun i => by
    have h1 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have h2 : |g (i + 1)| ≤ |Dr g i| := by
      unfold Dr
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1)]
      nlinarith [mul_nonneg h1 (abs_nonneg (g (i + 1)))]
    calc _ = q * (|g (i + 1)| * q ^ i) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr
  have hD : HasSum (fun i => q * (|Dr g i| * q ^ i)) (q * wn1 q (Dr g)) := h.hasSum.mul_left q
  have hs1 : Summable fun i => |g (i + 1)| * q ^ (i + 1) :=
    Summable.of_nonneg_of_le (fun i => by positivity) hb hD.summable
  have hs : WS1 q g := (summable_nat_add_iff 1).mp hs1
  have h1 : wn1 q g = |g 0| * q ^ 0 + ∑' i, |g (i + 1)| * q ^ (i + 1) := hs.tsum_eq_zero_add
  have h2 : ∑' i, |g (i + 1)| * q ^ (i + 1) ≤ q * wn1 q (Dr g) :=
    (Summable.tsum_le_tsum hb hs1 hD.summable).trans_eq hD.tsum_eq
  have h3 : ∀ i, ‖g i * 1 ^ i‖ ≤ |g i| * q ^ i := fun i => by
    rw [one_pow, mul_one, Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hq)
  have hs2 : Summable fun i => g i * 1 ^ i := Summable.of_norm_bounded hs h3
  have h4 : ev1 g 1 = g 0 * 1 ^ 0 + ∑' i, g (i + 1) * 1 ^ (i + 1) := hs2.tsum_eq_zero_add
  have h5 : ‖∑' i, g (i + 1) * 1 ^ (i + 1)‖ ≤ q * wn1 q (Dr g) :=
    tsum_of_norm_bounded hD fun i => (h3 (i + 1)).trans (hb i)
  rw [Real.norm_eq_abs] at h5
  have h6 : |g 0| ≤ |ev1 g 1| + |∑' i, g (i + 1) * 1 ^ (i + 1)| := by
    have : g 0 = ev1 g 1 - ∑' i, g (i + 1) * 1 ^ (i + 1) := by rw [h4]; ring
    calc |g 0| = |ev1 g 1 - ∑' i, g (i + 1) * 1 ^ (i + 1)| := by rw [← this]
      _ ≤ _ := rad_abs_sub _ _
  refine ⟨hs, ?_⟩
  rw [h1, pow_zero, mul_one]
  linarith

/-- `Λ ≠ 0`, particular solution. -/
theorem radSol_zero_le {κ q Λ : ℝ} (hκ : 0 < κ) (hq : 0 < q) (hΛ : 0 ≤ Λ) {t : ℕ → ℝ} (ht : WS1 q t) :
    WS1 q (radSol κ Λ t 0) ∧ wn1 q (radSol κ Λ t 0) ≤ q / (4 * κ) * Real.exp (Λ * q / (4 * κ)) * wn1 q t := by
  set c := q / (4 * κ) with hc
  have hc0 : 0 < c := by positivity
  have hx : Λ * q / (4 * κ) = Λ * c := by rw [hc]; ring
  rw [hx]
  set x := Λ * c with hxd
  have hx0 : 0 ≤ x := by positivity
  set T : ℕ → ℝ := fun i => |t i| * q ^ i with hT
  set e : ℕ → ℝ := fun k => x ^ k / (k.factorial : ℝ) with he
  have hT0 : ∀ i, 0 ≤ T i := fun i => by positivity
  have he0 : ∀ i, 0 ≤ e i := fun i => by positivity
  have hes : ∀ k, x * e k = (k + 1) * e (k + 1) := fun k => by
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (k:ℝ) + 1 ≠ 0 := by positivity
    simp only [he, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  set S : ℕ → ℝ := fun i => ∑ l ∈ Finset.range (i + 1), T l * e (i - l) with hS
  have key : ∀ i, |radSol κ Λ t 0 (i + 1)| * q ^ (i + 1) ≤ c * S i := by
    intro i
    induction i with
    | zero =>
      have h := rad_abs_step hκ hq hΛ t 0 0
      have h0 : radSol κ Λ t 0 0 = 0 := rfl
      have hS0 : S 0 = T 0 := by simp [hS, he]
      rw [h0, abs_zero, zero_mul, mul_zero, add_zero] at h
      rw [hS0]
      simpa [hT, hc] using h
    | succ i ih =>
      have h := rad_abs_step hκ hq hΛ t 0 (i + 1)
      have hS1 : S (i + 1) = ∑ l ∈ Finset.range (i + 1), T l * e (i + 1 - l) + T (i + 1) := by
        simp only [hS]
        rw [Finset.sum_range_succ]
        simp [he]
      have hS2 : x * S i ≤ (i + 2) * ∑ l ∈ Finset.range (i + 1), T l * e (i + 1 - l) := by
        simp only [hS]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have h1 : i + 1 - l = i - l + 1 := by omega
        have h2 : ((i - l : ℕ) : ℝ) ≤ i := by exact_mod_cast Nat.sub_le i l
        have h3 : 0 ≤ T l * e (i - l + 1) := mul_nonneg (hT0 _) (he0 _)
        rw [h1]
        calc x * (T l * e (i - l)) = T l * (x * e (i - l)) := by ring
          _ = (((i - l : ℕ) : ℝ) + 1) * (T l * e (i - l + 1)) := by rw [hes]; ring
          _ ≤ (i + 2) * (T l * e (i - l + 1)) := by nlinarith
      have h4 : (0:ℝ) < (i:ℝ) + 2 := by positivity
      have h5 : |radSol κ Λ t 0 (i + 1 + 1)| * q ^ (i + 1 + 1) * (i + 2) ≤ c * S (i + 1) * (i + 2) := by
        calc _ = |radSol κ Λ t 0 (i + 1 + 1)| * q ^ (i + 1 + 1) * (((i + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
          _ ≤ c * (T (i + 1) + Λ * (|radSol κ Λ t 0 (i + 1)| * q ^ (i + 1))) := h
          _ ≤ c * (T (i + 1) + Λ * (c * S i)) := by gcongr
          _ = c * (T (i + 1) + x * S i) := by rw [hxd]; ring
          _ ≤ c * ((i + 2) * T (i + 1) + (i + 2) * ∑ l ∈ Finset.range (i + 1), T l * e (i + 1 - l)) := by
            have h1 : (0:ℝ) ≤ i := Nat.cast_nonneg i
            have : T (i + 1) ≤ (i + 2) * T (i + 1) := by nlinarith [hT0 (i + 1), mul_nonneg h1 (hT0 (i + 1))]
            gcongr
          _ = _ := by rw [hS1]; ring
      exact le_of_mul_le_mul_right h5 h4
  have hTn : Summable fun i => ‖T i‖ := by
    refine ht.congr fun i => ?_
    rw [Real.norm_of_nonneg (hT0 i)]
  have hen : Summable fun i => ‖e i‖ := by
    refine (rad_exp_hasSum x).summable.congr fun i => ?_
    rw [Real.norm_of_nonneg (he0 i)]
  have hSs : Summable S := (summable_norm_sum_mul_range_of_summable_norm hTn hen).of_norm
  have hSt : ∑' i, S i = wn1 q t * Real.exp x := by
    have h := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hTn hen
    rw [(rad_exp_hasSum x).tsum_eq] at h
    exact h.symm
  have hu : HasSum (fun i => c * S i) (c * (wn1 q t * Real.exp x)) := by
    rw [← hSt]; exact hSs.hasSum.mul_left c
  obtain ⟨h1, h2⟩ := rad_shift (f := radSol κ Λ t 0) hq hu rfl key
  exact ⟨h1, h2.trans_eq (by ring)⟩

private theorem rad_hom_term {κ q Λ : ℝ} (hκ : 0 < κ) (hq : 0 < q) (hΛ : 0 ≤ Λ) (i : ℕ) :
    |radSol κ Λ 0 1 i| * q ^ i ≤ (Λ * q / (4 * κ)) ^ i / (i.factorial : ℝ) := by
  induction i with
  | zero => simp [radSol]
  | succ i ih =>
    have h := rad_abs_step hκ hq hΛ 0 1 i
    have h4 : (0:ℝ) < (i:ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_right (h.trans ?_) h4
    have hf : (i.factorial : ℝ) ≠ 0 := by positivity
    simp only [Pi.zero_apply, abs_zero, zero_mul, zero_add]
    calc _ = Λ * q / (4 * κ) * (|radSol κ Λ 0 1 i| * q ^ i) := by ring
      _ ≤ Λ * q / (4 * κ) * ((Λ * q / (4 * κ)) ^ i / (i.factorial : ℝ)) := by gcongr
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (Λ * q / (4 * κ)) i]
        field_simp

/-- `Λ ≠ 0`, homogeneous solution; it is `Φ_κ(Λ ρ / 4)` of `KerrSource/Bridge/Scaled.lean`. -/
theorem radSol_hom_le {κ q Λ : ℝ} (hκ : 0 < κ) (hq : 0 < q) (hΛ : 0 ≤ Λ) :
    WS1 q (radSol κ Λ 0 1) ∧ wn1 q (radSol κ Λ 0 1) ≤ Real.exp (Λ * q / (4 * κ)) := by
  exact rad_cmp hq (rad_exp_hasSum _) (rad_hom_term hκ hq hΛ)

theorem ev1_radSol_hom {κ Λ : ℝ} (hκ : 0 < κ) (ρ : ℝ) : ev1 (radSol κ Λ 0 1) ρ = Analytic.Phi κ (Λ / 4 * ρ) := by
  have h : ∀ i : ℕ, radSol κ Λ 0 1 i = (-(Λ / 4)) ^ i / (i.factorial * (ascPochhammer ℝ i).eval κ) := by
    intro i
    induction i with
    | zero => simp [radSol]
    | succ i ih =>
      have h1 : (0:ℝ) < i + κ := by positivity
      have h2 : (0:ℝ) < (i:ℝ) + 1 := by positivity
      have h3 : 0 < (ascPochhammer ℝ i).eval κ := ascPochhammer_pos i κ hκ
      have h4 : (i.factorial : ℝ) ≠ 0 := by positivity
      have h5 : κ + (i:ℝ) ≠ 0 := by positivity
      rw [radSol, ih, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
        Pi.zero_apply, add_comm (i:ℝ) κ]
      field_simp
      ring
  unfold ev1 Analytic.Phi
  refine tsum_congr fun i => ?_
  rw [h, ← neg_mul, mul_pow]
  ring

/-- Coefficients of `Phi c`. -/
private def rad_co (c : ℝ) : ℕ → ℝ := radSol c 4 0 1

private theorem rad_co_bound {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (i : ℕ) :
    |rad_co c i| * R ^ i ≤ (R / c) ^ i / (i.factorial : ℝ) := by
  have h := rad_hom_term hc hR (by norm_num : (0:ℝ) ≤ 4) i
  rwa [mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)] at h

private theorem rad_co_WS {c R : ℝ} (hc : 0 < c) (hR : 0 < R) : WS1 R (rad_co c) :=
  (rad_cmp hR (rad_exp_hasSum _) (rad_co_bound hc hR)).1

private theorem rad_hasSum {c : ℝ} (hc : 0 < c) (s : ℝ) : HasSum (fun i => rad_co c i * s ^ i) (Analytic.Phi c s) := by
  have h : Summable fun i => rad_co c i * s ^ i := by
    refine Summable.of_norm_bounded (rad_co_WS hc (by positivity : 0 < |s| + 1)) fun i => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    gcongr
    linarith
  have h1 : ev1 (rad_co c) s = Analytic.Phi c s := by
    have := ev1_radSol_hom (Λ := 4) hc s
    rwa [div_self (by norm_num : (4:ℝ) ≠ 0), one_mul] at this
  rw [← h1]; exact h.hasSum

private theorem rad_co_step {c : ℝ} (hc : 0 < c) (i : ℕ) : ((i:ℝ) + 1) * (i + c) * rad_co c (i + 1) = - rad_co c i := by
  have h := rad_step hc 4 0 1 i
  simp only [Pi.zero_apply] at h
  unfold rad_co
  linarith

private theorem rad_co_shift {c : ℝ} (hc : 0 < c) (i : ℕ) : ((i:ℝ) + c) * rad_co (c + 1) i = c * rad_co c i := by
  induction i with
  | zero => simp [rad_co, radSol]
  | succ i ih =>
    have h1 := rad_co_step hc i
    have h2 := rad_co_step (by positivity : 0 < c + 1) i
    have h3 : ((i:ℝ) + 1) * (i + c) ≠ 0 := by positivity
    refine mul_left_cancel₀ h3 ?_
    push_cast
    linear_combination (i + c) * h2 - ih - c * h1

private theorem rad_co_deriv {c : ℝ} (hc : 0 < c) (i : ℕ) : ((i:ℝ) + 1) * rad_co c (i + 1) = - (1 / c) * rad_co (c + 1) i := by
  have h1 := rad_co_step hc i
  have h2 := rad_co_shift hc i
  have h3 : (i:ℝ) + c ≠ 0 := by positivity
  refine mul_left_cancel₀ h3 ?_
  calc _ = - rad_co c i := by linear_combination h1
    _ = - (1 / c) * (c * rad_co c i) := by field_simp
    _ = _ := by rw [← h2]; ring

/-- Contiguity. -/
private theorem rad_contig {c : ℝ} (hc : 0 < c) (s : ℝ) :
    Analytic.Phi c s - Analytic.Phi (c + 1) s = - (s / (c * (c + 1))) * Analytic.Phi (c + 1 + 1) s := by
  have hc1 : 0 < c + 1 := by positivity
  have h1 := (rad_hasSum hc s).sub (rad_hasSum hc1 s)
  have h2 := (rad_hasSum (by positivity : 0 < c + 1 + 1) s).mul_left (- (s / (c * (c + 1))))
  have h3 := (hasSum_nat_add_iff' 1).mpr h1
  have h0 : ∀ b, rad_co b 0 = 1 := fun b => rfl
  simp only [Finset.sum_range_one, h0, pow_zero, sub_self, sub_zero] at h3
  refine h3.unique (h2.congr_fun ?_)
  intro i
  have h4 := rad_co_shift hc (i + 1)
  have h5 := rad_co_deriv hc1 i
  push_cast at h4
  have h6 : rad_co c (i + 1) - rad_co (c + 1) (i + 1) = - (1 / (c * (c + 1))) * rad_co (c + 1 + 1) i := by
    refine mul_left_cancel₀ hc.ne' ?_
    calc _ = ((i:ℝ) + 1) * rad_co (c + 1) (i + 1) := by linear_combination -h4
      _ = _ := by rw [h5]; field_simp
  calc _ = (rad_co c (i + 1) - rad_co (c + 1) (i + 1)) * s ^ (i + 1) := by ring
    _ = _ := by rw [h6, pow_succ]; ring

private theorem rad_hasDerivAt {c : ℝ} (hc : 0 < c) (s : ℝ) :
    HasDerivAt (Analytic.Phi c) (- (1 / c) * Analytic.Phi (c + 1) s) s := by
  have hc1 : 0 < c + 1 := by positivity
  set R := |s| + 1 with hR
  have hR0 : 0 < R := by positivity
  have hfun : Analytic.Phi c = fun y => ∑' i, rad_co c i * y ^ i := funext fun y => (rad_hasSum hc y).tsum_eq.symm
  have hu : Summable fun i : ℕ => |rad_co c i| * (i * R ^ (i - 1)) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine ((rad_co_WS hc1 hR0).mul_left (1 / c)).congr fun i => ?_
    have h := congrArg abs (rad_co_deriv hc i)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1),
      abs_of_pos (by positivity : 0 < 1 / c)] at h
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination -(R ^ i) * h
  have hs : HasSum (fun i : ℕ => rad_co c i * (i * s ^ (i - 1))) (- (1 / c) * Analytic.Phi (c + 1) s) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    refine ((rad_hasSum hc1 s).mul_left (- (1 / c))).congr_fun fun i => ?_
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination (s ^ i) * rad_co_deriv hc i
  have hmem : s ∈ Set.Ioo (-R) R := by
    constructor
    · linarith [neg_abs_le s]
    · linarith [le_abs_self s]
  rw [hfun, ← hs.tsum_eq]
  refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => (hasDerivAt_pow i y).const_mul (rad_co c i)) (fun i y hy => ?_) hmem (rad_hasSum hc s).summable hmem
  have hy' : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  gcongr

/-- `(s ^ c Φ_{c+1})' = c s ^ (c-1) Φ_c`: positivity moves up. -/
private theorem rad_pos_up {c t : ℝ} (hc : 0 < c) (h : ∀ s ∈ Set.Ioo 0 t, 0 < Analytic.Phi c s) :
    ∀ s ∈ Set.Ioc 0 t, 0 < Analytic.Phi (c + 1) s := by
  have hc1 : 0 < c + 1 := by positivity
  have hd : ∀ s, 0 < s → HasDerivAt (fun s => s ^ c * Analytic.Phi (c + 1) s) (c * s ^ (c - 1) * Analytic.Phi c s) s := by
    intro s hs
    refine ((Real.hasDerivAt_rpow_const (p := c) (Or.inl hs.ne')).mul (rad_hasDerivAt hc1 s)).congr_deriv ?_
    have h1 := rad_contig hc s
    have h2 : s ^ c = s ^ (c - 1) * s := by rw [Real.rpow_sub_one hs.ne']; field_simp
    rw [h2]
    have h3 : Analytic.Phi c s = Analytic.Phi (c + 1) s - s / (c * (c + 1)) * Analytic.Phi (c + 1 + 1) s := by linarith
    rw [h3]
    field_simp
    ring
  have hcont : Continuous fun s => s ^ c * Analytic.Phi (c + 1) s :=
    (Real.continuous_rpow_const hc.le).mul
      (continuous_iff_continuousAt.mpr fun s => (rad_hasDerivAt hc1 s).continuousAt)
  have hm : StrictMonoOn (fun s => s ^ c * Analytic.Phi (c + 1) s) (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) hcont.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s hs.1).deriv]
    have := h s hs
    have := Real.rpow_pos_of_pos hs.1 (c - 1)
    positivity
  intro s hs
  have h1 := hm (Set.left_mem_Icc.mpr (hs.1.le.trans hs.2)) (Set.Ioc_subset_Icc_self hs) hs.1
  simp only [Real.zero_rpow hc.ne', zero_mul] at h1
  exact pos_of_mul_pos_right h1 (Real.rpow_nonneg hs.1.le c)

private theorem rad_near {c s : ℝ} (hs : 0 < s) (hc : 3 * s ≤ c) : 1 / 2 ≤ Analytic.Phi c s := by
  have hc0 : 0 < c := by linarith
  have h1 := (hasSum_nat_add_iff' 1).mpr (rad_hasSum hc0 s)
  have h2 := (hasSum_nat_add_iff' 1).mpr (rad_exp_hasSum (s / c))
  have h0 : rad_co c 0 = 1 := rfl
  simp only [Finset.sum_range_one, h0, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h1 h2
  have h3 := tsum_of_norm_bounded h2 (f := fun i => rad_co c (i + 1) * s ^ (i + 1)) fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hs _)]
    exact rad_co_bound hc0 hs (i + 1)
  rw [h1.tsum_eq, Real.norm_eq_abs] at h3
  have h4 : s / c ≤ 1 / 3 := by rw [div_le_div_iff₀ hc0 (by norm_num)]; linarith
  have h5 : Real.exp (s / c) ≤ 3 / 2 := by
    have h6 := Real.add_one_le_exp (-(s / c))
    have h7 : Real.exp (s / c) * Real.exp (-(s / c)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (s / c)]
  linarith [(abs_le.mp h3).1]

private theorem rad_ne_52 {t : ℝ} (ht : Analytic.IsT1 t) : Analytic.Phi (5 / 2) t ≠ 0 := by
  intro h0
  have h : ∀ m : ℕ, Analytic.Phi (5 / 2 + m) t = 0 ∧ Analytic.Phi (5 / 2 + m + 1) t = 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simpa using h0, ?_⟩
      have h1 : (5 / 2 + ((0:ℕ):ℝ) + 1 : ℝ) = 7 / 2 := by norm_num
      rw [h1]; exact ht.2.1
    | succ m ih =>
      have hc : (0:ℝ) < 5 / 2 + m := by positivity
      have h1 := rad_contig hc t
      rw [ih.1, ih.2, sub_zero] at h1
      have h2 : -(t / ((5 / 2 + (m:ℝ)) * (5 / 2 + m + 1))) ≠ 0 := by
        have := ht.1
        exact neg_ne_zero.mpr (by positivity)
      have h3 : (5 / 2 + ((m + 1 : ℕ) : ℝ) : ℝ) = 5 / 2 + m + 1 := by push_cast; ring
      rw [h3]
      exact ⟨ih.2, (mul_eq_zero.mp h1.symm).resolve_left h2⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (3 * t)
  have h1 := rad_near ht.1 (by linarith : 3 * t ≤ 5 / 2 + (m:ℝ))
  rw [(h m).1] at h1
  norm_num at h1

private theorem rad_pos_all {t : ℝ} (ht : Analytic.IsT1 t) (m : ℕ) : ∀ s ∈ Set.Ioc 0 t, 0 < Analytic.Phi (7 / 2 + m + 1) s := by
  induction m with
  | zero =>
    have := rad_pos_up (c := 7 / 2) (t := t) (by norm_num) fun s hs => ht.2.2 s hs.1.le hs.2
    simpa using this
  | succ m ih =>
    have := rad_pos_up (c := 7 / 2 + m + 1) (t := t) (by positivity) fun s hs => ih s (Set.Ioo_subset_Ioc_self hs)
    have h3 : (7 / 2 + ((m + 1 : ℕ) : ℝ) : ℝ) = 7 / 2 + m + 1 := by push_cast; ring
    rwa [h3]

private theorem rad_fin_min {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (N : ℕ) : ∃ c0 > 0, ∀ n < N, c0 ≤ a n := by
  induction N with
  | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ N ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨min c (a N), lt_min hc (ha N), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h1 | h1
    · exact (min_le_left _ _).trans (h n h1)
    · rw [h1]; exact min_le_right _ _

/-- The homogeneous solutions do not vanish on the surface, uniformly in the mode. -/
theorem Phi_lower {t : ℝ} (ht : Analytic.IsT1 t) : ∃ c0 > 0, ∀ n : ℕ, c0 ≤ |Analytic.Phi (2 * n + 5 / 2) t| := by
  have hpos : ∀ n : ℕ, 0 < |Analytic.Phi (2 * n + 5 / 2) t| := by
    intro n
    rw [abs_pos]
    cases n with
    | zero => simpa using rad_ne_52 ht
    | succ k =>
      have h := rad_pos_all ht (2 * k) t ⟨ht.1, le_refl t⟩
      have h3 : (2 * ((k + 1 : ℕ) : ℝ) + 5 / 2 : ℝ) = 7 / 2 + ((2 * k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h3]; exact h.ne'
  obtain ⟨N, hN⟩ := exists_nat_ge (3 * t)
  obtain ⟨c, hc, h⟩ := rad_fin_min hpos N
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (min_le_left _ _).trans (h n hn)
  · have h1 : (N:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact (min_le_right _ _).trans ((rad_near ht.1 (by linarith)).trans (le_abs_self _))

private theorem rad_lin (κ Λ : ℝ) (t : ℕ → ℝ) (g0 : ℝ) (i : ℕ) :
    radSol κ Λ t g0 i = radSol κ Λ t 0 i + g0 * radSol κ Λ 0 1 i := by
  induction i with
  | zero => simp [radSol]
  | succ i ih => simp only [radSol, Pi.zero_apply]; rw [ih]; ring

/-- The Dirichlet problem on one mode for `Lap_5 + λ²`, uniformly in the mode. -/
theorem radial_dirichlet {t q : ℝ} (ht : Analytic.IsT1 t) (hq : 1 ≤ q) : ∃ C > 0, ∀ (n : ℕ) (g : ℕ → ℝ),
    WS1 q g → WS1 q (radOp (2 * n + 5 / 2) (4 * t) g) → ev1 g 1 = 0 →
      (1 + 2 * n) * wn1 q g + wn1 q (Dr g) ≤ C * wn1 q (radOp (2 * n + 5 / 2) (4 * t) g) := by
  obtain ⟨c0, hc0, hΦ⟩ := Phi_lower ht
  have ht0 : 0 < t := ht.1
  have hq0 : 0 < q := by linarith
  set E := Real.exp (t * q) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set K := q / 4 * E * (1 + E / c0) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K + 1 / 4 + t * K, by positivity, fun n g _ hs hg1 => ?_⟩
  set κ : ℝ := 2 * n + 5 / 2 with hκd
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hκ1 : 1 ≤ κ := by rw [hκd]; linarith
  have hκ : 0 < κ := by linarith
  have h4t : 0 ≤ 4 * t := by linarith
  set s := radOp κ (4 * t) g with hsd
  set S := wn1 q s with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun i => by positivity
  have hx : Real.exp (4 * t * q / (4 * κ)) ≤ E := by
    rw [hE]
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos ht0 hq0]
  obtain ⟨hPs, hP⟩ := radSol_zero_le hκ hq0 h4t hs
  obtain ⟨hFs, hF⟩ := radSol_hom_le hκ hq0 h4t
  set P := radSol κ (4 * t) s 0 with hPd
  set F := radSol κ (4 * t) 0 1 with hFd
  have hg : ∀ i, g i = P i + g 0 * F i := fun i => by
    have h := congrFun (radSol_unique hκ (4 * t) g) i
    rw [h, rad_lin]
  have hwP0 : 0 ≤ wn1 q P := tsum_nonneg fun i => by positivity
  have h1 : κ * wn1 q P ≤ q / 4 * E * S := by
    calc κ * wn1 q P ≤ κ * (q / (4 * κ) * Real.exp (4 * t * q / (4 * κ)) * S) := by gcongr
      _ = q / 4 * Real.exp (4 * t * q / (4 * κ)) * S := by field_simp
      _ ≤ _ := by gcongr
  -- the value at the surface
  have hle : ∀ (f : ℕ → ℝ) (i : ℕ), ‖f i * 1 ^ i‖ ≤ |f i| * q ^ i := fun f i => by
    rw [one_pow, mul_one, Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hq)
  have hP1 : |ev1 P 1| ≤ wn1 q P := by
    have := tsum_of_norm_bounded hPs.hasSum (hle P)
    rwa [Real.norm_eq_abs] at this
  have hsP : HasSum (fun i => P i * 1 ^ i) (ev1 P 1) := (Summable.of_norm_bounded hPs (hle P)).hasSum
  have hsF : HasSum (fun i => F i * 1 ^ i) (ev1 F 1) := (Summable.of_norm_bounded hFs (hle F)).hasSum
  have h2 : ev1 g 1 = ev1 P 1 + g 0 * ev1 F 1 := by
    refine Eq.trans ?_ (hsP.add (hsF.mul_left (g 0))).tsum_eq
    refine tsum_congr fun i => ?_
    rw [hg i]; ring
  have h3 : ev1 F 1 = Analytic.Phi κ t := by
    rw [hFd, ev1_radSol_hom hκ]
    congr 1; ring
  have h4 : |g 0| ≤ wn1 q P / c0 := by
    rw [le_div_iff₀ hc0]
    have h5 : g 0 * Analytic.Phi κ t = - ev1 P 1 := by rw [← h3]; linarith
    calc |g 0| * c0 ≤ |g 0| * |Analytic.Phi κ t| := by gcongr; exact hΦ n
      _ = |ev1 P 1| := by rw [← abs_mul, h5, abs_neg]
      _ ≤ _ := hP1
  have hWs : HasSum (fun i => |P i| * q ^ i + |g 0| * (|F i| * q ^ i)) (wn1 q P + |g 0| * wn1 q F) :=
    hPs.hasSum.add (hFs.hasSum.mul_left _)
  obtain ⟨hgs, hW⟩ := rad_cmp (f := g) hq0 hWs fun i => by
    calc |g i| * q ^ i = |P i + g 0 * F i| * q ^ i := by rw [← hg i]
      _ ≤ (|P i| + |g 0 * F i|) * q ^ i := by gcongr; exact abs_add_le _ _
      _ = _ := by rw [abs_mul]; ring
  have h6 : wn1 q g ≤ wn1 q P * (1 + E / c0) := by
    calc wn1 q g ≤ wn1 q P + |g 0| * wn1 q F := hW
      _ ≤ wn1 q P + wn1 q P / c0 * E := by
        have h12 := hF.trans hx
        have h13 : 0 ≤ wn1 q F := tsum_nonneg fun i => by positivity
        gcongr
      _ = _ := by ring
  have h7 : κ * wn1 q g ≤ K * S := by
    calc κ * wn1 q g ≤ κ * (wn1 q P * (1 + E / c0)) := by gcongr
      _ = κ * wn1 q P * (1 + E / c0) := by ring
      _ ≤ q / 4 * E * S * (1 + E / c0) := by gcongr
      _ = _ := by rw [hK]; ring
  have hg0 : 0 ≤ wn1 q g := tsum_nonneg fun i => by positivity
  have h8 : (1 + 2 * (n:ℝ)) * wn1 q g ≤ K * S := by
    refine le_trans ?_ h7
    gcongr
    rw [hκd]; linarith
  have h9 : wn1 q g ≤ K * S := by
    refine le_trans ?_ h7
    nlinarith
  -- the derivative
  have hDs : HasSum (fun i => 1 / 4 * (|s i| * q ^ i) + t * (|g i| * q ^ i)) (1 / 4 * S + t * wn1 q g) :=
    (hs.hasSum.mul_left _).add (hgs.hasSum.mul_left _)
  obtain ⟨_, hD⟩ := rad_cmp (f := Dr g) hq0 hDs fun i => by
    have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have h10 : 4 * (i + κ) * Dr g i = s i - 4 * t * g i := by rw [hsd]; unfold radOp Dr; ring
    have h11 : 4 * |Dr g i| ≤ |s i| + 4 * t * |g i| := by
      calc 4 * |Dr g i| ≤ 4 * (i + κ) * |Dr g i| := by gcongr; linarith
        _ = |s i - 4 * t * g i| := by rw [← h10, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * (i + κ))]
        _ ≤ |s i| + |4 * t * g i| := rad_abs_sub _ _
        _ = _ := by rw [abs_mul, abs_of_nonneg h4t]
    calc |Dr g i| * q ^ i = 1 / 4 * (4 * |Dr g i|) * q ^ i := by ring
      _ ≤ 1 / 4 * (|s i| + 4 * t * |g i|) * q ^ i := by gcongr
      _ = _ := by ring
  calc (1 + 2 * (n:ℝ)) * wn1 q g + wn1 q (Dr g) ≤ K * S + (1 / 4 * S + t * (K * S)) := by
        refine add_le_add h8 (hD.trans ?_)
        gcongr
    _ = _ := by ring

end ExB

end

end KerrPerfectFluid
