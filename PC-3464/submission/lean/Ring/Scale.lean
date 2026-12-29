import Ring.Geo
/-! The field equations are preserved by `g ↦ L² g`, `A ↦ L A` with a constant `L > 0`. -/
namespace Ring5
theorem pd_mul (k : Fin 5) (c : ℝ) (f : (Fin 5 → ℝ) → ℝ) (x : Fin 5 → ℝ) : pd k (fun y => c * f y) x = c * pd k f x := by
  unfold pd; exact deriv_const_mul_field c
section
variable (g : Mf) (A : Fin 5 → (Fin 5 → ℝ) → ℝ) {L : ℝ} (hL : 0 < L)
/-- `L² g` -/
def scM (L : ℝ) (g : Mf) : Mf := fun a b x => L ^ 2 * g a b x
/-- `L A` -/
def scA (L : ℝ) (A : Fin 5 → (Fin 5 → ℝ) → ℝ) : Fin 5 → (Fin 5 → ℝ) → ℝ := fun a x => L * A a x
theorem sc_mat (x : Fin 5 → ℝ) : (Matrix.of fun a b => scM L g a b x) = (L ^ 2) • Matrix.of fun a b => g a b x := by
  ext a b; rfl
include hL
theorem sc_ginv (a b : Fin 5) (x) : ginv (scM L g) a b x = (L ^ 2)⁻¹ * ginv g a b x := by
  have h2 : L ^ 2 ≠ 0 := by positivity
  unfold ginv
  rw [sc_mat]
  by_cases h : IsUnit (Matrix.of fun a b => g a b x).det
  · have : ((L ^ 2) • Matrix.of fun a b => g a b x)⁻¹ = (L ^ 2)⁻¹ • (Matrix.of fun a b => g a b x)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ h, smul_smul, mul_inv_cancel₀ h2, one_smul]
    rw [this]; rfl
  · have h' : ¬ IsUnit ((L ^ 2) • Matrix.of fun a b => g a b x).det := by
      rw [Matrix.det_smul]; intro hh; exact h (isUnit_of_mul_isUnit_right hh)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h']
    show (0 : ℝ) = _ * (0 : ℝ); rw [mul_zero]
theorem sc_chris (a b c : Fin 5) : chris (scM L g) a b c = chris g a b c := by
  funext x
  have h2 : L ^ 2 ≠ 0 := by positivity
  unfold chris
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sc_ginv g hL]
  have p : ∀ k i j, pd k (scM L g i j) x = L ^ 2 * pd k (g i j) x := fun k i j => pd_mul k _ _ x
  rw [p, p, p]; field_simp
theorem sc_ricci (b c : Fin 5) : ricci (scM L g) b c = ricci g b c := by
  funext x; unfold ricci; simp only [sc_chris g hL]
theorem sc_fs (a b : Fin 5) (x) : fs (scA L A) a b x = L * fs A a b x := by
  unfold fs
  have p : ∀ k i, pd k (scA L A i) x = L * pd k (A i) x := fun k i => pd_mul k _ _ x
  rw [p, p]; ring
theorem sc_fsUp (a b : Fin 5) (x) : fsUp (scM L g) (scA L A) a b x = (L ^ 3)⁻¹ * fsUp g A a b x := by
  unfold fsUp
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [sc_ginv g hL, sc_ginv g hL, sc_fs A hL]; field_simp
theorem sc_fsSq (x) : fsSq (scM L g) (scA L A) x = (L ^ 2)⁻¹ * fsSq g A x := by
  unfold fsSq
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [sc_fsUp g A hL, sc_fs A hL]; field_simp
theorem sc_vol (x) : vol (scM L g) x = L ^ 5 * vol g x := by
  unfold vol
  rw [sc_mat, Matrix.det_smul, abs_mul, Fintype.card_fin, Real.sqrt_mul (abs_nonneg _), abs_of_nonneg (by positivity),
    show (L ^ 2) ^ 5 = (L ^ 5) ^ 2 by ring, Real.sqrt_sq (by positivity)]
theorem sc_einstein {x} (h : Einstein g A x) : Einstein (scM L g) (scA L A) x := by
  intro a b
  have h2 : L ≠ 0 := hL.ne'
  rw [sc_ricci g hL, h a b, sc_fsSq g A hL]
  have e : ∑ c, ∑ d, ginv (scM L g) c d x * fs (scA L A) a c x * fs (scA L A) b d x = ∑ c, ∑ d, ginv g c d x * fs A a c x * fs A b d x := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [sc_ginv g hL, sc_fs A hL, sc_fs A hL]; field_simp
  rw [e]; show _ = 3 / 2 * (_ - 1 / 6 * (L ^ 2 * g a b x) * _); field_simp
theorem sc_maxwell {x} (h : Maxwell g A x) : Maxwell (scM L g) (scA L A) x := by
  intro n
  have h2 : L ≠ 0 := hL.ne'
  have e : ∀ a, (fun y => vol (scM L g) y * fsUp (scM L g) (scA L A) n a y) = fun y => L ^ 2 * (vol g y * fsUp g A n a y) := fun a => by
    funext y; rw [sc_vol g hL, sc_fsUp g A hL]; field_simp
  have e2 : ∀ a, pd a (fun y => vol (scM L g) y * fsUp (scM L g) (scA L A) n a y) x = L ^ 2 * pd a (fun y => vol g y * fsUp g A n a y) x := fun a => by
    rw [e a]; exact pd_mul a _ _ x
  simp only [e2, ← Finset.mul_sum]
  rw [h n]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [sc_fs A hL, sc_fs A hL]; ring
end
end Ring5
