import KerrSource.Core.Fold.Adapted
import KerrSource.Analysis.Profile

/-! # The fold equations in a Banach algebra, with constants that do not depend on the algebra -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

/-! ## Entire series -/

/-- Entire. -/
def Ent (c : ℕ → ℝ) : Prop := ∀ Z : ℝ, Summable fun a => |c a| * Z ^ a
def sr {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] (c : ℕ → ℝ) (r : B) : B := ∑' a, c a • r ^ a
/-- The derivative at a real point. -/
def dr (c : ℕ → ℝ) (ρ : ℝ) : ℝ := ∑' a, c a * (a * ρ ^ (a - 1))

section ser

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

theorem sr_sum {c : ℕ → ℝ} (hc : Ent c) (r : B) : HasSum (fun a => c a • r ^ a) (sr c r) :=
  (Summable.of_norm_bounded (hc ‖r‖) fun a => by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (abs_nonneg _)).hasSum

theorem dr_sum {c : ℕ → ℝ} (hc : Ent c) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : HasSum (fun a => c a * (a * ρ ^ (a - 1))) (dr c ρ) :=
  (Summable.of_norm_bounded (hc 2) fun a => by
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    calc (a:ℝ) * ρ ^ (a - 1) ≤ a * 1 := by gcongr; exact pow_le_one₀ h0 h1
      _ ≤ 2 ^ a := by rw [mul_one]; exact_mod_cast (Nat.lt_two_pow_self (n := a)).le).hasSum

theorem mono_lip {ρ m : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hm : m ≤ 1) {w w' : B} (hw : ‖w‖ ≤ m) (hw' : ‖w'‖ ≤ m) (a : ℕ) :
    ‖(algebraMap ℝ B ρ + w) ^ a - (algebraMap ℝ B ρ + w') ^ a - (a * ρ ^ (a - 1)) • (w - w')‖ ≤ 4 ^ a * m * ‖w - w'‖ := by
  have m0 : 0 ≤ m := (norm_nonneg _).trans hw
  have hρ : ‖algebraMap ℝ B ρ‖ ≤ 1 := by rw [norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have b2 : ∀ {x : B}, ‖x‖ ≤ m → ‖algebraMap ℝ B ρ + x‖ ≤ 2 := fun hx => (norm_add_le _ _).trans (by linarith)
  -- first order for one point
  have hr : ∀ a : ℕ, ‖algebraMap ℝ B (ρ ^ a)‖ ≤ 1 := fun a => by
    rw [norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pow_le_one₀ h0 h1
  have hp : ∀ a : ℕ, ‖(algebraMap ℝ B ρ + w') ^ a - algebraMap ℝ B (ρ ^ a)‖ ≤ 3 ^ a * m := fun a => by
    induction a with
    | zero => simpa using m0
    | succ a ih =>
      rw [show (algebraMap ℝ B ρ + w') ^ (a + 1) - algebraMap ℝ B (ρ ^ (a + 1)) =
          (algebraMap ℝ B ρ + w') * ((algebraMap ℝ B ρ + w') ^ a - algebraMap ℝ B (ρ ^ a)) + w' * algebraMap ℝ B (ρ ^ a) by
        rw [pow_succ ρ, map_mul]; ring]
      have h3 : (1:ℝ) ≤ 3 ^ a := one_le_pow₀ (by norm_num)
      calc _ ≤ 2 * (3 ^ a * m) + m * 1 := (norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul (b2 hw') ih (norm_nonneg _) (by norm_num)))
            ((norm_mul_le _ _).trans (mul_le_mul hw' (hr a) (norm_nonneg _) m0)))
        _ ≤ _ := by rw [pow_succ]; nlinarith
  induction a with
  | zero => simp; positivity
  | succ a ih =>
    have e : (algebraMap ℝ B ρ + w) ^ (a + 1) - (algebraMap ℝ B ρ + w') ^ (a + 1) - (((a + 1 : ℕ) : ℝ) * ρ ^ (a + 1 - 1)) • (w - w') =
        (algebraMap ℝ B ρ + w) * ((algebraMap ℝ B ρ + w) ^ a - (algebraMap ℝ B ρ + w') ^ a - (a * ρ ^ (a - 1)) • (w - w'))
        + w * (a * ρ ^ (a - 1)) • (w - w') + (w - w') * ((algebraMap ℝ B ρ + w') ^ a - algebraMap ℝ B (ρ ^ a)) := by
      have e1 : ((a:ℝ) * ρ ^ (a - 1)) * ρ = a * ρ ^ a := by
        rcases a with _ | a
        · simp
        · rw [Nat.add_sub_cancel, pow_succ]; ring
      have e2 := congrArg (algebraMap ℝ B) e1
      rw [map_mul] at e2
      rw [Nat.add_sub_cancel, Algebra.smul_def, Algebra.smul_def, show ((a + 1 : ℕ) : ℝ) * ρ ^ a = a * ρ ^ a + ρ ^ a by push_cast; ring, map_add]
      linear_combination (w - w') * e2
    rw [e]
    have h4 : (1:ℝ) ≤ 4 ^ a := one_le_pow₀ (by norm_num)
    have h5 : (a:ℝ) ≤ 4 ^ a := by exact_mod_cast (Nat.lt_pow_self (n := a) (by norm_num : 1 < 4)).le
    have h6 : (3:ℝ) ^ a ≤ 4 ^ a := by gcongr; norm_num
    have hd := norm_nonneg (w - w')
    have h7 : ‖((a:ℝ) * ρ ^ (a - 1)) • (w - w')‖ ≤ 4 ^ a * ‖w - w'‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h5) hd
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1)
    calc _ ≤ 2 * (4 ^ a * m * ‖w - w'‖) + m * (4 ^ a * ‖w - w'‖) + ‖w - w'‖ * (4 ^ a * m) :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul (b2 hw) ih (norm_nonneg _) (by norm_num)))
            ((norm_mul_le _ _).trans (mul_le_mul hw h7 (norm_nonneg _) m0))))
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((hp a).trans (mul_le_mul_of_nonneg_right h6 m0)) hd)))
      _ = _ := by rw [pow_succ]; ring

/-- **Taylor formula of first order**, uniform in the algebra. -/
theorem sr_lip {c : ℕ → ℝ} (hc : Ent c) {ρ m : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hm : m ≤ 1) {w w' : B} (hw : ‖w‖ ≤ m) (hw' : ‖w'‖ ≤ m) :
    ‖sr c (algebraMap ℝ B ρ + w) - sr c (algebraMap ℝ B ρ + w') - dr c ρ • (w - w')‖ ≤ (∑' a, |c a| * 4 ^ a) * m * ‖w - w'‖ := by
  have hs := ((sr_sum hc (algebraMap ℝ B ρ + w)).sub (sr_sum hc (algebraMap ℝ B ρ + w'))).sub ((dr_sum hc h0 h1).smul_const (w - w'))
  rw [← hs.tsum_eq]
  have hb := ((hc 4).hasSum.mul_right m).mul_right ‖w - w'‖
  refine (tsum_of_norm_bounded hb fun a => ?_)
  rw [mul_smul, ← smul_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc, ← mul_assoc (4 ^ a)]
  exact mul_le_mul_of_nonneg_left (mono_lip h0 h1 hm hw hw' a) (abs_nonneg _)

theorem sr_real {c : ℕ → ℝ} (hc : Ent c) (ρ : ℝ) : sr c (algebraMap ℝ B ρ) = algebraMap ℝ B (sr c ρ) := by
  have h := (sr_sum hc ρ).mapL (Algebra.linearMap ℝ B |>.mkContinuous 1 fun x => by simp [norm_algebraMap'])
  refine ((sr_sum hc (algebraMap ℝ B ρ)).unique (h.congr_fun fun a => ?_))
  show c a • algebraMap ℝ B ρ ^ a = algebraMap ℝ B (c a • ρ ^ a)
  rw [smul_eq_mul, map_mul, map_pow, Algebra.smul_def]

theorem dr_deriv {c : ℕ → ℝ} (hc : Ent c) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : HasDerivAt (fun x : ℝ => sr c x) (dr c ρ) ρ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_ (Asymptotics.isLittleO_pow_id (by norm_num))
  refine Asymptotics.IsBigO.of_bound (∑' a, |c a| * 4 ^ a) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) one_pos] with h hh
  have hh' : ‖h‖ ≤ 1 := by simpa using hh
  have := sr_lip (B := ℝ) hc h0 h1 hh' (w := h) (w' := 0) le_rfl (by simp)
  simp only [Algebra.algebraMap_self, RingHom.id_apply, add_zero, sub_zero, smul_eq_mul] at this
  rw [smul_eq_mul, mul_comm h]
  refine this.trans (le_of_eq ?_)
  rw [norm_pow]; ring

end ser

end FoldT

end

end ExA

end KerrPerfectFluid
