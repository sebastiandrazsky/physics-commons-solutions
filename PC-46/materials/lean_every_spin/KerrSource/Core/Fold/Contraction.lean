import KerrSource.Core.Fold.Constants

/-! # The fold equations: contraction and consequences -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

section contr

variable (fx : Fx) {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

/-- `r = ρ_* + w`, `τ = e (1+v)²`, `1 + v = 1/(1+g)`. -/
def Ta (e w v : B) : B := (kk0 fx)⁻¹ • (e * (1 + v) ^ 2 * sr (c1 fx) (algebraMap ℝ B fx.ρs + w) - (sr (cN fx) (algebraMap ℝ B fx.ρs + w) - kk0 fx • w))
def Tb (e w v : B) : B := (1 / 2 : ℝ) • ((4 * fx.Λ)⁻¹ • ((algebraMap ℝ B fx.ρs + w - e * (1 + v) ^ 2) ^ 2 * sr (c0 fx) (algebraMap ℝ B fx.ρs + w)) - 1 - v ^ 2)

/-- The two equations of the fold in terms of `Ta`, `Tb`. -/
theorem fold_eq (e w v f0 f1 : B) :
    (2 * (algebraMap ℝ B fx.ρs + w) * (sr (c0 fx) (algebraMap ℝ B fx.ρs + w) + f0)
      + (algebraMap ℝ B fx.ρs + w - e * (1 + v) ^ 2) * (sr (c1 fx) (algebraMap ℝ B fx.ρs + w) + f1) = 0 ↔
      w = Ta fx e w v - (kk0 fx)⁻¹ • (2 * (algebraMap ℝ B fx.ρs + w) * f0 + (algebraMap ℝ B fx.ρs + w - e * (1 + v) ^ 2) * f1)) ∧
    ((algebraMap ℝ B fx.ρs + w - e * (1 + v) ^ 2) ^ 2 * (sr (c0 fx) (algebraMap ℝ B fx.ρs + w) + f0) = algebraMap ℝ B (4 * fx.Λ) * (1 + v) ^ 2 ↔
      v = Tb fx e w v + (1 / 2 : ℝ) • ((4 * fx.Λ)⁻¹ • ((algebraMap ℝ B fx.ρs + w - e * (1 + v) ^ 2) ^ 2 * f0))) := by
  obtain ⟨_, _, _, hk, _, _, hL⟩ := facts fx
  have hL' : 4 * fx.Λ ≠ 0 := by positivity
  have k1 : algebraMap ℝ B (kk0 fx)⁻¹ * algebraMap ℝ B (kk0 fx) = 1 := by rw [← map_mul, inv_mul_cancel₀ hk, map_one]
  have k2 : algebraMap ℝ B (4 * fx.Λ)⁻¹ * algebraMap ℝ B (4 * fx.Λ) = 1 := by rw [← map_mul, inv_mul_cancel₀ hL', map_one]
  have k3 : algebraMap ℝ B (1 / 2) * 2 = 1 := by rw [← map_ofNat (algebraMap ℝ B) 2, ← map_mul]; norm_num
  unfold Ta Tb
  rw [cN_sr]
  simp only [Algebra.smul_def]
  generalize algebraMap ℝ B fx.ρs + w = r at *
  generalize sr (c0 fx) r = X at *
  generalize sr (c1 fx) r = Y at *
  generalize e * (1 + v) ^ 2 = τ at *
  generalize algebraMap ℝ B (kk0 fx)⁻¹ = ki at *
  generalize algebraMap ℝ B (kk0 fx) = k at *
  generalize algebraMap ℝ B (4 * fx.Λ)⁻¹ = li at *
  generalize algebraMap ℝ B (4 * fx.Λ) = l at *
  generalize algebraMap ℝ B (1 / 2) = h at *
  refine ⟨⟨fun E => ?_, fun E => ?_⟩, ⟨fun E => ?_, fun E => ?_⟩⟩
  · linear_combination ki * E - w * k1
  · linear_combination k * E + (τ * Y - r * (2 * X + Y) - 2 * r * f0 - (r - τ) * f1 + k * w) * k1
  · linear_combination (-h * li) * E - (h * (1 + v) ^ 2) * k2 + (-v) * k3
  · linear_combination (-2 * l) * E - ((r - τ) ^ 2 * (X + f0)) * k2 - (l * li * ((r - τ) ^ 2 * (X + f0)) - l * (1 + v ^ 2)) * k3

/-- **Contraction**, uniform in the algebra. -/
theorem T_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : Type) [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B] (m : ℝ), 0 ≤ m → m ≤ 1 →
    ∀ e w v w' v' : B, ‖e‖ ≤ m → ‖w‖ ≤ m → ‖v‖ ≤ m → ‖w'‖ ≤ m → ‖v'‖ ≤ m →
    ‖Ta fx e w v - Ta fx e w' v'‖ ≤ K * m * (‖w - w'‖ + ‖v - v'‖) ∧ ‖Tb fx e w v - Tb fx e w' v'‖ ≤ K * m * (‖w - w'‖ + ‖v - v'‖) ∧
    ‖Ta fx e 0 0‖ ≤ K * ‖e‖ ∧ ‖Tb fx e 0 0‖ ≤ K * ‖e‖ := by
  obtain ⟨f1, _, _, hk, fL, _, hL⟩ := facts fx
  have h0 := fx.hs.1.le
  have h1 := fx.hs.2.le
  let S : (ℕ → ℝ) → ℝ := fun c => ∑' a, |c a| * 4 ^ a
  have hS : ∀ c, 0 ≤ S c := fun c => tsum_nonneg fun a => by positivity
  -- one constant for all pieces
  suffices H : ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧ ∀ (B : Type) [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B] (m : ℝ), 0 ≤ m → m ≤ 1 →
      ∀ e w v w' v' : B, ‖e‖ ≤ m → ‖w‖ ≤ m → ‖v‖ ≤ m → ‖w'‖ ≤ m → ‖v'‖ ≤ m →
      Lb ((1 + v) ^ 2 * sr (c1 fx) (algebraMap ℝ B fx.ρs + w)) ((1 + v') ^ 2 * sr (c1 fx) (algebraMap ℝ B fx.ρs + w')) K1 (‖w - w'‖ + ‖v - v'‖) ∧
      Lb ((1 + v) ^ 2 * ((e * (1 + v) ^ 2 - 2 * (algebraMap ℝ B fx.ρs + w)) * sr (c0 fx) (algebraMap ℝ B fx.ρs + w)))
        ((1 + v') ^ 2 * ((e * (1 + v') ^ 2 - 2 * (algebraMap ℝ B fx.ρs + w')) * sr (c0 fx) (algebraMap ℝ B fx.ρs + w'))) K2 (‖w - w'‖ + ‖v - v'‖) by
    obtain ⟨K1, K2, p1, p2, H⟩ := H
    have q1 : 0 ≤ |(kk0 fx)⁻¹| * (K1 + S (cN fx)) := by have := hS (cN fx); positivity
    have q2 : 0 ≤ |(4 * fx.Λ)⁻¹| * (K2 + S (cM fx)) + 1 := by have := hS (cM fx); positivity
    refine ⟨|(kk0 fx)⁻¹| * (K1 + S (cN fx)) + (|(4 * fx.Λ)⁻¹| * (K2 + S (cM fx)) + 1), add_nonneg q1 q2, fun B _ _ _ _ m m0 m1 e w v w' v' he hw hv hw' hv' => ?_⟩
    obtain ⟨l1, l2⟩ := H B m m0 m1 e w v w' v' he hw hv hw' hv'
    have zz : ‖(0:B)‖ ≤ m := by simpa using m0
    obtain ⟨o1, o2⟩ := H B m m0 m1 e 0 0 0 0 he zz zz zz zz
    set D := ‖w - w'‖ + ‖v - v'‖ with hD
    have D0 : 0 ≤ D := by positivity
    have dw : ‖w - w'‖ ≤ D := le_add_of_nonneg_right (norm_nonneg _)
    have dv' : ‖v - v'‖ ≤ D := le_add_of_nonneg_left (norm_nonneg _)
    have eq2 : ∀ w v : B, Tb fx e w v = (1 / 2 : ℝ) • ((4 * fx.Λ)⁻¹ • (sr (cM fx) (algebraMap ℝ B fx.ρs + w)
        + e * ((1 + v) ^ 2 * ((e * (1 + v) ^ 2 - 2 * (algebraMap ℝ B fx.ρs + w)) * sr (c0 fx) (algebraMap ℝ B fx.ρs + w)))) - 1 - v ^ 2) := fun w v => by
      unfold Tb; rw [cM_sr]; congr 4; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e1 : Ta fx e w v - Ta fx e w' v' = (kk0 fx)⁻¹ • (e * ((1 + v) ^ 2 * sr (c1 fx) (algebraMap ℝ B fx.ρs + w) - (1 + v') ^ 2 * sr (c1 fx) (algebraMap ℝ B fx.ρs + w'))
          - (sr (cN fx) (algebraMap ℝ B fx.ρs + w) - sr (cN fx) (algebraMap ℝ B fx.ρs + w') - dr (cN fx) fx.ρs • (w - w'))) := by
        unfold Ta; rw [← smul_sub]; congr 1; rw [smul_sub, show dr (cN fx) fx.ρs = kk0 fx from rfl]; ring
      rw [e1, norm_smul, Real.norm_eq_abs]
      have b1 := (norm_mul_le e _).trans (mul_le_mul he l1.2.2 (norm_nonneg _) m0)
      have b2 := (sr_lip (cN_ent fx) h0 h1 m1 hw hw').trans (mul_le_mul_of_nonneg_left dw (mul_nonneg (hS _) m0))
      have b3 := (norm_sub_le _ _).trans (add_le_add b1 b2)
      refine (mul_le_mul_of_nonneg_left b3 (abs_nonneg _)).trans ?_
      have : 0 ≤ (|(4 * fx.Λ)⁻¹| * (K2 + S (cM fx)) + 1) * (m * D) := by positivity
      show |(kk0 fx)⁻¹| * (m * (K1 * D) + S (cN fx) * m * D) ≤ _
      nlinarith
    · have e1 : Tb fx e w v - Tb fx e w' v' = (1 / 2 : ℝ) • ((4 * fx.Λ)⁻¹ • ((sr (cM fx) (algebraMap ℝ B fx.ρs + w) - sr (cM fx) (algebraMap ℝ B fx.ρs + w') - dr (cM fx) fx.ρs • (w - w'))
          + e * ((1 + v) ^ 2 * ((e * (1 + v) ^ 2 - 2 * (algebraMap ℝ B fx.ρs + w)) * sr (c0 fx) (algebraMap ℝ B fx.ρs + w)) -
            (1 + v') ^ 2 * ((e * (1 + v') ^ 2 - 2 * (algebraMap ℝ B fx.ρs + w')) * sr (c0 fx) (algebraMap ℝ B fx.ρs + w')))) - (v - v') * (v + v')) := by
        rw [eq2, eq2, dcM fx h0 h1, f1, zero_smul, sub_zero, ← smul_sub]; congr 1
        simp only [smul_add, smul_sub, mul_sub]; ring
      rw [e1, norm_smul, Real.norm_eq_abs]
      have b1 := (norm_mul_le e _).trans (mul_le_mul he l2.2.2 (norm_nonneg _) m0)
      have b2 := (sr_lip (cM_ent fx) h0 h1 m1 hw hw').trans (mul_le_mul_of_nonneg_left dw (mul_nonneg (hS _) m0))
      have b3 := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b2 b1)) (abs_nonneg (4 * fx.Λ)⁻¹)
      have b4 : ‖(v - v') * (v + v')‖ ≤ D * (m + m) := (norm_mul_le _ _).trans (mul_le_mul dv' ((norm_add_le _ _).trans (add_le_add hv hv')) (norm_nonneg _) D0)
      have b5 := (norm_sub_le _ _).trans (add_le_add ((norm_smul_le ((4 * fx.Λ)⁻¹) _).trans b3) b4)
      refine (mul_le_mul_of_nonneg_left b5 (abs_nonneg _)).trans ?_
      have t1 : 0 ≤ |(kk0 fx)⁻¹| * (K1 + S (cN fx)) * (m * D) := by positivity
      have t2 : 0 ≤ |(4 * fx.Λ)⁻¹| * (K2 + S (cM fx)) * (m * D) := by have := hS (cM fx); positivity
      show |(1/2 : ℝ)| * (|(4 * fx.Λ)⁻¹| * (S (cM fx) * m * D + m * (K2 * D)) + D * (m + m)) ≤ _
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      nlinarith
    · have e1 : Ta fx e 0 0 = (kk0 fx)⁻¹ • (e * ((1 + 0) ^ 2 * sr (c1 fx) (algebraMap ℝ B fx.ρs + 0))) := by
        unfold Ta; rw [show sr (cN fx) (algebraMap ℝ B fx.ρs + 0) = 0 by rw [add_zero, sr_real (cN_ent fx), f1, map_zero], smul_zero, sub_zero, sub_zero, mul_assoc]
      rw [e1, norm_smul, Real.norm_eq_abs]
      have b1 := (norm_mul_le e _).trans (mul_le_mul_of_nonneg_left o1.1 (norm_nonneg e))
      refine (mul_le_mul_of_nonneg_left b1 (abs_nonneg _)).trans ?_
      have t1 : 0 ≤ |(kk0 fx)⁻¹| * S (cN fx) * ‖e‖ := by have := hS (cN fx); positivity
      have t2 : 0 ≤ (|(4 * fx.Λ)⁻¹| * (K2 + S (cM fx)) + 1) * ‖e‖ := by positivity
      nlinarith
    · have e1 : Tb fx e 0 0 = (1 / 2 : ℝ) • ((4 * fx.Λ)⁻¹ • (e * ((1 + 0) ^ 2 * ((e * (1 + 0) ^ 2 - 2 * (algebraMap ℝ B fx.ρs + 0)) * sr (c0 fx) (algebraMap ℝ B fx.ρs + 0))))) := by
        have hl : (4 * fx.Λ)⁻¹ • algebraMap ℝ B (4 * fx.Λ) = 1 := by
          rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
        rw [eq2, smul_add, show sr (cM fx) (algebraMap ℝ B fx.ρs + 0) = algebraMap ℝ B (4 * fx.Λ) by
          rw [add_zero, sr_real (cM_ent fx), cM_sr, fL]; rfl, hl]
        congr 1; ring
      rw [e1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      have b1 := (norm_mul_le e _).trans (mul_le_mul_of_nonneg_left o2.1 (norm_nonneg e))
      have b2 := mul_le_mul_of_nonneg_left b1 (abs_nonneg (4 * fx.Λ)⁻¹)
      have t1 : 0 ≤ |(kk0 fx)⁻¹| * (K1 + S (cN fx)) * ‖e‖ := by positivity
      have t2 : 0 ≤ |(4 * fx.Λ)⁻¹| * S (cM fx) * ‖e‖ := by have := hS (cM fx); positivity
      have t3 : 0 ≤ |(4 * fx.Λ)⁻¹| * K2 * ‖e‖ := by positivity
      have t4 := norm_nonneg e
      nlinarith
  refine ⟨2 * (2 * 2 * 2) * (2 * (|dr (c1 fx) fx.ρs| + S (c1 fx) + |sr (c1 fx) fx.ρs|)),
    2 * (2 * 2 * 2) * (2 * (2 * 1 * (2 * 2 * 2) + 2 * 2 * 2) * (2 * (|dr (c0 fx) fx.ρs| + S (c0 fx) + |sr (c0 fx) fx.ρs|))),
    ?_, ?_, fun B _ _ _ _ m m0 m1 e w v w' v' he hw hv hw' hv' => ?_⟩
  rotate_left 2
  · set D := ‖w - w'‖ + ‖v - v'‖ with hD
    have D0 : 0 ≤ D := by positivity
    have dw : ‖w - w'‖ ≤ D := le_add_of_nonneg_right (norm_nonneg _)
    have dv' : ‖v - v'‖ ≤ D := le_add_of_nonneg_left (norm_nonneg _)
    have lv : Lb (1 + v) (1 + v') 2 D := ⟨(norm_add_le _ _).trans (by rw [norm_one]; linarith), (norm_add_le _ _).trans (by rw [norm_one]; linarith), by
      rw [add_sub_add_left_eq_sub]; linarith⟩
    have nρ : ‖algebraMap ℝ B fx.ρs‖ ≤ 1 := by rw [norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    have lr : Lb (algebraMap ℝ B fx.ρs + w) (algebraMap ℝ B fx.ρs + w') 2 D := ⟨(norm_add_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith), by
      rw [add_sub_add_left_eq_sub]; linarith⟩
    have ls : ∀ c, Ent c → Lb (sr c (algebraMap ℝ B fx.ρs + w)) (sr c (algebraMap ℝ B fx.ρs + w')) (2 * (|dr c fx.ρs| + S c + |sr c fx.ρs|)) D := fun c hc => by
      have k0 : 0 ≤ |dr c fx.ρs| + S c + |sr c fx.ρs| := by have := hS c; positivity
      refine ⟨(Nr.ser hc h0 h1 m1 hw).bd m1, (Nr.ser hc h0 h1 m1 hw').bd m1, ?_⟩
      have h := sr_lip hc h0 h1 m1 hw hw'
      have h2 := norm_add_le (sr c (algebraMap ℝ B fx.ρs + w) - sr c (algebraMap ℝ B fx.ρs + w') - dr c fx.ρs • (w - w')) (dr c fx.ρs • (w - w'))
      rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h2
      have h3 : (∑' a, |c a| * 4 ^ a) * m * ‖w - w'‖ ≤ S c * D := by
        refine mul_le_mul ?_ dw (norm_nonneg _) (hS c)
        exact mul_le_of_le_one_right (hS c) m1
      have h4 := mul_le_mul_of_nonneg_left dw (abs_nonneg (dr c fx.ρs))
      have h5 := mul_nonneg (abs_nonneg (sr c fx.ρs)) D0
      have h6 := mul_nonneg (abs_nonneg (dr c fx.ρs)) D0
      have h7 := mul_nonneg (hS c) D0
      nlinarith
    have lv2 : Lb ((1 + v) ^ 2) ((1 + v') ^ 2) (2 * 2 * 2) D := by rw [pow_two, pow_two]; exact lv.mul lv D0
    have le' : Lb e e 1 D := Lb.cst (he.trans m1) D0
    have l2 : Lb (2:B) 2 2 D := Lb.cst (by rw [← map_ofNat (algebraMap ℝ B) 2, norm_algebraMap']; norm_num) D0
    exact ⟨lv2.mul (ls _ (c1_ent fx)) D0, lv2.mul (((le'.mul lv2 D0).sub (l2.mul lr D0)).mul (ls _ (c0_ent fx)) D0) D0⟩
  · have := hS (c1 fx); positivity
  · have := hS (c0 fx); positivity

end contr

end FoldT

end

end ExA

end KerrPerfectFluid
