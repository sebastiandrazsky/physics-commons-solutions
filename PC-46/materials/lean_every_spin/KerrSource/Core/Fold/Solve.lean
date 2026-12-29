import KerrSource.Core.Fold.Sizes

/-! # Solving the fold equations by contraction: uniqueness, change of algebra, parity -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

section fixp

variable (fx : Fx) {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

/-- The fixed-point map with the terms of `χ - χ₀`. -/
def Pa (e F0 F1 w v : B) : B := Ta fx e w v - (kk0 fx)⁻¹ • (2 * (algebraMap ℝ B fx.ρs + w) * F0 + (algebraMap ℝ B fx.ρs + w - e * (1 + v) ^ 2) * F1)
def Pb (e F0 w v : B) : B := Tb fx e w v + (1 / 2 : ℝ) • ((4 * fx.Λ)⁻¹ • ((algebraMap ℝ B fx.ρs + w - e * (1 + v) ^ 2) ^ 2 * F0))

theorem P_lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : Type) [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B] (m : ℝ), 0 ≤ m → m ≤ 1 →
    ∀ e F0 F1 w v w' v' : B, ‖e‖ ≤ m → ‖F0‖ ≤ m → ‖F1‖ ≤ m → ‖w‖ ≤ m → ‖v‖ ≤ m → ‖w'‖ ≤ m → ‖v'‖ ≤ m →
    ‖Pa fx e F0 F1 w v - Pa fx e F0 F1 w' v'‖ ≤ K * m * (‖w - w'‖ + ‖v - v'‖) ∧ ‖Pb fx e F0 w v - Pb fx e F0 w' v'‖ ≤ K * m * (‖w - w'‖ + ‖v - v'‖) ∧
    ‖Pa fx e F0 F1 0 0‖ ≤ K * (‖e‖ + ‖F0‖ + ‖F1‖) ∧ ‖Pb fx e F0 0 0‖ ≤ K * (‖e‖ + ‖F0‖ + ‖F1‖) := by
  obtain ⟨K, hK, H⟩ := T_lip fx
  have h0 := fx.hs.1.le
  have h1 := fx.hs.2.le
  have c1 : 0 ≤ |(kk0 fx)⁻¹| := abs_nonneg _
  have c2 : 0 ≤ |(4 * fx.Λ)⁻¹| := abs_nonneg _
  refine ⟨K + |(kk0 fx)⁻¹| * 40 + |(4 * fx.Λ)⁻¹| * 400, by positivity, fun B _ _ _ _ m m0 m1 e F0 F1 w v w' v' he h0' h1' hw hv hw' hv' => ?_⟩
  obtain ⟨t1, t2, t3, t4⟩ := H B m m0 m1 e w v w' v' he hw hv hw' hv'
  set D := ‖w - w'‖ + ‖v - v'‖ with hD
  have D0 : 0 ≤ D := by positivity
  have dw : ‖w - w'‖ ≤ D := le_add_of_nonneg_right (norm_nonneg _)
  have dv' : ‖v - v'‖ ≤ D := le_add_of_nonneg_left (norm_nonneg _)
  have nρ : ‖algebraMap ℝ B fx.ρs‖ ≤ 1 := by rw [norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  -- Lipschitz bounds of the factors
  have L : ∀ (w v w' v' : B) (D : ℝ), 0 ≤ D → ‖w‖ ≤ m → ‖v‖ ≤ m → ‖w'‖ ≤ m → ‖v'‖ ≤ m → ‖w - w'‖ ≤ D → ‖v - v'‖ ≤ D →
      Lb (2 * (algebraMap ℝ B fx.ρs + w)) (2 * (algebraMap ℝ B fx.ρs + w')) 8 D ∧
      Lb (algebraMap ℝ B fx.ρs + w - e * (1 + v) ^ 2) (algebraMap ℝ B fx.ρs + w' - e * (1 + v') ^ 2) 18 D := fun w v w' v' D D0 hw hv hw' hv' dw dv' => by
    have lv : Lb (1 + v) (1 + v') 2 D := ⟨(norm_add_le _ _).trans (by rw [norm_one]; linarith), (norm_add_le _ _).trans (by rw [norm_one]; linarith), by
      rw [add_sub_add_left_eq_sub]; linarith⟩
    have lr : Lb (algebraMap ℝ B fx.ρs + w) (algebraMap ℝ B fx.ρs + w') 2 D := ⟨(norm_add_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith), by
      rw [add_sub_add_left_eq_sub]; linarith⟩
    have lv2 : Lb ((1 + v) ^ 2) ((1 + v') ^ 2) (2 * 2 * 2) D := by rw [pow_two, pow_two]; exact lv.mul lv D0
    have le' : Lb e e 1 D := Lb.cst (he.trans m1) D0
    have l2 : Lb (2:B) 2 2 D := Lb.cst (by rw [← map_ofNat (algebraMap ℝ B) 2, norm_algebraMap']; norm_num) D0
    have a := l2.mul lr D0
    have b := lr.sub (le'.mul lv2 D0)
    norm_num at a b
    exact ⟨a, b⟩
  obtain ⟨l1, l2⟩ := L w v w' v' D D0 hw hv hw' hv' dw dv'
  have z0 : ‖(0:B)‖ ≤ m := by rw [norm_zero]; exact m0
  obtain ⟨o1, o2⟩ := L 0 0 0 0 0 le_rfl z0 z0 z0 z0 (by simp) (by simp)
  have mu : ∀ {a b : B} {x y : ℝ}, ‖a‖ ≤ x → ‖b‖ ≤ y → ‖a * b‖ ≤ x * y := fun ha hb =>
    (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have n0 := norm_nonneg e
  have n1 := norm_nonneg F0
  have n2 := norm_nonneg F1
  have mD : 0 ≤ m * D := mul_nonneg m0 D0
  have sq : ∀ {x x' : B} {D : ℝ}, 0 ≤ D → Lb x x' 18 D → Lb (x ^ 2) (x' ^ 2) 648 D := fun D0 h => by
    rw [pow_two, pow_two]; have := h.mul h D0; norm_num at this; exact this
  have l3 := sq D0 l2
  have o3 := sq le_rfl o2
  have half : ∀ x : B, ‖(1 / 2 : ℝ) • ((4 * fx.Λ)⁻¹ • x)‖ = 1 / 2 * (|(4 * fx.Λ)⁻¹| * ‖x‖) := fun x => by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have k1 : 0 ≤ |(kk0 fx)⁻¹| * (m * D) := mul_nonneg c1 mD
  have k2 : 0 ≤ |(4 * fx.Λ)⁻¹| * (m * D) := mul_nonneg c2 mD
  have a0 := mul_nonneg c1 n0; have a1 := mul_nonneg c1 n1; have a2 := mul_nonneg c1 n2
  have b0 := mul_nonneg c2 n0; have b1 := mul_nonneg c2 n1; have b2 := mul_nonneg c2 n2
  have d1 := mul_nonneg hK n1; have d2 := mul_nonneg hK n2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : Pa fx e F0 F1 w v - Pa fx e F0 F1 w' v' = (Ta fx e w v - Ta fx e w' v') - (kk0 fx)⁻¹ • ((2 * (algebraMap ℝ B fx.ρs + w) - 2 * (algebraMap ℝ B fx.ρs + w')) * F0
        + ((algebraMap ℝ B fx.ρs + w - e * (1 + v) ^ 2) - (algebraMap ℝ B fx.ρs + w' - e * (1 + v') ^ 2)) * F1) := by
      unfold Pa; simp only [Algebra.smul_def]; ring
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (mu l1.2.2 h0') (mu l2.2.2 h1'))) c1
    calc _ ≤ K * m * D + |(kk0 fx)⁻¹| * (8 * D * m + 18 * D * m) := add_le_add t1 h
      _ ≤ _ := by linarith
  · have e1 : Pb fx e F0 w v - Pb fx e F0 w' v' = (Tb fx e w v - Tb fx e w' v') + (1 / 2 : ℝ) • ((4 * fx.Λ)⁻¹ •
        (((algebraMap ℝ B fx.ρs + w - e * (1 + v) ^ 2) ^ 2 - (algebraMap ℝ B fx.ρs + w' - e * (1 + v') ^ 2) ^ 2) * F0)) := by
      unfold Pb; simp only [Algebra.smul_def]; ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [half]
    have h := mul_le_mul_of_nonneg_left (mu l3.2.2 h0') c2
    calc _ ≤ K * m * D + 1 / 2 * (|(4 * fx.Λ)⁻¹| * (648 * D * m)) := add_le_add t2 (mul_le_mul_of_nonneg_left h (by norm_num))
      _ ≤ _ := by linarith
  · unfold Pa
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (mu o1.1 (le_refl ‖F0‖)) (mu o2.1 (le_refl ‖F1‖)))) c1
    calc _ ≤ K * ‖e‖ + |(kk0 fx)⁻¹| * (8 * ‖F0‖ + 18 * ‖F1‖) := add_le_add t3 h
      _ ≤ _ := by linarith
  · unfold Pb
    refine (norm_add_le _ _).trans ?_
    rw [half]
    have h := mul_le_mul_of_nonneg_left (mu o3.1 (le_refl ‖F0‖)) c2
    calc _ ≤ K * ‖e‖ + 1 / 2 * (|(4 * fx.Λ)⁻¹| * (648 * ‖F0‖)) := add_le_add t4 (mul_le_mul_of_nonneg_left h (by norm_num))
      _ ≤ _ := by linarith

/-- **Existence.** -/
theorem fixp_ex {K : ℝ} (hK : 0 ≤ K) {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) (hm : 2 * K * m ≤ 1 / 2)
    (H : ∀ e F0 F1 w v w' v' : B, ‖e‖ ≤ m → ‖F0‖ ≤ m → ‖F1‖ ≤ m → ‖w‖ ≤ m → ‖v‖ ≤ m → ‖w'‖ ≤ m → ‖v'‖ ≤ m →
      ‖Pa fx e F0 F1 w v - Pa fx e F0 F1 w' v'‖ ≤ K * m * (‖w - w'‖ + ‖v - v'‖) ∧ ‖Pb fx e F0 w v - Pb fx e F0 w' v'‖ ≤ K * m * (‖w - w'‖ + ‖v - v'‖) ∧
      ‖Pa fx e F0 F1 0 0‖ ≤ K * (‖e‖ + ‖F0‖ + ‖F1‖) ∧ ‖Pb fx e F0 0 0‖ ≤ K * (‖e‖ + ‖F0‖ + ‖F1‖))
    (e F0 F1 : B) (he : ‖e‖ ≤ m) (h0 : ‖F0‖ ≤ m) (h1 : ‖F1‖ ≤ m) (hs : 2 * K * (‖e‖ + ‖F0‖ + ‖F1‖) ≤ m) :
    ∃ w v : B, ‖w‖ ≤ 2 * K * (‖e‖ + ‖F0‖ + ‖F1‖) ∧ ‖v‖ ≤ 2 * K * (‖e‖ + ‖F0‖ + ‖F1‖) ∧ w = Pa fx e F0 F1 w v ∧ v = Pb fx e F0 w v := by
  set r := 2 * K * (‖e‖ + ‖F0‖ + ‖F1‖) with hr
  have r0 : 0 ≤ r := by positivity
  let Φ : B × B → B × B := fun x => (Pa fx e F0 F1 x.1 x.2, Pb fx e F0 x.1 x.2)
  let s : Set (B × B) := Metric.closedBall 0 r
  have hin : ∀ x ∈ s, ‖x.1‖ ≤ r ∧ ‖x.2‖ ≤ r := fun x hx => by
    have h := mem_closedBall_zero_iff.1 hx
    exact ⟨(norm_fst_le x).trans h, (norm_snd_le x).trans h⟩
  have lip : ∀ x ∈ s, ∀ y ∈ s, ‖Φ x - Φ y‖ ≤ 1 / 2 * ‖x - y‖ := fun x hx y hy => by
    obtain ⟨a1, a2⟩ := hin x hx; obtain ⟨b1, b2⟩ := hin y hy
    obtain ⟨p1, p2, _, _⟩ := H e F0 F1 x.1 x.2 y.1 y.2 he h0 h1 (a1.trans hs) (a2.trans hs) (b1.trans hs) (b2.trans hs)
    have d1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
    have d2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
    have h2 : K * m * (‖x.1 - y.1‖ + ‖x.2 - y.2‖) ≤ 1 / 2 * ‖x - y‖ := by
      calc _ ≤ K * m * (‖x - y‖ + ‖x - y‖) := mul_le_mul_of_nonneg_left (add_le_add d1 d2) (by positivity)
        _ = 2 * K * m * ‖x - y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (norm_nonneg _)
    exact norm_prod_le_iff.2 ⟨p1.trans h2, p2.trans h2⟩
  have z : (0 : B × B) ∈ s := Metric.mem_closedBall_self r0
  have hz : ‖Φ 0‖ ≤ r / 2 := by
    obtain ⟨_, _, p1, p2⟩ := H e F0 F1 0 0 0 0 he h0 h1 (by simpa using m0) (by simpa using m0) (by simpa using m0) (by simpa using m0)
    have : r / 2 = K * (‖e‖ + ‖F0‖ + ‖F1‖) := by rw [hr]; ring
    rw [this]; exact norm_prod_le_iff.2 ⟨p1, p2⟩
  have maps : MapsTo Φ s s := fun x hx => by
    have h2 := lip x hx 0 z
    rw [sub_zero] at h2
    have h3 := mem_closedBall_zero_iff.1 hx
    refine mem_closedBall_zero_iff.2 ?_
    calc ‖Φ x‖ = ‖(Φ x - Φ 0) + Φ 0‖ := by rw [sub_add_cancel]
      _ ≤ 1 / 2 * r + r / 2 := (norm_add_le _ _).trans (add_le_add (h2.trans (by linarith)) hz)
      _ = r := by ring
  have con : ContractingWith (1 / 2) (maps.restrict Φ s s) := ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => by
    show dist (Φ x) (Φ y) ≤ _ * dist (x : B × B) y
    rw [dist_eq_norm, dist_eq_norm]; have := lip x x.2 y y.2; simpa using this⟩
  obtain ⟨y, hy, hf, _⟩ := con.exists_fixedPoint' Metric.isClosed_closedBall.isComplete maps z (edist_ne_top _ _)
  obtain ⟨a1, a2⟩ := hin y hy
  exact ⟨y.1, y.2, a1, a2, (congrArg Prod.fst hf).symm, (congrArg Prod.snd hf).symm⟩

/-- **Uniqueness.** -/
theorem fixp_un {K : ℝ} (hK : 0 ≤ K) {m : ℝ} (hm : 2 * K * m ≤ 1 / 2)
    (H : ∀ e F0 F1 w v w' v' : B, ‖e‖ ≤ m → ‖F0‖ ≤ m → ‖F1‖ ≤ m → ‖w‖ ≤ m → ‖v‖ ≤ m → ‖w'‖ ≤ m → ‖v'‖ ≤ m →
      ‖Pa fx e F0 F1 w v - Pa fx e F0 F1 w' v'‖ ≤ K * m * (‖w - w'‖ + ‖v - v'‖) ∧ ‖Pb fx e F0 w v - Pb fx e F0 w' v'‖ ≤ K * m * (‖w - w'‖ + ‖v - v'‖) ∧
      ‖Pa fx e F0 F1 0 0‖ ≤ K * (‖e‖ + ‖F0‖ + ‖F1‖) ∧ ‖Pb fx e F0 0 0‖ ≤ K * (‖e‖ + ‖F0‖ + ‖F1‖))
    {e F0 F1 w v w' v' : B} (he : ‖e‖ ≤ m) (h0 : ‖F0‖ ≤ m) (h1 : ‖F1‖ ≤ m) (hw : ‖w‖ ≤ m) (hv : ‖v‖ ≤ m) (hw' : ‖w'‖ ≤ m) (hv' : ‖v'‖ ≤ m)
    (e1 : w = Pa fx e F0 F1 w v) (e2 : v = Pb fx e F0 w v) (e1' : w' = Pa fx e F0 F1 w' v') (e2' : v' = Pb fx e F0 w' v') : w = w' ∧ v = v' := by
  obtain ⟨p1, p2, _, _⟩ := H e F0 F1 w v w' v' he h0 h1 hw hv hw' hv'
  rw [← e1, ← e1'] at p1
  rw [← e2, ← e2'] at p2
  have n1 := norm_nonneg (w - w')
  have n2 := norm_nonneg (v - v')
  have h2 : 2 * K * m * (‖w - w'‖ + ‖v - v'‖) ≤ 1 / 2 * (‖w - w'‖ + ‖v - v'‖) := mul_le_mul_of_nonneg_right hm (by positivity)
  constructor
  · exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))
  · exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith))

section map

variable {B' : Type} [NormedCommRing B'] [NormedAlgebra ℝ B'] [CompleteSpace B'] [NormOneClass B'] (φ : B →ₐ[ℝ] B') (C : ℝ) (hφ : ∀ x, ‖φ x‖ ≤ C * ‖x‖)
include hφ

theorem sr_map {c : ℕ → ℝ} (hc : Ent c) (r : B) : φ (sr c r) = sr c (φ r) := by
  have h := (sr_sum hc r).mapL (φ.toLinearMap.mkContinuous C hφ)
  refine h.unique ((sr_sum hc (φ r)).congr_fun fun a => ?_)
  show φ (c a • r ^ a) = c a • φ r ^ a
  rw [map_smul, map_pow]
theorem P_map (e F0 F1 w v : B) : φ (Pa fx e F0 F1 w v) = Pa fx (φ e) (φ F0) (φ F1) (φ w) (φ v) ∧ φ (Pb fx e F0 w v) = Pb fx (φ e) (φ F0) (φ w) (φ v) := by
  have hr : φ (algebraMap ℝ B fx.ρs + w) = algebraMap ℝ B' fx.ρs + φ w := by rw [map_add, AlgHom.commutes]
  have s1 := fun {c} (hc : Ent c) => (sr_map φ C hφ hc (algebraMap ℝ B fx.ρs + w)).trans (congrArg (sr c) hr)
  unfold Pa Pb Ta Tb
  simp only [map_sub, map_add, map_smul, map_mul, map_pow, map_one, map_ofNat, AlgHom.commutes, s1 (c0_ent fx), s1 (c1_ent fx), s1 (cN_ent fx)]
  exact ⟨trivial, trivial⟩

end map

end fixp

/-! ### Parity in `ς` -/

theorem sgn_mul (i j : ℤ) : ((-1:ℝ) ^ (i + j)) = (-1) ^ i * (-1) ^ j := zpow_add₀ (by norm_num) i j

theorem par_nm {W : Wgt ℤ ℝ} (j : ℤ) (x : ℝ) : W.n j ((-1:ℝ) ^ j * x) = W.n j x := by
  rcases Int.even_or_odd j with h | h
  · rw [h.neg_one_zpow, one_mul]
  · rw [h.neg_one_zpow, neg_one_mul, W.neg]
/-- `ς ↦ -ς`. -/
def parL (W : Wgt ℤ ℝ) : LA W →ₐ[ℝ] LA W :=
  AlgHom.ofLinearMap
    { toFun := fun f => ⟨fun j => (-1:ℝ) ^ j * f.co j, by simp only [par_nm]; exact f.sm⟩
      map_add' := fun f g => LA.ext' fun j => mul_add _ _ _
      map_smul' := fun c f => LA.ext' fun j => mul_left_comm _ _ _ }
    (LA.ext' fun j => by
      classical
      show (-1:ℝ) ^ j * (LA.sgl 0 1 : LA W).co j = (LA.sgl 0 1 : LA W).co j
      rw [sgl_co]; split_ifs with h
      · rw [h, zpow_zero, one_mul]
      · rw [mul_zero])
    (fun f g => LA.ext' fun j => by
      show (-1:ℝ) ^ j * ∑' i, f.co i * g.co (j - i) = ∑' i, ((-1:ℝ) ^ i * f.co i) * ((-1:ℝ) ^ (j - i) * g.co (j - i))
      rw [← tsum_mul_left]
      refine tsum_congr fun i => ?_
      have h := sgn_mul i (j - i)
      rw [add_sub_cancel] at h
      rw [h]; ring)
theorem parL_co {W : Wgt ℤ ℝ} (f : LA W) (j : ℤ) : (parL W f).co j = (-1:ℝ) ^ j * f.co j := rfl
theorem parL_norm {W : Wgt ℤ ℝ} (f : LA W) : ‖parL W f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, LA.norm_def, LA.norm_def]; exact le_of_eq (tsum_congr fun j => par_nm j _)
theorem parL_iff {W : Wgt ℤ ℝ} (f : LA W) : parL W f = f ↔ ∀ j, Odd j → f.co j = 0 := by
  refine ⟨fun h j hj => ?_, fun h => LA.ext' fun j => ?_⟩
  · have h1 := congrArg (fun f => LA.co f j) h
    simp only [parL_co, hj.neg_one_zpow] at h1; linarith
  · rw [parL_co]
    rcases Int.even_or_odd j with h' | h'
    · rw [h'.neg_one_zpow, one_mul]
    · rw [h j h', mul_zero]

/-- `κ = 0` and `ς ↦ -ς`. -/
def pq {N : ℕ} {W : Wgt ℤ ℝ} : Tr N (LA W) →ₐ[ℝ] Tr N (LA W) := pr (parL W) 1 le_rfl
theorem pq_norm {N : ℕ} {W : Wgt ℤ ℝ} (f : Tr N (LA W)) : ‖pq f‖ ≤ 1 * ‖f‖ := pr_norm _ _ _ (by simp) 1 zero_le_one parL_norm f
theorem pq_iff {N : ℕ} {W : Wgt ℤ ℝ} (f : Tr N (LA W)) : pq f = f ↔ (∀ q, ¬ K00 N q → f.co q = 0) ∧ ∀ q, K00 N q → ∀ j, Odd j → (f.co q).co j = 0 := by
  have h0 : ∀ q, (pq f).co q = if K00 N q then parL W (f.co q) else 0 := fun q => by
    show (if K00 N q then (1:ℝ) ^ q.2.2 • parL W (f.co q) else 0) = _
    rw [one_pow, one_smul]
  refine ⟨fun h => ⟨fun q hq => ?_, fun q hq => (parL_iff _).1 ?_⟩, fun h => Tr.ext' fun q _ => ?_⟩
  · rw [← h, h0, if_neg hq]
  · have := h0 q; rw [if_pos hq, h] at this; exact this.symm
  · rw [h0]; split_ifs with hq
    · exact (parL_iff _).2 (h.2 q hq)
    · exact (h.1 q hq).symm

end FoldT

end

end ExA

end KerrPerfectFluid
