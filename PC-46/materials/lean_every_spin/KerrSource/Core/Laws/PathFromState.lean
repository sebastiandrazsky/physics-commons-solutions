import KerrSource.Core.Laws.Composition
import KerrSource.Core.Fold.Sizes

/-! # The adapted path is controlled by the state -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace FoldT

/-- Small constants. -/
theorem fold_const (fx : Fx) (Ke de Kt M : ℝ) (h1 : 0 ≤ Ke) (h2 : 0 < de) (h3 : 0 ≤ Kt) (hM : 1 ≤ M) : ∃ δ : ℝ, 0 < δ ∧ M * δ ≤ de ∧ M * δ ≤ 1 ∧
    2 * Kt * (M * δ) ≤ 1 / 2 ∧ Ke * (2 * (M * δ)) ≤ 4 * fx.Λ ∧ Ke * (M * δ) ≤ |fx.ρs ^ 2 * kk0 fx| / 2 := by
  obtain ⟨_, _, _, hk, _, _, hL⟩ := facts fx
  have hs := fx.hs.1
  have h4 : 0 < |fx.ρs ^ 2 * kk0 fx| := abs_pos.2 (mul_ne_zero (by positivity) hk)
  set c := min de (min 1 (min (1 / (4 * (Kt + 1))) (min (2 * fx.Λ / (Ke + 1)) (|fx.ρs ^ 2 * kk0 fx| / (2 * (Ke + 1)))))) with hc
  have c0 : 0 < c := by positivity
  have a1 : c ≤ de := min_le_left _ _
  have a2 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : c ≤ 1 / (4 * (Kt + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have a4 : c ≤ 2 * fx.Λ / (Ke + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a5 : c ≤ |fx.ρs ^ 2 * kk0 fx| / (2 * (Ke + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [le_div_iff₀ (by positivity)] at a3 a4 a5
  have e : M * (c / M) = c := mul_div_cancel₀ _ (by positivity)
  refine ⟨c / M, by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e] <;> nlinarith

/-- `ς∂_ς ς² = 2ς²`. -/
theorem dsg (p : Par fx) : dT p (sg p 5 * sg p 5) = 2 * (sg p 3 * sg p 3) := by
  have h : ∀ a, sg p a * sg p a = Tr.cst p.N (LA.sgl 2 1) := fun a => by rw [sg, cst_mul, LA.sgl_mul, mul_one]; rfl
  rw [h 5, h 3, dT_cst, Algebra.smul_def]; congr 1; push_cast; exact map_ofNat _ 2

/-- Sizes of `ω` and `q`. -/
theorem wq_est {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B] {ω q E1 D4 K4 : B} {l c : ℝ} (hl : 0 < l) (hc : c ≠ 0)
    (o1 : (1 + ω) * (algebraMap ℝ B (2 * l) + E1) = algebraMap ℝ B (2 * l)) (o2 : q * K4 = (1 + ω) * D4) (n1 : ‖E1‖ ≤ l)
    (nK : ‖K4 - algebraMap ℝ B c‖ ≤ |c| / 2) : ‖ω‖ ≤ ‖E1‖ / l ∧ ‖ω‖ ≤ 1 ∧ ‖q‖ ≤ 4 * ‖D4‖ / |c| := by
  have h : algebraMap ℝ B (2 * l) * ω = -((1 + ω) * E1) := by linear_combination o1
  have h1 : 2 * l * ‖ω‖ = ‖(1 + ω) * E1‖ := by
    rw [← norm_neg ((1 + ω) * E1), ← h, ← Algebra.smul_def, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 : ‖(1 + ω) * E1‖ ≤ ‖E1‖ + ‖ω‖ * ‖E1‖ := by
    rw [add_mul, one_mul]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
  have h3 := mul_le_mul_of_nonneg_left n1 (norm_nonneg ω)
  have h4 : ‖ω‖ * l ≤ ‖E1‖ := by linarith
  have w1 : ‖ω‖ ≤ 1 := le_of_mul_le_mul_right (by linarith) hl
  refine ⟨(le_div_iff₀ hl).2 h4, w1, ?_⟩
  obtain ⟨b, hb, nb⟩ := inv_near hc nK
  have h5 : q = (1 + ω) * D4 * b := by rw [← o2, mul_assoc, hb, mul_one]
  have h6 : ‖1 + ω‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  calc ‖q‖ = ‖(1 + ω) * D4 * b‖ := congrArg _ h5
    _ ≤ (2 * ‖D4‖) * (2 / |c|) := (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))) nb (norm_nonneg _) (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Everything about the fold in `PT 3`. -/
theorem fold_data (fx : Fx) : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ.toNNReal u → p.Adp u w → p.eta u w ≤ δ.toNNReal →
    ∃ T : ℝ, 0 ≤ T ∧ ENNReal.ofReal T ≤ ENNReal.ofReal (p.ϖ⁻¹ ^ 2) * p.szc u (w.dch fx) ∧
    ‖Lk p u 3 (by norm_num)‖ + ‖Gk p u 3 (by norm_num)‖ ≤ K * (p.Ro⁻¹ + T) ∧
    ‖dL p u‖ + ‖dG p u‖ ≤ K * (p.Ro⁻¹ + T) := by
  obtain ⟨Kj, hKj, J⟩ := jets fx
  obtain ⟨Ke, de, hKe, hde, hde1, ES⟩ := fold_est fx
  obtain ⟨Kt, hKt, TL⟩ := T_lip fx
  obtain ⟨_, _, _, hk, hL4, hx0, hL⟩ := facts fx
  have hθ := fx.θpos
  have hx : 0 < fx.ρs * (1 - fx.ρs) := mul_pos fx.hs.1 (by linarith [fx.hs.2])
  have hx1 : fx.ρs * (1 - fx.ρs) ≤ 1 := by nlinarith [fx.hs.1, fx.hs.2]
  have hc4 : 0 < |fx.ρs ^ 2 * kk0 fx| := abs_pos.2 (mul_ne_zero (by have := fx.hs.1; positivity) hk)
  set y := (fx.ρs * (1 - fx.ρs))⁻¹ with hy
  have y0 : 0 < y := inv_pos.2 hx
  set E0 := 48 / fx.θ with hE0
  have E00 : 0 < E0 := by positivity
  set KJ := 1 + Kj * Ke + Kj * Ke ^ 2 with hKJ
  have KJ1 : 1 ≤ KJ := by have := mul_nonneg hKj hKe; have := mul_nonneg hKj (sq_nonneg Ke); linarith
  set M := 1 + E0 + KJ with hM
  obtain ⟨δ, hδ, c1', c2', c3', c4', c5'⟩ := fold_const fx Ke de Kt M hKe hde hKt (by linarith)
  set C := |(kk0 fx)⁻¹| * (3 * Ke * KJ) + |(4 * fx.Λ)⁻¹| * Ke ^ 2 * KJ with hC
  have C0 : 0 ≤ C := by positivity
  refine ⟨(y + 2) * (4 * Kt * E0 + 2 * C) + y * Ke * (8 * Ke * (E0 + KJ) / |fx.ρs ^ 2 * kk0 fx|) + 2 * (Ke * (E0 + KJ) / (4 * fx.Λ)), δ, by positivity, hδ,
    fun p u w hS hA hη => ?_⟩
  have hδ' : ((δ.toNNReal : ℝ≥0) : ℝ) = δ := Real.coe_toNNReal _ hδ.le
  set R := p.Ro⁻¹ with hR
  have R0 : 0 < R := inv_pos.2 p.Ro_pos
  have R1 : R ≤ δ := by have := hS.R; rwa [hδ'] at this
  set f := w.dch fx with hf
  set T := p.ϖ⁻¹ ^ 2 * ‖p.at_ u 3 (by norm_num) fx.ρs f‖ with hT
  have T0 : 0 ≤ T := by positivity
  have hTe : ENNReal.ofReal T ≤ ENNReal.ofReal (p.ϖ⁻¹ ^ 2) * p.szc u f := by
    rw [hT, ENNReal.ofReal_mul (by positivity), ofReal_norm_eq_enorm]
    refine mul_le_mul_right (le_trans (at_le_sN p u 3 (by norm_num) ⟨fx.ρs, fx.hs.1.le, fx.hs.2.le⟩ f) ?_) _
    exact le_self_add.trans (le_self_add.trans le_self_add)
  have T1 : T ≤ δ := by
    have h : ENNReal.ofReal T ≤ (δ.toNNReal : ℝ≥0∞) := hTe.trans (le_add_self.trans hη)
    exact (ENNReal.ofReal_le_ofReal_iff hδ.le).1 h
  refine ⟨T, T0, hTe, ?_⟩
  obtain ⟨nL, nG, nI⟩ := pts_le p u 3 (by norm_num) hS.path
  rw [hδ'] at nL nG nI
  -- names
  set L := Lk p u 3 (by norm_num) with hLd
  set G := Gk p u 3 (by norm_num) with hGd
  set v := Ik p u 3 (by norm_num) with hvd
  set W := (fx.ρs * (1 - fx.ρs)) • L with hW
  set e := si p 3 * si p 3 with he
  have ne : ‖e‖ ≤ E0 * R := e_norm p 3 (by norm_num)
  have nW : ‖W‖ ≤ ‖L‖ := by
    rw [hW, norm_smul, Real.norm_eq_abs, abs_of_pos hx]; exact mul_le_of_le_one_left (norm_nonneg _) hx1
  have m0 : 0 ≤ M * δ := by positivity
  have dM : δ ≤ M * δ := le_mul_of_one_le_left hδ.le (by linarith)
  have hem : ‖e‖ ≤ M * δ := ne.trans (mul_le_mul (by linarith) R1 R0.le (by linarith))
  have hTm : KJ * T ≤ M * δ := mul_le_mul (by linarith) T1 T0 (by linarith)
  have z0 : ‖(0 : p.PT 3)‖ ≤ M * δ := by rw [norm_zero]; exact m0
  obtain ⟨_, ⟨ri, hri, _⟩, nr, _⟩ := ES (p.PT 3) (M * δ) m0 c1' e W v G 0 0 0 0 hem (nW.trans (nL.trans dM)) (nI.trans dM) (nG.trans dM) z0 z0
  obtain ⟨j0, j1, j2, j3, j4⟩ := J p u f ri Ke hri nr
  set E := EK p u 3 (by norm_num) fx.ρs with hE
  have pKT : ∀ {x : ℝ}, x ≤ KJ → x * T ≤ KJ * T := fun h => mul_le_mul_of_nonneg_right h T0
  have t1 := mul_nonneg hKj hKe
  have t2 := mul_nonneg hKj (sq_nonneg Ke)
  replace j0 : ‖E f‖ ≤ KJ * T := j0.trans (by have := pKT KJ1; linarith)
  replace j1 : ‖E (mc Vb f)‖ ≤ KJ * T := j1.trans (pKT (by linarith))
  replace j2 : ‖E (mc V f) - E (mc Vb f)‖ ≤ KJ * T := j2.trans (by have := pKT KJ1; linarith)
  replace j3 : ‖E (mc V (mc Vb f)) - E (mc Vb (mc Vb f))‖ ≤ KJ * T := j3.trans (pKT (by linarith))
  replace j4 : ‖E (mc Vb (mc Vb f))‖ ≤ KJ * T := j4.trans (pKT (by linarith))
  obtain ⟨⟨j, hj⟩, _, nr, nrt, nE1, nD4, nK4⟩ := ES (p.PT 3) (M * δ) m0 c1' e W v G (E f) (E (mc Vb (mc Vb f))) (E (mc V f) - E (mc Vb f))
    (E (mc V (mc Vb f)) - E (mc Vb (mc Vb f))) hem (nW.trans (nL.trans dM)) (nI.trans dM) (nG.trans dM) (j0.trans hTm) (j4.trans hTm)
  -- the two conditions
  obtain ⟨a1, a2⟩ := (adp_iff p u 3 (by norm_num) w).1 hA
  have a3 : E (mc Vb w.s) = 0 := by rw [mcVb_eq, map_mul, show E (mc Dn w.s) = 0 from a2, mul_zero]
  set Z := Zk p u 3 (by norm_num) with hZ
  set H := Nk p u 3 (by norm_num) fx.ρs with hH
  have s0 : 4 * E w.s = -((Z - H) ^ 2 * E w.ch) := (EK_s p u 3 (by norm_num) fx.ρs w).1
  have s1 : 4 * E (mc V w.s) = -(2 * (Z - H) * Z * E w.ch + (Z - H) ^ 2 * E (mc V w.ch)) := (EK_s p u 3 (by norm_num) fx.ρs w).2.1
  have s2 : 4 * E (mc Vb w.s) = 2 * (Z - H) * H * E w.ch - (Z - H) ^ 2 * E (mc Vb w.ch) := (EK_s p u 3 (by norm_num) fx.ρs w).2.2.1
  have s3 : 4 * E (mc Vb (mc Vb w.s)) = 2 * (-(H * H) + (Z - H) * H) * E w.ch + 4 * (Z - H) * H * E (mc Vb w.ch) - (Z - H) ^ 2 * E (mc Vb (mc Vb w.ch)) :=
    (EK_s p u 3 (by norm_num) fx.ρs w).2.2.2.1
  have s4 : 4 * E (mc V (mc Vb w.s)) = 2 * Z * H * E w.ch + 2 * (Z - H) * H * E (mc V w.ch) - 2 * (Z - H) * Z * E (mc Vb w.ch) - (Z - H) ^ 2 * E (mc V (mc Vb w.ch)) :=
    (EK_s p u 3 (by norm_num) fx.ρs w).2.2.2.2
  have x0' : E w.ch = sr (c0 fx) (algebraMap ℝ (p.PT 3) fx.ρs + W) + E f := (EK_ch p u 3 (by norm_num) fx.ρs w).1
  have x1 : E (mc Vb w.ch) = sr (c1 fx) (algebraMap ℝ (p.PT 3) fx.ρs + W) + E (mc Vb f) := (EK_ch p u 3 (by norm_num) fx.ρs w).2.1
  have x2 : E (mc Vb (mc Vb w.ch)) = sr (c2 fx) (algebraMap ℝ (p.PT 3) fx.ρs + W) + E (mc Vb (mc Vb f)) := (EK_ch p u 3 (by norm_num) fx.ρs w).2.2.1
  have x3 : E (mc V w.ch) = E (mc Vb w.ch) + (E (mc V f) - E (mc Vb f)) := (EK_ch p u 3 (by norm_num) fx.ρs w).2.2.2.1
  have x4 : E (mc V (mc Vb w.ch)) = E (mc Vb (mc Vb w.ch)) + (E (mc V (mc Vb f)) - E (mc Vb (mc Vb f))) := (EK_ch p u 3 (by norm_num) fx.ρs w).2.2.2.2
  have sm : ∀ (c : ℝ) (y : p.PT 3), c • y = algebraMap ℝ (p.PT 3) c * y := fun c y => Algebra.smul_def c y
  have g3 : (1 + G) * (1 + v) = 1 := GI p u 3 (by norm_num)
  have a1' : E w.s = (-fx.Λ) • (sg p 3 * sg p 3) := a1
  have A1 : (Z - H) ^ 2 * E w.ch = algebraMap ℝ (p.PT 3) (4 * fx.Λ) * (sg p 3 * sg p 3) := by
    rw [a1', sm, map_neg] at s0
    rw [map_mul, map_ofNat]; linear_combination s0
  have A2 : 2 * (Z - H) * H * E w.ch - (Z - H) ^ 2 * E (mc Vb w.ch) = 0 := by rw [← s2, a3, mul_zero]
  obtain ⟨B1, B2, b3, b4, b5⟩ := fold_alg (r := algebraMap ℝ (p.PT 3) fx.ρs + W) (Z := Z) (H := H) (i := si p 3) (g := G) (v := v) (τ := e * (1 + v) ^ 2)
    (sg_si p 3) g3 rfl rfl rfl hj x3 x4 A1 A2
  -- step 1: `w`, `v`
  have Wm := nW.trans (nL.trans dM)
  have vm := nI.trans dM
  obtain ⟨l1, l2, l3, l4⟩ := TL (p.PT 3) (M * δ) m0 c2' e W v 0 0 hem Wm vm z0 z0
  rw [sub_zero, sub_zero] at l1 l2
  have F1 := ((fold_eq fx e W v (E f) (E (mc Vb f))).1).1 (by rw [← x0', ← x1]; exact B2)
  have F2 := ((fold_eq fx e W v (E f) (E (mc Vb f))).2).1 (by rw [← x0']; exact B1)
  have mu : ∀ {a b : p.PT 3} {x y : ℝ}, ‖a‖ ≤ x → ‖b‖ ≤ y → ‖a * b‖ ≤ x * y := fun ha hb =>
    (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have n2 : ‖(2 : p.PT 3)‖ ≤ 2 := by rw [← map_ofNat (algebraMap ℝ (p.PT 3)) 2, norm_algebraMap']; norm_num
  have r1 : ‖(kk0 fx)⁻¹ • (2 * (algebraMap ℝ (p.PT 3) fx.ρs + W) * E f + (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) * E (mc Vb f))‖ ≤ |(kk0 fx)⁻¹| * (3 * Ke * KJ) * T := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |(kk0 fx)⁻¹| * (2 * Ke * (KJ * T) + Ke * (KJ * T)) := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (mu (mu n2 nr) j0) (mu nrt j1))) (abs_nonneg _)
      _ = _ := by ring
  have r2 : ‖(1 / 2 : ℝ) • ((4 * fx.Λ)⁻¹ • ((algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) ^ 2 * E f))‖ ≤ |(4 * fx.Λ)⁻¹| * Ke ^ 2 * KJ * T := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have h := mul_le_mul_of_nonneg_left (mu ((norm_pow_le _ 2).trans (pow_le_pow_left₀ (norm_nonneg _) nrt 2)) j0) (abs_nonneg (4 * fx.Λ)⁻¹)
    have h' : 0 ≤ |(4 * fx.Λ)⁻¹| * (Ke ^ 2 * (KJ * T)) := by positivity
    calc _ ≤ 1 / 2 * (|(4 * fx.Λ)⁻¹| * (Ke ^ 2 * (KJ * T))) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ _ := by linarith
  have w1 : ‖W‖ ≤ Kt * (M * δ) * (‖W‖ + ‖v‖) + Kt * ‖e‖ + |(kk0 fx)⁻¹| * (3 * Ke * KJ) * T := by
    calc ‖W‖ = ‖(Ta fx e W v - Ta fx e 0 0) + Ta fx e 0 0 - (kk0 fx)⁻¹ • (2 * (algebraMap ℝ (p.PT 3) fx.ρs + W) * E f + (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) * E (mc Vb f))‖ := by
          rw [sub_add_cancel, ← F1]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add l1 l3)) r1)
  have v1 : ‖v‖ ≤ Kt * (M * δ) * (‖W‖ + ‖v‖) + Kt * ‖e‖ + |(4 * fx.Λ)⁻¹| * Ke ^ 2 * KJ * T := by
    calc ‖v‖ = ‖(Tb fx e W v - Tb fx e 0 0) + Tb fx e 0 0 + (1 / 2 : ℝ) • ((4 * fx.Λ)⁻¹ • ((algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) ^ 2 * E f))‖ := by
          rw [sub_add_cancel, ← F2]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add l2 l4)) r2)
  have hs : ‖W‖ + ‖v‖ ≤ (4 * Kt * E0 + 2 * C) * (R + T) := by
    set S := ‖W‖ + ‖v‖ with hSd
    have S0 : 0 ≤ S := by positivity
    have q1 : 2 * Kt * (M * δ) * S ≤ 1 / 2 * S := mul_le_mul_of_nonneg_right c3' S0
    have q2 : Kt * ‖e‖ ≤ Kt * (E0 * R) := mul_le_mul_of_nonneg_left ne hKt
    have q3 : S ≤ 4 * Kt * E0 * R + 2 * C * T := by
      have : C * T = |(kk0 fx)⁻¹| * (3 * Ke * KJ) * T + |(4 * fx.Λ)⁻¹| * Ke ^ 2 * KJ * T := by rw [hC]; ring
      linarith
    have q4 : 0 ≤ 4 * Kt * E0 * T := by positivity
    have q5 : 0 ≤ 2 * C * R := by positivity
    linarith
  have hL' : ‖L‖ = y * ‖W‖ := by
    rw [hW, norm_smul, Real.norm_eq_abs, abs_of_pos hx, hy, inv_mul_cancel_left₀ hx.ne']
  have hG' : ‖G‖ ≤ 2 * ‖v‖ := by
    have h : G = -(v * (1 + G)) := by linear_combination g3
    have h1 : ‖1 + G‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [nG.trans (dM.trans c2')])
    calc ‖G‖ = ‖-(v * (1 + G))‖ := congrArg _ h
      _ = ‖v * (1 + G)‖ := norm_neg _
      _ ≤ ‖v‖ * 2 := mu le_rfl h1
      _ = _ := mul_comm _ _
  have RT : 0 ≤ R + T := by positivity
  -- step 2: `ω`, `δℓ`
  have hes : e * (sg p 3 * sg p 3) = 1 := by linear_combination (sg p 3 * si p 3 + 1) * sg_si p 3
  have o1 : (1 + ow p u) * (algebraMap ℝ (p.PT 3) (2 * (4 * fx.Λ)) + (4 * (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) * (e * (1 + v) ^ 2) * E w.ch
      - (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) ^ 2 * (E (mc V f) - E (mc Vb f)))) = algebraMap ℝ (p.PT 3) (2 * (4 * fx.Λ)) := by
    have h : dT p (EK p u 5 le_rfl fx.ρs w.s) = -(1 + ow p u) * E (mc V w.s) + (1 + ow p u + (fx.ρs * (1 - fx.ρs)) • (dL p u * ri)) * E (mc Vb w.s) := EK_der p u fx.ρs ri hri w.s
    rw [((adp_iff p u 5 le_rfl w).1 hA).1, map_smul, dsg, a3, mul_zero, add_zero, sm, map_neg] at h
    rw [map_mul (algebraMap ℝ (p.PT 3)) 2 (4 * fx.Λ), map_ofNat, ← b3, ← s1, map_mul (algebraMap ℝ (p.PT 3)) 4 fx.Λ, map_ofNat]
    linear_combination (4 * e) * h + (8 * algebraMap ℝ (p.PT 3) fx.Λ) * hes
  have o2 : ((fx.ρs * (1 - fx.ρs)) • (dL p u * ri)) * (2 * e * (algebraMap ℝ (p.PT 3) fx.ρs + W) * E w.ch + 4 * (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W) ^ 2 * E w.ch
      - (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) ^ 2 * E (mc Vb (mc Vb w.ch))) =
      (1 + ow p u) * (-(4 * e * (algebraMap ℝ (p.PT 3) fx.ρs + W) * E w.ch) - 2 * (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) * (algebraMap ℝ (p.PT 3) fx.ρs + W) * (E (mc V f) - E (mc Vb f))
      - (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) ^ 2 * (E (mc V (mc Vb f)) - E (mc Vb (mc Vb f)))) := by
    have h : dT p (EK p u 5 le_rfl fx.ρs (mc Vb w.s)) = -(1 + ow p u) * E (mc V (mc Vb w.s)) + (1 + ow p u + (fx.ρs * (1 - fx.ρs)) • (dL p u * ri)) * E (mc Vb (mc Vb w.s)) :=
      EK_der p u fx.ρs ri hri (mc Vb w.s)
    rw [show EK p u 5 le_rfl fx.ρs (mc Vb w.s) = 0 by rw [mcVb_eq, map_mul, ((adp_iff p u 5 le_rfl w).1 hA).2, mul_zero], map_zero] at h
    have c4 := b4.symm; have c5 := b5.symm
    rw [← s3] at c4; rw [← s4, ← s3] at c5
    refine (congrArg _ c4).trans (Eq.trans ?_ (congrArg _ c5).symm)
    linear_combination (-4 * e) * h
  -- step 3: sizes
  set ω := ow p u with hω
  set q := (fx.ρs * (1 - fx.ρs)) • (dL p u * ri) with hq
  set E1 := 4 * (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) * (e * (1 + v) ^ 2) * E w.ch
      - (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) ^ 2 * (E (mc V f) - E (mc Vb f)) with hE1
  set D4 := -(4 * e * (algebraMap ℝ (p.PT 3) fx.ρs + W) * E w.ch) - 2 * (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) * (algebraMap ℝ (p.PT 3) fx.ρs + W) * (E (mc V f) - E (mc Vb f))
      - (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) ^ 2 * (E (mc V (mc Vb f)) - E (mc Vb (mc Vb f))) with hD4
  set K4 := 2 * e * (algebraMap ℝ (p.PT 3) fx.ρs + W) * E w.ch + 4 * (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W) ^ 2 * E w.ch
      - (1 + G) ^ 2 * (algebraMap ℝ (p.PT 3) fx.ρs + W - e * (1 + v) ^ 2) ^ 2 * E (mc Vb (mc Vb w.ch)) with hK4
  have nE1' : ‖E1‖ ≤ Ke * (‖e‖ + ‖E (mc V f) - E (mc Vb f)‖) := by rw [hE1, x0']; exact nE1
  have nD4' : ‖D4‖ ≤ Ke * (‖e‖ + ‖E (mc V f) - E (mc Vb f)‖ + ‖E (mc V (mc Vb f)) - E (mc Vb (mc Vb f))‖) := by rw [hD4, x0']; exact nD4
  have nK4' : ‖K4 - algebraMap ℝ (p.PT 3) (-(fx.ρs ^ 2 * kk0 fx))‖ ≤ Ke * (M * δ) := by rw [hK4, x0', x2]; exact nK4
  have eR : E0 * R + KJ * T ≤ (E0 + KJ) * (R + T) := by
    have := mul_nonneg E00.le T0
    have := mul_nonneg (zero_le_one.trans KJ1) R0.le
    linarith
  have hE1a : ‖E1‖ ≤ Ke * (E0 + KJ) * (R + T) := nE1'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hKe)
  have hE1b : ‖E1‖ ≤ 4 * fx.Λ := (nE1'.trans (mul_le_mul_of_nonneg_left (by linarith [j2.trans hTm]) hKe)).trans c4'
  have hD4a : ‖D4‖ ≤ 2 * Ke * (E0 + KJ) * (R + T) := nD4'.trans (by
    have := mul_le_mul_of_nonneg_left (show ‖e‖ + ‖E (mc V f) - E (mc Vb f)‖ + ‖E (mc V (mc Vb f)) - E (mc Vb (mc Vb f))‖ ≤ 2 * ((E0 + KJ) * (R + T)) by
      have := mul_nonneg E00.le R0.le
      linarith) hKe
    linarith)
  have hcn : -(fx.ρs ^ 2 * kk0 fx) ≠ 0 := by rw [← abs_pos, abs_neg]; exact hc4
  obtain ⟨nω, ω1, nq'⟩ := wq_est (by positivity) hcn o1 o2 hE1b (nK4'.trans (by rw [abs_neg]; exact c5'))
  rw [abs_neg] at nq'
  have ωb : ‖ω‖ ≤ Ke * (E0 + KJ) / (4 * fx.Λ) * (R + T) := nω.trans (by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hE1a (by positivity))
  have nq : ‖q‖ ≤ 8 * Ke * (E0 + KJ) / |fx.ρs ^ 2 * kk0 fx| * (R + T) := nq'.trans (by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity))
  have nL' : ‖dL p u‖ ≤ y * Ke * ‖q‖ := by
    have h : dL p u = y • (q * (algebraMap ℝ (p.PT 3) fx.ρs + W)) := by
      have hri' : (algebraMap ℝ (p.PT 3) fx.ρs + W) * ri = 1 := hri
      have h1 : algebraMap ℝ (p.PT 3) y * algebraMap ℝ (p.PT 3) (fx.ρs * (1 - fx.ρs)) = 1 := by rw [← map_mul, hy, inv_mul_cancel₀ hx.ne', map_one]
      rw [hq, sm, sm]; linear_combination (-(dL p u) * (algebraMap ℝ (p.PT 3) fx.ρs + W) * ri) * h1 - dL p u * hri'
    calc ‖dL p u‖ = ‖y • (q * (algebraMap ℝ (p.PT 3) fx.ρs + W))‖ := congrArg _ h
      _ = y * ‖q * (algebraMap ℝ (p.PT 3) fx.ρs + W)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos y0]
      _ ≤ y * (‖q‖ * Ke) := mul_le_mul_of_nonneg_left (mu le_rfl nr) y0.le
      _ = _ := by ring
  have nG' : ‖dG p u‖ ≤ 2 * ‖ω‖ := by
    have h : dG p u = ω * (1 + G) := by
      have : ω = dG p u * (1 + v) := rfl
      rw [this]; linear_combination (-(dG p u)) * g3
    have h1 : ‖1 + G‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [nG.trans (dM.trans c2')])
    calc ‖dG p u‖ = ‖ω * (1 + G)‖ := congrArg _ h
      _ ≤ ‖ω‖ * 2 := mu le_rfl h1
      _ = _ := mul_comm _ _
  have t3 : 0 ≤ y * Ke * (8 * Ke * (E0 + KJ) / |fx.ρs ^ 2 * kk0 fx|) := by positivity
  have t4 : 0 ≤ 2 * (Ke * (E0 + KJ) / (4 * fx.Λ)) := by positivity
  have t5 : 0 ≤ (y + 2) * (4 * Kt * E0 + 2 * C) := by positivity
  constructor
  · have h1 : ‖L‖ + ‖G‖ ≤ (y + 2) * (‖W‖ + ‖v‖) := by
      have := mul_nonneg y0.le (norm_nonneg v)
      have := norm_nonneg W
      rw [hL']; linarith
    calc _ ≤ (y + 2) * ((4 * Kt * E0 + 2 * C) * (R + T)) := h1.trans (mul_le_mul_of_nonneg_left hs (by positivity))
      _ = (y + 2) * (4 * Kt * E0 + 2 * C) * (R + T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) RT
  · calc _ ≤ y * Ke * (8 * Ke * (E0 + KJ) / |fx.ρs ^ 2 * kk0 fx| * (R + T)) + 2 * (Ke * (E0 + KJ) / (4 * fx.Λ) * (R + T)) :=
          add_le_add (nL'.trans (mul_le_mul_of_nonneg_left nq (by positivity))) (nG'.trans (by linarith))
      _ = (y * Ke * (8 * Ke * (E0 + KJ) / |fx.ρs ^ 2 * kk0 fx|) + 2 * (Ke * (E0 + KJ) / (4 * fx.Λ))) * (R + T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) RT

theorem pw53 (j : ℤ) : pw 5 j = pw 3 j + pw 3 j * |(j:ℝ)| := by
  have h : Real.sqrt (1 + |(j:ℝ)|) ^ 2 = 1 + |(j:ℝ)| := Real.sq_sqrt (by positivity)
  unfold pw; rw [show Real.sqrt (1 + |(j:ℝ)|) ^ 5 = Real.sqrt (1 + |(j:ℝ)|) ^ 3 * Real.sqrt (1 + |(j:ℝ)|) ^ 2 by ring, h]; ring

/-- Weight 5 is weight 3 plus one derivative. -/
theorem nrm5 (p : Par fx) (f : p.LP) : ‖f‖ = ‖p.toPT 3 (by norm_num) f‖ + ‖dLA p.toRd f‖ := by
  rw [LA.norm_def, LA.norm_def, LA.norm_def, ← Summable.tsum_add (p.toPT 3 _ f).sm (dLA p.toRd f).sm]
  refine tsum_congr fun j => ?_
  rw [toPT_co]
  show om p.Ro p.ri j * pw 5 j * |f.co j| = om p.Ro p.ri j * pw 3 j * |f.co j| + om p.Ro p.ri j * pw 3 j * |(j:ℝ) * f.co j|
  rw [pw53, abs_mul]; ring
theorem dL_ser (p : Par fx) (c : ℕ → p.LP) : dT p (Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (c k)) = Tr.ser p.N fun k => p.ν ^ k • dLA p.toRd (c k) := by
  refine Tr.ext' fun q hq => ?_
  rw [dT_co]
  obtain ⟨i, j, k⟩ := q
  show (if K00 p.N (i, j, k) then dLA p.toRd (if i = 0 ∧ j = 0 ∧ k < p.N then p.ν ^ k • p.toPT 5 le_rfl (c k) else 0) else 0)
    = if i = 0 ∧ j = 0 ∧ k < p.N then p.ν ^ k • dLA p.toRd (c k) else 0
  by_cases h : i = 0 ∧ j = 0 ∧ k < p.N
  · rw [if_pos h, if_pos h, if_pos (show K00 p.N (i, j, k) from h)]
    refine LA.ext' fun m => ?_
    show (m:ℝ) * (p.ν ^ k * (p.toPT 5 le_rfl (c k)).co m) = p.ν ^ k * ((m:ℝ) * (c k).co m)
    rw [toPT_co]; ring
  · rw [if_neg (show ¬ K00 p.N (i, j, k) from h), if_neg h]
/-- The bound of `fold_data`, in `ℝ≥0∞`. -/
theorem fold_enn {K a R T : ℝ} {S : ℝ≥0∞} (hK : 0 ≤ K) (hR : 0 ≤ R) (hT : 0 ≤ T) (h : a ≤ K * (R + T)) (hS : ENNReal.ofReal T ≤ S) :
    ENNReal.ofReal a ≤ (K.toNNReal : ℝ≥0∞) * (ENNReal.ofReal R + S) := by
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_add hR hT]
  exact mul_le_mul_right (add_le_add le_rfl hS) _
theorem ser_nrm {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (p : Par fx) (c : ℕ → E) : ‖(Tr.ser p.N fun k => p.ν ^ k • c k : Tr p.N E)‖ = ∑ k ∈ Finset.range p.N, p.ν ^ k * ‖c k‖ := by
  rw [ser_norm]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg p.νnn k)]

end FoldT

open FoldT

namespace Laws2F

theorem path_reg (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ u → p.Adp u w → p.eta u w ≤ δ →
    p.pN u ≤ C * (ENNReal.ofReal p.Ro⁻¹ + ENNReal.ofReal (p.ϖ⁻¹ ^ 2) * p.szc u (w.dch fx)) := by
  obtain ⟨K, δ, hK, hδ, H⟩ := fold_data fx
  refine ⟨(6 * K).toNNReal, (min δ 1).toNNReal, Real.toNNReal_pos.2 (lt_min hδ one_pos), fun p u w h1 h2 h3 => ?_⟩
  have hm : (min δ 1).toNNReal ≤ δ.toNNReal := Real.toNNReal_le_toNNReal (min_le_left _ _)
  have hm' : ((min δ 1).toNNReal : ℝ≥0∞) ≤ δ.toNNReal := by exact_mod_cast hm
  obtain ⟨T, hT, hS, ha, hb⟩ := H p u w ⟨h1.R.trans (by exact_mod_cast hm), h1.ϖ.trans (by exact_mod_cast hm), h1.path.trans hm'⟩ h2 (h3.trans hm')
  obtain ⟨_, _, nI⟩ := pts_le p u 5 le_rfl h1.path
  rw [Real.coe_toNNReal _ (lt_min hδ one_pos).le] at nI
  replace nI := nI.trans (min_le_right _ _)
  have e : ∀ c : ℕ → p.LP, ‖(Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (c k) : p.PT 5)‖ = ∑ k ∈ Finset.range p.N, p.ν ^ k * ‖c k‖ := fun c => by
    rw [ser_nrm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [show p.toPT 5 le_rfl (c k) = c k from LA.ext' fun j => toPT_co p 5 le_rfl _ j]
  have e5 : ∀ c : ℕ → p.LP, ‖(Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (c k) : p.PT 5)‖ =
      ‖(Tr.ser p.N fun k => p.ν ^ k • p.toPT 3 (by norm_num) (c k) : p.PT 3)‖ + ‖dT p (Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (c k))‖ := fun c => by
    rw [e, dL_ser, ser_nrm, ser_nrm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_add, ← nrm5]
  have nL : ‖Lk p u 5 le_rfl‖ = ‖Lk p u 3 (by norm_num)‖ + ‖dL p u‖ := e5 u.l
  have nG : ‖Gk p u 5 le_rfl‖ = ‖Gk p u 3 (by norm_num)‖ + ‖dG p u‖ := e5 u.g
  have nI' : ‖Ik p u 5 le_rfl‖ ≤ 2 * ‖Gk p u 5 le_rfl‖ := by
    have h : Ik p u 5 le_rfl = -(Gk p u 5 le_rfl * (1 + Ik p u 5 le_rfl)) := by linear_combination GI p u 5 le_rfl
    calc ‖Ik p u 5 le_rfl‖ = ‖-(Gk p u 5 le_rfl * (1 + Ik p u 5 le_rfl))‖ := congrArg _ h
      _ = ‖Gk p u 5 le_rfl * (1 + Ik p u 5 le_rfl)‖ := norm_neg _
      _ ≤ ‖Gk p u 5 le_rfl‖ * 2 := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) (norm_nonneg _))
      _ = _ := mul_comm _ _
  have hR := (inv_pos.2 p.Ro_pos).le
  have hall : ‖Lk p u 5 le_rfl‖ + ‖Gk p u 5 le_rfl‖ + ‖Ik p u 5 le_rfl‖ ≤ 6 * K * (p.Ro⁻¹ + T) := by
    have := norm_nonneg (Lk p u 3 (by norm_num)); have := norm_nonneg (dL p u)
    linarith
  refine le_trans (le_of_eq ?_) (fold_enn (by positivity) hR hT hall hS)
  rw [show Lk p u 5 le_rfl = Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (u.l k) from rfl, show Gk p u 5 le_rfl = Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (u.g k) from rfl,
    show Ik p u 5 le_rfl = Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (u.gi k) from rfl, e, e, e, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ENNReal.ofReal_sum_of_nonneg fun k _ => by have := pow_nonneg p.νnn k; positivity]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_add, ← mul_add, ENNReal.ofReal_mul (pow_nonneg p.νnn k), ENNReal.ofReal_add (by positivity) (norm_nonneg _), ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ofReal_norm_eq_enorm, ofReal_norm_eq_enorm, ofReal_norm_eq_enorm]

end Laws2F

end

end ExA

end KerrPerfectFluid
