import KerrSource.Core.Formal.Modes
import KerrSource.Analysis.Transport
import KerrSource.Analysis.Profile

/-! # One mode of the overdetermined problem -/

open Polynomial Set

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace ModeAlg

noncomputable section

theorem ev_lin {c d : ℕ → ℝ} (hc : Ent c) (hd : Ent d) (a b x : ℝ) :
    ExB.ev1 (fun i => a * c i + b * d i) x = a * ExB.ev1 c x + b * ExB.ev1 d x := by
  unfold ExB.ev1
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((hc.nrm x).of_norm.mul_left a).tsum_add ((hd.nrm x).of_norm.mul_left b)]
  exact tsum_congr fun i => by ring
theorem ev_id {c : ℕ → ℝ} (hc : Ent c) (x : ℝ) : ExB.ev1 (fun i => (i:ℝ) * c i) x = x * ExB.ev1 (ExB.Cut_D c) x := by
  unfold ExB.ev1
  rw [(hc.mul_id.nrm x).of_norm.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  exact tsum_congr fun i => by unfold ExB.Cut_D; push_cast; ring
theorem ev_one (c : ℕ → ℝ) : ExB.ev1 c 1 = ∑' i, c i := by unfold ExB.ev1; simp

/-- The homogeneous problem has the zero solution only. -/
theorem mode_inj {t : ℝ} (ht : Analytic.IsT1 t) (m : ℕ) {G Mm : ℕ → ℝ} (hG : Ent G) (hGv : ∀ x, ExB.ev1 G x = Analytic.G t x)
    (hM : Ent Mm) (hMv : ∀ x, ExB.ev1 Mm x = Analytic.G t x ^ m) {g a : ℕ → ℝ} {E β : ℝ} (hg : Ent g) (ha : Ent a)
    (e1 : ∀ i : ℕ, 4 * ((i:ℝ) + 1) * (i + (2 * m + 5 / 2)) * g (i + 1) + Analytic.lam t ^ 2 * g i
      = β * Mm i + -(Analytic.lam t * (m + 2) * E) * cv G Mm i)
    (e2 : ∀ i : ℕ, 4 * ((i:ℝ) + 1) * (i + (2 * m + 5 / 2)) * a (i + 1) = 12 * Analytic.lam t * g i + 12 * E * cv G Mm i)
    (b1 : ∑' i, g i = 0) (b2 : ∑' i : ℕ, (i:ℝ) * g i = 0) (b3 : ∑' i, a i = 0) (b4 : ∑' i : ℕ, (i:ℝ) * a i = 0) :
    E = 0 ∧ β = 0 ∧ (∀ i, g i = 0) ∧ ∀ i, a i = 0 := by
  obtain ⟨_, _, _, hGp, _, ρs, hs, _, hmax, _⟩ := Analytic.profile_facts' ht
  have hMs : 0 < Analytic.M t ρs := mul_pos (pow_pos hs.1 2) (hGp ρs ⟨hs.1.le, hs.2⟩)
  have t0 := ht.1
  have hl : 0 < Analytic.lam t := mul_pos two_pos (Real.sqrt_pos.2 t0)
  have hA : 0 < Analytic.Amp t := by unfold Analytic.Amp; positivity
  obtain ⟨C, hC, H⟩ := ExB.mode_block_e ht hs hmax
  have cont : ∀ {c : ℕ → ℝ}, Ent c → Continuous (ExB.ev1 c) := fun h => continuous_iff_continuousAt.2 fun x => (h.hasDeriv x).continuousAt
  have hMG : ∀ x, (Analytic.M t x / Analytic.M t ρs) ^ m * Analytic.M t ρs ^ m = x ^ (2 * m) * ExB.ev1 Mm x := fun x => by
    rw [hMv, ← mul_pow, div_mul_cancel₀ _ hMs.ne', Analytic.M, mul_pow, ← pow_mul]
  have dpow : ∀ x : ℝ, 0 < x → HasDerivAt (fun x : ℝ => x ^ (2 * m)) (2 * m * x ^ (2 * m) / x) x := fun x hx => by
    refine (hasDerivAt_pow (2 * m) x).congr_deriv ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ, ← hk]; push_cast; field_simp
  have ser : ∀ {c s : ℕ → ℝ}, Ent c → (∀ i : ℕ, 4 * ((i:ℝ) + 1) * (i + (2 * m + 5 / 2)) * c (i + 1) = s i) → ∀ x,
      (8 * m + 6) * ExB.ev1 (ExB.Cut_D c) x + 4 * ExB.ev1 (ExB.Cut_D fun i => (i:ℝ) * c i) x = ExB.ev1 s x := fun {c s} hc h x => by
    rw [← ev_lin hc.deriv hc.mul_id.deriv]
    congr 1
    funext i
    rw [← h i]; unfold ExB.Cut_D; push_cast; ring
  have key := H m (E * Analytic.M t ρs ^ m / Analytic.Amp t) (β * Analytic.M t ρs ^ m) (fun x => x ^ (2 * m) * ExB.ev1 g x)
    (fun x => x ^ (2 * m) * ExB.ev1 (fun i => (i:ℝ) * g i) x) (fun x => x ^ (2 * m) * ExB.ev1 (fun i => (i:ℝ) * a i) x)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) 0
    ((continuous_pow _).mul (cont hg)).continuousOn ((continuous_pow _).mul (cont hg.mul_id)).continuousOn
    ((continuous_pow _).mul (cont ha.mul_id)).continuousOn continuousOn_const continuousOn_const continuousOn_const
    (fun x _ => by simp)
    (fun x hx => by
      refine ((dpow x hx.1).mul (hg.hasDeriv x)).congr_deriv ?_
      have := hx.1.ne'
      rw [ev_id hg]; field_simp; ring)
    (fun x hx => by
      refine ((dpow x hx.1).mul (hg.mul_id.hasDeriv x)).congr_deriv ?_
      have h0 := hx.1.ne'
      have h1 := ser hg (s := fun i => 1 * (β * Mm i + -(Analytic.lam t * (m + 2) * E) * cv G Mm i) + -(Analytic.lam t ^ 2) * g i)
        (fun i => by linarith [e1 i]) x
      rw [ev_lin (((hM.smul β).add ((hG.cv hM).smul _))) hg, ev_lin hM (hG.cv hM), ev_cv hG hM, hGv] at h1
      have h2 := hMG x
      rw [ev_id hg]
      generalize (Analytic.M t x / Analytic.M t ρs) ^ m = R at *
      have h3 : 2 * m * x ^ (2 * m) / x * (x * ExB.ev1 (ExB.Cut_D g) x) = 2 * m * x ^ (2 * m) * ExB.ev1 (ExB.Cut_D g) x := by field_simp
      have h4 : 6 / x * (x ^ (2 * m) * (x * ExB.ev1 (ExB.Cut_D g) x)) = 6 * x ^ (2 * m) * ExB.ev1 (ExB.Cut_D g) x := by field_simp
      have h5 : ((m:ℝ) + 2) * Analytic.lam t * Analytic.Amp t * (E * Analytic.M t ρs ^ m / Analytic.Amp t) * Analytic.G t x * R
        = ((m:ℝ) + 2) * Analytic.lam t * E * Analytic.G t x * (R * Analytic.M t ρs ^ m) := by field_simp
      rw [h3, h4, h5, h2]
      linear_combination (x ^ (2 * m) / 4) * h1 - (β / 4) * h2)
    (fun x hx => by
      refine ((dpow x hx.1).mul (ha.mul_id.hasDeriv x)).congr_deriv ?_
      have h0 := hx.1.ne'
      have h1 := ser ha e2 x
      rw [ev_lin hg (hG.cv hM), ev_cv hG hM, hGv] at h1
      have h2 := hMG x
      rw [ev_id ha]
      generalize (Analytic.M t x / Analytic.M t ρs) ^ m = R at *
      have h3 : 2 * m * x ^ (2 * m) / x * (x * ExB.ev1 (ExB.Cut_D a) x) = 2 * m * x ^ (2 * m) * ExB.ev1 (ExB.Cut_D a) x := by field_simp
      have h4 : 6 / x * (x ^ (2 * m) * (x * ExB.ev1 (ExB.Cut_D a) x)) = 6 * x ^ (2 * m) * ExB.ev1 (ExB.Cut_D a) x := by field_simp
      have h5 : 12 * Analytic.Amp t * (E * Analytic.M t ρs ^ m / Analytic.Amp t) * Analytic.G t x * R
        = 12 * E * Analytic.G t x * (R * Analytic.M t ρs ^ m) := by field_simp
      rw [h3, h4, h5, h2]
      linear_combination (x ^ (2 * m) / 4) * h1)
  simp only [one_pow, ev_one, b1, b2, b4, abs_zero, intervalIntegral.integral_zero, add_zero, mul_zero] at key
  have p0 : 0 < Analytic.M t ρs ^ m := pow_pos hMs m
  have k1 : |E * Analytic.M t ρs ^ m / Analytic.Amp t| = 0 := by
    have a1 := abs_nonneg (E * Analytic.M t ρs ^ m / Analytic.Amp t)
    have a2 := abs_nonneg (β * Analytic.M t ρs ^ m)
    have a3 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have k2 : |β * Analytic.M t ρs ^ m| = 0 := by
    rw [k1] at key
    have a2 := abs_nonneg (β * Analytic.M t ρs ^ m)
    linarith
  have hE : E = 0 := by
    have := abs_eq_zero.1 k1
    rw [div_eq_zero_iff] at this
    exact (mul_eq_zero.1 (this.resolve_right hA.ne')).resolve_right p0.ne'
  have hβ : β = 0 := (mul_eq_zero.1 (abs_eq_zero.1 k2)).resolve_right p0.ne'
  subst hE; subst hβ
  have g0 : ∀ i, g i = 0 := by
    obtain ⟨C', _, H'⟩ := ExB.radial_dirichlet (q := 1) ht le_rfl
    have h1 : ExB.radOp (2 * m + 5 / 2) (4 * t) g = fun _ => 0 := funext fun i => by
      have := e1 i
      rw [Analytic.Profile_lam_sq ht] at this
      unfold ExB.radOp; linarith
    have h2 := H' m g (hg 1) (by rw [h1]; exact Ent.zero 1) (by rw [ev_one, b1])
    rw [h1] at h2
    have h3 : ExB.wn1 1 (fun _ => (0:ℝ)) = 0 := by unfold ExB.wn1; simp
    have h4 : 0 ≤ ExB.wn1 1 g := tsum_nonneg fun i => by positivity
    have h5 : 0 ≤ ExB.wn1 1 (ExB.Dr g) := tsum_nonneg fun i => by positivity
    rw [h3, mul_zero] at h2
    have h6 : ExB.wn1 1 g = 0 := by
      have a3 : (0:ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    intro i
    have h7 := (hg 1).le_tsum i fun j _ => by positivity
    have h8 : |g i| * 1 ^ i ≤ 0 := h7.trans h6.le
    have h9 := abs_nonneg (g i)
    simp only [one_pow, mul_one] at h8
    exact abs_eq_zero.1 (le_antisymm h8 h9)
  refine ⟨rfl, rfl, g0, ?_⟩
  have a1 : ∀ i, a (i + 1) = 0 := fun i => by
    have h := e2 i
    rw [g0 i] at h
    have h1 : 4 * ((i:ℝ) + 1) * (i + (2 * m + 5 / 2)) ≠ 0 := by positivity
    exact (mul_eq_zero.1 (by linarith : 4 * ((i:ℝ) + 1) * (i + (2 * m + 5 / 2)) * a (i + 1) = 0)).resolve_left h1
  intro i
  cases i with
  | zero => rw [tsum_eq_single 0 fun j hj => by obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj; exact a1 k] at b3; exact b3
  | succ i => exact a1 i

theorem mode_solve {t : ℝ} (ht : Analytic.IsT1 t) (m : ℕ) (S1 S2 : ℕ → ℝ) (h1 : Ent S1) (h2 : Ent S2) (G : ℕ → ℝ) (hG : Ent G)
    (hGv : ∀ ρ, ∑' i, G i * ρ ^ i = Analytic.G t ρ) (Mm : ℕ → ℝ) (hM : Ent Mm)
    (hMv : ∀ ρ, ∑' i, Mm i * ρ ^ i = Analytic.G t ρ ^ m) (v1 a0 a1 : ℝ) :
    ∃ (g a : ℕ → ℝ) (E β : ℝ), Ent g ∧ Ent a ∧
      (∀ i : ℕ, 4 * ((i:ℝ) + 1) * (i + 2 * m + 5 / 2) * g (i + 1) + Analytic.lam t ^ 2 * g i = S1 i + β * Mm i
        - Analytic.lam t * (m + 2) * E * ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i, G j.1 * Mm j.2) ∧
      (∀ i : ℕ, 4 * ((i:ℝ) + 1) * (i + 2 * m + 5 / 2) * a (i + 1) - 12 * Analytic.lam t * g i = S2 i
        + 12 * E * ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i, G j.1 * Mm j.2) ∧
      ∑' i, g i = 0 ∧ ∑' i : ℕ, (i:ℝ) * g i = v1 ∧ ∑' i, a i = a0 ∧ ∑' i : ℕ, (i:ℝ) * a i = a1 := by
  set κ : ℝ := 2 * m + 5 / 2 with hκd
  have hκ : 0 < κ := by positivity
  set l := Analytic.lam t with hl
  have hl2 : 0 ≤ l ^ 2 := by positivity
  let gS : ℝ × ℝ × ℝ × ℝ → ℕ → ℝ := fun v => ExB.radSol κ (l ^ 2) (fun i => v.2.1 * Mm i + -(l * (m + 2) * v.1) * cv G Mm i) v.2.2.1
  let aS : ℝ × ℝ × ℝ × ℝ → ℕ → ℝ := fun v => ExB.radSol κ 0 (fun i => 12 * l * gS v i + 12 * v.1 * cv G Mm i) v.2.2.2
  have gE : ∀ v, Ent (gS v) := fun v => Ent.radSol hκ hl2 ((hM.smul _).add ((hG.cv hM).smul _)) _
  have aE : ∀ v, Ent (aS v) := fun v => Ent.radSol hκ le_rfl (((gE v).smul _).add ((hG.cv hM).smul _)) _
  have gl : ∀ (r s : ℝ) (v w : ℝ × ℝ × ℝ × ℝ) (i : ℕ), gS (r • v + s • w) i = r * gS v i + s * gS w i := fun r s v w i => by
    simp only [gS]
    rw [← radSol_lin]
    congr 1
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have al : ∀ (r s : ℝ) (v w : ℝ × ℝ × ℝ × ℝ) (i : ℕ), aS (r • v + s • w) i = r * aS v i + s * aS w i := fun r s v w i => by
    simp only [aS]
    rw [← radSol_lin]
    congr 1
    funext i
    simp only [gl, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  have sl : ∀ {c d e : ℕ → ℝ} (r s : ℝ), Ent c → Ent d → (∀ i, e i = r * c i + s * d i) → ∑' i, e i = r * ∑' i, c i + s * ∑' i, d i ∧
      ∑' i : ℕ, (i:ℝ) * e i = r * ∑' i : ℕ, (i:ℝ) * c i + s * ∑' i : ℕ, (i:ℝ) * d i := fun {c d e} r s hc hd h => by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← (hc.sm.mul_left r).tsum_add (hd.sm.mul_left s),
      ← (hc.mul_id.sm.mul_left r).tsum_add (hd.mul_id.sm.mul_left s)]
    exact ⟨tsum_congr h, tsum_congr fun i => by rw [h]; ring⟩
  let T : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun v => (∑' i, gS v i, ∑' i : ℕ, (i:ℝ) * gS v i, ∑' i, aS v i, ∑' i : ℕ, (i:ℝ) * aS v i)
  have Tl : ∀ (r s : ℝ) (v w : ℝ × ℝ × ℝ × ℝ), T (r • v + s • w) = r • T v + s • T w := fun r s v w => by
    have h3 := sl r s (gE v) (gE w) (gl r s v w)
    have h4 := sl r s (aE v) (aE w) (al r s v w)
    simp only [T, h3.1, h3.2, h4.1, h4.2]
    rfl
  let TL : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
    { toFun := T
      map_add' := fun v w => by simpa using Tl 1 1 v w
      map_smul' := fun r v => by simpa using Tl r 0 v 0 }
  have hinj : Function.Injective TL := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h3 : T v = 0 := hv
    obtain ⟨b1, b2, b3, b4⟩ : ∑' i, gS v i = 0 ∧ ∑' i : ℕ, (i:ℝ) * gS v i = 0 ∧ ∑' i, aS v i = 0 ∧ ∑' i : ℕ, (i:ℝ) * aS v i = 0 := by
      simpa [T, Prod.ext_iff] using h3
    obtain ⟨c1, c2, c3, c4⟩ := mode_inj ht m hG hGv hM hMv (gE v) (aE v) (E := v.1) (β := v.2.1)
      (fun i => radSol_eq hκ (l ^ 2) _ _ i)
      (fun i => by have := radSol_eq hκ 0 (fun i => 12 * l * gS v i + 12 * v.1 * cv G Mm i) v.2.2.2 i; rw [zero_mul, add_zero] at this; exact this)
      b1 b2 b3 b4
    exact Prod.ext c1 (Prod.ext c2 (Prod.ext (c3 0) (c4 0)))
  have hsur : Function.Surjective TL := LinearMap.injective_iff_surjective.1 hinj
  set p := ExB.radSol κ (l ^ 2) S1 0 with hp
  have pE : Ent p := Ent.radSol hκ hl2 h1 0
  set r := ExB.radSol κ 0 (fun i => S2 i + 12 * l * p i) 0 with hr
  have rE : Ent r := Ent.radSol hκ le_rfl (h2.add (pE.smul _)) 0
  obtain ⟨v, hv⟩ := hsur (0 - ∑' i, p i, v1 - ∑' i : ℕ, (i:ℝ) * p i, a0 - ∑' i, r i, a1 - ∑' i : ℕ, (i:ℝ) * r i)
  have hv' : T v = _ := hv
  simp only [T, Prod.mk.injEq] at hv'
  obtain ⟨b1, b2, b3, b4⟩ := hv'
  have s1 := sl (e := fun i => p i + gS v i) 1 1 pE (gE v) (fun i => by ring)
  have s2 := sl (e := fun i => r i + aS v i) 1 1 rE (aE v) (fun i => by ring)
  refine ⟨fun i => p i + gS v i, fun i => r i + aS v i, v.1, v.2.1, pE.add (gE v), rE.add (aE v), fun i => ?_, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · have e1 := radSol_eq hκ (l ^ 2) S1 0 i
    have e2 : 4 * ((i:ℝ) + 1) * (i + κ) * gS v (i + 1) + l ^ 2 * gS v i = v.2.1 * Mm i + -(l * (m + 2) * v.1) * cv G Mm i :=
      radSol_eq hκ (l ^ 2) _ _ i
    rw [← hp] at e1
    unfold cv at e2
    simp only [hκd] at e1 e2
    linear_combination e1 + e2
  · have e1 := radSol_eq hκ 0 (fun i => S2 i + 12 * l * p i) 0 i
    have e2 : 4 * ((i:ℝ) + 1) * (i + κ) * aS v (i + 1) + 0 * aS v i = 12 * l * gS v i + 12 * v.1 * cv G Mm i :=
      radSol_eq hκ 0 _ _ i
    rw [← hr] at e1
    unfold cv at e2
    simp only [hκd] at e1 e2
    linear_combination e1 + e2
  · rw [s1.1, b1]; ring
  · rw [s1.2, b2]; ring
  · rw [s2.1, b3]; ring
  · rw [s2.2, b4]; ring

end

end ModeAlg

end ExA

end KerrPerfectFluid
