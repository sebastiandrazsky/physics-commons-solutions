import KerrSource.Bridge.Scaled

/-! From the scaled solution to `Data.Small`. -/

open scoped ContDiff

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

private theorem BridgeB_L {L : ℝ → ℝ} {C : ℝ} (hL : ContDiff ℝ ∞ L) (h0 : L 0 = 0) (h : ∀ s, |deriv L s| ≤ C) (s : ℝ) :
    |L s| ≤ C * |s| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := L) (s := Set.univ) (x := 0) (y := s) (C := C)
    (fun x _ => (hL.differentiable (by simp)) x) (fun x _ => h x) convex_univ trivial trivial
  simpa [h0] using this

private theorem BridgeB_d {f : Pt → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (p : Pt) :
    dy (fun p => c * f p) p = c * dy f p ∧ dz (fun p => c * f p) p = c * dz f p ∧
    dy (fun p => p.2 + c * f p) p = c * dy f p ∧ dz (fun p => p.2 + c * f p) p = 1 + c * dz f p ∧
    dy (fun p => 1 + c * f p) p = c * dy f p ∧ dz (fun p => 1 + c * f p) p = c * dz f p := by
  have h := ((hf.differentiable (by simp)) p).hasFDerivAt.const_mul c
  have h1 : HasFDerivAt (fun p : Pt => p.2 + c * f p) _ p := hasFDerivAt_snd.add h
  have h2 : HasFDerivAt (fun p : Pt => 1 + c * f p) _ p := h.const_add 1
  simp [dy, dz, h.fderiv, h1.fderiv, h2.fderiv]

private theorem BridgeB_q {S : Scaled} {e K s : ℝ} (he : 0 < e) (e1 : e ≤ 1 / 4) (e3 : e * K ≤ 1 / 4) (hτ : |S.τ| ≤ K)
    (hB : |S.B s| ≤ K) : S.q2 e s ≤ 2 ^ 2 := by
  have h1 : Real.exp (-2 * e) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h6 := Real.exp_pos (-2 * e)
  have hK : 0 ≤ e * K := mul_nonneg he.le ((abs_nonneg _).trans hτ)
  have h2 : e ^ 2 * S.B s ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left (abs_le.1 hB).2 (sq_nonneg e)
    nlinarith
  have h3 : e ^ 3 * S.τ ≤ 1 / 4 := by
    have h4 : e ^ 3 * S.τ ≤ e ^ 3 * K := mul_le_mul_of_nonneg_left (abs_le.1 hτ).2 (by positivity)
    have h5 : e ^ 2 ≤ 1 := by nlinarith
    have h7 : e ^ 2 * (e * K) ≤ 1 * (1 / 4) := mul_le_mul h5 e3 hK zero_le_one
    linarith [show e ^ 3 * K = e ^ 2 * (e * K) by ring]
  have h7 : Real.exp (-2 * e) * (1 + e ^ 3 * S.τ) ≤ Real.exp (-2 * e) * (5 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) h6.le
  unfold Scaled.q2
  linarith

theorem Scaled.small_of_bounded' (C δ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ e2 > 0, ∀ e, 0 < e → e < e2 → ∀ S : Scaled,
    S.Bounded δ C → (S.toData e).Small δ ε := by
  have hj := Spin.pos
  obtain ⟨K, hK1, hCK, hjK⟩ : ∃ K : ℝ, 1 ≤ K ∧ C ≤ K ∧ Spin.j ≤ K :=
    ⟨max 1 (max C Spin.j), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK1
  have hKK : K ≤ K ^ 3 := by nlinarith [sq_nonneg (K - 1), mul_self_nonneg K]
  refine ⟨min 1 ε / (4 * K ^ 3), by positivity, fun e he he2 S hS => ?_⟩
  have hm : e * (4 * K ^ 3) < min 1 ε := (lt_div_iff₀ (by positivity)).1 he2
  have hm1 := hm.trans_le (min_le_left _ _)
  have hm2 := hm.trans_le (min_le_right _ _)
  have a1 : e ≤ e * K ^ 3 := by nlinarith
  have a2 : e * K ≤ e * K ^ 3 := mul_le_mul_of_nonneg_left hKK he.le
  have e1 : e ≤ 1 / 4 := by linarith
  have e3 : e * K ≤ 1 / 4 := by linarith
  have e4 : e * K ≤ ε / 4 := by linarith
  have e5 : e * K ^ 3 ≤ ε / 4 := by linarith
  have e6 : e ≤ ε / 4 := by linarith
  have e7 : e ^ 2 * K ≤ ε / 4 := by nlinarith
  have small : ∀ x : ℝ, |x| ≤ C → |e ^ 2 * x| ≤ ε := fun x hx => by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (hx.trans hCK) (sq_nonneg e)
    linarith
  have hπ := Real.pi_gt_three
  have hκ : 3 * e / (4 * Real.pi) ≤ e := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hκ0 : 0 < 3 * e / (4 * Real.pi) := by positivity
  have hc0 : 0 < Scaled.c0 e := by unfold Scaled.c0; positivity
  have hc1 : Scaled.c0 e ≤ e := by
    have : Real.sqrt (3 * e / (4 * Real.pi)) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    unfold Scaled.c0; nlinarith
  have hs1 : Real.sqrt (Scaled.epss e) ≤ 1 := by
    apply Real.sqrt_le_one.2
    unfold Scaled.epss
    nlinarith
  refine ⟨?_, ?_, fun p hp hq => ?_, fun p hp hq => ?_, fun p hp hq => ?_⟩
  · show e ≤ ε
    linarith
  · show |Spin.j * e| ≤ ε
    rw [abs_of_pos (mul_pos hj he)]
    have := mul_le_mul_of_nonneg_right hjK he.le
    linarith
  · obtain ⟨⟨u, -, -⟩, ⟨a, -, -⟩, ⟨b, b1, -⟩, ⟨k, k1, -⟩, -⟩ := hS.fields p hp hq
    refine ⟨?_, small _ a, small _ b, small _ k, ?_, ?_⟩
    · show |e * (p.1 + p.2 ^ 2 - 3) / 2 + e ^ 2 * S.u2 p| ≤ ε
      have h2 := abs_le.1 (u.trans hCK)
      have := sq_nonneg p.2
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg he.le (add_nonneg hp this), sq_nonneg e,
        mul_le_mul_of_nonneg_left h2.1 (sq_nonneg e), mul_le_mul_of_nonneg_left h2.2 (sq_nonneg e)]
    · show |dy (fun p => e ^ 2 * S.bh p) p| ≤ ε
      rw [(BridgeB_d hS.smb _ p).1]; exact small _ b1
    · show |dy (fun p => e ^ 2 * S.kh p) p| ≤ ε
      rw [(BridgeB_d hS.smk _ p).1]; exact small _ k1
  · obtain ⟨-, -, -, -, ⟨x, -, -⟩, -⟩ := hS.fields p hp hq
    have hs : p.1 * (Scaled.c0 e * S.χ p) / Scaled.c0 e = p.1 * S.χ p := by field_simp
    have hsb : |p.1 * S.χ p| ≤ p.1 * K := by
      rw [abs_mul, abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left (x.trans hCK) hp
    constructor
    · show |-(Real.sqrt (Scaled.epss e) * Scaled.c0 e) *
        ∫ s in (0:ℝ)..(p.1 * (Scaled.c0 e * S.χ p) / Scaled.c0 e), Real.sqrt (S.q2 e s)| ≤ ε * p.1
      rw [hs, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have hI : ‖∫ s in (0:ℝ)..(p.1 * S.χ p), Real.sqrt (S.q2 e s)‖ ≤ 2 * |p.1 * S.χ p - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
        exact BridgeB_q he e1 e3 (hS.bτ.trans hCK) ((hS.laws s).2.2.2.1.trans hCK)
      rw [sub_zero, Real.norm_eq_abs] at hI
      have h1 : Real.sqrt (Scaled.epss e) * Scaled.c0 e ≤ e := by nlinarith [Real.sqrt_nonneg (Scaled.epss e)]
      calc _ ≤ e * (2 * (p.1 * K)) := by gcongr; linarith
        _ = (e * K) * 2 * p.1 := by ring
        _ ≤ ε * p.1 := by gcongr; linarith
    · show |Scaled.c0 e ^ 2 * ∫ s in (0:ℝ)..(p.1 * (Scaled.c0 e * S.χ p) / Scaled.c0 e), S.L s| ≤ ε * p.1 ^ 2
      rw [hs, abs_mul, abs_of_nonneg (by positivity)]
      have hI : ‖∫ s in (0:ℝ)..(p.1 * S.χ p), S.L s‖ ≤ (K * (p.1 * K)) * |p.1 * S.χ p - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s h => ?_
        have h1 := BridgeB_L hS.smL hS.L0 (fun s => (hS.laws s).2.1.trans hCK) s
        have h2 : |s| ≤ |p.1 * S.χ p| := by
          have := Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc h)
          simpa using this
        exact h1.trans (by gcongr; exact h2.trans hsb)
      rw [sub_zero, Real.norm_eq_abs] at hI
      calc _ ≤ e ^ 2 * ((K * (p.1 * K)) * (p.1 * K)) := by gcongr; exact hI.trans (by gcongr)
        _ = (e * (e * K ^ 3)) * p.1 ^ 2 := by ring
        _ ≤ ε * p.1 ^ 2 := by gcongr; nlinarith
  · obtain ⟨⟨P0, P1, P2⟩, ⟨Q0, Q1, Q2⟩⟩ := hS.collar p hp hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show |p.2 + e ^ 2 * S.P1 p - p.2| ≤ ε
      rw [add_sub_cancel_left]; exact small _ P0
    · show |1 + e ^ 2 * S.Q1 p - 1| ≤ ε
      rw [add_sub_cancel_left]; exact small _ Q0
    · show |dy (fun p => p.2 + e ^ 2 * S.P1 p) p| ≤ ε
      rw [(BridgeB_d hS.smP _ p).2.2.1]; exact small _ P1
    · show |dz (fun p => p.2 + e ^ 2 * S.P1 p) p - 1| ≤ ε
      rw [(BridgeB_d hS.smP _ p).2.2.2.1, add_sub_cancel_left]; exact small _ P2
    · show |dy (fun p => 1 + e ^ 2 * S.Q1 p) p| ≤ ε
      rw [(BridgeB_d hS.smQ _ p).2.2.2.2.1]; exact small _ Q1
    · show |dz (fun p => 1 + e ^ 2 * S.Q1 p) p| ≤ ε
      rw [(BridgeB_d hS.smQ _ p).2.2.2.2.2]; exact small _ Q2

end

end KerrPerfectFluid
