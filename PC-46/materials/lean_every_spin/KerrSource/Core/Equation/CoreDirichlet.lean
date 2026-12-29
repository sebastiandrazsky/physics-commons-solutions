import KerrSource.Core.Equation.CoreNorm
import KerrSource.Analysis.Radial

/-! # The Dirichlet problem and the Helmholtz problem in the core, mode by mode -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace CoreDir

/-! ### One field -/

/-- The weight of the core. -/
def wt (Z : ℝ) (a b : ℕ) : ℝ := 6 ^ min a b * Z ^ ((a - b) + (b - a))
theorem wt_nonneg {Z : ℝ} (hZ : 0 ≤ Z) (a b : ℕ) : 0 ≤ wt Z a b := by unfold wt; positivity
theorem wt_diag (Z : ℝ) (i d : ℕ) : wt Z i (i + d) = 6 ^ i * Z ^ d := by
  unfold wt; rw [min_eq_left (Nat.le_add_right _ _)]; congr 2; omega
theorem wt_comm (Z : ℝ) (a b : ℕ) : wt Z a b = wt Z b a := by unfold wt; rw [min_comm, Nat.add_comm]

/-- The coefficients of `ρ^i η^d`. -/
def md (G : Fld) (d i : ℕ) : ℝ := cf G.1 i (i + d)
/-- The norm of one field. -/
def N0 (Z : ℝ) (G : Fld) : ℝ≥0∞ := ∑' q : ℕ × ℕ, ENNReal.ofReal (|cf G.1 q.1 q.2| * wt Z q.1 q.2)
def N0' (Z : ℝ) (G : Fld) : ℝ≥0∞ := ∑' q : ℕ × ℕ, ENNReal.ofReal ((1 + q.1 + q.2) * |cf G.1 q.1 q.2| * wt Z q.1 q.2)

theorem md_ws (G : Fld) (d : ℕ) : ExB.WS1 6 (md G d) := by
  have h := (G.2.2 6).comp_injective (i := fun i : ℕ => (i, i + d)) fun i j hij => (Prod.ext_iff.1 hij).1
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) h
  show |cf G.1 i (i + d)| * 6 ^ i ≤ |cf G.1 i (i + d)| * 6 ^ (i + (i + d))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)

theorem ev1_md (G : Fld) (d : ℕ) : ExB.ev1 (md G d) 1 = rS G.1 d := by
  unfold ExB.ev1 rS md
  refine tsum_congr fun a => ?_
  simp

/-- A symmetric sum is at most twice the sum over the part `b ≥ a`. -/
theorem half (T : ℕ → ℕ → ℝ≥0∞) (hT : ∀ a b, T a b = T b a) : ∑' q : ℕ × ℕ, T q.1 q.2 ≤ 2 * ∑' (d : ℕ) (i : ℕ), T i (i + d) := by
  have h := ENNReal.tsum_le_tsum_comp_of_surjective (f := fun x : (ℕ × ℕ) ⊕ (ℕ × ℕ) =>
    Sum.elim (fun p : ℕ × ℕ => (p.2, p.2 + p.1)) (fun p : ℕ × ℕ => (p.2 + p.1, p.2)) x) (by
      rintro ⟨a, b⟩
      rcases le_total a b with h | h
      · exact ⟨Sum.inl (b - a, a), by simp only [Sum.elim_inl, Prod.mk.injEq, true_and]; omega⟩
      · exact ⟨Sum.inr (a - b, b), by simp only [Sum.elim_inr, Prod.mk.injEq, and_true]; omega⟩) (fun q : ℕ × ℕ => T q.1 q.2)
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [Sum.elim_inl, Sum.elim_inr, hT (_ + _) _]
  rw [← two_mul, ENNReal.tsum_prod (f := fun d i => T i (i + d))]

theorem diag_le (T : ℕ → ℕ → ℝ≥0∞) : ∑' (d : ℕ) (i : ℕ), T i (i + d) ≤ ∑' q : ℕ × ℕ, T q.1 q.2 := by
  rw [← ENNReal.tsum_prod (f := fun d i => T i (i + d))]
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun p : ℕ × ℕ => (p.2, p.2 + p.1))
    (fun p q h => by simp only [Prod.mk.injEq] at h; ext <;> omega) (fun q : ℕ × ℕ => T q.1 q.2)

theorem ofReal_wn1 {q : ℝ} (hq : 0 ≤ q) {g : ℕ → ℝ} (h : ExB.WS1 q g) :
    ENNReal.ofReal (ExB.wn1 q g) = ∑' i, ENNReal.ofReal (|g i| * q ^ i) :=
  ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) h

theorem Dr_sum {g : ℕ → ℝ} (h : ExB.WS1 6 (ExB.Dr g)) :
    ∑' i : ℕ, ENNReal.ofReal (i * |g i| * 6 ^ i) = 6 * ENNReal.ofReal (ExB.wn1 6 (ExB.Dr g)) := by
  rw [ofReal_wn1 (by norm_num) h, tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, zero_add]
  refine tsum_congr fun i => ?_
  rw [show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  unfold ExB.Dr
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ) + 1)]; push_cast; ring

/-- From one mode to the weighted sum. `B`: what bounds the mode. -/
theorem mode_sum {Z : ℝ} (hZ : 0 ≤ Z) (F G : Fld) (hF : ∀ a b, cf F.1 a b = cf F.1 b a) (C : ℝ≥0) (b : ℕ → ℝ) (hb : ∀ d, 0 ≤ b d)
    (h : ∀ d, ExB.WS1 6 (ExB.Dr (md F d)) ∧ (1 + d) * ExB.wn1 6 (md F d) + 12 * ExB.wn1 6 (ExB.Dr (md F d)) ≤ b d + C * ExB.wn1 6 (md G d)) :
    N0' Z F ≤ 2 * (∑' d : ℕ, ENNReal.ofReal (b d * Z ^ d) + C * N0 Z G) := by
  refine (half (fun a c => ENNReal.ofReal ((1 + a + c) * |cf F.1 a c| * wt Z a c)) fun a c => ?_).trans (mul_le_mul_right ?_ _)
  · rw [hF a c, wt_comm Z a c]; congr 3; ring
  have e1 : N0 Z G ≥ ∑' d : ℕ, ENNReal.ofReal (Z ^ d) * ENNReal.ofReal (ExB.wn1 6 (md G d)) := by
    refine le_trans (ENNReal.tsum_le_tsum fun d => ?_) (diag_le (fun a c => ENNReal.ofReal (|cf G.1 a c| * wt Z a c)))
    rw [ofReal_wn1 (by norm_num) (md_ws G d), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hZ _), wt_diag]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold md; ring
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right e1 _))
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun d => ?_
  obtain ⟨h1, h2⟩ := h d
  have e2 : ∑' i : ℕ, ENNReal.ofReal ((1 + (i:ℝ) + ((i + d : ℕ):ℝ)) * |cf F.1 i (i + d)| * wt Z i (i + d)) =
      ENNReal.ofReal (Z ^ d) * (ENNReal.ofReal ((1 + d) * ExB.wn1 6 (md F d)) + 2 * (6 * ENNReal.ofReal (ExB.wn1 6 (ExB.Dr (md F d))))) := by
    rw [← Dr_sum h1, ENNReal.ofReal_mul (by positivity), ofReal_wn1 (by norm_num) (md_ws F d), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (pow_nonneg hZ _), wt_diag]
    congr 1
    unfold md; push_cast; ring
  have w0 : 0 ≤ ExB.wn1 6 (md F d) := tsum_nonneg fun i => by positivity
  have w1 : 0 ≤ ExB.wn1 6 (ExB.Dr (md F d)) := tsum_nonneg fun i => by positivity
  have w2 : 0 ≤ ExB.wn1 6 (md G d) := tsum_nonneg fun i => by positivity
  rw [e2]
  have e3 : ENNReal.ofReal ((1 + d) * ExB.wn1 6 (md F d)) + 2 * (6 * ENNReal.ofReal (ExB.wn1 6 (ExB.Dr (md F d)))) ≤
      ENNReal.ofReal (b d) + C * ENNReal.ofReal (ExB.wn1 6 (md G d)) := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (hb d) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (mul_le_mul_right e3 _).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (hb d)]; ring

/-! ### The equation for one mode -/

theorem cf_sub' (F G : Fld) (a b : ℕ) : cf (F - G).1 a b = cf F.1 a b - cf G.1 a b := by
  rw [show (F - G).1 = F.1 + (-1:ℝ) • G.1 by rw [Subalgebra.coe_sub]; simp [sub_eq_add_neg], cf_add, cf_smul]; ring
theorem cf_add' (F G : Fld) (a b : ℕ) : cf (F + G).1 a b = cf F.1 a b + cf G.1 a b := cf_add _ _ _ _
theorem cf_smul' (c : ℝ) (F : Fld) (a b : ℕ) : cf (c • F).1 a b = c * cf F.1 a b := cf_smul _ _ _ _

/-- `Lap_n F - 2(n-2) 𝖯F` on the part `b ≥ a` is the radial operator. -/
theorem rad_eq (n : ℕ) (L : ℝ) (F : Fld) (d : ℕ) :
    ExB.radOp (d + n / 2) L (md F d) = md (La n F + L • F - (2 * ((n:ℝ) - 2)) • PP F) d := by
  funext i
  have h1 : cf (PP F).1 i (i + d) = cf (dY F).1 i (i + d) - (i + 1) * cf F.1 (i + 1) (i + d + 1) := by
    show cf (PPR F.1) i (i + d) = _
    unfold PPR
    rw [cf_mkF, ite_eq_left (Nat.le_add_right _ _)]; rfl
  have h2 : cf (La n F).1 i (i + d) = 4 * ((i + 1) * ((i + d : ℕ) + 1) * cf F.1 (i + 1) (i + d + 1)) + 2 * ((n:ℝ) - 2) * cf (dY F).1 i (i + d) := by
    show cf (((4:ℝ) • Dz (Dn F) + (2 * ((n:ℝ) - 2)) • dY F : Fld)).1 i (i + d) = _
    rw [cf_add', cf_smul', cf_smul']
    congr 2
    show cf (DzR (DnR F.1)) i (i + d) = _
    unfold DzR DnR
    rw [cf_mkF, cf_mkF]; ring
  unfold ExB.radOp md
  rw [cf_sub', cf_add', cf_smul', cf_smul', h1, h2, show i + 1 + d = i + d + 1 by omega]
  push_cast; ring

/-! ### Sum over the orders in `μ` -/

section orders

variable (p : Par fx)

theorem Z_pos : 0 ≤ p.Z := by have := p.Zge; linarith
/-- The sum over the orders. -/
def oS (g : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * g k
theorem oS_add (g g' : ℕ → ℝ≥0∞) : oS p (fun k => g k + g' k) = oS p g + oS p g' := by
  unfold oS; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => mul_add _ _ _
theorem oS_mul (c : ℝ≥0∞) (g : ℕ → ℝ≥0∞) : oS p (fun k => c * g k) = c * oS p g := by
  unfold oS; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
theorem oS_mono {g g' : ℕ → ℝ≥0∞} (h : ∀ k < p.N, g k ≤ g' k) : oS p g ≤ oS p g' :=
  Finset.sum_le_sum fun k hk => mul_le_mul_right (h k (Finset.mem_range.1 hk)) _
theorem co_eq (F : Mu Fld) : ‖p.co F‖ₑ = oS p fun k => N0 p.Z (PowerSeries.coeff k F) := by
  rw [co_norm]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine tsum_congr fun q => ?_
  unfold wt; congr 1; ring
theorem K_eq (F : Mu Fld) : p.K F = oS p fun k => N0' p.Z (PowerSeries.coeff k F) := by
  unfold Par.K
  rw [co_eq, co_eq, co_eq, ← oS_add, ← oS_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  show N0 _ _ + N0 _ _ + N0 _ _ = N0' _ _
  rw [coeff_mc, coeff_mc]
  unfold N0 N0'
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine tsum_congr fun q => ?_
  have hw := wt_nonneg (Z_pos p) q.1 q.2
  have e1 : cf (V (PowerSeries.coeff k F)).1 q.1 q.2 = q.1 * cf (PowerSeries.coeff k F).1 q.1 q.2 := by
    show cf (VR _) _ _ = _
    unfold VR; rw [cf_mkF]
  have e2 : cf (Vb (PowerSeries.coeff k F)).1 q.1 q.2 = q.2 * cf (PowerSeries.coeff k F).1 q.1 q.2 := by
    show cf (VbR _) _ _ = _
    unfold VbR; rw [cf_mkF]
  rw [e1, e2, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring
theorem K_fin (F : Mu Fld) : p.K F < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨enorm_lt_top, enorm_lt_top⟩, enorm_lt_top⟩

/-- `K F ≤ C (data + ‖𝖯F‖)` is enough. -/
theorem absorb_PP (fx : Fx) (C : ℝ≥0) : ∃ C' : ℝ≥0, C ≤ C' ∧ ∀ p : Par fx, C' ≤ p.Ro → ∀ F, SymN p.N F → ∀ A : ℝ≥0∞,
    p.K F ≤ C * A + C * ‖p.co (mc PP F)‖ₑ → p.K F ≤ C' * A := by
  obtain ⟨C3, h3⟩ := core_PP fx
  refine ⟨2 * C * (1 + C3) + C + 1, ?_, fun p hp F hF A h => ?_⟩
  · rw [add_assoc]; exact le_add_self.trans (add_le_add le_rfl le_self_add)
  have hR := p.Ro_pos
  have h1 : C * (C3 * ENNReal.ofReal p.Ro⁻¹) ≤ 1 / 2 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast at hp
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hR]
    have := C.2; have := C3.2
    nlinarith [NNReal.coe_nonneg C, NNReal.coe_nonneg C3]
  refine (absorb (K_fin p F) h1 (h.trans (add_le_add le_rfl ((mul_le_mul_right (h3 p F hF) _).trans (le_of_eq (by ring)))))).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  have : 2 * C ≤ 2 * C * (1 + C3) + C + 1 := by
    rw [add_assoc]; exact (le_mul_of_one_le_right' le_self_add).trans le_self_add
  exact_mod_cast this

end orders

theorem N0_sub {Z : ℝ} (hZ : 0 ≤ Z) (F G : Fld) (c : ℝ) : N0 Z (F - c • G) ≤ N0 Z F + ENNReal.ofReal |c| * N0 Z G := by
  unfold N0
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun q => ?_
  have hw := wt_nonneg hZ q.1 q.2
  rw [← ENNReal.ofReal_mul (abs_nonneg c), ← ENNReal.ofReal_add (by positivity) (by positivity), cf_sub', cf_smul']
  refine ENNReal.ofReal_le_ofReal ?_
  have := abs_sub (cf F.1 q.1 q.2) (c * cf G.1 q.1 q.2)
  rw [abs_mul] at this
  nlinarith [mul_le_mul_of_nonneg_right this hw]

/-- Summation of the estimates of the modes and orders. -/
theorem sum_up (p : Par fx) (n : ℕ) (hn : 2 ≤ n) (hn5 : n ≤ 5) (L : ℝ) (F : Mu Fld) (hF : SymN p.N F) (C : ℝ≥0) (b : ℕ → ℕ → ℝ) (hb : ∀ k d, 0 ≤ b k d)
    (h : ∀ k < p.N, ∀ d, let g := md (PowerSeries.coeff k F) d
      ExB.WS1 6 (ExB.Dr g) ∧ (1 + d) * ExB.wn1 6 g + 12 * ExB.wn1 6 (ExB.Dr g) ≤ b k d + C * ExB.wn1 6 (ExB.radOp (d + n / 2) L g)) :
    p.K F ≤ 2 * (oS p (fun k => ∑' d : ℕ, ENNReal.ofReal (b k d * p.Z ^ d)) + C * (‖p.co (mc (La n) F + cF L * F)‖ₑ + 6 * ‖p.co (mc PP F)‖ₑ)) := by
  rw [K_eq, co_eq, co_eq, ← oS_mul, ← oS_add, ← oS_mul, ← oS_add, ← oS_mul]
  refine oS_mono p fun k hk => ?_
  have e : PowerSeries.coeff k (mc (La n) F + cF L * F) = La n (PowerSeries.coeff k F) + L • PowerSeries.coeff k F := by
    rw [cF_mul, map_add, coeff_mc, PowerSeries.coeff_smul]
  have m := mode_sum (Z_pos p) (PowerSeries.coeff k F)
    (La n (PowerSeries.coeff k F) + L • PowerSeries.coeff k F - (2 * ((n:ℝ) - 2)) • PP (PowerSeries.coeff k F)) (hF k hk).1 C (b k) (hb k) fun d => by
      have := h k hk d
      dsimp only at this
      rw [rad_eq] at this
      exact this
  have m2 := N0_sub (Z_pos p) (La n (PowerSeries.coeff k F) + L • PowerSeries.coeff k F) (PP (PowerSeries.coeff k F)) (2 * ((n:ℝ) - 2))
  have m3 : ENNReal.ofReal |2 * ((n:ℝ) - 2)| ≤ 6 := by
    rw [show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (n:ℝ) ≤ 5 := by exact_mod_cast hn5
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [e, coeff_mc]
  exact m.trans (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (m2.trans (add_le_add le_rfl (mul_le_mul_left m3 _))) _)) _)

end CoreDir

/-- The Dirichlet problem in the core. -/
theorem core_dirichlet (fx : Fx) : ∃ C : ℝ≥0, ∀ p : Par fx, C ≤ p.Ro → ∀ n : ℕ, 2 ≤ n → n ≤ 5 → ∀ F, SymN p.N F →
    p.K F ≤ C * (p.bC F + ‖p.co (mc (La n) F)‖ₑ) := by
  obtain ⟨C', hC, h⟩ := CoreDir.absorb_PP fx (2 * 6 * 6)
  refine ⟨C', fun p hp n hn hn5 F hF => h p hp F hF _ ?_⟩
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  refine (CoreDir.sum_up p n hn hn5 0 F hF 6 (fun k d => (1 + d) * |rS (PowerSeries.coeff k F).1 d|) (fun k d => by positivity) ?_).trans ?_
  · intro k hk d g
    have hw : ExB.WS1 6 (ExB.radOp (d + n / 2) 0 g) := by rw [CoreDir.rad_eq]; exact CoreDir.md_ws _ _
    obtain ⟨h1, h2⟩ := ExB.Dr_le (κ := d + n / 2) (by positivity) (by norm_num : (0:ℝ) < 6) hw
    obtain ⟨-, h3⟩ := ExB.wn1_le_boundary (by norm_num : (1:ℝ) ≤ 6) h1
    refine ⟨h1, ?_⟩
    rw [CoreDir.ev1_md] at h3
    rw [le_div_iff₀ (by positivity)] at h2
    have w1 : 0 ≤ ExB.wn1 6 (ExB.Dr g) := tsum_nonneg fun i => by positivity
    have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 1 + d)
    have h5 : ((1:ℝ) + d) * ExB.wn1 6 (ExB.Dr g) ≤ (d + n / 2) * ExB.wn1 6 (ExB.Dr g) := mul_le_mul_of_nonneg_right (by linarith) w1
    have h6 : 1 * ExB.wn1 6 (ExB.Dr g) ≤ (1 + d) * ExB.wn1 6 (ExB.Dr g) := mul_le_mul_of_nonneg_right (by linarith) w1
    push_cast
    nlinarith
  · have e1 : cF (0:ℝ) * F = 0 := by rw [cF_mul, zero_smul]
    rw [e1, add_zero]
    have e2 : CoreDir.oS p (fun k => ∑' d : ℕ, ENNReal.ofReal ((1 + d) * |rS (PowerSeries.coeff k F).1 d| * p.Z ^ d)) ≤ p.bC F := by
      refine CoreDir.oS_mono p fun k _ => ?_
      refine le_trans (le_of_eq (tsum_congr fun d : ℕ => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun d : ℕ => (d:ℤ))
        Nat.cast_injective (fun d : ℤ => ENNReal.ofReal ((1 + |(d:ℝ)|) * |rS (PowerSeries.coeff k F).1 d| * p.Z ^ d.natAbs)))
      simp
    refine (mul_le_mul_right (add_le_add e2 le_rfl) _).trans ?_
    push_cast
    calc _ = 2 * p.bC F + 2 * 6 * ‖p.co (mc (La n) F)‖ₑ + 2 * 6 * 6 * ‖p.co (mc PP F)‖ₑ := by ring
      _ ≤ 2 * 6 * 6 * p.bC F + 2 * 6 * 6 * ‖p.co (mc (La n) F)‖ₑ + 2 * 6 * 6 * ‖p.co (mc PP F)‖ₑ := by
        gcongr ?_ * _ + ?_ * _ + _ <;> norm_num
      _ = _ := by ring

/-- The Helmholtz problem in the core, for fields that vanish on `S`. -/
theorem core_helmholtz (fx : Fx) : ∃ C : ℝ≥0, ∀ p : Par fx, C ≤ p.Ro → ∀ F, SymN p.N F → (∀ k < p.N, VS (PowerSeries.coeff k F)) →
    p.K F ≤ C * ‖p.co (mc (La 5) F + cF (fx.lam ^ 2) * F)‖ₑ := by
  obtain ⟨c, hc, hr⟩ := ExB.radial_dirichlet fx.ht (by norm_num : (1:ℝ) ≤ 6)
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, (D:ℝ) = 12 * c := ⟨⟨12 * c, by positivity⟩, rfl⟩
  obtain ⟨C', hC, h⟩ := CoreDir.absorb_PP fx (2 * D * 6)
  refine ⟨C', fun p hp F hF hV => h p hp F hF _ ?_⟩
  have hl : fx.lam ^ 2 = 4 * fx.t := by
    unfold Fx.lam Analytic.lam; rw [mul_pow, Real.sq_sqrt fx.ht.1.le]; norm_num
  refine (CoreDir.sum_up p 5 (by norm_num) le_rfl (fx.lam ^ 2) F hF D (fun _ _ => 0) (fun _ _ => le_rfl) ?_).trans ?_
  · intro k hk d g
    have hw : ExB.WS1 6 (ExB.radOp (d + (5:ℕ) / 2) (fx.lam ^ 2) g) := by rw [CoreDir.rad_eq]; exact CoreDir.md_ws _ _
    have w0 : 0 ≤ ExB.wn1 6 (ExB.radOp (d + (5:ℕ) / 2) (fx.lam ^ 2) g) := tsum_nonneg fun i => by positivity
    rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ho
    · have h1 := hr m g (CoreDir.md_ws _ _)
      rw [← hl] at h1
      have e : (((m + m : ℕ) : ℝ) + (5:ℕ) / 2) = 2 * m + 5 / 2 := by push_cast; ring
      rw [e] at hw w0 ⊢
      have h2 := h1 hw (by rw [CoreDir.ev1_md]; exact hV k hk _)
      have w1 : 0 ≤ ExB.wn1 6 (ExB.Dr g) := tsum_nonneg fun i => by positivity
      have w2 : 0 ≤ ExB.wn1 6 g := tsum_nonneg fun i => by positivity
      refine ⟨?_, ?_⟩
      · have := CoreDir.md_ws (Dz (PowerSeries.coeff k F)) (m + m + 1)
        refine this.congr fun i => ?_
        congr 2
        show cf (DzR _) i (i + (m + m + 1)) = (i + 1) * cf _ (i + 1) (i + 1 + (m + m))
        unfold DzR
        rw [cf_mkF, show i + (m + m + 1) = i + 1 + (m + m) by omega]
      · rw [hD]; push_cast
        have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
        have : 0 ≤ (1 + 2 * (m:ℝ)) * ExB.wn1 6 g := by positivity
        nlinarith
    · have hg : g = 0 := by
        funext i
        refine (hF k hk).2 _ _ ?_
        rw [← Nat.add_assoc]; exact (Even.add_odd ⟨i, rfl⟩ ho)
      have hg' : ExB.Dr g = 0 := by funext i; simp [ExB.Dr, hg]
      refine ⟨by rw [hg']; simp [ExB.WS1], ?_⟩
      rw [hg']
      have e0 : ExB.wn1 6 (0 : ℕ → ℝ) = 0 := by simp [ExB.wn1]
      rw [hg, e0] at *
      have := D.2
      simp only [mul_zero, add_zero, zero_add]
      exact mul_nonneg D.2 (tsum_nonneg fun i => by positivity)
  · simp only [zero_mul, ENNReal.ofReal_zero, tsum_zero]
    have : CoreDir.oS p (fun _ => 0) = 0 := by unfold CoreDir.oS; simp
    rw [this, zero_add]
    push_cast
    calc _ = 2 * D * ‖p.co (mc (La 5) F + cF (fx.lam ^ 2) * F)‖ₑ + 2 * D * 6 * ‖p.co (mc PP F)‖ₑ := by ring
      _ ≤ 2 * D * 6 * ‖p.co (mc (La 5) F + cF (fx.lam ^ 2) * F)‖ₑ + 2 * D * 6 * ‖p.co (mc PP F)‖ₑ :=
        add_le_add (mul_le_mul_left (le_mul_of_one_le_right' (by norm_num)) _) le_rfl

end

end ExA

end KerrPerfectFluid
