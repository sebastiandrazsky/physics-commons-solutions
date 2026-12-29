import KerrSource.Core.Real.ConformalMap
import KerrSource.Analysis.Profile

/-! # The laws and values at points for a real `μ` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.deprecated false

noncomputable section

open Ids

namespace RealRaw

/-! ## Operations on power series -/

def sh (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a n
theorem sh_laws {r : ℝ} (a : ℕ → ℝ) (h : ExB.WS1 r a) : ExB.WS1 r (sh a) ∧ ExB.wn1 r (sh a) = r * ExB.wn1 r a ∧
    ∀ x, |x| ≤ r → ExB.ev1 (sh a) x = x * ExB.ev1 a x := by
  have h1 : Summable fun n => |sh a (n + 1)| * r ^ (n + 1) := by
    refine (h.mul_left r).congr fun n => ?_
    show _ = |a n| * _; ring
  have h2 : ExB.WS1 r (sh a) := (summable_nat_add_iff 1).1 h1
  refine ⟨h2, ?_, fun x hx => ?_⟩
  · rw [ExB.wn1, Summable.tsum_eq_zero_add h2, ExB.wn1, ← tsum_mul_left]
    show |(0:ℝ)| * _ + _ = _
    rw [abs_zero, zero_mul, zero_add]
    exact tsum_congr fun n => by show |a n| * _ = _; ring
  · have h3 : Summable fun n => sh a n * x ^ n := by
      refine Summable.of_norm_bounded h2 fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
    rw [ExB.ev1, h3.tsum_eq_zero_add, ExB.ev1, ← tsum_mul_left]
    show (0:ℝ) * _ + _ = _
    rw [zero_mul, zero_add]
    exact tsum_congr fun n => by show a n * _ = _; ring
theorem sm_ev {r x : ℝ} {a : ℕ → ℝ} (h : ExB.WS1 r a) (hx : |x| ≤ r) : Summable (fun n => ‖a n * x ^ n‖) ∧ |ExB.ev1 a x| ≤ ExB.wn1 r a := by
  have le : ∀ n, ‖a n * x ^ n‖ ≤ |a n| * r ^ n := fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
  have h1 := Summable.of_nonneg_of_le (fun n => norm_nonneg _) le h
  exact ⟨h1, (norm_tsum_le_tsum_norm h1).trans (h1.tsum_le_tsum le h)⟩
def sqc (a : ℕ → ℝ) : ℕ → ℝ := fun n => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * a p.2
theorem sq_laws {r : ℝ} (hr : 0 < r) (a : ℕ → ℝ) (h : ExB.WS1 r a) : ExB.WS1 r (sqc a) ∧ ExB.wn1 r (sqc a) ≤ ExB.wn1 r a ^ 2 ∧
    ∀ x, |x| ≤ r → ExB.ev1 (sqc a) x = ExB.ev1 a x ^ 2 := by
  have h0 : Summable fun n => ‖|a n| * r ^ n‖ := h.congr fun n => by rw [Real.norm_of_nonneg (by positivity)]
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm h0 h0
  have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h0 h0
  have le : ∀ n, |sqc a n| * r ^ n ≤ ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, |a p.1| * r ^ p.1 * (|a p.2| * r ^ p.2)‖ := fun n => by
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => by positivity), sqc]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [abs_mul, ← hp, pow_add]; ring
  have h3 := Summable.of_nonneg_of_le (fun n => by positivity) le h1
  refine ⟨h3, (h3.tsum_le_tsum le h1).trans_eq ?_, fun x hx => ?_⟩
  · rw [sq, ExB.wn1, h2]
    exact tsum_congr fun n => Real.norm_of_nonneg (Finset.sum_nonneg fun p _ => by positivity)
  · have s := (sm_ev h hx).1
    rw [sq, ExB.ev1, ExB.ev1, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm s s]
    refine tsum_congr fun n => ?_
    rw [sqc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, pow_add]; ring
theorem lin_laws {r : ℝ} (hr : 0 < r) (a b : ℕ → ℝ) (ha : ExB.WS1 r a) (hb : ExB.WS1 r b) (α β : ℝ) :
    ExB.WS1 r (fun n => α * a n + β * b n) ∧ ExB.wn1 r (fun n => α * a n + β * b n) ≤ |α| * ExB.wn1 r a + |β| * ExB.wn1 r b ∧
    ∀ x, |x| ≤ r → ExB.ev1 (fun n => α * a n + β * b n) x = α * ExB.ev1 a x + β * ExB.ev1 b x := by
  have le : ∀ n, |α * a n + β * b n| * r ^ n ≤ |α| * (|a n| * r ^ n) + |β| * (|b n| * r ^ n) := fun n => by
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans_eq ?_
    rw [abs_mul, abs_mul]; ring
  have h1 := (Summable.mul_left |α| ha).add (Summable.mul_left |β| hb)
  have h2 := Summable.of_nonneg_of_le (fun n => by positivity) le h1
  refine ⟨h2, (h2.tsum_le_tsum le h1).trans_eq ?_, fun x hx => ?_⟩
  · rw [(Summable.mul_left |α| ha).tsum_add (Summable.mul_left |β| hb), tsum_mul_left, tsum_mul_left]; rfl
  · have s1 := (sm_ev ha hx).1.of_norm
    have s2 := (sm_ev hb hx).1.of_norm
    rw [ExB.ev1, ExB.ev1, ExB.ev1, ← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left α).tsum_add (s2.mul_left β)]
    exact tsum_congr fun n => by ring

/-! ## The laws of the raw data -/

theorem th_le {ν μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) (th : Mu ℝ) (B0 : ℝ≥0)
    (h : ∑' k : ℕ, ENNReal.ofReal (ν ^ k * |PowerSeries.coeff k th|) ≤ B0) : |∑' k : ℕ, μ ^ k * PowerSeries.coeff k th| ≤ B0 := by
  have hν := h0.trans hμ
  obtain ⟨s, t⟩ := sm_of_top (f := fun k : ℕ => ν ^ k * |PowerSeries.coeff k th|) (fun k => by positivity) (h.trans_lt ENNReal.coe_lt_top)
  have le : ∀ k : ℕ, ‖μ ^ k * PowerSeries.coeff k th‖ ≤ ν ^ k * |PowerSeries.coeff k th| := fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hμ _) (abs_nonneg _)
  have s1 := Summable.of_nonneg_of_le (fun k => norm_nonneg _) le s
  refine (norm_tsum_le_tsum_norm s1).trans ((s1.tsum_le_tsum le s).trans ?_)
  rw [t]; exact ENNReal.toReal_le_coe_of_le_coe h
theorem laws (t : ℝ) (w : St) {ν r : ℝ} (hr : 0 < r) (hν : 0 < ν) (B0 : ℝ≥0) (hE : Nl r ν w.E < ⊤) (hbe : Nl r ν w.be < ⊤)
    (e : ℝ → ℝ) (he : ∀ μ, 0 < μ → μ ≤ ν → 0 ≤ e μ ∧ e μ ≤ 1) (θ : ℝ → ℝ) (hθ : ∀ μ, 0 < μ → μ ≤ ν → |θ μ| ≤ B0) :
    ∃ C : ℝ, ∀ μ, 0 < μ → μ ≤ ν → ∃ l B : ℕ → ℝ, (ExB.WS1 r l ∧ ExB.wn1 r l ≤ C) ∧ (ExB.WS1 r B ∧ ExB.wn1 r B ≤ C) ∧ l 0 = 0 ∧
      (∀ x, |x| ≤ r → ExB.ev1 l x = x * le_ μ (w.L1 t) x) ∧
      ∀ x, |x| ≤ r → ExB.ev1 B x = Real.exp (-e μ) * (1 + e μ ^ 3 * θ μ) *
        le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) x
        + e μ ^ 2 / 2 * le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) x ^ 2 := by
  have n1 : Nl r ν (w.L1 t) < ⊤ := (Nl_add r ν hr.le hν.le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨Nl_C _ _ _, hE⟩)
  have n2 : Nl r ν (w.Qp t) < ⊤ := (Nl_add r ν hr.le hν.le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨Nl_C _ _ _, hbe⟩)
  have n3 : Nl r ν (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) < ⊤ :=
    (Nl_Q hr hν.le _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top n2)
  generalize mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t) = Q at *
  generalize w.L1 t = L at *
  refine ⟨r * (Nl r ν L).toReal + ((1 + (B0:ℝ)) * (Nl r ν Q).toReal + 1 * (Nl r ν Q).toReal ^ 2), fun μ h0 hμ => ?_⟩
  obtain ⟨a1, a2, _, a4⟩ := en_laws hr h0.le hμ L n1
  obtain ⟨b1, b2, _, b4⟩ := en_laws hr h0.le hμ Q n3
  have ev : ∀ (E : Mu ℝ[X]) x, HasSum (fun n => en μ E n * x ^ n) (le_ μ E x) → ExB.ev1 (en μ E) x = le_ μ E x := fun E x h => h.tsum_eq
  obtain ⟨c1, c2, c3⟩ := sh_laws _ a1
  obtain ⟨d1, d2, d3⟩ := sq_laws hr _ b1
  obtain ⟨f1, f2, f3⟩ := lin_laws hr _ _ b1 d1 (Real.exp (-e μ) * (1 + e μ ^ 3 * θ μ)) (e μ ^ 2 / 2)
  obtain ⟨e0, e1⟩ := he μ h0 hμ
  have w0 : 0 ≤ ExB.wn1 r (en μ Q) := tsum_nonneg fun n => by positivity
  have k1 : |Real.exp (-e μ) * (1 + e μ ^ 3 * θ μ)| ≤ 1 + (B0:ℝ) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-e μ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : |1 + e μ ^ 3 * θ μ| ≤ 1 + (B0:ℝ) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg (pow_nonneg e0 3)]
      have := mul_le_mul (pow_le_one₀ e0 e1 : e μ ^ 3 ≤ 1) (hθ μ h0 hμ) (abs_nonneg _) zero_le_one
      linarith
    calc _ ≤ 1 * (1 + (B0:ℝ)) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have k2 : |e μ ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : e μ ^ 2 ≤ 1 := pow_le_one₀ e0 e1
    linarith
  have T : (0:ℝ) ≤ (Nl r ν L).toReal := ENNReal.toReal_nonneg
  have T' : (0:ℝ) ≤ (Nl r ν Q).toReal := ENNReal.toReal_nonneg
  refine ⟨sh (en μ L), _, ⟨c1, ?_⟩, ⟨f1, f2.trans ?_⟩, rfl, fun x hx => ?_, fun x hx => ?_⟩
  · rw [c2]
    have := mul_le_mul_of_nonneg_left a2 hr.le
    have : 0 ≤ (1 + (B0:ℝ)) * (Nl r ν Q).toReal + 1 * (Nl r ν Q).toReal ^ 2 := by positivity
    linarith
  · have h1 := mul_le_mul k1 b2 w0 (by positivity)
    have h2 := mul_le_mul k2 (d2.trans (pow_le_pow_left₀ w0 b2 2)) (tsum_nonneg fun n => by positivity) zero_le_one
    have : 0 ≤ r * (Nl r ν L).toReal := by positivity
    linarith
  · rw [c3 x hx, ev _ _ (a4 x hx).1]
  · rw [f3 x hx, d3 x hx, ev _ _ (b4 x hx).1]

/-! ## Values at a point -/

theorem ce_ze (μ : ℝ) (z n : ℂ) : ce μ z n (K0 ze) = z := by
  rw [ce, tsum_eq_single (0, 1, 0)]
  · rw [PowerSeries.coeff_C, if_pos rfl]; show ((μ ^ 0 * cf zeR 1 0 : ℝ) : ℂ) * _ = z
    rw [zeR, cf_mkF]; simp
  · rintro ⟨k, a, b⟩ h
    rw [PowerSeries.coeff_C]
    split
    · next hk =>
      show ((μ ^ k * cf zeR a b : ℝ) : ℂ) * _ = 0
      rw [zeR, cf_mkF, if_neg]
      · simp
      · rintro ⟨h1, h2⟩; exact h (by rw [show k = 0 from hk, h1, h2])
    · show ((μ ^ k * cf 0 a b : ℝ) : ℂ) * _ = 0
      rw [cf_zero]; simp
theorem ce_et (μ : ℝ) (z n : ℂ) : ce μ z n (K0 et) = n := by
  rw [ce, tsum_eq_single (0, 0, 1)]
  · rw [PowerSeries.coeff_C, if_pos rfl]; show ((μ ^ 0 * cf etR 0 1 : ℝ) : ℂ) * _ = n
    rw [etR, cf_mkF]; simp
  · rintro ⟨k, a, b⟩ h
    rw [PowerSeries.coeff_C]
    split
    · next hk =>
      show ((μ ^ k * cf etR a b : ℝ) : ℂ) * _ = 0
      rw [etR, cf_mkF, if_neg]
      · simp
      · rintro ⟨h1, h2⟩; exact h (by rw [show k = 0 from hk, h1, h2])
    · show ((μ ^ k * cf 0 a b : ℝ) : ℂ) * _ = 0
      rw [cf_zero]; simp
theorem ce_ch0 {t : ℝ} (b : Base t) (μ : ℝ) {z n : ℂ} {ρ : ℝ} (h : z * n = ρ) :
    ce μ z n (K0 b.ch) = (Analytic.Amp t * Analytic.G t ρ : ℝ) := by
  have hi : Function.Injective fun a : ℕ => ((0, a, a) : ℕ × ℕ × ℕ) := fun a b h => (Prod.mk.inj (Prod.mk.inj h).2).1
  rw [ce, ← b.ch_val, Complex.ofReal_tsum, ← hi.tsum_eq]
  · refine tsum_congr fun a => ?_
    rw [PowerSeries.coeff_C, if_pos rfl, pow_zero, one_mul, ← mul_pow, h]; push_cast; rfl
  · rintro ⟨k, a, c⟩ hx
    rw [Function.mem_support, PowerSeries.coeff_C] at hx
    by_cases hk : k = 0
    · by_cases hac : a = c
      · exact ⟨a, by rw [hk, ← hac]⟩
      · exact absurd (by rw [if_pos hk, b.ch_rad _ _ hac]; simp) hx
    · exact absurd (by rw [if_neg hk]; show ((μ ^ k * cf 0 a c : ℝ) : ℂ) * _ = 0; rw [cf_zero]; simp) hx

section point

variable {w : St} {Z ν : ℝ} {B0 : ℝ≥0} (hB : Bd1 w Z ν B0) {μ : ℝ} (h0 : 0 < μ) (hμ : μ ≤ ν)
include hB h0 hμ

omit h0 hμ in
theorem zt_norm {p : Pt} (h1 : 0 ≤ p.1) (h2 : p.1 + p.2 ^ 2 ≤ 1) : ‖zt p‖ ≤ Z ∧ ‖starRingEnd ℂ (zt p)‖ ≤ Z ∧ ‖zt p * starRingEnd ℂ (zt p)‖ ≤ 6 ∧
    zt p * starRingEnd ℂ (zt p) = ((p.1 + p.2 ^ 2 : ℝ) : ℂ) := by
  have e : zt p * starRingEnd ℂ (zt p) = ((p.1 + p.2 ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_apply]
    show (((p.2 * p.2 + Real.sqrt p.1 * Real.sqrt p.1 : ℝ)) : ℂ) = _
    rw [Real.mul_self_sqrt h1]; congr 1; ring
  have e2 : ‖zt p‖ ^ 2 = p.1 + p.2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    show p.2 * p.2 + Real.sqrt p.1 * Real.sqrt p.1 = _
    rw [Real.mul_self_sqrt h1]; ring
  have n1 : ‖zt p‖ ≤ 1 := by nlinarith [norm_nonneg (zt p)]
  have hZ := hB.hZ
  refine ⟨by linarith, by rw [RCLike.norm_conj]; linarith, ?_, e⟩
  rw [norm_mul, RCLike.norm_conj]; nlinarith [norm_nonneg (zt p)]
theorem s_val {p : Pt} (h1 : 0 ≤ p.1) (h2 : p.1 + p.2 ^ 2 ≤ 1) :
    ce μ (zt p) (starRingEnd ℂ (zt p)) w.s = p.1 * ce μ (zt p) (starRingEnd ℂ (zt p)) w.ch ∧
    ‖ce μ (zt p) (starRingEnd ℂ (zt p)) w.s‖ₑ ≤ Nq 6 Z ν w.s := by
  obtain ⟨n1, n2, n3, -⟩ := zt_norm hB h1 h2
  have H := Ra6 hB
  obtain ⟨⟨Φ, hΦ⟩, bd⟩ := ce_hom H h0.le hμ n1 n2 n3
  have mch : w.ch ∈ SA H := hB.i.1.trans_lt ENNReal.coe_lt_top
  have my : K0 yF ∈ SA H := m_K0 H _
  refine ⟨?_, (bd w.s (mul_mem my mch)).1⟩
  have e1 := hΦ (⟨_, my⟩ * ⟨_, mch⟩)
  rw [map_mul, hΦ, hΦ] at e1
  have e2 : ce μ (zt p) (starRingEnd ℂ (zt p)) (K0 yF) = p.1 := by
    have h3 : (⟨K0 yF, my⟩ : SA H) = algebraMap ℝ (SA H) (-1 / 4) * (⟨K0 ze, m_K0 H _⟩ + algebraMap ℝ (SA H) (-1) * ⟨K0 et, m_K0 H _⟩) ^ 2 := by
      refine Subtype.ext ?_
      show K0 yF = algebraMap ℝ (Mu Fld) (-1 / 4) * (K0 ze + algebraMap ℝ (Mu Fld) (-1) * K0 et) ^ 2
      rw [← C_alg, yF, Algebra.smul_def, map_neg, map_one]; simp only [K0, map_mul, map_pow, map_sub]; ring
    have h4 := (hΦ ⟨K0 yF, my⟩).symm.trans (congrArg Φ h3)
    rw [map_mul, AlgHom.commutes, map_pow, map_add, map_mul, AlgHom.commutes, hΦ, hΦ, ce_ze, ce_et] at h4
    refine h4.trans ?_
    have h5 : zt p - starRingEnd ℂ (zt p) = (2 * Real.sqrt p.1 : ℝ) * Complex.I := by
      rw [Complex.sub_conj]; rfl
    have h6 : zt p + algebraMap ℝ ℂ (-1) * starRingEnd ℂ (zt p) = zt p - starRingEnd ℂ (zt p) := by
      show _ + ((-1 : ℝ) : ℂ) * _ = _
      push_cast; ring
    rw [h6, h5, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt h1]
    show ((-1 / 4 : ℝ) : ℂ) * _ = _
    push_cast; ring
  rw [e2] at e1; exact e1.symm
/-- `χ > 0` at `(ρ_*, 0)`. -/
theorem ch_near {t : ℝ} (b : Base t) (hb : PowerSeries.coeff 0 w.ch = b.ch) {ρ : ℝ} (h1 : 0 ≤ ρ) (h2 : ρ ≤ 1) :
    ‖ce μ (zt (ρ, 0)) (starRingEnd ℂ (zt (ρ, 0))) w.ch - (Analytic.Amp t * Analytic.G t ρ : ℝ)‖ ≤
      μ / ν * (Nq 6 Z ν (w.ch - K0 b.ch)).toReal := by
  obtain ⟨n1, n2, n3, n4⟩ := zt_norm hB (p := (ρ, 0)) h1 (by simpa using h2)
  have H := Ra6 hB
  obtain ⟨⟨Φ, hΦ⟩, bd⟩ := ce_hom H h0.le hμ n1 n2 n3
  have mch : w.ch ∈ SA H := hB.i.1.trans_lt ENNReal.coe_lt_top
  have m0 : K0 b.ch ∈ SA H := m_K0 H _
  have m : w.ch - K0 b.ch ∈ SA H := sub_mem mch m0
  have e1 := hΦ (⟨_, mch⟩ + algebraMap ℝ (SA H) (-1) * ⟨_, m0⟩)
  rw [show ((⟨_, mch⟩ + algebraMap ℝ (SA H) (-1) * ⟨_, m0⟩ : SA H) : Mu Fld) = w.ch - K0 b.ch from by
    show w.ch + algebraMap ℝ (Mu Fld) (-1) * K0 b.ch = _
    rw [map_neg, map_one]; ring, map_add, map_mul, AlgHom.commutes, hΦ, hΦ, ce_ch0 b μ (ρ := ρ) (by rw [n4]; simp)] at e1
  rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at e1
  rw [e1]
  have h3 := (bd (w.ch - K0 b.ch) m).2 1 (fun k hk => by
    obtain rfl : k = 0 := by omega
    rw [map_sub, hb, PowerSeries.coeff_C, if_pos rfl, sub_self]
    refine (tsum_congr fun x => ?_).trans tsum_zero
    show ((cf 0 x.1 x.2 : ℝ) : ℂ) * _ = 0
    rw [cf_zero]; simp)
  have h4 : ENNReal.ofReal ((μ / ν) ^ 1) * Nq 6 Z ν (w.ch - K0 b.ch) ≠ ⊤ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top m).ne
  have h5 := ENNReal.toReal_mono h4 h3
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := hB.ν0; positivity), pow_one] at h5
  exact h5

end point

theorem le_L1 (t : ℝ) (w : St) {ν r μ : ℝ} (hr : 0 < r) (h0 : 0 < μ) (hμ : μ ≤ ν) (hE : Nl r ν w.E ≤ 1) {x : ℝ} (hx : |x| ≤ r) :
    Analytic.lam t - 1 ≤ le_ μ (w.L1 t) x := by
  obtain ⟨a1, a2, -, a4⟩ := en_laws hr h0.le hμ w.E (hE.trans_lt ENNReal.one_lt_top)
  obtain ⟨b1, b2⟩ := a4 x hx
  have e1 : le_ μ (w.L1 t) x = Analytic.lam t + le_ μ w.E x := by
    have s0 : HasSum (fun k : ℕ => μ ^ k * (PowerSeries.coeff k (K0 (C (Analytic.lam t)) : Mu ℝ[X])).eval x) (Analytic.lam t) := by
      have := hasSum_single (f := fun k : ℕ => μ ^ k * (PowerSeries.coeff k (K0 (C (Analytic.lam t)) : Mu ℝ[X])).eval x) 0 fun k hk => by
        rw [PowerSeries.coeff_C, if_neg hk]; simp
      simpa [PowerSeries.coeff_C] using this
    refine Eq.trans ?_ (congrArg (· + le_ μ w.E x) s0.tsum_eq)
    show _ = _ + ∑' k : ℕ, _
    rw [← s0.summable.tsum_add b2]
    exact tsum_congr fun k => by rw [St.L1, map_add, eval_add]; ring
  have e2 : |le_ μ w.E x| ≤ 1 := by
    rw [← b1.tsum_eq]
    refine (sm_ev a1 hx).2.trans (a2.trans ?_)
    have := ENNReal.toReal_mono ENNReal.one_ne_top hE
    simpa using this
  have := (abs_le.1 e2).1
  linarith
theorem lam_gt {t : ℝ} (ht : Analytic.IsT1 t) : 1 < Analytic.lam t := by
  have h := (Analytic.t1_facts'.2 t ht).1
  have h1 : 1 < Real.sqrt t := by rw [Real.lt_sqrt (by norm_num)]; linarith
  rw [Analytic.lam]; linarith

end RealRaw

end

end ExA

end KerrPerfectFluid
