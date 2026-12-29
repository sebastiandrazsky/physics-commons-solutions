import KerrSource.Core.Real.Evaluation
import KerrSource.Analysis.Conformal

/-! # The conformal map as a function of `ζ` -/

open Set Filter Topology
open scoped ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

def Ph (A : ℕ → ℝ) (w : ℂ) : ℂ := ∑' k : ℕ, (A k : ℂ) * w ^ k

theorem ph_sum {A : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : ExB.WS1 (2 * c) A) (u v : ℂ) (hu : ‖u‖ ≤ c) (hv : ‖v‖ ≤ c) :
    Summable (fun q : ℕ × ℕ => ((q.1 + q.2).choose q.1 : ℂ) * (A (q.1 + q.2) : ℂ) * (u ^ q.1 * v ^ q.2)) ∧
    Ph A (u + v) = ∑' q : ℕ × ℕ, ((q.1 + q.2).choose q.1 : ℂ) * (A (q.1 + q.2) : ℂ) * (u ^ q.1 * v ^ q.2) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have h1 : Summable fun q : ℕ × ℕ => ((q.1 + q.2).choose q.1 : ℝ) * (|A (q.1 + q.2)| * c ^ (q.1 + q.2)) := by
    set g : ℕ × ℕ → ℝ := fun q => ((q.1 + q.2).choose q.1 : ℝ) * (|A (q.1 + q.2)| * c ^ (q.1 + q.2)) with hg
    have hs : ∀ n, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, g q = |A n| * (2 * c) ^ n := by
      intro n
      have h1 : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal n, g q = (n.choose q.1 : ℝ) * (|A n| * c ^ n) := by
        intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        simp only [hg, hq]
      have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
      rw [Finset.sum_congr rfl h1, ← Finset.sum_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun q : ℕ × ℕ => (n.choose q.1 : ℝ))]
      simp only [h2]
      rw [mul_pow]; ring
    have ht : ∀ n, ∑' y : (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)), (g ∘ e) ⟨n, y⟩ = |A n| * (2 * c) ^ n := by
      intro n
      rw [← hs n]
      exact Finset.tsum_subtype _ g
    refine e.summable_iff.1 ((summable_sigma_of_nonneg (f := g ∘ e) (fun x => by simp only [Function.comp, hg]; positivity)).2
      ⟨fun n => (hasSum_fintype _).summable, ?_⟩)
    simp only [ht]; exact hA
  have h2 : Summable (fun q : ℕ × ℕ => ((q.1 + q.2).choose q.1 : ℂ) * (A (q.1 + q.2) : ℂ) * (u ^ q.1 * v ^ q.2)) := by
    refine Summable.of_norm_bounded h1 fun q => ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_assoc, pow_add]
    gcongr
  refine ⟨h2, ?_⟩
  rw [← e.tsum_eq, Ph]
  refine Eq.trans ?_ (e.summable_iff.2 h2).tsum_sigma.symm
  refine tsum_congr fun n => ?_
  have h3 : ∑' y : (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)), ((((e ⟨n, y⟩).1 + (e ⟨n, y⟩).2).choose (e ⟨n, y⟩).1 : ℕ) : ℂ) *
      (A ((e ⟨n, y⟩).1 + (e ⟨n, y⟩).2) : ℂ) * (u ^ (e ⟨n, y⟩).1 * v ^ (e ⟨n, y⟩).2) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ((q.1 + q.2).choose q.1 : ℂ) * (A (q.1 + q.2) : ℂ) * (u ^ q.1 * v ^ q.2) :=
    Finset.tsum_subtype _ fun q : ℕ × ℕ => ((q.1 + q.2).choose q.1 : ℂ) * (A (q.1 + q.2) : ℂ) * (u ^ q.1 * v ^ q.2)
  refine Eq.trans ?_ h3.symm
  rw [(Commute.all u v).add_pow', Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [hq, nsmul_eq_mul]; ring

theorem ph_ev {c : ℝ} (hc : 1 ≤ c) {A : ℕ → ℝ} (hA : ExB.WS1 (2 * c) A) {p : Pt} (hy : 0 ≤ p.1) (h1 : p.1 ≤ c) (h2 : |p.2| ≤ c) :
    Ph A (zt p) = ExB.ev (ExB.reA A) p + Complex.I * Real.sqrt p.1 * ExB.ev (ExB.imA A) p := by
  set ϖ := Real.sqrt p.1 with hϖ
  have w0 : 0 ≤ ϖ := Real.sqrt_nonneg _
  have w2 : ϖ ^ 2 = p.1 := Real.sq_sqrt hy
  have w1 : ϖ ≤ c := by nlinarith
  have e0 : zt p = Complex.I * ϖ + p.2 := by apply Complex.ext <;> simp [zt, hϖ]
  obtain ⟨hs, he⟩ := ph_sum (by linarith) hA (Complex.I * ϖ) p.2
    (by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w0]; exact w1)
    (by rw [Complex.norm_real]; exact h2)
  have I2 : ∀ i : ℕ, (Complex.I * ϖ) ^ (2 * i) = (-1) ^ i * (p.1:ℂ) ^ i := fun i => by
    rw [pow_mul, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, w2, ← mul_pow]
  rw [e0, he]
  clear he e0
  have t1 : ∀ q : ℕ × ℕ, ((2 * q.1 + q.2).choose (2 * q.1) : ℂ) * (A (2 * q.1 + q.2) : ℂ) * ((Complex.I * ϖ) ^ (2 * q.1) * (p.2:ℂ) ^ q.2) =
      ((ExB.reA A q * (p.1 ^ q.1 * p.2 ^ q.2) : ℝ) : ℂ) := fun q => by
    rw [I2, ExB.reA]; push_cast; ring
  have t2 : ∀ q : ℕ × ℕ, ((2 * q.1 + 1 + q.2).choose (2 * q.1 + 1) : ℂ) * (A (2 * q.1 + 1 + q.2) : ℂ) *
      ((Complex.I * ϖ) ^ (2 * q.1 + 1) * (p.2:ℂ) ^ q.2) = Complex.I * ϖ * ((ExB.imA A q * (p.1 ^ q.1 * p.2 ^ q.2) : ℝ) : ℂ) := fun q => by
    rw [pow_succ, I2, ExB.imA]; push_cast; ring
  obtain ⟨T, hT⟩ : ∃ T : ℕ × ℕ → ℂ, T = fun q : ℕ × ℕ => ((q.1 + q.2).choose q.1 : ℂ) * (A (q.1 + q.2) : ℂ) * ((Complex.I * ϖ) ^ q.1 * (p.2:ℂ) ^ q.2) :=
    ⟨_, rfl⟩
  have T1 : ∀ q : ℕ × ℕ, T (2 * q.1, q.2) = ((ExB.reA A q * (p.1 ^ q.1 * p.2 ^ q.2) : ℝ) : ℂ) := fun q => by rw [hT]; exact t1 q
  have T2 : ∀ q : ℕ × ℕ, T (2 * q.1 + 1, q.2) = Complex.I * ϖ * ((ExB.imA A q * (p.1 ^ q.1 * p.2 ^ q.2) : ℝ) : ℂ) := fun q => by rw [hT]; exact t2 q
  rw [← hT] at hs ⊢
  clear hT t1 t2 I2
  have hg : Summable fun i => ∑' j, T (i, j) := hs.prod
  have i1 : Function.Injective fun i : ℕ => 2 * i := fun a b h => by simpa using h
  have i2 : Function.Injective fun i : ℕ => 2 * i + 1 := fun a b h => by simpa using h
  have j1 : Function.Injective fun q : ℕ × ℕ => (2 * q.1, q.2) := fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
  have j2 : Function.Injective fun q : ℕ × ℕ => (2 * q.1 + 1, q.2) := fun a b h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
  have s1 : ∑' q : ℕ × ℕ, T (2 * q.1, q.2) = ∑' i, ∑' j, T (2 * i, j) := (hs.comp_injective j1).tsum_prod
  have s2 : ∑' q : ℕ × ℕ, T (2 * q.1 + 1, q.2) = ∑' i, ∑' j, T (2 * i + 1, j) := (hs.comp_injective j2).tsum_prod
  have s3 : ∑' i, ∑' j, T (2 * i, j) + ∑' i, ∑' j, T (2 * i + 1, j) = ∑' i, ∑' j, T (i, j) :=
    tsum_even_add_odd (f := fun i => ∑' j, T (i, j)) (hg.comp_injective i1) (hg.comp_injective i2)
  rw [hs.tsum_prod, ← s3, ← s1, ← s2, tsum_congr T1, tsum_congr T2, tsum_mul_left, ExB.ev, ExB.ev, Complex.ofReal_tsum, Complex.ofReal_tsum]

theorem ph_deriv {r : ℝ} {A : ℕ → ℝ} (hA : ExB.WS1 r A) {w : ℂ} (hw : ‖w‖ < r) :
    HasDerivAt (Ph A) (∑' k : ℕ, (A k : ℂ) * (k * w ^ (k - 1))) w := by
  obtain ⟨r', h1, h2⟩ := exists_between hw
  have h0 : 0 < r' := (norm_nonneg w).trans_lt h1
  have hr : 0 < r := h0.trans h2
  have hu : Summable fun k : ℕ => |A k| * (k * r' ^ (k - 1)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hA.div_const (r - r'))
    have := ExB.Ev_pow_pred h0 h2 k 0
    rw [add_zero, add_zero] at this
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  refine hasDerivAt_tsum_of_isPreconnected hu (Metric.isOpen_ball (x := (0:ℂ)) (ε := r')) (convex_ball _ _).isPreconnected
    (fun k y _ => (hasDerivAt_pow k y).const_mul _) (fun k y hy => ?_) (y₀ := w) (by simpa using h1) ?_ (by simpa using h1)
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    have : ‖y‖ ≤ r' := by simpa using (Metric.mem_ball.1 hy).le
    gcongr
  · refine Summable.of_norm_bounded hA fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr

theorem ph_conj (A : ℕ → ℝ) (w : ℂ) : (starRingEnd ℂ) (Ph A w) = Ph A ((starRingEnd ℂ) w) := by
  rw [Ph, Ph, Complex.conj_tsum]
  exact tsum_congr fun k => by simp

/-- `P + i ϖ Q = Φ_A(ζ) + Φ_{A'}(ζ⁻¹)`. -/
theorem cPQ_ph {c : ℝ} (hc : 1 ≤ c) {A A' : ℕ → ℝ} (hA : ExB.WS1 (2 * c) A) (hA' : ExB.WS1 (2 * c) A') {p : Pt} (hy : 0 ≤ p.1)
    (hp : p ∈ ExB.UU c) : (ExB.cP A A' p : ℂ) + Complex.I * Real.sqrt p.1 * ExB.cQ A A' p = Ph A (zt p) + Ph A' (zt p)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := hp
  have w2 := Real.sq_sqrt hy
  have w0 := Real.sqrt_nonneg p.1
  have hs : Real.sqrt (ExB.inv p).1 = Real.sqrt p.1 / (p.1 + p.2 ^ 2) := by
    rw [ExB.inv, Real.sqrt_div hy, Real.sqrt_sq h2.le]
  have hi : (zt p)⁻¹ = (starRingEnd ℂ) (zt (ExB.inv p)) := by
    have n : Complex.normSq (zt p) = p.1 + p.2 ^ 2 := by
      rw [Complex.normSq_apply]; simp only [zt]; rw [Real.mul_self_sqrt hy]; ring
    apply Complex.ext
    · rw [Complex.inv_re, n, Complex.conj_re]; rfl
    · rw [Complex.inv_im, n, Complex.conj_im]
      show _ = -Real.sqrt (ExB.inv p).1
      rw [hs]; simp only [zt]; ring
  have hy' : 0 ≤ (ExB.inv p).1 := div_nonneg hy (by positivity)
  have e2 := ph_ev hc hA' hy' ((le_abs_self _).trans h3.1.le) h3.2.le
  rw [ph_ev hc hA hy ((le_abs_self _).trans h1.1.le) h1.2.le, hi, ← ph_conj, e2, hs, ExB.cP, ExB.cQ]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- The two equations for the conformal map on `S`. -/
theorem conf_cx {c : ℝ} (hc : 1 ≤ c) {A A' : ℕ → ℝ} (hA : ExB.WS1 (2 * c) A) (hA' : ExB.WS1 (2 * c) A') {p : Pt} (hy : 0 ≤ p.1)
    (hp : p ∈ ExB.UU c) (hS : ‖zt p‖ = 1) :
    (ExB.cP A A' p : ℂ) + Complex.I * Real.sqrt p.1 * ExB.cQ A A' p = (∑' k : ℕ, (A k : ℂ) * zt p ^ k) + ∑' k : ℕ, (A' k : ℂ) * (zt p)⁻¹ ^ k ∧
    zt p * ((dz (ExB.cP A A') p : ℂ) + Complex.I * Real.sqrt p.1 * dz (ExB.cQ A A') p) =
      (∑' k : ℕ, (k * A k : ℂ) * zt p ^ k) - ∑' k : ℕ, (k * A' k : ℂ) * (zt p)⁻¹ ^ k := by
  refine ⟨cPQ_ph hc hA hA' hy hp, ?_⟩
  have z0 : zt p ≠ 0 := fun h => by rw [h, norm_zero] at hS; exact zero_ne_one hS
  set ϖ := Real.sqrt p.1 with hϖ
  have hU := (ExB.isOpen_UU c).mem_nhds hp
  obtain ⟨sP, sQ⟩ := ExB.cPQ_smooth hc hA hA'
  have dP : HasFDerivAt (ExB.cP A A') (fderiv ℝ (ExB.cP A A') p) (p.1, p.2) := ((sP.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
  have dQ : HasFDerivAt (ExB.cQ A A') (fderiv ℝ (ExB.cQ A A') p) (p.1, p.2) := ((sQ.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => ((p.1, t) : Pt)) (0, 1) p.2 := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have a1 : HasDerivAt (fun t : ℝ => ExB.cP A A' (p.1, t)) (dz (ExB.cP A A') p) p.2 := dP.comp_hasDerivAt p.2 l
  have a2 : HasDerivAt (fun t : ℝ => ExB.cQ A A' (p.1, t)) (dz (ExB.cQ A A') p) p.2 := dQ.comp_hasDerivAt p.2 l
  have a3 := a1.ofReal_comp.add (a2.ofReal_comp.const_mul (Complex.I * ϖ))
  have ez : (p.2 : ℂ) + Complex.I * ϖ = zt p := by apply Complex.ext <;> simp [zt, hϖ]
  have b0 : HasDerivAt (fun w : ℂ => w + Complex.I * ϖ) 1 (p.2 : ℂ) := (hasDerivAt_id _).add_const _
  have b1 : HasDerivAt (Ph A) (∑' k : ℕ, (A k : ℂ) * (k * zt p ^ (k - 1))) ((p.2 : ℂ) + Complex.I * ϖ) := by
    rw [ez]; exact ph_deriv hA (by rw [hS]; linarith)
  have b2 : HasDerivAt (Ph A') (∑' k : ℕ, (A' k : ℂ) * (k * (zt p)⁻¹ ^ (k - 1))) ((p.2 : ℂ) + Complex.I * ϖ)⁻¹ := by
    rw [ez]; exact ph_deriv hA' (by rw [norm_inv, hS]; linarith)
  have b3 : HasDerivAt (fun w : ℂ => (w + Complex.I * ϖ)⁻¹) (-1 / (zt p) ^ 2) (p.2 : ℂ) := by
    have := b0.inv (by rw [ez]; exact z0)
    rwa [ez] at this
  have b4 := ((b1.comp (p.2 : ℂ) b0).add (b2.comp (p.2 : ℂ) b3)).comp_ofReal
  have ev : (fun t : ℝ => (ExB.cP A A' (p.1, t) : ℂ) + Complex.I * ϖ * ExB.cQ A A' (p.1, t)) =ᶠ[𝓝 p.2]
      fun t : ℝ => Ph A ((t : ℂ) + Complex.I * ϖ) + Ph A' ((t : ℂ) + Complex.I * ϖ)⁻¹ := by
    have hcc : ContinuousAt (fun t : ℝ => ((p.1, t) : Pt)) p.2 := l.continuousAt
    filter_upwards [hcc.preimage_mem_nhds hU] with t ht
    have := cPQ_ph hc hA hA' (p := (p.1, t)) hy ht
    have e : (t : ℂ) + Complex.I * ϖ = zt (p.1, t) := by apply Complex.ext <;> simp [zt, hϖ]
    rw [e]; exact this
  have key := (a3.congr_of_eventuallyEq ev.symm).unique b4
  rw [key]
  rw [mul_add, mul_one, ← tsum_mul_left, sub_eq_add_neg, ← tsum_neg]
  congr 1
  · refine tsum_congr fun k => ?_
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  · rw [show zt p * ((∑' k : ℕ, (A' k : ℂ) * (k * (zt p)⁻¹ ^ (k - 1))) * (-1 / zt p ^ 2)) =
      -(zt p)⁻¹ * ∑' k : ℕ, (A' k : ℂ) * (k * (zt p)⁻¹ ^ (k - 1)) by field_simp, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring

end

end RV

end ExA

end KerrPerfectFluid
