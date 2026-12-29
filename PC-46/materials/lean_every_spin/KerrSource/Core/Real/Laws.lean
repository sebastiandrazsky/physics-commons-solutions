import KerrSource.Core.Real.Coefficients
import KerrSource.Analysis.CutOff

/-! # The laws at a real `μ` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

theorem le2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  first | (simp; done) | exact WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤) | exact ENat.LEInfty.out
/-- Coefficients of the law at `μ`. -/
def lc (μ : ℝ) (E : Mu ℝ[X]) (n : ℕ) : ℝ := ∑' k : ℕ, μ ^ k * (PowerSeries.coeff k E).coeff n
def sh (l : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => l n

theorem law_sum {r ν μ x : ℝ} (hr : 0 < r) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {E : Mu ℝ[X]} (hE : Nl r ν E < ⊤) (hx : |x| ≤ r) :
    Summable (fun q : ℕ × ℕ => μ ^ q.1 * x ^ q.2 * (PowerSeries.coeff q.1 E).coeff q.2) := by
  have hν := h0.trans hμ
  have h1 : Summable fun q : ℕ × ℕ => ν ^ q.1 * r ^ q.2 * |(PowerSeries.coeff q.1 E).coeff q.2| := by
    have := ENNReal.summable_toReal hE.ne
    refine this.congr fun q => ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  refine Summable.of_norm_bounded h1 fun q => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg h0]
  gcongr
theorem lc_WS {r ν μ : ℝ} (hr : 0 < r) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {E : Mu ℝ[X]} (hE : Nl r ν E < ⊤) : ExB.WS1 r (lc μ E) := by
  have h1 := (law_sum hr h0 hμ hE (abs_of_pos hr).le).abs
  have h2 : Summable fun n : ℕ => ∑' k : ℕ, |μ ^ k * r ^ n * (PowerSeries.coeff k E).coeff n| :=
    ((Equiv.prodComm ℕ ℕ).summable_iff.2 h1).prod
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h2
  have h3 : Summable fun k : ℕ => |μ ^ k * r ^ n * (PowerSeries.coeff k E).coeff n| :=
    ((Equiv.prodComm ℕ ℕ).summable_iff.2 h1).prod_factor n
  rw [show |lc μ E n| * r ^ n = ‖∑' k : ℕ, μ ^ k * r ^ n * (PowerSeries.coeff k E).coeff n‖ by
    rw [← abs_of_pos (pow_pos hr n), ← abs_mul, lc, ← tsum_mul_right, abs_of_pos (pow_pos hr n), Real.norm_eq_abs]
    congr 2; ext k; ring]
  exact norm_tsum_le_tsum_norm h3
theorem le_eq {r ν μ x : ℝ} (hr : 0 < r) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {E : Mu ℝ[X]} (hE : Nl r ν E < ⊤) (hx : |x| ≤ r) :
    le_ μ E x = ExB.ev1 (lc μ E) x := by
  have h1 := law_sum hr h0 hμ hE hx
  rw [le_, ExB.ev1]
  calc ∑' k : ℕ, μ ^ k * (PowerSeries.coeff k E).eval x = ∑' k : ℕ, ∑' n : ℕ, μ ^ k * x ^ n * (PowerSeries.coeff k E).coeff n := by
        refine tsum_congr fun k => ?_
        rw [Polynomial.eval_eq_sum_range, tsum_eq_sum (s := Finset.range ((PowerSeries.coeff k E).natDegree + 1)), Finset.mul_sum]
        · exact Finset.sum_congr rfl fun n _ => by ring
        · intro n hn
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn), mul_zero]
    _ = ∑' n : ℕ, ∑' k : ℕ, μ ^ k * x ^ n * (PowerSeries.coeff k E).coeff n := Summable.tsum_comm ((Equiv.prodComm ℕ ℕ).summable_iff.2 h1)
    _ = _ := tsum_congr fun n => by rw [lc, ← tsum_mul_right]; exact tsum_congr fun k => by ring

theorem scl_coeff (c : ℕ → ℝ) (p : ℝ[X]) (n : ℕ) : (scl c p).coeff n = c n * p.coeff n := by
  rw [scl, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, mul_zero]
theorem lc_scl (μ : ℝ) (c : ℕ → ℝ) (E : Mu ℝ[X]) : lc μ (mc (scl c) E) = fun n => c n * lc μ E n := by
  ext n
  rw [lc, lc, ← tsum_mul_left]
  exact tsum_congr fun k => by rw [coeff_mc, scl_coeff]; ring
theorem lc_X (μ : ℝ) (c : ℕ → ℝ) (E : Mu ℝ[X]) : lc μ (mc (fun p => X * scl c p) E) = sh (fun n => c n * lc μ E n) := by
  ext n
  rcases n with _ | n
  · rw [lc, sh]; simp
  · rw [sh, ← congrFun (lc_scl μ c E) n, lc, lc]
    exact tsum_congr fun k => by rw [coeff_mc, coeff_mc, Polynomial.coeff_X_mul]

theorem Nl_scl {r r' ν : ℝ} (h0 : 0 < r') (h : r' < r) (hν : 0 ≤ ν) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ n + 1) {E : Mu ℝ[X]} (hE : Nl r ν E < ⊤) :
    Nl r' ν (mc (scl c) E) < ⊤ := by
  have hd : 0 < r - r' := by linarith
  have hr : 0 < r := h0.trans h
  refine lt_of_le_of_lt (b := ENNReal.ofReal (r / (r - r')) * Nl r ν E) ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
  rw [Nl, Nl, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity), coeff_mc, scl_coeff, abs_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := ExB.Ev_pow h0 h x.2
  have h2 : r' ^ x.2 * |c x.2| ≤ r / (r - r') * r ^ x.2 := by
    calc r' ^ x.2 * |c x.2| ≤ r' ^ x.2 * (x.2 + 1) := by gcongr; exact hc _
      _ ≤ r ^ (x.2 + 1) / (r - r') := by linarith
      _ = _ := by rw [pow_succ]; ring
  calc ν ^ x.1 * r' ^ x.2 * (|c x.2| * |(PowerSeries.coeff x.1 E).coeff x.2|)
      = ν ^ x.1 * (r' ^ x.2 * |c x.2|) * |(PowerSeries.coeff x.1 E).coeff x.2| := by ring
    _ ≤ ν ^ x.1 * (r / (r - r') * r ^ x.2) * |(PowerSeries.coeff x.1 E).coeff x.2| := by gcongr
    _ = _ := by ring
theorem Nl_X {r ν : ℝ} (hr : 0 < r) (hν : 0 ≤ ν) {c : ℕ → ℝ} {E : Mu ℝ[X]} (hE : Nl r ν (mc (scl c) E) < ⊤) :
    Nl r ν (mc (fun p => X * scl c p) E) < ⊤ := by
  refine lt_of_le_of_lt (b := ENNReal.ofReal r * Nl r ν (mc (scl c) E)) ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
  rw [Nl, Nl, ← ENNReal.tsum_mul_left, ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [tsum_eq_zero_add' ENNReal.summable]
  dsimp only
  rw [coeff_mc, Polynomial.coeff_X_mul_zero, abs_zero, mul_zero, ENNReal.ofReal_zero, zero_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.ofReal_mul hr.le, coeff_mc, Polynomial.coeff_X_mul]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem sh_WS {r : ℝ} (hr : 0 ≤ r) {l : ℕ → ℝ} (hl : ExB.WS1 r l) : ExB.WS1 r (sh l) := by
  rw [ExB.WS1, ← summable_nat_add_iff 1]
  exact (hl.mul_right r).congr fun n => by rw [sh]; ring
theorem sh_ev {r x : ℝ} {l : ℕ → ℝ} (hl : ExB.WS1 r l) (hx : |x| ≤ r) : ExB.ev1 (sh l) x = x * ExB.ev1 l x := by
  have h1 : Summable fun n => sh l n * x ^ n := by
    refine Summable.of_norm_bounded (sh_WS ((abs_nonneg x).trans hx) hl) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    gcongr
  rw [ExB.ev1, h1.tsum_eq_zero_add, ExB.ev1, ← tsum_mul_left]
  simp only [sh, zero_mul, zero_add]
  exact tsum_congr fun n => by ring
theorem Cut_D_sh (l : ℕ → ℝ) (n : ℕ) : ExB.Cut_D (sh l) n = (n + 1) * l n := rfl

theorem int_ev {r x : ℝ} {l : ℕ → ℝ} (hl : ExB.WS1 r l) (hx : |x| < r) (h0 : l 0 = 0) :
    ∫ s in (0:ℝ)..x, ExB.ev1 (ExB.Cut_D l) s = ExB.ev1 l x := by
  have hsub : ∀ s ∈ uIcc 0 x, |s| < r := fun s hs => (by
    have := abs_sub_left_of_mem_uIcc hs
    simpa using this : |s| ≤ |x|).trans_lt hx
  have hz : ExB.ev1 l 0 = 0 := by
    rw [ExB.ev1, tsum_eq_single 0 (by intro n hn; simp [hn])]; simp [h0]
  obtain ⟨r', h1, h2⟩ := exists_between hx
  have hD := (ExB.Cut_D_le ((abs_nonneg x).trans_lt h1) h2 hl).1
  have hsub' : ∀ s ∈ uIcc 0 x, |s| < r' := fun s hs => (by
    have := abs_sub_left_of_mem_uIcc hs
    simpa using this : |s| ≤ |x|).trans_lt h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => ExB.Cut_deriv hl (hsub s hs)), hz, sub_zero]
  exact ((ExB.Cut_contDiffOn hD).continuousOn.mono hsub').intervalIntegrable

/-- Everything about the laws that is needed in the interior. -/
theorem law_pack {r ν μ : ℝ} (hr : 0 < r) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {E1 E2 : Mu ℝ[X]} (h1 : Nl r ν E1 < ⊤) (h2 : Nl r ν E2 < ⊤)
    {Ls : ℝ → ℝ} (hL : ∀ x, |x| ≤ r → Ls x = x * le_ μ E1 x) {x : ℝ} (hx : |x| < r) :
    ContDiffAt ℝ 2 (le_ μ E1) x ∧ ContDiffAt ℝ 2 (le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) E2)) x ∧
    deriv Ls x = le_ μ (mc (scl fun n => n + 1) E1) x ∧
    deriv (le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) E2)) x = le_ μ E2 x ∧
    x * le_ μ (mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p) E2) x =
      ∫ s in (0:ℝ)..x, le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) E2) s ∧
    x ^ 2 * le_ μ (mc (scl fun n => 1 / (n + 2)) E1) x = ∫ s in (0:ℝ)..x, Ls s := by
  have hν := h0.trans hμ
  obtain ⟨r', hr1, hr2⟩ := exists_between hx
  have hr0 : 0 < r' := (abs_nonneg x).trans_lt hr1
  have b1 : ∀ n : ℕ, |((n:ℝ) + 1)| ≤ n + 1 := fun n => (abs_of_nonneg (by positivity)).le
  have b2 : ∀ n : ℕ, |1 / ((n:ℝ) + 1)| ≤ n + 1 := fun n => by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have b3 : ∀ n : ℕ, |1 / (((n:ℝ) + 1) * (n + 2))| ≤ n + 1 := fun n => by
    have := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg this this, mul_nonneg this (mul_nonneg this this)]
  have b4 : ∀ n : ℕ, |1 / ((n:ℝ) + 2)| ≤ n + 1 := fun n => by
    have := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith
  have c1 := Nl_scl hr0 hr2 hν b1 h1
  have c2 := Nl_X hr0 hν (Nl_scl hr0 hr2 hν b2 h2)
  have c3 := Nl_X hr0 hν (Nl_scl hr0 hr2 hν b3 h2)
  have c4 := Nl_scl hr0 hr2 hν b4 h1
  have w1 := lc_WS hr h0 hμ h1
  have w1' := (ExB.Cut_D_le hr0 hr2 (sh_WS hr.le w1)).1
  have w2 := lc_WS hr0 h0 hμ c2
  have w3 := lc_WS hr0 h0 hμ c3
  have w4 := lc_WS hr0 h0 hμ c4
  have op : IsOpen {s : ℝ | |s| < r'} := isOpen_lt (by fun_prop) continuous_const
  have nb : ∀ {f g : ℝ → ℝ}, (∀ s, |s| < r' → f s = g s) → f =ᶠ[𝓝 x] g := fun h => eventually_of_mem (op.mem_nhds hr1) h
  have hsub : ∀ s ∈ uIcc 0 x, |s| < r' := fun s hs => (by
    have := abs_sub_left_of_mem_uIcc hs
    simpa using this : |s| ≤ |x|).trans_lt hr1
  have eL : ∀ s, |s| < r' → Ls s = ExB.ev1 (sh (lc μ E1)) s := fun s hs => by
    rw [hL s (hs.trans hr2).le, le_eq hr h0 hμ h1 (hs.trans hr2).le, sh_ev w1 (hs.trans hr2).le]
  have eQ : ∀ s, |s| < r' → le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) E2) s =
      ExB.ev1 (sh fun n => 1 / ((n:ℝ) + 1) * lc μ E2 n) s := fun s hs => by
    rw [le_eq hr0 h0 hμ c2 hs.le, lc_X]
  have wL := sh_WS hr.le w1
  rw [lc_X] at w2 w3
  rw [lc_scl] at w4
  have sm : ∀ {l : ℕ → ℝ}, ExB.WS1 r' l → ContDiffAt ℝ 2 (ExB.ev1 l) x := fun hl =>
    ((ExB.Cut_contDiffOn hl).contDiffAt (op.mem_nhds hr1)).of_le le2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq (f := ExB.ev1 (lc μ E1)) ?_ (nb fun s hs => le_eq hr h0 hμ h1 (hs.trans hr2).le)
    exact ((ExB.Cut_contDiffOn w1).contDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hx)).of_le le2
  · exact (sm w2).congr_of_eventuallyEq (nb eQ)
  · rw [(nb eL).deriv_eq, (ExB.Cut_deriv wL hx).deriv, le_eq hr0 h0 hμ c1 hr1.le, lc_scl]
    rfl
  · rw [(nb eQ).deriv_eq, (ExB.Cut_deriv w2 hr1).deriv, le_eq hr h0 hμ h2 hx.le]
    congr 1
    ext n
    rw [Cut_D_sh]
    field_simp
  · rw [le_eq hr0 h0 hμ c3 hr1.le, lc_X, ← sh_ev w3 hr1.le, ← int_ev (sh_WS hr0.le w3) hr1 rfl]
    refine intervalIntegral.integral_congr fun s hs => ?_
    show _ = le_ μ _ s
    rw [eQ s (hsub s hs)]
    congr 1
    ext n
    rw [Cut_D_sh]
    rcases n with _ | n
    · simp [sh]
    · simp only [sh]; push_cast; field_simp; ring
  · rw [le_eq hr0 h0 hμ c4 hr1.le, lc_scl, sq, mul_assoc, ← sh_ev w4 hr1.le, ← sh_ev (sh_WS hr0.le w4) hr1.le,
      ← int_ev (sh_WS hr0.le (sh_WS hr0.le w4)) hr1 rfl]
    refine intervalIntegral.integral_congr fun s hs => ?_
    show _ = Ls s
    rw [eL s (hsub s hs)]
    congr 1
    ext n
    rw [Cut_D_sh]
    rcases n with _ | n
    · simp [sh]
    · simp only [sh]; push_cast; field_simp; ring

/-- A bound that does not depend on `μ`. -/
theorem le_bd {r ν μ x : ℝ} (hr : 0 < r) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {E : Mu ℝ[X]} (hE : Nl r ν E < ⊤) (hx : |x| ≤ r) :
    |le_ μ E x| ≤ (Nl r ν E).toReal := by
  have hν := h0.trans hμ
  have h1 : Summable fun q : ℕ × ℕ => ν ^ q.1 * r ^ q.2 * |(PowerSeries.coeff q.1 E).coeff q.2| :=
    (ENNReal.summable_toReal hE.ne).congr fun q => by rw [ENNReal.toReal_ofReal (by positivity)]
  have h2 : le_ μ E x = ∑' q : ℕ × ℕ, μ ^ q.1 * x ^ q.2 * (PowerSeries.coeff q.1 E).coeff q.2 := by
    rw [(law_sum hr h0 hμ hE hx).tsum_prod, le_]
    refine tsum_congr fun k => ?_
    rw [Polynomial.eval_eq_sum_range, tsum_eq_sum (s := Finset.range ((PowerSeries.coeff k E).natDegree + 1)), Finset.mul_sum]
    · exact Finset.sum_congr rfl fun n _ => by ring
    · intro n hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn), mul_zero]
  rw [h2, Nl, ← ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) h1, ENNReal.toReal_ofReal (tsum_nonneg fun q => by positivity)]
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded h1.hasSum fun q => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg h0]
  gcongr

end

end RV

end ExA

end KerrPerfectFluid
