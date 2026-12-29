import KerrSource.Core.Equation.Errors
import KerrSource.Analysis.Profile
import KerrSource.Analysis.Composition
import KerrSource.Core.Algebra.Homs

/-! # Composition with the laws on an adapted path: the fold, and powers of `s` without loss -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

section

open Filter Topology
open scoped ContDiff

theorem Laws1.m_cont0 (fx : Fx) : Continuous fun x : I01 => fx.m x := by
  have hG := (Analytic.Profile_G_contDiff fx.t).continuous
  unfold Fx.m Analytic.M
  exact ((continuous_subtype_val.pow 2).mul (hG.comp continuous_subtype_val)).div_const _

end

namespace Par

variable (p : Par fx) (u : Pth p.toRd)

/-- `x - ρ_*` and `m(x)` as functions on `[0,1]`. `m` is continuous. -/
def tf (fx : Fx) : CI := xf - algebraMap ℝ CI fx.ρs
theorem m_cont (fx : Fx) : Continuous fun x : I01 => fx.m x := Laws1.m_cont0 fx
def mf (fx : Fx) : CI := ⟨fun x : I01 => fx.m x, m_cont fx⟩
/-- `m̂ = -ŝ/(Λ ς²)`. -/
def mh (w : St) : p.PA 3 le_rfl := (-1 / fx.Λ) • (Tr.cst p.N (LA.sgl (-2) 1) * p.ph u 3 le_rfl w.s)
/-- Only terms with at least one `κ`; no `κ` at all. -/
def JJ (f : p.PA 3 le_rfl) : Prop := ∀ q : Ix, q.1 = 0 → q.2.1 = 0 → f.co q = 0
/-- The number that must be small: it contains the second jets of `χ - χ₀`. -/
def eta (w : St) : ℝ≥0∞ := ENNReal.ofReal p.Ro⁻¹ + ENNReal.ofReal p.ϖ + p.pN u + ENNReal.ofReal (p.ϖ⁻¹ ^ 2) * p.szc u (w.dch fx)

/-- The leading part of `E(s)`: `Σ_n E_n (1 + ϖκ₂)^{2n} ς^{2n} m^n`, `E_n = (-Λ)^n e_n`. -/
def mainL (E : Mu ℝ[X]) : Cf := fun q j =>
  if q.1 = 0 ∧ q.2.1 < 3 ∧ q.2.2 < p.N ∧ 0 ≤ j ∧ Even j then
    ((j.toNat.choose q.2.1 : ℝ) * p.ϖ ^ q.2.1 * p.ν ^ q.2.2 * (-fx.Λ) ^ (j.toNat / 2) * (PowerSeries.coeff q.2.2 E).coeff (j.toNat / 2)) •
      mf fx ^ (j.toNat / 2) else 0

end Par

section

open Filter Topology
open scoped ContDiff

theorem Laws1.m_bound0 (fx : Fx) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ fx.m x ∧ fx.m x ≤ 1 - 4 * c * (x - fx.ρs) ^ 2 := by
  obtain ⟨hG, hG1, -, hGp, -, ρ', hρ', hcr, -, hdd⟩ := Analytic.profile_facts' fx.ht
  have e : fx.ρs = ρ' := (hcr fx.ρs fx.hs).1 fx.hcrit
  rw [← e] at hdd
  set r := fx.ρs with hr
  have hr0 := fx.hs.1
  have hr1 := fx.hs.2
  set M := Analytic.M fx.t with hM
  have hMc : ContDiff ℝ ∞ M := (contDiff_id.pow 2).mul hG
  have hMd : Differentiable ℝ M := hMc.differentiable (by simp)
  have hMd2 : Differentiable ℝ (deriv M) := ((contDiff_infty_iff_deriv.1 hMc).2).differentiable (by simp)
  have Gn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ Analytic.G fx.t x := fun x hx => by
    rcases eq_or_lt_of_le hx.2 with h | h
    · rw [h, hG1]
    · exact (hGp x ⟨hx.1, h⟩).le
  have Mn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ M x := fun x hx => mul_nonneg (sq_nonneg _) (Gn x hx)
  have Ms : 0 < M r := mul_pos (pow_pos hr0 2) (hGp r ⟨hr0.le, hr1⟩)
  have Mlt : ∀ x ∈ Icc (0:ℝ) 1, x ≠ r → M x < M r := fun x hx hne => by
    refine lt_of_le_of_ne (fx.hmax x hx) fun h => hne ?_
    have hx0 : x ≠ 0 := by rintro rfl; rw [show M 0 = 0 by simp [hM, Analytic.M]] at h; linarith
    have hx1 : x ≠ 1 := by rintro rfl; rw [show M 1 = 0 by simp [hM, Analytic.M, hG1]] at h; linarith
    have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
    have hm : IsLocalMax M x := by
      filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
      rw [h]; exact fx.hmax y ⟨hy.1.le, hy.2.le⟩
    exact ((hcr x hx').1 hm.deriv_eq_zero).trans e.symm
  have hne : ∀ᶠ x in 𝓝[≠] r, x ≠ r := eventually_mem_nhdsWithin
  have lim : Tendsto (fun x => (M r - M x) / (x - r) ^ 2) (𝓝[≠] r) (𝓝 (-(deriv (deriv M) r) / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => -(deriv M x)) (g' := fun x => 2 * (x - r)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x => by simpa using (hMd x).hasDerivAt.const_sub (M r)
    · refine Eventually.of_forall fun x => ?_
      have := ((hasDerivAt_id x).sub_const r).fun_pow 2
      simpa using this
    · filter_upwards [hne] with x hx
      exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hx)
    · have : Tendsto (fun x => M r - M x) (𝓝 r) (𝓝 (M r - M r)) := (continuous_const.sub hMd.continuous).tendsto r
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · have : Tendsto (fun x : ℝ => (x - r) ^ 2) (𝓝 r) (𝓝 ((r - r) ^ 2)) := (Continuous.tendsto (by fun_prop) r)
      rw [sub_self, zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · have h1 := hasDerivAt_iff_tendsto_slope.1 (hMd2 r).hasDerivAt
      have h2 := (h1.neg).div_const 2
      refine h2.congr' ?_
      filter_upwards [hne] with x hx
      have h0 : deriv M r = 0 := fx.hcrit
      have h3 : x - r ≠ 0 := sub_ne_zero.2 hx
      rw [slope_def_field, h0]; field_simp; ring
  set L := -(deriv (deriv M) r) / 2 with hL
  have Lp : 0 < L := by rw [hL]; linarith
  let q := Function.update (fun x => (M r - M x) / (x - r) ^ 2) r L
  have qc : Continuous q := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x = r
    · subst hx; exact continuousAt_update_same.2 lim
    · refine (continuousAt_update_of_ne hx).2 ?_
      exact (continuousAt_const.sub hMd.continuous.continuousAt).div (by fun_prop) (pow_ne_zero 2 (sub_ne_zero.2 hx))
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ)) qc.continuousOn
  have q0 : 0 < q x0 := by
    by_cases h : x0 = r
    · rw [h]; simpa [q] using Lp
    · simp only [q, Function.update_of_ne h]
      exact div_pos (sub_pos.2 (Mlt x0 hx0 h)) (by have := sub_ne_zero.2 h; positivity)
  refine ⟨min (1 / 8) (q x0 / (4 * M r)), lt_min (by norm_num) (by positivity), min_le_left _ _, fun x hx => ⟨div_nonneg (Mn x hx) Ms.le, ?_⟩⟩
  have key : q x0 * (x - r) ^ 2 ≤ M r - M x := by
    by_cases h : x = r
    · rw [h]; simp
    · have h1 : q x0 ≤ q x := hmin hx
      simp only [q, Function.update_of_ne h] at h1
      have h2 : 0 < (x - r) ^ 2 := by have := sub_ne_zero.2 h; positivity
      calc _ ≤ (M r - M x) / (x - r) ^ 2 * (x - r) ^ 2 := mul_le_mul_of_nonneg_right h1 h2.le
        _ = _ := div_mul_cancel₀ _ h2.ne'
  show M x / M r ≤ _
  rw [div_le_iff₀ Ms]
  have h3 : min (1 / 8) (q x0 / (4 * M r)) * (4 * M r) ≤ q x0 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (x - r))]

end

/-- `m ≤ 1 - 4c t²`. -/
theorem m_bound (fx : Fx) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ fx.m x ∧ fx.m x ≤ 1 - 4 * c * (x - fx.ρs) ^ 2 := Laws1.m_bound0 fx

/-- `∂/∂κ₁` on the family (one degree in `κ` is lost). -/
def Par.S1 (p : Par fx) (f : p.PA 3 le_rfl) : p.PA 3 le_rfl :=
  ⟨fun q => if live p.N q then ((q.1:ℝ) + 1) • f.co (q.1 + 1, q.2.1, q.2.2) else 0, fun q h => ite_eq_right h⟩

namespace Laws1

/-- `exp` bounds for the binomial terms. -/
theorem binom_pt {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 8) {t m : ℝ} (ht : t ^ 2 ≤ 1) (h0 : 0 ≤ m) (hm : m ≤ 1 - 4 * c * t ^ 2) (r i : ℕ)
    (hi : i ≤ r) : (r.choose i : ℝ) * (t ^ 2) ^ i * m ^ (r - i) ≤ (1 / c) ^ i * Real.exp (-(2 * c * r * t ^ 2)) := by
  set q : ℝ := 2 * c * t ^ 2 with hq
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 1 / 4 := by rw [hq]; nlinarith
  have h1 : (r.choose i : ℝ) * q ^ i * (1 - q) ^ (r - i) ≤ 1 := by
    have h := add_pow q (1 - q) r
    rw [add_sub_cancel, one_pow] at h
    have h2 : ∀ k ∈ Finset.range (r + 1), 0 ≤ q ^ k * (1 - q) ^ (r - k) * (r.choose k : ℝ) := fun k _ =>
      mul_nonneg (mul_nonneg (pow_nonneg q0 _) (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)
    have h3 := Finset.single_le_sum h2 (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [← h] at h3
    linarith
  have h2 : m ^ (r - i) ≤ (1 - q) ^ (r - i) * (1 - q) ^ (r - i) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ h0 (by rw [hq] at *; nlinarith) _
  have h3 : (1 - q) ^ (r - i) ≤ 2 ^ i * Real.exp (-(2 * c * r * t ^ 2)) := by
    have e1 : (1 - q) ^ r ≤ Real.exp (-(2 * c * r * t ^ 2)) := by
      have h4 : 1 - q ≤ Real.exp (-q) := Real.one_sub_le_exp_neg q
      refine (pow_le_pow_left₀ (by linarith) h4 r).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; rw [hq]; ring
    calc (1 - q) ^ (r - i) ≤ (2 * (1 - q)) ^ i * (1 - q) ^ (r - i) :=
          le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ (by linarith))
      _ = 2 ^ i * (1 - q) ^ r := by
          rw [mul_pow, mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by positivity)
  have e2 : (t ^ 2) ^ i * 2 ^ i = (1 / c) ^ i * q ^ i := by
    rw [← mul_pow, ← mul_pow]; congr 1; rw [hq]; field_simp
  have p0 : 0 ≤ (1 - q) ^ (r - i) := pow_nonneg (by linarith) _
  calc (r.choose i : ℝ) * (t ^ 2) ^ i * m ^ (r - i)
      ≤ (r.choose i : ℝ) * (t ^ 2) ^ i * ((1 - q) ^ (r - i) * (2 ^ i * Real.exp (-(2 * c * r * t ^ 2)))) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 p0)) (by positivity)
    _ = (r.choose i : ℝ) * q ^ i * (1 - q) ^ (r - i) * ((1 / c) ^ i * Real.exp (-(2 * c * r * t ^ 2))) := by
        rw [show (r.choose i : ℝ) * (t ^ 2) ^ i * ((1 - q) ^ (r - i) * (2 ^ i * Real.exp (-(2 * c * r * t ^ 2)))) =
          (r.choose i : ℝ) * ((t ^ 2) ^ i * 2 ^ i) * (1 - q) ^ (r - i) * Real.exp (-(2 * c * r * t ^ 2)) by ring, e2]; ring
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _

/-- The function `C(r,i) t^{2i+s} m^{r-i}`. -/
def bf (fx : Fx) (r i s : ℕ) : CI := (r.choose i : CI) * (Par.tf fx ^ (2 * i + s) * Par.mf fx ^ (r - i))

theorem bf_apply (fx : Fx) (r i s : ℕ) (x : I01) :
    bf fx r i s x = (r.choose i : ℝ) * (((x:ℝ) - fx.ρs) ^ (2 * i + s) * fx.m x ^ (r - i)) := by
  simp only [bf, ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.natCast_apply]
  rfl

/-- `|t|^s e^{-c r t²} ≤ K (n+1)^{-s/2}`. -/
theorem t_exp {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t ^ 2 ≤ 1) (n r s : ℕ) (h2 : n ≤ r + 2) (hs : s ≤ 2) :
    |t| ^ s * Real.exp (-(c * r * t ^ 2)) ≤ (3 + 1 / c) * (1 / Real.sqrt (n + 1)) ^ s := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hsq : Real.sqrt ((n:ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt hn.le
  have hsp : 0 < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.2 hn
  have hE0 : 0 < Real.exp (-(c * r * t ^ 2)) := Real.exp_pos _
  have hE1 : Real.exp (-(c * r * t ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by have := sq_nonneg t; nlinarith [mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) r)) (sq_nonneg t)])
  set E := Real.exp (-(c * r * t ^ 2)) with hE
  have hc1 : 0 < 1 / c := by positivity
  have key : t ^ 2 * E * (n + 1) ≤ 3 + 1 / c := by
    have h1 : c * r * t ^ 2 * E ≤ 1 := by
      have h1 := Real.add_one_le_exp (c * r * t ^ 2)
      rw [hE, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith
    have h3 : (r:ℝ) * t ^ 2 * E ≤ 1 / c := by
      rw [le_div_iff₀ hc]; linarith
    have h4 : (n:ℝ) + 1 ≤ r + 3 := by have : (n:ℝ) ≤ r + 2 := by exact_mod_cast h2
                                      linarith
    have h5 : t ^ 2 * E ≤ 1 := mul_le_one₀ ht hE0.le hE1
    have h6 : 0 ≤ t ^ 2 * E := by positivity
    calc t ^ 2 * E * (n + 1) ≤ t ^ 2 * E * (r + 3) := mul_le_mul_of_nonneg_left h4 h6
      _ = r * t ^ 2 * E + 3 * (t ^ 2 * E) := by ring
      _ ≤ _ := by linarith
  have key2 : t ^ 2 * E ≤ (3 + 1 / c) * (1 / Real.sqrt (n + 1)) ^ 2 := by
    rw [div_pow, one_pow, hsq, mul_one_div, le_div_iff₀ hn]; exact key
  interval_cases s
  · simp only [pow_zero, one_mul, mul_one]; linarith
  · simp only [pow_one]
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (|t| * E) ^ 2 = t ^ 2 * E * E := by rw [mul_pow, sq_abs]; ring
      _ ≤ t ^ 2 * E * 1 := mul_le_mul_of_nonneg_left hE1 (by positivity)
      _ ≤ (3 + 1 / c) * (1 / Real.sqrt (n + 1)) ^ 2 := by rw [mul_one]; exact key2
      _ ≤ (3 + 1 / c) ^ 2 * (1 / Real.sqrt (n + 1)) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  · rw [sq_abs]; exact key2

theorem bf_bound (fx : Fx) : ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n r i s : ℕ, i ≤ r → r ≤ n → n ≤ r + 2 → s ≤ 2 →
    ‖bf fx r i s‖ ≤ (1 / c) ^ i * (K * (1 / Real.sqrt (n + 1)) ^ s) ∧
    intA (bf fx r i s) ≤ (1 / c) ^ i * (K * (1 / Real.sqrt (n + 1)) ^ s) * (1 / Real.sqrt (n + 1)) := by
  obtain ⟨c, hc, hc', hm⟩ := m_bound fx
  obtain ⟨Cg, hCg, hg⟩ := ExB.gauss_int hc
  refine ⟨(3 + 1 / c) * (1 + 3 * Cg), c, by positivity, hc, fun n r i s hi hr h2 hs => ?_⟩
  set K0 := 3 + 1 / c with hK0
  have K0p : 0 < K0 := by positivity
  set σ := 1 / Real.sqrt ((n:ℝ) + 1) with hσ
  have hσ0 : 0 < σ := by positivity
  have pt : ∀ x : I01, |bf fx r i s x| ≤ (1 / c) ^ i * (K0 * σ ^ s) * Real.exp (-(c * r * ((x:ℝ) - fx.ρs) ^ 2)) := fun x => by
    have hx := x.2
    have hρ := fx.hs
    have ht : ((x:ℝ) - fx.ρs) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2, hρ.1, hρ.2]
    obtain ⟨m0, m1⟩ := hm x hx
    have b := binom_pt hc hc' ht m0 m1 r i hi
    have e := t_exp hc ht n r s h2 hs
    rw [bf_apply, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg m0 _), Nat.abs_cast, abs_pow, pow_add, pow_mul, sq_abs]
    set t := (x:ℝ) - fx.ρs
    have e3 : Real.exp (-(2 * c * r * t ^ 2)) = Real.exp (-(c * r * t ^ 2)) * Real.exp (-(c * r * t ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc _ = |t| ^ s * ((r.choose i : ℝ) * (t ^ 2) ^ i * fx.m x ^ (r - i)) := by ring
      _ ≤ |t| ^ s * ((1 / c) ^ i * Real.exp (-(2 * c * r * t ^ 2))) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = (1 / c) ^ i * (|t| ^ s * Real.exp (-(c * r * t ^ 2))) * Real.exp (-(c * r * t ^ 2)) := by rw [e3]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by positivity)) (Real.exp_pos _).le
  have hexp1 : ∀ x : ℝ, Real.exp (-(c * r * (x - fx.ρs) ^ 2)) ≤ 1 := fun x => Real.exp_le_one_iff.2 (by
    have := mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) r)) (sq_nonneg (x - fx.ρs)); linarith)
  have hB0 : 0 ≤ (1 / c) ^ i * (K0 * σ ^ s) := by positivity
  have hB1 : (1 / c) ^ i * (K0 * σ ^ s) ≤ (1 / c) ^ i * (K0 * (1 + 3 * Cg) * σ ^ s) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right K0p.le (by linarith)) (by positivity)
  constructor
  · refine ((ContinuousMap.norm_le _ hB0).2 fun x => ?_).trans hB1
    rw [Real.norm_eq_abs]
    exact (pt x).trans (mul_le_of_le_one_right hB0 (hexp1 x))
  · have h3 : 1 / Real.sqrt ((r:ℝ) + 1) ≤ 3 * σ := by
      have hr1 : (0:ℝ) < (r:ℝ) + 1 := by positivity
      have hs1 : 0 < Real.sqrt ((r:ℝ) + 1) := Real.sqrt_pos.2 hr1
      have hs2 : 0 < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      rw [hσ, mul_one_div, div_le_div_iff₀ hs1 hs2, one_mul]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hr1.le]
      have : (n:ℝ) ≤ r + 2 := by exact_mod_cast h2
      nlinarith
    calc intA (bf fx r i s) ≤ ∫ x in (0:ℝ)..1, (1 / c) ^ i * (K0 * σ ^ s) * Real.exp (-(c * r * (x - fx.ρs) ^ 2)) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x hx => ?_
          · exact ((bf fx r i s).continuous.comp continuous_projIcc).abs.intervalIntegrable _ _
          · exact Continuous.intervalIntegrable (by fun_prop) _ _
          · have := pt (projIcc 0 1 zero_le_one x)
            rwa [show ((projIcc 0 1 zero_le_one x : I01) : ℝ) = x by rw [projIcc_of_mem _ hx]] at this
      _ = (1 / c) ^ i * (K0 * σ ^ s) * ∫ x in (0:ℝ)..1, Real.exp (-(c * r * (x - fx.ρs) ^ 2)) := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ (1 / c) ^ i * (K0 * σ ^ s) * (Cg * (3 * σ)) := by
          refine mul_le_mul_of_nonneg_left ((hg r fx.ρs).trans ?_) hB0
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h3 hCg.le
      _ = (1 / c) ^ i * (K0 * (3 * Cg) * σ ^ s) * σ := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) K0p.le) (by positivity)) (by positivity)) hσ0.le

section alg

variable (p : Par fx)

abbrev P3 := p.PA 3 le_rfl
theorem raw_sgl (q0 : Ix) (i : ℤ) (c : CI) (q : Ix) (j : ℤ) :
    p.raw (Tr.sgl q0 (LA.sgl i c) : P3 p) q j = if q = q0 ∧ live p.N q ∧ j = i then c else 0 := by
  by_cases h1 : q = q0 ∧ live p.N q
  · obtain ⟨rfl, hl⟩ := h1
    by_cases h2 : j = i <;> simp [Par.raw, Tr.sgl, LA.sgl, hl, h2]
  · rw [ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩]
    simp [Par.raw, Tr.sgl, h1]
theorem tsum_one {q0 : Ix} {i : ℤ} {b : ℝ≥0∞} (F : Ix → ℤ → ℝ≥0∞) (h : F q0 i ≤ b) (h0 : ∀ q j, ¬ (q = q0 ∧ j = i) → F q j = 0) :
    ∑' (q : Ix) (j : ℤ), F q j ≤ b := by
  rw [tsum_eq_single q0 fun q hq => by simp [h0 q _ fun h => hq h.1], tsum_eq_single i fun j hj => h0 q0 j fun h => hj h.2]
  exact h
theorem sN_sgl (a : ℕ) (q0 : Ix) (i : ℤ) (c : CI) :
    p.sN a (p.raw (Tr.sgl q0 (LA.sgl i c) : P3 p)) ≤ ENNReal.ofReal (om p.Ro p.ri i * pw a i * ‖c‖) := by
  refine tsum_one (q0 := q0) (i := i) _ ?_ fun q j h => ?_
  · rw [raw_sgl]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (p.w_nonneg a i))
    split_ifs <;> simp
  · rw [raw_sgl, ite_eq_right fun h' => h ⟨h'.1, h'.2.2⟩]; simp
theorem intA_zero : intA 0 = 0 := by simp [intA]
theorem iN_sgl (a : ℕ) (q0 : Ix) (i : ℤ) (c : CI) :
    p.iN a (p.raw (Tr.sgl q0 (LA.sgl i c) : P3 p)) ≤ ENNReal.ofReal (om p.Ro p.ri i * pw a i * intA c) := by
  refine tsum_one (q0 := q0) (i := i) _ ?_ fun q j h => ?_
  · rw [raw_sgl]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (p.w_nonneg a i))
    split_ifs
    · exact le_rfl
    · rw [intA_zero]; exact (intA_laws.1 c).1
  · rw [raw_sgl, ite_eq_right fun h' => h ⟨h'.1, h'.2.2⟩, intA_zero]; simp
theorem algMap_sgl {W : Wgt ℤ CI} (c : ℝ) : (algebraMap ℝ (LA W) c) = LA.sgl 0 (algebraMap ℝ CI c) := by
  rw [Algebra.algebraMap_eq_smul_one]
  refine LA.ext' fun j => ?_
  rw [LA.co_smul]
  show c • (LA.sgl (W := W) 0 (1 : CI)).co j = _
  by_cases h : j = 0
  · simp [LA.sgl, h, Algebra.algebraMap_eq_smul_one]
  · simp [LA.sgl, h]
theorem sgl_add0 {W : Wgt ℤ CI} (f g : CI) : (LA.sgl 0 (f + g) : LA W) = LA.sgl 0 f + LA.sgl 0 g :=
  LA.ext' fun j => by by_cases h : j = 0 <;> simp [LA.sgl, h]
/-- `fn` is a homomorphism. -/
def fnH : CI →+* P3 p where
  toFun := p.fn 3 le_rfl
  map_one' := rfl
  map_mul' f g := by
    show Tr.sgl _ _ = Tr.sgl _ _ * Tr.sgl _ _
    rw [Tr.sgl_mul, LA.sgl_mul]; rfl
  map_zero' := by
    refine Tr.ext' fun q _ => LA.ext' fun j => ?_
    have := raw_sgl p (0, 0, 0) 0 0 q j
    simp only [ite_self] at this
    exact this
  map_add' f g := by
    refine Tr.ext' fun q hq => ?_
    show (Tr.sgl _ _ : P3 p).co q = (Tr.sgl _ _ : P3 p).co q + (Tr.sgl _ _ : P3 p).co q
    rw [sgl_add0]
    by_cases h : q = (0, 0, 0) ∧ live p.N q
    · simp only [Tr.sgl, ite_eq_left h]
    · simp only [Tr.sgl, ite_eq_right h, add_zero]
theorem fnH_eq (f : CI) : fnH p f = p.fn 3 le_rfl f := rfl
theorem om0 : om p.Ro p.ri 0 = 1 := (om_laws p.ri_pos p.ri_le).2.2
theorem pw0 (a : ℕ) : pw a 0 = 1 := (pw_laws a).2.2.2
theorem U_fn (a : ℕ) (ha : a ≤ 3) (f : CI) (G : P3 p) : p.sN a (p.raw (p.fn 3 le_rfl f * G)) ≤ ENNReal.ofReal ‖f‖ * p.sN a (p.raw G) := by
  refine (sN_mul p a ha _ _).1.trans (mul_le_mul_left ((sN_sgl p a _ _ _).trans ?_) _)
  rw [om0, pw0, one_mul, one_mul]
theorem I_fn (a : ℕ) (ha : a ≤ 3) (f : CI) (G : P3 p) : p.iN a (p.raw (p.fn 3 le_rfl f * G)) ≤ ENNReal.ofReal (intA f) * p.sN a (p.raw G) := by
  rw [mul_comm, mul_comm (ENNReal.ofReal _)]
  refine (sN_mul p a ha _ _).2.1.trans (mul_le_mul_right ((iN_sgl p a _ _ _).trans ?_) _)
  rw [om0, pw0, one_mul, one_mul]
theorem U_k2 (a : ℕ) : p.sN a (p.raw (Tr.k2 p.N p.ϖ : P3 p)) ≤ ENNReal.ofReal p.ϖ := by
  unfold Tr.k2
  rw [algMap_sgl]
  refine (sN_sgl p a _ _ _).trans ?_
  rw [om0, pw0, one_mul, one_mul, norm_algebraMap', Real.norm_of_nonneg p.ϖpos.le]
theorem sN_zero (a : ℕ) : p.sN a 0 = 0 := by simp [Par.sN]
theorem iN_zero (a : ℕ) : p.iN a 0 = 0 := by
  simp [Par.iN, intA_zero]
theorem sN_sum {ι : Type} (a : ℕ) (s : Finset ι) (f : ι → P3 p) : p.sN a (p.raw (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, p.sN a (p.raw (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (sN_zero p a).le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (p.sN_add a _ _).trans (add_le_add le_rfl ih)
theorem iN_sum {ι : Type} (a : ℕ) (s : Finset ι) (f : ι → P3 p) : p.iN a (p.raw (∑ i ∈ s, f i)) ≤ ∑ i ∈ s, p.iN a (p.raw (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (iN_zero p a).le
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (p.iN_add a _ _).trans (add_le_add le_rfl ih)
theorem co_sum {N : ℕ} {E ι : Type} [NormedCommRing E] (s : Finset ι) (f : ι → Tr N E) (q : Ix) : (∑ i ∈ s, f i).co q = ∑ i ∈ s, (f i).co q := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Tr.co_add, ih]
theorem ser_eq {N : ℕ} {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] (c : ℕ → D) : Tr.ser N c = ∑ k ∈ Finset.range N, Tr.sgl (0, 0, k) (c k) := by
  refine Tr.ext' fun q hq => ?_
  rw [co_sum]
  obtain ⟨a, b, k⟩ := q
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single k]
    · simp [Tr.ser, Tr.sgl, hq, hq.2]
    · intro i _ hi; simp [Tr.sgl, Ne.symm hi]
    · intro h; exact absurd (Finset.mem_range.2 hq.2) h
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · simp only [Tr.ser]; rw [ite_eq_right fun h' => h ⟨h'.1, h'.2.1⟩]
    · simp only [Tr.sgl]; rw [ite_eq_right]; rintro ⟨h', _⟩; simp only [Prod.mk.injEq] at h'; exact h ⟨h'.1, h'.2.1⟩
theorem U_P0 (a : ℕ) (ha : a ≤ 3) (n : ℕ) (e : ℕ → ℝ) :
    p.sN a (p.raw (Tr.cst p.N (LA.sgl (2 * (n:ℤ)) 1) * Tr.ser p.N (fun k => algebraMap ℝ _ (e k)) : P3 p)) ≤
      ENNReal.ofReal (p.Ro ^ (2 * n) * pw a (2 * (n:ℤ)) * ∑ k ∈ Finset.range p.N, |e k|) := by
  refine (sN_mul p a ha _ _).1.trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg p.Ro_pos.le _) (Par.pw_pos a _).le)]
  refine mul_le_mul' ((sN_sgl p a _ _ _).trans (le_of_eq ?_)) ?_
  · have : om p.Ro p.ri (2 * (n:ℤ)) = p.Ro ^ (2 * n) := by
      rw [om, ite_eq_left (by positivity)]; exact_mod_cast zpow_natCast p.Ro (2 * n)
    rw [this, norm_one, mul_one]
  · rw [ser_eq, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine (sN_sum p a _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [algMap_sgl]
    refine (sN_sgl p a _ _ _).trans ?_
    rw [om0, pw0, one_mul, one_mul, norm_algebraMap', Real.norm_eq_abs]
theorem anti {q : Ix} {x : Ix × Ix} (h : x ∈ Finset.HasAntidiagonal.antidiagonal q) :
    x.1.1 + x.2.1 = q.1 ∧ x.1.2.1 + x.2.2.1 = q.2.1 ∧ x.1.2.2 + x.2.2.2 = q.2.2 := by
  have h := Finset.HasAntidiagonal.mem_antidiagonal.1 h
  exact ⟨by rw [← h]; rfl, by rw [← h]; rfl, by rw [← h]; rfl⟩
/-- Three factors with at least one `κ`. -/
theorem JJ3 {f g h : P3 p} (hf : p.JJ f) (hg : p.JJ g) (hh : p.JJ h) : f * g * h = 0 := by
  refine Tr.ext' fun q hq => ?_
  rw [Tr.co_mul _ _ _ hq, Tr.co_zero]
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨h1, h2, h3⟩ := anti hx
  by_cases c1 : x.2.1 = 0 ∧ x.2.2.1 = 0
  · rw [hh _ c1.1 c1.2, mul_zero]
  have hl : live p.N x.1 := ⟨by have := hq.1; omega, by have := hq.2; omega⟩
  rw [Tr.co_mul _ _ _ hl, Finset.sum_eq_zero fun y hy => ?_, zero_mul]
  obtain ⟨h4, h5, h6⟩ := anti hy
  by_cases c2 : y.1.1 = 0 ∧ y.1.2.1 = 0
  · rw [hf _ c2.1 c2.2, zero_mul]
  · rw [hg _ (by have := hq.1; omega) (by have := hq.1; omega), mul_zero]
theorem JJ_mul {f : P3 p} (g : P3 p) (hf : p.JJ f) : p.JJ (g * f) := by
  intro q h1 h2
  by_cases hq : live p.N q
  · rw [Tr.co_mul _ _ _ hq]
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨h3, h4, h5⟩ := anti hx
    rw [hf _ (by omega) (by omega), mul_zero]
  · exact (g * f).van q hq
theorem JJ_add {f g : P3 p} (hf : p.JJ f) (hg : p.JJ g) : p.JJ (f + g) := fun q h1 h2 => by
  rw [Tr.co_add, hf q h1 h2, hg q h1 h2, add_zero]
theorem JJ_k2 : p.JJ (Tr.k2 p.N p.ϖ) := fun q h1 h2 => by
  simp only [Tr.k2, Tr.sgl]
  rw [ite_eq_right]; rintro ⟨h, _⟩; rw [h] at h2; simp at h2

end alg

/-- Truncated binomial formula. -/
theorem add_pow3 {R : Type} [CommRing R] (a b : R) (hb : b ^ 3 = 0) (n : ℕ) :
    (a + b) ^ n = a ^ n + (n:R) * (a ^ (n - 1) * b) + (n.choose 2 : R) * (a ^ (n - 2) * b ^ 2) := by
  have h0 : ∀ m, 3 ≤ m → b ^ m = 0 := fun m hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [pow_add, hb, zero_mul]
  have h1 : (a + b) ^ n = ∑ m ∈ Finset.range (n + 3), b ^ m * a ^ (n - m) * (n.choose m : R) := by
    rw [add_comm, add_pow]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m _ hm => ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [h1, ← Finset.sum_subset (s₁ := Finset.range 3) (Finset.range_subset_range.2 (by omega)) (fun m _ hm => by
    rw [Finset.mem_range, not_lt] at hm
    rw [h0 m hm]; ring)]
  simp [Finset.sum_range_succ]; ring

end Laws1

namespace Laws1

section

open Filter Topology
open scoped ContDiff
open Par (fr)

theorem fr_coe (c : CI) (x : I01) : fr c x = c x := by unfold Par.fr; rw [projIcc_val]
theorem fr_le (c : CI) (x : ℝ) : |fr c x| ≤ ‖c‖ := c.norm_coe_le_norm _
theorem fr_cont (c : CI) : Continuous (fr c) := c.continuous.comp continuous_projIcc

/-- The scalar core: `x (1-x) e' = (x-ρ_*)^i g`, `i = 0, 1`, with a window around `ρ_*`. -/
theorem slope_bd {r d : ℝ} (hd : 0 < d) (h0 : 2 * d ≤ r) (h1 : 2 * d ≤ 1 - r) (i : ℕ) (e g : CI)
    (he : ∀ x ∈ Ioo (0:ℝ) 1, ∃ D : ℝ, HasDerivAt (fr e) D x ∧ x * (1 - x) * D = (x - r) ^ i * fr g x) {x : ℝ} (hx : |x - r| ≤ d) :
    |fr e x - fr e r| ≤ ‖g‖ / d ^ 2 * |x - r| ^ (i + 1) := by
  have hs : ∀ y ∈ Icc (r - |x - r|) (r + |x - r|), y ∈ Ioo (0:ℝ) 1 ∧ d ^ 2 ≤ y * (1 - y) ∧ |y - r| ≤ |x - r| := fun y hy => by
    have a1 : d ≤ y := by linarith [hy.1]
    have a2 : d ≤ 1 - y := by linarith [hy.2]
    refine ⟨⟨by linarith, by linarith⟩, ?_, abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    rw [pow_two]; exact mul_le_mul a1 a2 hd.le (hd.le.trans a1)
  have hD : ∀ y ∈ Icc (r - |x - r|) (r + |x - r|), HasDerivWithinAt (fr e) ((y - r) ^ i * fr g y / (y * (1 - y))) (Icc (r - |x - r|) (r + |x - r|)) y := fun y hy => by
    obtain ⟨h2, h3, -⟩ := hs y hy
    obtain ⟨D, h4, h5⟩ := he y h2
    have h6 : 0 < y * (1 - y) := (pow_pos hd 2).trans_le h3
    rw [← h5, mul_div_cancel_left₀ _ h6.ne']; exact h4.hasDerivWithinAt
  have hB : ∀ y ∈ Icc (r - |x - r|) (r + |x - r|), ‖(y - r) ^ i * fr g y / (y * (1 - y))‖ ≤ ‖g‖ / d ^ 2 * |x - r| ^ i := fun y hy => by
    obtain ⟨h2, h3, h4⟩ := hs y hy
    have h6 : 0 < y * (1 - y) := (pow_pos hd 2).trans_le h3
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos h6, div_mul_eq_mul_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) h3
    rw [mul_comm]; exact mul_le_mul (fr_le g y) (pow_le_pow_left₀ (abs_nonneg _) h4 i) (by positivity) (norm_nonneg _)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB (convex_Icc _ _)
    (show r ∈ Icc _ _ from ⟨by linarith [abs_nonneg (x - r)], by linarith [abs_nonneg (x - r)]⟩)
    (show x ∈ Icc _ _ from ⟨by linarith [neg_abs_le (x - r)], by linarith [le_abs_self (x - r)]⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  rw [pow_succ |x - r|, ← mul_assoc]; exact this

theorem glue1 (fx : Fx) : ∃ K : ℝ, 0 < K ∧ ∀ e g : CI, (∀ x ∈ Ioo (0:ℝ) 1, ∃ D : ℝ, HasDerivAt (fr e) D x ∧ x * (1 - x) * D = fr g x) →
    ∃ Q : CI, (∀ x : I01, e x = fr e fx.ρs + (x - fx.ρs) * Q x) ∧ ‖Q‖ ≤ K * (‖g‖ + ‖e‖) := by
  set r := fx.ρs with hr
  have r0 := fx.hs.1
  have r1 := fx.hs.2
  obtain ⟨d, hd, h0, h1, hd1⟩ : ∃ d : ℝ, 0 < d ∧ 2 * d ≤ r ∧ 2 * d ≤ 1 - r ∧ d ≤ 1 :=
    ⟨min r (1 - r) / 2, by have : 0 < min r (1 - r) := lt_min r0 (by linarith)
                           positivity, by linarith [min_le_left r (1 - r)], by linarith [min_le_right r (1 - r)], by linarith [min_le_left r (1 - r)]⟩
  refine ⟨2 / d ^ 2, by positivity, fun e g he => ?_⟩
  obtain ⟨D, hD, hD'⟩ := he r ⟨r0, r1⟩
  let Q0 := Function.update (fun x => (fr e x - fr e r) / (x - r)) r D
  have Qc : Continuous Q0 := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x = r
    · subst hx
      refine continuousAt_update_same.2 ((hasDerivAt_iff_tendsto_slope.1 hD).congr fun x => ?_)
      rw [slope_def_field]
    · refine (continuousAt_update_of_ne hx).2 ?_
      exact ((fr_cont e).continuousAt.sub continuousAt_const).div (by fun_prop) (sub_ne_zero.2 hx)
  have he' : ∀ x ∈ Ioo (0:ℝ) 1, ∃ D : ℝ, HasDerivAt (fr e) D x ∧ x * (1 - x) * D = (x - r) ^ 0 * fr g x := by
    simpa only [pow_zero, one_mul] using he
  refine ⟨⟨fun x : I01 => Q0 x, Qc.comp continuous_subtype_val⟩, fun x => ?_, (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_⟩
  · show e x = _ + _ * Q0 x
    by_cases hx : (x:ℝ) = r
    · rw [hx, sub_self, zero_mul, add_zero, ← hx, fr_coe]
    · simp only [Q0, Function.update_of_ne hx]
      rw [mul_div_cancel₀ _ (sub_ne_zero.2 hx), fr_coe]; ring
  · show ‖Q0 x‖ ≤ _
    have b1 : ‖g‖ / d ^ 2 ≤ 2 / d ^ 2 * (‖g‖ + ‖e‖) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith [norm_nonneg g, norm_nonneg e]) (by positivity)
    by_cases hx : (x:ℝ) = r
    · rw [hx]; simp only [Q0, Function.update_self]
      refine le_trans ?_ b1
      have h3 : d ^ 2 ≤ r * (1 - r) := by nlinarith
      have h4 : 0 < r * (1 - r) := (pow_pos hd 2).trans_le h3
      rw [Real.norm_eq_abs, show D = fr g r / (r * (1 - r)) by rw [← hD', mul_div_cancel_left₀ _ h4.ne'], abs_div, abs_of_pos h4]
      exact div_le_div₀ (norm_nonneg _) (fr_le _ _) (by positivity) h3
    · simp only [Q0, Function.update_of_ne hx]
      have hx' : 0 < |(x:ℝ) - r| := abs_pos.2 (sub_ne_zero.2 hx)
      rw [Real.norm_eq_abs, abs_div, div_le_iff₀ hx']
      by_cases hw : |(x:ℝ) - r| ≤ d
      · have := slope_bd hd h0 h1 0 e g he' hw
        rw [zero_add, pow_one] at this
        exact this.trans (mul_le_mul_of_nonneg_right b1 hx'.le)
      · push_neg at hw
        have c1 : |fr e x - fr e r| ≤ 2 * ‖e‖ := by
          refine (abs_sub _ _).trans ?_
          linarith [fr_le e x, fr_le e r]
        refine c1.trans ?_
        have c2 : 2 * ‖e‖ ≤ 2 / d ^ 2 * (‖g‖ + ‖e‖) * d := by
          rw [show 2 / d ^ 2 * (‖g‖ + ‖e‖) * d = 2 * (‖g‖ + ‖e‖) / d by field_simp, le_div_iff₀ hd]
          nlinarith [norm_nonneg g, norm_nonneg e]
        exact c2.trans (mul_le_mul_of_nonneg_left hw.le (by positivity))

theorem glue2 (fx : Fx) : ∃ K : ℝ, 0 < K ∧ ∀ e h : CI, (∀ x ∈ Ioo (0:ℝ) 1, ∃ D : ℝ, HasDerivAt (fr e) D x ∧ x * (1 - x) * D = (x - fx.ρs) * fr h x) →
    fr e fx.ρs = 0 → ∃ Q : CI, (∀ x : I01, e x = (x - fx.ρs) ^ 2 * Q x) ∧ ‖Q‖ ≤ K * (‖h‖ + ‖e‖) := by
  set r := fx.ρs with hr
  have r0 := fx.hs.1
  have r1 := fx.hs.2
  obtain ⟨d, hd, h0, h1, hd1⟩ : ∃ d : ℝ, 0 < d ∧ 2 * d ≤ r ∧ 2 * d ≤ 1 - r ∧ d ≤ 1 :=
    ⟨min r (1 - r) / 2, by have : 0 < min r (1 - r) := lt_min r0 (by linarith)
                           positivity, by linarith [min_le_left r (1 - r)], by linarith [min_le_right r (1 - r)], by linarith [min_le_left r (1 - r)]⟩
  refine ⟨1 / d ^ 2, by positivity, fun e h he er => ?_⟩
  have rr : 0 < r * (1 - r) := mul_pos r0 (by linarith)
  set L := fr h r / (r * (1 - r)) / 2 with hL
  have near : ∀ᶠ x in 𝓝[≠] r, x ∈ Ioo (0:ℝ) 1 := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds r0 r1)
  have hne : ∀ᶠ x in 𝓝[≠] r, x ≠ r := eventually_mem_nhdsWithin
  have lim : Tendsto (fun x => fr e x / (x - r) ^ 2) (𝓝[≠] r) (𝓝 L) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => (x - r) * fr h x / (x * (1 - x))) (g' := fun x => 2 * (x - r)) ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [near] with x hx
      obtain ⟨D, h2, h3⟩ := he x hx
      have h4 : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
      rw [← h3, mul_div_cancel_left₀ _ h4.ne']; exact h2
    · refine Eventually.of_forall fun x => ?_
      have := ((hasDerivAt_id x).sub_const r).fun_pow 2
      simpa using this
    · filter_upwards [hne] with x hx
      exact mul_ne_zero two_ne_zero (sub_ne_zero.2 hx)
    · have := (fr_cont e).tendsto r
      rw [er] at this; exact this.mono_left nhdsWithin_le_nhds
    · have : Tendsto (fun x : ℝ => (x - r) ^ 2) (𝓝 r) (𝓝 ((r - r) ^ 2)) := (Continuous.tendsto (by fun_prop) r)
      rw [sub_self, zero_pow two_ne_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · have h2 : Tendsto (fun x => fr h x / (x * (1 - x)) / 2) (𝓝 r) (𝓝 L) := by
        have hb : ContinuousAt (fun x : ℝ => x * (1 - x)) r := by fun_prop
        have : ContinuousAt (fun x => fr h x / (x * (1 - x)) / 2) r :=
          ((fr_cont h).continuousAt.div hb rr.ne').div_const 2
        exact this.tendsto
      refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hne] with x hx
      have h3 : x - r ≠ 0 := sub_ne_zero.2 hx
      field_simp
  let Q0 := Function.update (fun x => fr e x / (x - r) ^ 2) r L
  have Qc : Continuous Q0 := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x = r
    · subst hx; exact continuousAt_update_same.2 lim
    · refine (continuousAt_update_of_ne hx).2 ?_
      exact (fr_cont e).continuousAt.div (by fun_prop) (pow_ne_zero 2 (sub_ne_zero.2 hx))
  have he' : ∀ x ∈ Ioo (0:ℝ) 1, ∃ D : ℝ, HasDerivAt (fr e) D x ∧ x * (1 - x) * D = (x - r) ^ 1 * fr h x := by
    simpa only [pow_one] using he
  refine ⟨⟨fun x : I01 => Q0 x, Qc.comp continuous_subtype_val⟩, fun x => ?_, (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_⟩
  · show e x = _ * Q0 x
    by_cases hx : (x:ℝ) = r
    · rw [hx, sub_self, zero_pow two_ne_zero, zero_mul, ← fr_coe, hx, er]
    · simp only [Q0, Function.update_of_ne hx]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.2 hx)), fr_coe]
  · show ‖Q0 x‖ ≤ _
    have b1 : ‖h‖ / d ^ 2 ≤ 1 / d ^ 2 * (‖h‖ + ‖e‖) := by
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right (by linarith [norm_nonneg e]) (by positivity)
    by_cases hx : (x:ℝ) = r
    · rw [hx]; simp only [Q0, Function.update_self]
      refine le_trans ?_ b1
      have h3 : d ^ 2 ≤ r * (1 - r) := by nlinarith
      rw [Real.norm_eq_abs, hL, abs_div, abs_div, abs_of_pos rr, abs_two]
      have : |fr h r| / (r * (1 - r)) ≤ ‖h‖ / d ^ 2 := div_le_div₀ (norm_nonneg _) (fr_le _ _) (by positivity) h3
      have h5 : 0 ≤ |fr h r| / (r * (1 - r)) := by positivity
      linarith
    · simp only [Q0, Function.update_of_ne hx]
      have hx' : 0 < |(x:ℝ) - r| := abs_pos.2 (sub_ne_zero.2 hx)
      have hx2 : 0 < ((x:ℝ) - r) ^ 2 := by rw [← sq_abs]; positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hx2, div_le_iff₀ hx2]
      by_cases hw : |(x:ℝ) - r| ≤ d
      · have := slope_bd hd h0 h1 1 e h he' hw
        rw [er, sub_zero, one_add_one_eq_two, sq_abs] at this
        exact this.trans (mul_le_mul_of_nonneg_right b1 hx2.le)
      · push_neg at hw
        refine (fr_le e x).trans ?_
        have c0 : d ^ 2 ≤ ((x:ℝ) - r) ^ 2 := by rw [← sq_abs ((x:ℝ) - r)]; exact pow_le_pow_left₀ hd.le hw.le 2
        calc ‖e‖ ≤ 1 / d ^ 2 * (‖h‖ + ‖e‖) * d ^ 2 := by
              rw [show 1 / d ^ 2 * (‖h‖ + ‖e‖) * d ^ 2 = ‖h‖ + ‖e‖ by field_simp]; linarith [norm_nonneg h]
          _ ≤ _ := mul_le_mul_of_nonneg_left c0 (by positivity)

/-! ## The algebra with the norm `Σ ω_j (1+|j|)^{3/2} sup |f_j|` -/

def Wsp (R ri : ℝ) (h0 : 0 < ri) (h : ri ≤ R) (a : ℕ) : Wgt ℤ CI where
  n j f := om R ri j * pw a j * ‖f‖
  c j := om R ri j * pw a j
  C j := om R ri j * pw a j
  c_pos j := mul_pos ((om_laws h0 h).1 j) (zero_lt_one.trans_le ((pw_laws a).1 j))
  lo j a := le_rfl
  hi j a := le_rfl
  add j x y := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (mul_pos ((om_laws h0 h).1 j) (zero_lt_one.trans_le ((pw_laws a).1 j))).le
  smul j c x := by rw [norm_smul, Real.norm_eq_abs]; ring
  mul i j x y := by
    have h1 := (om_laws h0 h).2.1 i j
    have h2 := (pw_laws a).2.1 i j
    have h3 := (om_laws h0 h).1 (i + j)
    have h4 : 0 < pw a (i + j) := zero_lt_one.trans_le ((pw_laws a).1 _)
    calc om R ri (i + j) * pw a (i + j) * ‖x * y‖ ≤ (om R ri i * om R ri j) * (pw a i * pw a j) * (‖x‖ * ‖y‖) :=
          mul_le_mul (mul_le_mul h1 h2 h4.le (h3.le.trans h1)) (norm_mul_le _ _) (norm_nonneg _)
            (mul_nonneg (h3.le.trans h1) (h4.le.trans h2))
      _ = _ := by ring

abbrev SL (R : Rd fx) := LA (Wsp R.Ro R.ri R.ri_pos R.ri_le 3)
abbrev SB (R : Rd fx) (N : ℕ) := Tr N (SL R)

section sup

variable {R : Rd fx} {N : ℕ}

theorem map_co {G E E' : Type} [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    [NormedCommRing E'] [NormedAlgebra ℝ E'] [CompleteSpace E'] {W : Wgt G E} {W' : Wgt G E'} (φ : E →ₐ[ℝ] E') (K : ℝ)
    (h : ∀ j a, W'.n j (φ a) ≤ K * W.n j a) (f : LA W) (j : G) : (LA.map φ K h f).co j = φ (f.co j) := (LA.map_laws φ K h).choose_spec.1 f j
theorem map_nm {G E E' : Type} [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    [NormedCommRing E'] [NormedAlgebra ℝ E'] [CompleteSpace E'] {W : Wgt G E} {W' : Wgt G E'} (φ : E →ₐ[ℝ] E') (K : ℝ)
    (h : ∀ j a, W'.n j (φ a) ≤ K * W.n j a) (f : LA W) : ‖LA.map φ K h f‖ ≤ K * ‖f‖ := (LA.map_laws φ K h).choose_spec.2 f
theorem map_sgl {G E E' : Type} [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    [NormedCommRing E'] [NormedAlgebra ℝ E'] [CompleteSpace E'] {W : Wgt G E} {W' : Wgt G E'} (φ : E →ₐ[ℝ] E') (K : ℝ)
    (h : ∀ j a, W'.n j (φ a) ≤ K * W.n j a) (i : G) (c : E) : LA.map φ K h (LA.sgl i c) = LA.sgl i (φ c) := by
  refine LA.ext' fun j => ?_
  rw [map_co]
  by_cases hj : j = i
  · simp [LA.sgl, hj]
  · simp [LA.sgl, hj]

theorem sm_def {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (c : ℝ) (f : Tr N E) : c • f = algebraMap ℝ (Tr N E) c * f :=
  Algebra.smul_def c f

/-- A coefficient. -/
def cc (f : SB R N) (q : Ix) (j : ℤ) : CI := (f.co q).co j
theorem cc_ext {f g : SB R N} (h : ∀ q j, cc f q j = cc g q j) : f = g := Tr.ext' fun q _ => LA.ext' fun j => h q j
theorem cc_add (f g : SB R N) (q j) : cc (f + g) q j = cc f q j + cc g q j := rfl

theorem cc_smul (c : ℝ) (f : SB R N) (q j) : cc (c • f) q j = c • cc f q j := rfl
theorem cc_van {f : SB R N} {q : Ix} (h : ¬ live N q) (j) : cc f q j = 0 := by unfold cc; rw [f.van q h]; rfl

/-! ### The inclusion into `PA 3` -/

theorem iota_le (j : ℤ) (f : CI) : (Wpa R.Ro R.ri R.ri_pos R.ri_le 3 le_rfl).n j (AlgHom.id ℝ CI f) ≤ 3 * (Wsp R.Ro R.ri R.ri_pos R.ri_le 3).n j f := by
  have h1 := (intA_laws.1 f).2
  have h2 := (pw_laws 3).1 j
  have h3 := (om_laws R.ri_pos R.ri_le).1 j
  show om R.Ro R.ri j * (2 * ‖f‖ + pw 3 j * intA f) ≤ 3 * (om R.Ro R.ri j * pw 3 j * ‖f‖)
  calc _ ≤ om R.Ro R.ri j * (3 * (pw 3 j * ‖f‖)) := mul_le_mul_of_nonneg_left (by
        nlinarith [mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h2), mul_le_mul_of_nonneg_right h2 (norm_nonneg f)]) h3.le
    _ = _ := by ring
def iL (R : Rd fx) : SL R →ₐ[ℝ] LA (Wpa R.Ro R.ri R.ri_pos R.ri_le 3 le_rfl) := LA.map (AlgHom.id ℝ CI) 3 iota_le
theorem iL_nm (R : Rd fx) (f : SL R) : ‖iL R f‖ ≤ 3 * ‖f‖ := map_nm _ _ _ f
theorem iL_co (R : Rd fx) (f : SL R) (j : ℤ) : (iL R f).co j = f.co j := map_co _ _ _ f j
def io (p : Par fx) : SB p.toRd p.N →ₐ[ℝ] p.PA 3 le_rfl := Homs.tmap p.N (iL p.toRd) 3 (iL_nm _)
theorem io_raw (p : Par fx) (f : SB p.toRd p.N) (q : Ix) (j : ℤ) : p.raw (io p f) q j = cc f q j :=
  (congrArg (fun a => LA.co a j) (Homs.tmap_co (iL p.toRd) 3 (iL_nm _) f q)).trans (iL_co _ _ _)
theorem io_norm (p : Par fx) (f : SB p.toRd p.N) : p.sN 3 (p.raw (io p f)) = ENNReal.ofReal ‖f‖ := by
  have e1 : ∀ q, ∑' j : ℤ, ENNReal.ofReal (om p.Ro p.ri j * pw 3 j * ‖p.raw (io p f) q j‖) = ENNReal.ofReal ‖f.co q‖ := fun q => by
    rw [LA.norm_def, ENNReal.ofReal_tsum_of_nonneg (fun j => (Wsp _ _ _ _ 3).nonneg j _) (f.co q).sm]
    exact tsum_congr fun j => by rw [io_raw]; rfl
  have e2 : ENNReal.ofReal ‖f‖ = ∑ q ∈ liveS p.N, ENNReal.ofReal ‖f.co q‖ := by
    rw [show ‖f‖ = ∑ q ∈ liveS p.N, ‖f.co q‖ from rfl, ENNReal.ofReal_sum_of_nonneg fun q _ => norm_nonneg _]
  unfold Par.sN
  rw [e2, tsum_eq_sum (s := liveS p.N)]
  · exact Finset.sum_congr rfl fun q _ => e1 q
  · intro q hq
    have hl : ¬ live p.N q := fun hl => hq (by
      obtain ⟨h1, h2⟩ := hl
      simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, h2⟩, h1, h2⟩)
    rw [e1 q, f.van q hl, norm_zero, ENNReal.ofReal_zero]

/-! ### Multiplication by a single term -/

theorem tr_sgl_mul {E : Type} [NormedCommRing E] (i : Ix) (c : E) (g : Tr N E) (q : Ix) (hq : live N (i + q)) :
    (Tr.sgl i c * g).co (i + q) = c * g.co q := by
  have hi : live N i := ⟨by have := hq.1; have e1 : (i + q).1 = i.1 + q.1 := rfl; have e2 : (i + q).2.1 = i.2.1 + q.2.1 := rfl; omega,
      by have := hq.2; have e1 : (i + q).2.2 = i.2.2 + q.2.2 := rfl; omega⟩
  have hc : (Tr.sgl i c : Tr N E).co i = c := ite_eq_left ⟨rfl, hi⟩
  rw [Tr.co_mul _ _ _ hq, Finset.sum_eq_single_of_mem (i, q) (Homs.anti.2 ⟨rfl, rfl, rfl⟩)]
  · rw [hc]
  · intro x hx hne
    by_cases h : x.1 = i
    · obtain ⟨h1, h2, h3⟩ := Homs.anti.1 hx
      have e1 : (i + q).1 = i.1 + q.1 := rfl
      have e2 : (i + q).2.1 = i.2.1 + q.2.1 := rfl
      have e3 : (i + q).2.2 = i.2.2 + q.2.2 := rfl
      rw [h] at h1 h2 h3
      exact absurd (Prod.ext h (Prod.ext (by show x.2.1 = q.1; omega) (Prod.ext (by show x.2.2.1 = q.2.1; omega) (by show x.2.2.2 = q.2.2; omega)))) hne
    · have : (Tr.sgl i c : Tr N E).co x.1 = 0 := ite_eq_right fun h' => h h'.1
      rw [this, zero_mul]
theorem la_sgl_mul {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] {W : Wgt ℤ E} (i : ℤ) (c : E) (g : LA W) (j : ℤ) :
    (LA.sgl i c * g).co j = c * g.co (j - i) := by
  rw [LA.co_mul, tsum_eq_single i]
  · simp [LA.sgl]
  · intro k hk; simp [LA.sgl, hk]
theorem cst_mul (i : ℤ) (c : CI) (g : SB R N) (q : Ix) (j : ℤ) : cc (Tr.cst N (LA.sgl i c) * g) q j = c * cc g q (j - i) := by
  by_cases hq : live N q
  · have := tr_sgl_mul (0, 0, 0) (LA.sgl i c : SL R) g q (by rwa [show ((0, 0, 0) : Ix) + q = q from zero_add q])
    rw [show ((0, 0, 0) : Ix) + q = q from zero_add q] at this
    unfold cc Tr.cst; rw [this, la_sgl_mul]
  · rw [cc_van hq, cc_van hq, mul_zero]

/-- A function of `x`. -/
def fB (f : CI) : SB R N := Tr.cst N (LA.sgl 0 f)
theorem fB_mul (f : CI) (g : SB R N) (q j) : cc (fB f * g) q j = f * cc g q j := by
  unfold fB; rw [cst_mul, sub_zero]
theorem fB_cc (f : CI) (q j) : cc (fB f : SB R N) q j = if q = (0, 0, 0) ∧ live N q ∧ j = 0 then f else 0 := by
  by_cases h1 : q = (0, 0, 0) ∧ live N q
  · obtain ⟨rfl, hl⟩ := h1
    by_cases h2 : j = 0 <;> simp [cc, fB, Tr.cst, Tr.sgl, LA.sgl, hl, h2]
  · rw [ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩]
    simp [cc, fB, Tr.cst, Tr.sgl, h1]
theorem fB_one : (fB 1 : SB R N) = 1 := rfl
def fBH : CI →ₐ[ℝ] SB R N := AlgHom.ofLinearMap
  { toFun := fB
    map_add' := fun f g => cc_ext fun q j => by rw [cc_add, fB_cc, fB_cc, fB_cc]; split_ifs <;> simp
    map_smul' := fun c f => cc_ext fun q j => by rw [cc_smul, fB_cc, fB_cc]; split_ifs <;> simp }
  rfl (fun f g => cc_ext fun q j => by
    show cc (fB (f * g)) q j = cc (fB f * fB g) q j
    rw [fB_mul, fB_cc, fB_cc]; split_ifs <;> simp)
theorem fBH_eq (f : CI) : (fBH f : SB R N) = fB f := rfl
theorem nm_sgl (q0 : Ix) (i : ℤ) (c : CI) : ‖(Tr.sgl q0 (LA.sgl i c) : SB R N)‖ ≤ om R.Ro R.ri i * pw 3 i * ‖c‖ := by
  have h0 : 0 ≤ om R.Ro R.ri i * pw 3 i * ‖c‖ := (Wsp _ _ R.ri_pos R.ri_le 3).nonneg i c
  show ∑ q ∈ liveS N, ‖(Tr.sgl q0 (LA.sgl i c) : SB R N).co q‖ ≤ _
  calc _ ≤ ∑ q ∈ liveS N, if q = q0 then om R.Ro R.ri i * pw 3 i * ‖c‖ else 0 := Finset.sum_le_sum fun q _ => by
        by_cases h : q = q0
        · rw [ite_eq_left h]; simp only [Tr.sgl]
          split_ifs
          · rw [LA.norm_sgl]; exact le_rfl
          · rw [norm_zero]; exact h0
        · rw [ite_eq_right h]; simp [Tr.sgl, h]
    _ ≤ _ := by
        rw [Finset.sum_ite_eq']; split_ifs
        · exact le_rfl
        · exact h0
theorem nm_fB (f : CI) : ‖(fB f : SB R N)‖ ≤ ‖f‖ := by
  refine (nm_sgl _ _ _).trans ?_
  rw [(om_laws R.ri_pos R.ri_le).2.2, (pw_laws 3).2.2.2, one_mul, one_mul]
theorem nm_one : ‖(1 : SB R N)‖ ≤ 1 := (nm_fB (R := R) (N := N) 1).trans_eq (norm_one (α := CI))
theorem nm_k1 {ϖ : ℝ} (h : 0 ≤ ϖ) : ‖(Tr.k1 N ϖ : SB R N)‖ ≤ ϖ := by
  unfold Tr.k1; rw [algMap_sgl]; refine (nm_sgl _ _ _).trans (le_of_eq ?_)
  rw [(om_laws R.ri_pos R.ri_le).2.2, (pw_laws 3).2.2.2, one_mul, one_mul, norm_algebraMap', Real.norm_of_nonneg h]
theorem nm_k2 {ϖ : ℝ} (h : 0 ≤ ϖ) : ‖(Tr.k2 N ϖ : SB R N)‖ ≤ ϖ := by
  unfold Tr.k2; rw [algMap_sgl]; refine (nm_sgl _ _ _).trans (le_of_eq ?_)
  rw [(om_laws R.ri_pos R.ri_le).2.2, (pw_laws 3).2.2.2, one_mul, one_mul, norm_algebraMap', Real.norm_of_nonneg h]

/-! ### Extraction of the coefficient of `κ₁^i` -/

def ex (i : ℕ) : SB R N →ₗ[ℝ] SB R N where
  toFun f := ⟨fun q => if q.1 = 0 ∧ q.2.1 = 0 then f.co (i, 0, q.2.2) else 0, fun q h => by
    split_ifs with h1
    · exact f.van _ fun h2 => h ⟨by rw [h1.1, h1.2]; norm_num, h2.2⟩
    · rfl⟩
  map_add' f g := Tr.ext' fun q _ => by show ite _ _ _ = ite _ _ _ + ite _ _ _; split_ifs <;> simp
  map_smul' c f := Tr.ext' fun q _ => by show ite _ _ _ = c • ite _ _ _; split_ifs <;> simp
theorem ex_co (i : ℕ) (f : SB R N) (q : Ix) : (ex i f).co q = if q.1 = 0 ∧ q.2.1 = 0 then f.co (i, 0, q.2.2) else 0 := rfl
theorem ex_cc (i : ℕ) (f : SB R N) (q : Ix) (j : ℤ) : cc (ex i f) q j = if q.1 = 0 ∧ q.2.1 = 0 then cc f (i, 0, q.2.2) j else 0 := by
  unfold cc; rw [ex_co]; split_ifs <;> rfl
theorem ex0_eq (f : SB R N) : ex 0 f = Homs.dg 0 0 1 f := Tr.ext' fun q _ => by
  rw [ex_co, Homs.dg_co]
  obtain ⟨a, b, k⟩ := q
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [ite_eq_right h]
    have : (0:ℝ) ^ a * 0 ^ b * 1 ^ k = 0 := by
      rcases not_and_or.1 h with h | h <;> simp [h]
    simp only [this, zero_smul]
theorem ex0_mul (f g : SB R N) : ex 0 (f * g) = ex 0 f * ex 0 g := by rw [ex0_eq, ex0_eq, ex0_eq, map_mul]
theorem ex_norm (i : ℕ) (hi : i ≤ 2) (f : SB R N) : ‖ex i f‖ ≤ ‖f‖ := by
  show ∑ q ∈ liveS N, ‖(ex i f).co q‖ ≤ ∑ q ∈ liveS N, ‖f.co q‖
  have hinj : ∀ x ∈ (liveS N).filter (fun q => q.1 = 0 ∧ q.2.1 = 0), ∀ y ∈ (liveS N).filter (fun q => q.1 = 0 ∧ q.2.1 = 0),
      (fun q : Ix => ((i, 0, q.2.2) : Ix)) x = (fun q : Ix => ((i, 0, q.2.2) : Ix)) y → x = y := by
    rintro ⟨a, b, k⟩ hx ⟨a', b', k'⟩ hy h
    have h1 := (Finset.mem_filter.1 hx).2
    have h2 := (Finset.mem_filter.1 hy).2
    simp only [Prod.mk.injEq, true_and] at h h1 h2 ⊢
    exact ⟨by omega, by omega, h⟩
  calc _ = ∑ q ∈ (liveS N).filter (fun q => q.1 = 0 ∧ q.2.1 = 0), ‖f.co (i, 0, q.2.2)‖ := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun q _ => by rw [ex_co]; split_ifs <;> simp
    _ = ∑ q ∈ ((liveS N).filter (fun q => q.1 = 0 ∧ q.2.1 = 0)).image (fun q : Ix => ((i, 0, q.2.2) : Ix)), ‖f.co q‖ := by
        rw [Finset.sum_image hinj]
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => norm_nonneg _
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).2
        simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega, h1.2⟩, ⟨by show i + 0 < 3; omega, h1.2⟩⟩

/-- Antidiagonal of `(i, 0, k)` when the first factor contains no `κ`. -/
theorem anti_free {M : Type} [AddCommMonoid M] (i k : ℕ) (F : Ix × Ix → M) (hF : ∀ x : Ix × Ix, ¬ (x.1.1 = 0 ∧ x.1.2.1 = 0) → F x = 0) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ((i, 0, k) : Ix), F x = ∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, F ((0, 0, y.1), (i, 0, y.2)) := by
  have hinj : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k, ∀ y ∈ Finset.HasAntidiagonal.antidiagonal k,
      (fun y : ℕ × ℕ => (((0, 0, y.1), (i, 0, y.2)) : Ix × Ix)) x = (fun y : ℕ × ℕ => (((0, 0, y.1), (i, 0, y.2)) : Ix × Ix)) y → x = y := by
    rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [Prod.mk.injEq, true_and] at h ⊢; exact h
  rw [← Finset.sum_image (f := F) hinj]
  symm
  refine Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    exact Homs.anti.2 ⟨by simp, by simp, this⟩
  · refine hF x fun h => hx' ?_
    obtain ⟨h1, h2, h3⟩ := Homs.anti.1 hx
    refine Finset.mem_image.2 ⟨(x.1.2.2, x.2.2.2), Finset.HasAntidiagonal.mem_antidiagonal.2 h3, ?_⟩
    obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := x
    simp only at h h1 h2 h3 ⊢
    simp only [Prod.mk.injEq, true_and, and_true]
    exact ⟨⟨h.1.symm, h.2.symm⟩, by omega, by omega⟩
/-- No `κ`. -/
def Fr (g : SB R N) : Prop := ex 0 g = g
theorem Fr.co {g : SB R N} (h : Fr g) {q : Ix} (hq : ¬ (q.1 = 0 ∧ q.2.1 = 0)) : g.co q = 0 := by
  rw [← h, ex_co, ite_eq_right hq]
theorem Fr.mul {f g : SB R N} (hf : Fr f) (hg : Fr g) : Fr (f * g) := by unfold Fr; rw [ex0_mul, hf, hg]
theorem Fr.add {f g : SB R N} (hf : Fr f) (hg : Fr g) : Fr (f + g) := by unfold Fr; rw [map_add, hf, hg]

theorem Fr.smul (c : ℝ) {f : SB R N} (hf : Fr f) : Fr (c • f) := by unfold Fr; rw [map_smul, hf]
theorem Fr.ex (i : ℕ) (f : SB R N) : Fr (ex i f) := Tr.ext' fun q _ => by
  by_cases h : q.1 = 0 ∧ q.2.1 = 0
  · simp [ex_co, h.1, h.2]
  · simp only [ex_co, ite_eq_right h]
theorem Fr.cst (c : SL R) : Fr (Tr.cst N c) := by unfold Fr; rw [ex0_eq, Homs.dg_cst]
theorem Fr.fB (f : CI) : Fr (fB f : SB R N) := Fr.cst _
theorem Fr.one : Fr (1 : SB R N) := Fr.fB 1
theorem Fr.ser (c : ℕ → SL R) : Fr (Tr.ser N c) := by unfold Fr; rw [ex0_eq, Homs.dg_ser]; simp
theorem ex_free (i : ℕ) (hi : i ≤ 2) {g : SB R N} (hg : Fr g) (h : SB R N) : Laws1.ex i (g * h) = g * Laws1.ex i h := by
  refine Tr.ext' fun q hq => ?_
  rw [ex_co]
  split_ifs with h1
  · obtain ⟨a, b, k⟩ := q
    obtain ⟨h2, h3⟩ := h1
    simp only at h2 h3; subst h2; subst h3
    have hl : live N (i, 0, k) := ⟨by show i + 0 < 3; omega, hq.2⟩
    rw [Tr.co_mul _ _ _ hq, Tr.co_mul _ _ _ hl, anti_free i k (fun x => g.co x.1 * h.co x.2) fun x hx => by
        show _ * _ = _; rw [hg.co hx, zero_mul],
      anti_free 0 k (fun x => g.co x.1 * (Laws1.ex i h).co x.2) fun x hx => by show _ * _ = _; rw [hg.co hx, zero_mul]]
    exact Finset.sum_congr rfl fun y _ => by simp [ex_co]
  · have := (hg.mul (Fr.ex i h)).co h1
    exact this.symm
theorem ex1_k1 (ϖ : ℝ) (h : SB R N) : ex 1 (Tr.k1 N ϖ * h) = ϖ • ex 0 h := by
  refine Tr.ext' fun q hq => ?_
  rw [Tr.co_smul, ex_co, ex_co]
  split_ifs with h1
  · have h2 : ((1, 0, q.2.2) : Ix) = (1, 0, 0) + (0, 0, q.2.2) := by simp
    rw [h2]
    have := tr_sgl_mul (1, 0, 0) (algebraMap ℝ (SL R) ϖ) h (0, 0, q.2.2) (by rw [← h2]; exact ⟨by norm_num, hq.2⟩)
    refine this.trans ?_
    rw [Algebra.smul_def]
  · rw [smul_zero]
theorem ex0_k1 (ϖ : ℝ) (h : SB R N) : ex 0 (Tr.k1 N ϖ * h) = 0 := by
  rw [ex0_mul, ex0_eq, Homs.dg_k1, zero_mul]
  have : (Tr.k1 N 0 : SB R N) = 0 := by
    refine Tr.ext' fun q _ => ?_
    simp [Tr.k1, Tr.sgl]
  rw [this, zero_mul]

end sup

end

end Laws1

section

open Filter Topology
open scoped ContDiff

namespace Laws1

/-! ## `∂_{κ₁}` is a derivation up to degree 1 -/

section der

variable {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E]

def e1 : Ix := (1, 0, 0)
/-- `∂_{κ₁}`. -/
def dk (f : Tr N E) : Tr N E := ⟨fun q => if live N q then ((q.1:ℝ) + 1) • f.co (q.1 + 1, q.2.1, q.2.2) else 0, fun q h => ite_eq_right h⟩
theorem dk_co (f : Tr N E) (q : Ix) : (dk f).co q = ((q.1:ℝ) + 1) • f.co (q.1 + 1, q.2.1, q.2.2) := by
  by_cases h : live N q
  · exact ite_eq_left h
  · rw [show (dk f).co q = 0 from ite_eq_right h, f.van (q.1 + 1, q.2.1, q.2.2) fun h' => h ⟨by have := h'.1; simp only at this; omega, h'.2⟩, smul_zero]
/-- Equality of the coefficients of degree `≤ 1` in `κ`. -/
def Eq1 (f g : Tr N E) : Prop := ∀ q : Ix, q.1 + q.2.1 < 2 → f.co q = g.co q
theorem Eq1.refl (f : Tr N E) : Eq1 f f := fun _ _ => rfl
theorem Eq1.trans {f g h : Tr N E} (h1 : Eq1 f g) (h2 : Eq1 g h) : Eq1 f h := fun q hq => (h1 q hq).trans (h2 q hq)

theorem Eq1.add {f g f' g' : Tr N E} (h1 : Eq1 f g) (h2 : Eq1 f' g') : Eq1 (f + f') (g + g') := fun q hq => by
  rw [Tr.co_add, Tr.co_add, h1 q hq, h2 q hq]
theorem Eq1.mul (h : Tr N E) {f g : Tr N E} (h1 : Eq1 f g) : Eq1 (h * f) (h * g) := fun q hq => by
  by_cases hl : live N q
  · rw [Tr.co_mul _ _ _ hl, Tr.co_mul _ _ _ hl]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h3, h4, h5⟩ := Homs.anti.1 hx
    rw [h1 x.2 (by omega)]
  · rw [(h * f).van q hl, (h * g).van q hl]
theorem Eq1.mul' {f g f' g' : Tr N E} (h1 : Eq1 f g) (h2 : Eq1 f' g') : Eq1 (f * f') (g * g') := by
  refine (h2.mul f).trans ?_
  rw [mul_comm f, mul_comm g]; exact h1.mul g'
theorem dk_shift {M : Type} [AddCommMonoid M] (q : Ix) (F : Ix × Ix → M) (hF : ∀ x : Ix × Ix, x.1.1 = 0 → F x = 0) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ((q.1 + 1, q.2.1, q.2.2) : Ix), F x =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal q, F ((x.1.1 + 1, x.1.2.1, x.1.2.2), x.2) := by
  let G : Ix × Ix → Ix × Ix := fun x => ((x.1.1 + 1, x.1.2.1, x.1.2.2), x.2)
  have hinj : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal q, ∀ y ∈ Finset.HasAntidiagonal.antidiagonal q, G x = G y → x = y := by
    rintro ⟨⟨a, b, c⟩, d⟩ _ ⟨⟨a', b', c'⟩, d'⟩ _ h
    simp only [G, Prod.mk.injEq, Nat.add_right_cancel_iff] at h ⊢; exact h
  rw [show ∑ x ∈ Finset.HasAntidiagonal.antidiagonal q, F ((x.1.1 + 1, x.1.2.1, x.1.2.2), x.2) =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal q, F (G x) from rfl, ← Finset.sum_image (f := F) hinj]
  symm
  refine Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2, h3⟩ := Homs.anti.1 hy
    exact Homs.anti.2 ⟨by show y.1.1 + 1 + y.2.1 = q.1 + 1; omega, h2, h3⟩
  · refine hF x (by_contra fun h => hx' ?_)
    obtain ⟨h1, h2, h3⟩ := Homs.anti.1 hx
    simp only at h1 h2 h3
    obtain ⟨⟨a, b, c⟩, d⟩ := x
    simp only at h h1 h2 h3
    refine Finset.mem_image.2 ⟨((a - 1, b, c), d), Homs.anti.2 ⟨by show a - 1 + d.1 = q.1; omega, h2, h3⟩, ?_⟩
    simp only [G, Prod.mk.injEq, and_true]; omega
theorem aswap {M : Type} [AddCommMonoid M] (q : Ix) (F : Ix × Ix → M) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal q, F x = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal q, F x.swap := by
  have h : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal q, x.swap ∈ Finset.HasAntidiagonal.antidiagonal q := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := Homs.anti.1 hx
    exact Homs.anti.2 ⟨by show x.2.1 + x.1.1 = q.1; omega, by show x.2.2.1 + x.1.2.1 = q.2.1; omega, by show x.2.2.2 + x.1.2.2 = q.2.2; omega⟩
  exact Finset.sum_nbij' Prod.swap Prod.swap h h (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
theorem dk_mul (f g : Tr N E) : Eq1 (dk (f * g)) (dk f * g + f * dk g) := fun q hq => by
  by_cases hl : live N q
  · have hl' : live N (q.1 + 1, q.2.1, q.2.2) := ⟨by show q.1 + 1 + q.2.1 < 3; omega, hl.2⟩
    rw [dk_co, Tr.co_mul _ _ _ hl', Tr.co_add, Tr.co_mul _ _ _ hl, Tr.co_mul _ _ _ hl]
    have a1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal q, (dk f).co x.1 * g.co x.2 =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ((q.1 + 1, q.2.1, q.2.2) : Ix), (x.1.1:ℝ) • (f.co x.1 * g.co x.2) := by
      rw [dk_shift q (fun x => (x.1.1:ℝ) • (f.co x.1 * g.co x.2)) fun x hx => by simp [hx]]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dk_co, smul_mul_assoc]; push_cast; rfl
    have a2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal q, f.co x.1 * (dk g).co x.2 =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal ((q.1 + 1, q.2.1, q.2.2) : Ix), (x.2.1:ℝ) • (f.co x.1 * g.co x.2) := by
      rw [aswap q, aswap ((q.1 + 1, q.2.1, q.2.2) : Ix),
        dk_shift q (fun x => (x.swap.2.1:ℝ) • (f.co x.swap.1 * g.co x.swap.2)) fun x hx => by simp [hx]]
      refine Finset.sum_congr rfl fun x _ => ?_
      show f.co x.2 * (dk g).co x.1 = (((x.1.1 + 1 : ℕ)) : ℝ) • (f.co x.2 * g.co (x.1.1 + 1, x.1.2.1, x.1.2.2))
      rw [dk_co, mul_smul_comm]; push_cast; rfl
    rw [a1, a2, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h1, -, -⟩ := Homs.anti.1 hx
    rw [← add_smul]; congr 1
    exact_mod_cast h1.symm
  · rw [(dk (f * g)).van q hl, (dk f * g + f * dk g).van q hl]
theorem dk_add (f g : Tr N E) : dk (f + g) = dk f + dk g := Tr.ext' fun q _ => by
  rw [Tr.co_add, dk_co, dk_co, dk_co, Tr.co_add, smul_add]
theorem dk_free {f : Tr N E} (h : ∀ q : Ix, q.1 ≠ 0 → f.co q = 0) : dk f = 0 := Tr.ext' fun q _ => by
  rw [dk_co, h _ (Nat.succ_ne_zero _), smul_zero]; rfl
/-- No `κ₁` up to degree 1. -/
theorem dk0_mul {f g : Tr N E} (hf : Eq1 (dk f) 0) (hg : Eq1 (dk g) 0) : Eq1 (dk (f * g)) 0 := by
  refine (dk_mul f g).trans ?_
  have := ((hf.mul' (Eq1.refl g))).add ((Eq1.refl f).mul' hg)
  rwa [zero_mul, mul_zero, add_zero] at this
theorem dk0_mul_left {f : Tr N E} (g : Tr N E) (hf : Eq1 (dk f) 0) : Eq1 (dk (f * g)) (f * dk g) := by
  refine (dk_mul f g).trans ?_
  have := ((hf.mul' (Eq1.refl g))).add (Eq1.refl (f * dk g))
  rwa [zero_mul, zero_add] at this
theorem dk0_add {f g : Tr N E} (hf : Eq1 (dk f) 0) (hg : Eq1 (dk g) 0) : Eq1 (dk (f + g)) 0 := by
  rw [dk_add]; have := hf.add hg; rwa [add_zero] at this
theorem dk_cst (c : E) : dk (Tr.cst N c) = 0 := dk_free fun q h => by
  simp only [Tr.cst, Tr.sgl]; rw [ite_eq_right]; rintro ⟨rfl, _⟩; exact h rfl
theorem dk_ser (c : ℕ → E) : dk (Tr.ser N c) = 0 := dk_free fun q h => by
  simp only [Tr.ser]; rw [ite_eq_right]; exact fun h' => h h'.1
theorem dk_one : dk (1 : Tr N E) = 0 := dk_cst 1
theorem dk_k2 (ϖ : ℝ) : dk (Tr.k2 N ϖ : Tr N E) = 0 := dk_free fun q h => by
  simp only [Tr.k2, Tr.sgl]; rw [ite_eq_right]; rintro ⟨rfl, _⟩; exact h rfl
theorem dk_km (ν : ℝ) : dk (Tr.km N ν : Tr N E) = 0 := dk_free fun q h => by
  simp only [Tr.km, Tr.sgl]; rw [ite_eq_right]; rintro ⟨rfl, _⟩; exact h rfl
theorem dk_k1 (ϖ : ℝ) : Eq1 (dk (Tr.k1 N ϖ : Tr N E)) (algebraMap ℝ (Tr N E) ϖ) := fun q hq => by
  rw [dk_co, Algebra.algebraMap_eq_smul_one, Tr.co_smul]
  show _ • (Tr.sgl (1, 0, 0) _ : Tr N E).co _ = ϖ • (Tr.sgl (0, 0, 0) 1 : Tr N E).co q
  obtain ⟨a, b, k⟩ := q
  by_cases h : a = 0 ∧ b = 0 ∧ k = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    by_cases hN : 0 < N
    · simp [Tr.sgl, live, hN, Algebra.algebraMap_eq_smul_one]
    · simp [Tr.sgl, live, hN]
  · have h1 : ((a + 1, b, k) : Ix) ≠ (1, 0, 0) := fun h' => h (by simp only [Prod.mk.injEq] at h'; omega)
    have h2 : ((a, b, k) : Ix) ≠ (0, 0, 0) := fun h' => h (by simpa only [Prod.mk.injEq] using h')
    simp [Tr.sgl, h1, h2]

theorem dk0_pow {z : Tr N E} (hz : Eq1 (dk z) 0) (a : ℕ) : Eq1 (dk (z ^ a)) 0 := by
  induction a with
  | zero => rw [pow_zero, dk_one]; exact Eq1.refl _
  | succ a ih => rw [pow_succ]; exact dk0_mul ih hz
theorem dk_pow (n : Tr N E) (b : ℕ) : Eq1 (dk (n ^ b)) ((b:ℝ) • (dk n * n ^ (b - 1))) := by
  induction b with
  | zero => rw [pow_zero, dk_one]; simp only [Nat.cast_zero, zero_smul]; exact Eq1.refl _
  | succ b ih =>
    rw [pow_succ]
    refine (dk_mul _ _).trans (((ih.mul' (Eq1.refl n)).add (Eq1.refl _)).trans fun q _ => ?_)
    congr 1
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul, mul_comm (n ^ b)]
    congr 1
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · rw [smul_mul_assoc, mul_assoc, ← pow_succ, Nat.sub_add_cancel hb]
/-- One coefficient as a continuous functional. -/
def coL (q : Ix) : Tr N E →L[ℝ] E := LinearMap.mkContinuous
  { toFun := fun f => f.co q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul]
    by_cases h : live N q
    · refine Finset.single_le_sum (f := fun q => ‖f.co q‖) (fun _ _ => norm_nonneg _) ?_
      obtain ⟨h1, h2⟩ := h
      simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, h2⟩, h1, h2⟩
    · show ‖f.co q‖ ≤ _
      rw [f.van q h, norm_zero]; exact norm_nonneg f
theorem coL_eq (q : Ix) (f : Tr N E) : coL q f = f.co q := rfl

theorem dk_evF [CompleteSpace E] (z n : Tr N E) (hz : Eq1 (dk z) 0) (F : Fld) : Eq1 (dk (evF z n F)) (dk n * evF z n (Dn F)) := fun q hq => by
  have hs : ∀ F : Fld, Summable fun q : ℕ × ℕ => cf F.1 q.1 q.2 • (z ^ q.1 * n ^ q.2) := fun F => ((evR_laws z n).2.2.2 F.1 F.2).of_norm
  have l1 : (dk (evF z n F)).co q = ∑' x : ℕ × ℕ, cf F.1 x.1 x.2 • (dk (z ^ x.1 * n ^ x.2)).co q := by
    rw [dk_co, ← coL_eq]
    show _ • coL _ (∑' x : ℕ × ℕ, cf F.1 x.1 x.2 • (z ^ x.1 * n ^ x.2)) = _
    rw [(coL _).map_tsum (hs F), ← tsum_const_smul'']
    refine tsum_congr fun x => ?_
    rw [map_smul, coL_eq, dk_co, smul_comm]
  let mL : Tr N E →L[ℝ] Tr N E := ContinuousLinearMap.mul ℝ (Tr N E) (dk n)
  have l2 : (dk n * evF z n (Dn F)).co q = ∑' x : ℕ × ℕ, cf (Dn F).1 x.1 x.2 • (dk n * (z ^ x.1 * n ^ x.2)).co q := by
    rw [← coL_eq]
    show coL q (mL (∑' x : ℕ × ℕ, cf (Dn F).1 x.1 x.2 • (z ^ x.1 * n ^ x.2))) = _
    rw [mL.map_tsum (hs (Dn F)), (coL q).map_tsum (mL.summable (hs (Dn F)))]
    refine tsum_congr fun x => ?_
    rw [map_smul, map_smul]; rfl
  rw [l1, l2]
  have l3 : ∀ x : ℕ × ℕ, cf F.1 x.1 x.2 • (dk (z ^ x.1 * n ^ x.2)).co q = (cf F.1 x.1 x.2 * x.2) • (dk n * (z ^ x.1 * n ^ (x.2 - 1))).co q := fun x => by
    have h1 := (dk0_mul_left (n ^ x.2) (dk0_pow hz x.1)).trans ((dk_pow n x.2).mul (z ^ x.1))
    rw [h1 q hq, mul_smul_comm, Tr.co_smul, smul_smul, mul_left_comm]
  simp only [l3]
  have hinj : Function.Injective fun x : ℕ × ℕ => ((x.1, x.2 + 1) : ℕ × ℕ) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h ⊢; exact h
  rw [← hinj.tsum_eq (f := fun x : ℕ × ℕ => (cf F.1 x.1 x.2 * x.2) • (dk n * (z ^ x.1 * n ^ (x.2 - 1))).co q)]
  · refine tsum_congr fun x => ?_
    show (cf F.1 x.1 (x.2 + 1) * ((x.2 + 1 : ℕ) : ℝ)) • (dk n * (z ^ x.1 * n ^ (x.2 + 1 - 1))).co q = _
    rw [Nat.add_sub_cancel]
    congr 1
    show _ = cf (DnR F.1) x.1 x.2
    rw [DnR, cf_mkF]; push_cast; ring
  · rintro ⟨a, b⟩ hx
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact absurd (by simp) hx
    · exact ⟨(a, b - 1), by simp only [Prod.mk.injEq, true_and]; omega⟩
theorem dk_evN [CompleteSpace E] (z n : Tr N E) (hz : Eq1 (dk z) 0) (ν : ℝ) (F : Mu Fld) :
    Eq1 (dk (evN (evF z n) N (Tr.km N ν) (Tr.km_pow _ _) F)) (dk n * evN (evF z n) N (Tr.km N ν) (Tr.km_pow _ _) (mc Dn F)) := by
  rw [evN_apply, evN_apply]
  have h0 : ∀ (s : Finset ℕ) (f g : ℕ → Tr N E), (∀ k, Eq1 (dk (f k)) (dk n * g k)) → Eq1 (dk (∑ k ∈ s, f k)) (dk n * ∑ k ∈ s, g k) := fun s f g h => by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, mul_zero, dk_free fun q _ => rfl]; exact Eq1.refl _
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dk_add, mul_add]; exact (h i).add ih
  refine h0 _ _ _ fun k => ?_
  rw [coeff_mc]
  have hm : Eq1 (dk (Tr.km N ν ^ k : Tr N E)) 0 := dk0_pow (by rw [dk_km]; exact Eq1.refl _) k
  refine (dk0_mul_left _ hm).trans (((dk_evF z n hz _).mul _).trans ?_)
  rw [mul_left_comm]; exact Eq1.refl _

end der

theorem dk_zP {N : ℕ} {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] (ϖ : ℝ) (sgi : D) (gi : ℕ → D) : Eq1 (dk (Tr.zP N ϖ sgi gi)) 0 := by
  have h2 : Eq1 (dk (Tr.k2 N ϖ : Tr N D)) 0 := by rw [dk_k2]; exact Eq1.refl _
  have h1 : Eq1 (dk (1 : Tr N D)) 0 := by rw [dk_one]; exact Eq1.refl _
  have hc : Eq1 (dk (Tr.cst N sgi)) 0 := by rw [dk_cst]; exact Eq1.refl _
  have hs : Eq1 (dk (Tr.ser N gi)) 0 := by rw [dk_ser]; exact Eq1.refl _
  have hn : Eq1 (dk (1 - Tr.k2 N ϖ : Tr N D)) 0 := by
    have e : (1 - Tr.k2 N ϖ : Tr N D) = 1 + (-1 : Tr N D) * Tr.k2 N ϖ := by ring
    rw [e]
    refine dk0_add h1 (dk0_mul ?_ h2)
    have : (-1 : Tr N D) = Tr.cst N (-1) := Tr.ext' fun q _ => by
      show -(Tr.sgl (0, 0, 0) 1 : Tr N D).co q = (Tr.sgl (0, 0, 0) (-1) : Tr N D).co q
      simp only [Tr.sgl]; split_ifs <;> simp
    rw [this, dk_cst]; exact Eq1.refl _
  unfold Tr.zP
  exact dk0_mul (dk0_mul hc (dk0_add hn (dk0_pow h2 2))) (dk0_add h1 hs)
theorem dk_nP {N : ℕ} {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] (ϖ : ℝ) (x sg : D) (l g : ℕ → D) :
    Eq1 (dk (Tr.nP N ϖ x sg l g)) (ϖ • (Tr.cst N (x * (1 - x)) * (Tr.cst N sg * (1 + Tr.k2 N ϖ) * (1 + Tr.ser N g)))) := by
  have h2 : Eq1 (dk (Tr.k2 N ϖ : Tr N D)) 0 := by rw [dk_k2]; exact Eq1.refl _
  have h1 : Eq1 (dk (1 : Tr N D)) 0 := by rw [dk_one]; exact Eq1.refl _
  have hc : ∀ c : D, Eq1 (dk (Tr.cst N c)) 0 := fun c => by rw [dk_cst]; exact Eq1.refl _
  have hs : ∀ c : ℕ → D, Eq1 (dk (Tr.ser N c)) 0 := fun c => by rw [dk_ser]; exact Eq1.refl _
  have hr : Eq1 (dk (Tr.rP N ϖ x l)) (ϖ • Tr.cst N (x * (1 - x))) := by
    unfold Tr.rP
    rw [dk_add, dk_cst, zero_add]
    refine (dk0_mul_left _ (hc _)).trans ?_
    rw [dk_add, dk_ser, zero_add]
    refine ((dk_k1 ϖ).mul _).trans ?_
    rw [mul_comm, ← Algebra.smul_def]; exact Eq1.refl _
  have hE : Eq1 (dk (Tr.cst N sg * (1 + Tr.k2 N ϖ) * (1 + Tr.ser N g))) 0 := dk0_mul (dk0_mul (hc _) (dk0_add h1 h2)) (dk0_add h1 (hs _))
  have e : Tr.nP N ϖ x sg l g = (Tr.cst N sg * (1 + Tr.k2 N ϖ) * (1 + Tr.ser N g)) * Tr.rP N ϖ x l := by unfold Tr.nP; ring
  rw [e]
  refine (dk0_mul_left _ hE).trans ((hr.mul _).trans ?_)
  rw [mul_smul_comm, mul_comm]; exact Eq1.refl _

theorem fn_raw (p : Par fx) (f : CI) (G : P3 p) (q : Ix) (j : ℤ) : p.raw (p.fn 3 le_rfl f * G) q j = f * p.raw G q j := by
  by_cases hq : live p.N q
  · have := tr_sgl_mul (0, 0, 0) (LA.sgl 0 f) G q (by rwa [show ((0, 0, 0) : Ix) + q = q from zero_add q])
    rw [show ((0, 0, 0) : Ix) + q = q from zero_add q] at this
    unfold Par.raw Par.fn Tr.cst; rw [this, la_sgl_mul, sub_zero]
  · have e : ∀ H : P3 p, p.raw H q j = 0 := fun H => by unfold Par.raw; rw [H.van q hq]; rfl
    rw [e, e, mul_zero]

end Laws1

theorem Laws1.jet0 (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (q : Ix) (hq : q.1 + q.2.1 < 2) (j : ℤ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ D : ℝ, HasDerivAt (Par.fr (p.h u F q j)) D x ∧
      p.ϖ * (x * (1 - x)) * D = Par.fr (p.raw (p.rd u 3 le_rfl * p.S1 (p.ph u 3 le_rfl F)) q j) x := by
  refine ⟨_, p.h_deriv u F q j x hx, ?_⟩
  set E : p.PA 3 le_rfl := Tr.cst p.N (LA.sgl 1 1) * (1 + Tr.k2 p.N p.ϖ) * (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)) with hE
  have h1 := (Laws1.dk_evN (N := p.N) (Tr.zP p.N p.ϖ (LA.sgl (-1) 1) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.gi k))
    (Tr.nP p.N p.ϖ (LA.sgl 0 Par.xf) (LA.sgl 1 1) (fun k => p.ν ^ k • p.toPA 3 le_rfl (u.l k)) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k))
    (Laws1.dk_zP _ _ _) p.ν F).trans ((Laws1.dk_nP _ _ _ _ _).mul' (Laws1.Eq1.refl _))
  have h2 : p.S1 (p.ph u 3 le_rfl F) = Laws1.dk (p.ph u 3 le_rfl F) := rfl
  have h3 : (Tr.cst p.N (LA.sgl 0 Par.xf * (1 - LA.sgl 0 Par.xf)) : p.PA 3 le_rfl) = p.fn 3 le_rfl (Par.xf * (1 - Par.xf)) := by
    have e1 : (1 - LA.sgl 0 Par.xf : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) = LA.sgl 0 (1 - Par.xf) :=
      LA.ext' fun i => by
        rw [sub_eq_add_neg]
        show (LA.sgl 0 (1 : CI) : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)).co i + -(LA.sgl 0 Par.xf : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)).co i = _
        by_cases hi : i = 0 <;> simp [LA.sgl, hi, sub_eq_add_neg]
    rw [e1, LA.sgl_mul, add_zero]; rfl
  have h4 := (h1.mul (p.rd u 3 le_rfl)) q hq
  have h5 : p.rd u 3 le_rfl * (p.ϖ • (Tr.cst p.N (LA.sgl 0 Par.xf * (1 - LA.sgl 0 Par.xf)) * E) * p.ph u 3 le_rfl (mc Dn F)) =
      p.ϖ • (p.fn 3 le_rfl (Par.xf * (1 - Par.xf)) * (p.rd u 3 le_rfl * Tr.cst p.N (LA.sgl 1 1) * (1 + Tr.k2 p.N p.ϖ) *
      (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)) * p.ph u 3 le_rfl (mc Dn F))) := by
    have key : ∀ (A B C D E' G : p.PA 3 le_rfl) (c : ℝ), A * (c • (B * (C * D * E')) * G) = c • (B * (A * C * D * E' * G)) := fun A B C D E' G c => by
      simp only [Laws1.sm_def]; ring
    rw [h3, hE]; exact key _ _ _ _ _ _ _
  have h6 : p.raw (p.rd u 3 le_rfl * p.S1 (p.ph u 3 le_rfl F)) q j = p.ϖ • ((Par.xf * (1 - Par.xf)) * p.raw (p.rd u 3 le_rfl * Tr.cst p.N (LA.sgl 1 1) * (1 + Tr.k2 p.N p.ϖ) *
      (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)) * p.ph u 3 le_rfl (mc Dn F)) q j) := by
    rw [← Laws1.fn_raw]
    have := (congrArg (fun a => LA.co a j) h4).trans (congrArg (fun G : p.PA 3 le_rfl => (G.co q).co j) h5)
    exact this
  rw [h6]
  have hp : ((projIcc 0 1 zero_le_one x : I01) : ℝ) = x := by rw [projIcc_of_mem _ ⟨hx.1.le, hx.2.le⟩]
  show _ = p.ϖ * (((projIcc 0 1 zero_le_one x : I01) : ℝ) * (1 - ((projIcc 0 1 zero_le_one x : I01) : ℝ)) * _)
  rw [hp]; unfold Par.fr; ring

end

/-- **The jets are derivatives**: `ϖ x (1-x) ∂_x F̂ = r' ∂_{κ₁} F̂`, for the coefficients of degree `≤ 1` in `κ`. -/
theorem jet_x (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (q : Ix) (hq : q.1 + q.2.1 < 2) (j : ℤ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ D : ℝ, HasDerivAt (Par.fr (p.h u F q j)) D x ∧
      p.ϖ * (x * (1 - x)) * D = Par.fr (p.raw (p.rd u 3 le_rfl * p.S1 (p.ph u 3 le_rfl F)) q j) x := Laws1.jet0 p u F q hq j x hx

section

open Filter Topology
open scoped ContDiff

namespace Laws1

section tay

variable {R : Rd fx} {N : ℕ}
open Par (fr)

/-- Coefficientwise choice. -/
theorem lift (P : CI → CI → CI → Prop) (K : ℝ) (hK : 0 ≤ K) (e g : SB R N)
    (h : ∀ q j, ∃ Q, P (cc e q j) (cc g q j) Q ∧ ‖Q‖ ≤ K * (‖cc g q j‖ + ‖cc e q j‖)) :
    ∃ Q : SB R N, (∀ q j, live N q → P (cc e q j) (cc g q j) (cc Q q j)) ∧ (∀ q, ‖Q.co q‖ ≤ K * (‖g.co q‖ + ‖e.co q‖)) ∧
      ‖Q‖ ≤ K * (‖g‖ + ‖e‖) := by
  choose Q hQ hn using h
  let W := Wsp R.Ro R.ri R.ri_pos R.ri_le 3
  have le1 : ∀ q j, W.n j (Q q j) ≤ K * (W.n j ((g.co q).co j) + W.n j ((e.co q).co j)) := fun q j => by
    have w0 : 0 ≤ om R.Ro R.ri j * pw 3 j := (W.c_pos j).le
    calc om R.Ro R.ri j * pw 3 j * ‖Q q j‖ ≤ om R.Ro R.ri j * pw 3 j * (K * (‖cc g q j‖ + ‖cc e q j‖)) := mul_le_mul_of_nonneg_left (hn q j) w0
      _ = K * (om R.Ro R.ri j * pw 3 j * ‖cc g q j‖ + om R.Ro R.ri j * pw 3 j * ‖cc e q j‖) := by ring
  have sR : ∀ q, Summable fun j => K * (W.n j ((g.co q).co j) + W.n j ((e.co q).co j)) := fun q => ((g.co q).sm.add (e.co q).sm).mul_left K
  have smm : ∀ q, Summable fun j => W.n j (Q q j) := fun q => Summable.of_nonneg_of_le (fun j => W.nonneg j _) (le1 q) (sR q)
  let Q' : SB R N := ⟨fun q => if live N q then ⟨Q q, smm q⟩ else 0, fun q h => ite_eq_right h⟩
  have hl : ∀ q, live N q → Q'.co q = ⟨Q q, smm q⟩ := fun q h => ite_eq_left h
  have hq : ∀ q, ‖Q'.co q‖ ≤ K * (‖g.co q‖ + ‖e.co q‖) := fun q => by
    by_cases h : live N q
    · rw [hl q h, LA.norm_def, LA.norm_def, LA.norm_def, ← (g.co q).sm.tsum_add (e.co q).sm, ← tsum_mul_left]
      exact (smm q).tsum_le_tsum (le1 q) (sR q)
    · rw [Q'.van q h, norm_zero]; positivity
  refine ⟨Q', fun q j h => ?_, hq, ?_⟩
  · have : cc Q' q j = Q q j := by unfold cc; rw [hl q h]
    rw [this]; exact hQ q j
  · show ∑ q ∈ liveS N, ‖Q'.co q‖ ≤ K * (∑ q ∈ liveS N, ‖g.co q‖ + ∑ q ∈ liveS N, ‖e.co q‖)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => hq q

/-- `x (1-x) e' = g`, coefficient by coefficient. -/
def DD (e g : SB R N) : Prop := ∀ q j, ∀ x ∈ Ioo (0:ℝ) 1, ∃ D : ℝ, HasDerivAt (fr (cc e q j)) D x ∧ x * (1 - x) * D = fr (cc g q j) x
theorem DD.add {e g e' g' : SB R N} (h : DD e g) (h' : DD e' g') : DD (e + e') (g + g') := fun q j x hx => by
  obtain ⟨D, h1, h2⟩ := h q j x hx
  obtain ⟨D', h1', h2'⟩ := h' q j x hx
  refine ⟨D + D', h1.add h1', ?_⟩
  rw [mul_add, h2, h2']; rfl
theorem DD.smul (c : ℝ) {e g : SB R N} (h : DD e g) : DD (c • e) (c • g) := fun q j x hx => by
  obtain ⟨D, h1, h2⟩ := h q j x hx
  refine ⟨c * D, h1.const_mul c, ?_⟩
  rw [mul_left_comm, h2]; rfl
theorem DD.sub {e g e' g' : SB R N} (h : DD e g) (h' : DD e' g') : DD (e - e') (g - g') := by
  have := h.add (h'.smul (-1))
  rwa [neg_one_smul ℝ e', neg_one_smul ℝ g', ← sub_eq_add_neg, ← sub_eq_add_neg] at this
theorem DD.shift (i : ℤ) {e g : SB R N} (h : DD e g) : DD (Tr.cst N (LA.sgl i 1) * e) (Tr.cst N (LA.sgl i 1) * g) := fun q j x hx => by
  rw [cst_mul, cst_mul, one_mul, one_mul]; exact h q (j - i) x hx

/-- The point `ρ_*` and evaluation there. -/
def rp (fx : Fx) : I01 := ⟨fx.ρs, fx.hs.1.le, fx.hs.2.le⟩
def evc (fx : Fx) : CI →ₐ[ℝ] CI where
  toFun c := algebraMap ℝ CI (c (rp fx))
  map_one' := by show algebraMap ℝ CI 1 = 1; exact map_one _
  map_mul' f g := by show algebraMap ℝ CI (f (rp fx) * g (rp fx)) = _; exact map_mul _ _ _
  map_zero' := by show algebraMap ℝ CI 0 = 0; exact map_zero _
  map_add' f g := by show algebraMap ℝ CI (f (rp fx) + g (rp fx)) = _; exact map_add _ _ _
  commutes' c := rfl
theorem evc_nm (f : CI) : ‖evc fx f‖ ≤ ‖f‖ := by
  show ‖algebraMap ℝ CI (f (rp fx))‖ ≤ _
  rw [norm_algebraMap']; exact f.norm_coe_le_norm _
def evL (R : Rd fx) : SL R →ₐ[ℝ] SL R := LA.map (evc fx) 1 fun j a => by
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (evc_nm a) (mul_pos ((om_laws R.ri_pos R.ri_le).1 j) (zero_lt_one.trans_le ((pw_laws 3).1 j))).le
theorem evL_nm (R : Rd fx) (f : SL R) : ‖evL R f‖ ≤ 1 * ‖f‖ := map_nm _ _ _ f
theorem evL_co (R : Rd fx) (f : SL R) (j : ℤ) : (evL R f).co j = evc fx (f.co j) := map_co _ _ _ f j
/-- Evaluation at `x = ρ_*`. -/
def Ev : SB R N →ₐ[ℝ] SB R N := Homs.tmap N (evL R) 1 (evL_nm R)
theorem Ev_cc (f : SB R N) (q j) : cc (Ev f) q j = algebraMap ℝ CI (cc f q j (rp fx)) :=
  (congrArg (fun a => LA.co a j) (Homs.tmap_co (evL R) 1 (evL_nm R) f q)).trans (evL_co _ _ _)
theorem Ev_nm (f : SB R N) : ‖Ev f‖ ≤ ‖f‖ := (Homs.tmap_norm (evL R) 1 (evL_nm R) f).trans_eq (one_mul _)
theorem fr_rp (c : CI) : fr c fx.ρs = c (rp fx) := by rw [← fr_coe]; rfl

theorem glue1B (fx : Fx) : ∃ K : ℝ, 0 < K ∧ ∀ (R : Rd fx) (N : ℕ) (e g : SB R N), DD e g →
    ∃ Q : SB R N, e = Ev e + fB (Par.tf fx) * Q ∧ ‖Q‖ ≤ K * (‖g‖ + ‖e‖) := by
  obtain ⟨K, hK, h⟩ := glue1 fx
  refine ⟨K, hK, fun R N e g hD => ?_⟩
  obtain ⟨Q, h1, -, h2⟩ := lift (fun e g Q => ∀ x : I01, e x = fr e fx.ρs + (x - fx.ρs) * Q x) K hK.le e g fun q j => h _ _ (hD q j)
  refine ⟨Q, cc_ext fun q j => ?_, h2⟩
  by_cases hq : live N q
  · refine ContinuousMap.ext fun x => ?_
    rw [cc_add, Ev_cc, fB_mul, h1 q j hq x, fr_rp]; rfl
  · rw [cc_van hq, cc_van hq]
theorem glue2B (fx : Fx) : ∃ K : ℝ, 0 < K ∧ ∀ (R : Rd fx) (N : ℕ) (e h : SB R N), DD e (fB (Par.tf fx) * h) → Ev e = 0 →
    ∃ Q : SB R N, e = fB (Par.tf fx ^ 2) * Q ∧ ‖Q‖ ≤ K * (‖h‖ + ‖e‖) := by
  obtain ⟨K, hK, h⟩ := glue2 fx
  refine ⟨K, hK, fun R N e g hD h0 => ?_⟩
  obtain ⟨Q, h1, -, h2⟩ := lift (fun e g Q => ∀ x : I01, e x = (x - fx.ρs) ^ 2 * Q x) K hK.le e g fun q j => h _ _ (fun x hx => by
    obtain ⟨D, h3, h4⟩ := hD q j x hx
    refine ⟨D, h3, h4.trans ?_⟩
    rw [fB_mul]
    show (((projIcc 0 1 zero_le_one x : I01) : ℝ) - fx.ρs) * fr (cc g q j) x = _
    rw [projIcc_of_mem _ ⟨hx.1.le, hx.2.le⟩]) (by
    have := congrArg (fun f => cc f q j (rp fx)) h0
    rw [fr_rp]; simp only [Ev_cc] at this; exact this)
  refine ⟨Q, cc_ext fun q j => ?_, h2⟩
  by_cases hq : live N q
  · refine ContinuousMap.ext fun x => ?_
    rw [fB_mul, h1 q j hq x]; rfl
  · rw [cc_van hq, cc_van hq]

/-- `1 - 2x`. -/
def jf : CI := 1 - (2:ℝ) • Par.xf
theorem nm_mul (f g : SB R N) {a b : ℝ} (hf : ‖f‖ ≤ a) (hg : ‖g‖ ≤ b) : ‖f * g‖ ≤ a * b :=
  (norm_mul_le f g).trans (mul_le_mul hf hg (norm_nonneg _) ((norm_nonneg _).trans hf))
theorem nm_jf : ‖jf‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
  show |1 - 2 * (x:ℝ)| ≤ 1
  exact abs_le.2 ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
theorem Ev_fB (f : CI) : Ev (fB f : SB R N) = fB (algebraMap ℝ CI (f (rp fx))) := cc_ext fun q j => by
  rw [Ev_cc, fB_cc, fB_cc]; split_ifs
  · rfl
  · exact map_zero _
theorem jf_Ev : (fB jf : SB R N) = Ev (fB jf) - (2:ℝ) • fB (Par.tf fx) := by
  have e : jf = algebraMap ℝ CI (jf (rp fx)) - (2:ℝ) • Par.tf fx := ContinuousMap.ext fun x => by
    show 1 - 2 * (x:ℝ) = (1 - 2 * fx.ρs) - 2 * (x - fx.ρs); ring
  rw [Ev_fB]
  conv_lhs => rw [e]
  rw [← fBH_eq, ← fBH_eq, ← fBH_eq, map_sub, map_smul]

/-- The relations between the jets in `κ₁` and `∂_x`. -/
structure Jets (ϖ : ℝ) (L f : SB R N) : Prop where
  j0 : DD (ex 0 f) (ϖ⁻¹ • ((1 + fB jf * L) * ex 1 f))
  j1 : DD (ex 1 f) (ϖ⁻¹ • ((2:ℝ) • ((1 + fB jf * L) * ex 2 f)) + fB jf * ex 1 f)

set_option maxHeartbeats 1600000 in
theorem taylor (fx : Fx) : ∃ C : ℝ, 0 < C ∧ ∀ (R : Rd fx) (N : ℕ) (ϖ : ℝ) (L fA fB' fC : SB R N) (a b D : ℝ), 0 < ϖ → ϖ ≤ 1 →
    Ev L = L → ‖L‖ ≤ 1 → Jets ϖ L fA → Jets 1 L fB' → Jets 1 0 fC →
    (∀ i ≤ 2, ‖ex i fA‖ ≤ a) → (∀ i ≤ 2, ‖ex i fB'‖ ≤ b) → (∀ i ≤ 2, ‖ex i fB' - ex i fC‖ ≤ D) →
    Ev (ex 0 fA + ex 0 fB' - ex 0 fC) = 0 → Ev (ϖ⁻¹ • ((1 + fB jf * L) * ex 1 fA) + (1 + fB jf * L) * ex 1 fB' - ex 1 fC) = 0 →
    Ev (ex 1 fC) = 0 →
    ∃ q0 q1 : SB R N, ex 0 fA + ex 0 fB' - ex 0 fC = fB (Par.tf fx ^ 2) * q0 ∧ ‖q0‖ ≤ C * ((ϖ⁻¹) ^ 2 * a + ‖L‖ * b + D) ∧
      ex 1 fB' = Ev (ex 1 fB') + fB (Par.tf fx) * q1 ∧ ‖q1‖ ≤ C * b ∧ ‖Ev (ex 1 fB')‖ ≤ C * (ϖ⁻¹ * a + ‖L‖ * b) := by
  obtain ⟨K, hK, g1⟩ := glue1B fx
  obtain ⟨K2, hK2, g2⟩ := glue2B fx
  refine ⟨K2 * (12 * K + 4) + 6 * K + 2, by positivity, fun R N ϖ L fA fB' fC a b D hϖ hϖ1 hL hL1 jA jB jC ha hb hD e0 e1 e2 => ?_⟩
  set J : SB R N := fB jf with hJ
  set T : SB R N := fB (Par.tf fx) with hT
  have nJ : ‖J‖ ≤ 1 := (nm_fB _).trans nm_jf
  set W := ϖ⁻¹ with hW
  have W1 : 1 ≤ W := (one_le_inv₀ hϖ).2 hϖ1
  have a0 : 0 ≤ a := (norm_nonneg _).trans (ha 0 (by norm_num))
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (by norm_num))
  have D0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by norm_num))
  set l := ‖L‖ with hl
  have l0 : 0 ≤ l := norm_nonneg _
  have nR : ‖1 + J * L‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    have := nm_mul J L nJ hL1
    linarith [nm_one (R := R) (N := N)]
  have two : ∀ f : SB R N, ‖(2:ℝ) • f‖ = 2 * ‖f‖ := fun f => by rw [norm_smul]; norm_num
  have Wn : ∀ f : SB R N, ‖W • f‖ = W * ‖f‖ := fun f => by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  set aA := ex 1 fA with haA
  set aB := ex 1 fB' with haB
  set aC := ex 1 fC with haC
  -- first order expansions
  obtain ⟨QA, hQA, nQA⟩ := g1 R N _ _ jA.j1
  obtain ⟨QB, hQB, nQB⟩ := g1 R N _ _ jB.j1
  obtain ⟨QD, hQD, nQD⟩ := g1 R N _ _ (jB.j1.sub jC.j1)
  have nA1 : ‖aA‖ ≤ a := ha 1 (by norm_num)
  have nB1 : ‖aB‖ ≤ b := hb 1 (by norm_num)
  have nD1 : ‖aB - aC‖ ≤ D := hD 1 (by norm_num)
  have nQA' : ‖QA‖ ≤ 6 * K * (W * a) := by
    refine nQA.trans ?_
    have h1 : ‖W • ((2:ℝ) • ((1 + J * L) * ex 2 fA)) + J * aA‖ ≤ W * (2 * (2 * a)) + 1 * a := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (nm_mul _ _ nJ nA1))
      rw [Wn, two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (nm_mul _ _ nR (ha 2 le_rfl)) (by norm_num)) (by linarith)
    have h2 : a ≤ W * a := le_mul_of_one_le_left a0 W1
    calc _ ≤ K * ((W * (2 * (2 * a)) + 1 * a) + a) := mul_le_mul_of_nonneg_left (add_le_add h1 nA1) hK.le
      _ ≤ K * (6 * (W * a)) := mul_le_mul_of_nonneg_left (by linarith) hK.le
      _ = _ := by ring
  have nQB' : ‖QB‖ ≤ 6 * K * b := by
    refine nQB.trans ?_
    have h1 : ‖(1:ℝ)⁻¹ • ((2:ℝ) • ((1 + J * L) * ex 2 fB')) + J * aB‖ ≤ 2 * (2 * b) + 1 * b := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (nm_mul _ _ nJ nB1))
      rw [inv_one, one_smul, two]
      exact mul_le_mul_of_nonneg_left (nm_mul _ _ nR (hb 2 le_rfl)) (by norm_num)
    calc _ ≤ K * ((2 * (2 * b) + 1 * b) + b) := mul_le_mul_of_nonneg_left (add_le_add h1 nB1) hK.le
      _ = _ := by ring
  have nQD' : ‖QD‖ ≤ K * (4 * D + 2 * (l * b)) := by
    refine nQD.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    have h1 : ((1:ℝ)⁻¹ • ((2:ℝ) • ((1 + J * L) * ex 2 fB')) + J * aB) - ((1:ℝ)⁻¹ • ((2:ℝ) • ((1 + J * 0) * ex 2 fC)) + J * aC) =
        (2:ℝ) • (ex 2 fB' - ex 2 fC) + (2:ℝ) • (J * (L * ex 2 fB')) + J * (aB - aC) := by
      rw [inv_one, one_smul ℝ, one_smul ℝ]; simp only [sm_def]; ring
    rw [h1]
    have h2 : ‖(2:ℝ) • (ex 2 fB' - ex 2 fC)‖ ≤ 2 * D := by rw [two]; exact mul_le_mul_of_nonneg_left (hD 2 le_rfl) (by norm_num)
    have h3 : ‖(2:ℝ) • (J * (L * ex 2 fB'))‖ ≤ 2 * (1 * (l * b)) := by
      rw [two]; exact mul_le_mul_of_nonneg_left (nm_mul _ _ nJ (nm_mul _ _ le_rfl (hb 2 le_rfl))) (by norm_num)
    have h4 : ‖J * (aB - aC)‖ ≤ 1 * D := nm_mul _ _ nJ nD1
    have h5 := norm_add₃_le (a := (2:ℝ) • (ex 2 fB' - ex 2 fC)) (b := (2:ℝ) • (J * (L * ex 2 fB'))) (c := J * (aB - aC))
    linarith
  -- the first derivative
  have hJE : J = Ev J - (2:ℝ) • T := jf_Ev
  set g := W • ((1 + J * L) * aA) + (1 + J * L) * aB - aC with hg
  have hDg : DD (ex 0 fA + ex 0 fB' - ex 0 fC) g := by
    have := (jA.j0.add jB.j0).sub jC.j0
    rwa [inv_one, one_smul, one_smul, mul_zero, add_zero, one_mul] at this
  set h := W • ((1 + J * L) * QA - (2:ℝ) • (L * Ev aA)) + L * (J * QB - (2:ℝ) • Ev aB) + QD with hh
  have hgT : g = T * h := by
    have hE : Ev g = W • ((1 + Ev J * L) * Ev aA) + (1 + Ev J * L) * Ev aB - Ev aC := by
      rw [hg]; simp only [map_sub, map_add, map_smul, map_mul, map_one, hL]
    rw [e1] at hE
    have k1 : Ev aB - Ev aC = Ev (aB - aC) := (map_sub _ _ _).symm
    have x1 : aA = Ev aA + T * QA := hQA
    have x2 : aB = Ev aB + T * QB := hQB
    have x3 : aB - aC = Ev aB - Ev aC + T * QD := by rw [k1]; exact hQD
    have x4 : aC = Ev aC + T * QB - T * QD := by linear_combination x2 - x3
    rw [hg, hh]
    simp only [sm_def] at hE hJE ⊢
    generalize algebraMap ℝ (SB R N) W = w at *
    generalize algebraMap ℝ (SB R N) 2 = c2 at *
    generalize Ev J = J' at *
    generalize Ev aA = a' at *
    generalize Ev aB = b' at *
    generalize Ev aC = c' at *
    linear_combination (w * (1 + J * L)) * x1 + (1 + J * L) * x2 - x4 - hE + (w * L * a' + L * b') * hJE
  have nEA : ‖Ev aA‖ ≤ a := (Ev_nm _).trans nA1
  have nEB : ‖Ev aB‖ ≤ b := (Ev_nm _).trans nB1
  have WW : W * a ≤ W ^ 2 * a := mul_le_mul_of_nonneg_right (by nlinarith) a0
  have aW : a ≤ W * a := le_mul_of_one_le_left a0 W1
  have lb0 : 0 ≤ l * b := by positivity
  have Wa0 : 0 ≤ W ^ 2 * a := by positivity
  have nh : ‖h‖ ≤ (12 * K + 2) * (W ^ 2 * a + l * b + D) := by
    have h1 : ‖(1 + J * L) * QA - (2:ℝ) • (L * Ev aA)‖ ≤ 2 * (6 * K * (W * a)) + 2 * (1 * a) := by
      refine (norm_sub_le _ _).trans (add_le_add (nm_mul _ _ nR nQA') ?_)
      rw [two]; exact mul_le_mul_of_nonneg_left (nm_mul _ _ hL1 nEA) (by norm_num)
    have h2 : ‖L * (J * QB - (2:ℝ) • Ev aB)‖ ≤ l * (1 * (6 * K * b) + 2 * b) := by
      refine nm_mul _ _ le_rfl ((norm_sub_le _ _).trans (add_le_add (nm_mul _ _ nJ nQB') ?_))
      rw [two]; exact mul_le_mul_of_nonneg_left nEB (by norm_num)
    have h3 := norm_add₃_le (a := W • ((1 + J * L) * QA - (2:ℝ) • (L * Ev aA))) (b := L * (J * QB - (2:ℝ) • Ev aB)) (c := QD)
    rw [Wn] at h3
    have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ W)
    have h5 : W * (2 * (6 * K * (W * a)) + 2 * (1 * a)) = 12 * K * (W ^ 2 * a) + 2 * (W * a) := by ring
    have h6 : l * (1 * (6 * K * b) + 2 * b) = 6 * K * (l * b) + 2 * (l * b) := by ring
    have k1 : 0 ≤ K * (W ^ 2 * a) := by positivity
    have k2 : 0 ≤ K * (l * b) := by positivity
    have k3 : 0 ≤ K * D := by positivity
    calc ‖h‖ ≤ _ := h3
      _ ≤ (12 * K * (W ^ 2 * a) + 2 * (W * a)) + (6 * K * (l * b) + 2 * (l * b)) + K * (4 * D + 2 * (l * b)) :=
          add_le_add (add_le_add (h4.trans_eq h5) (h2.trans_eq h6)) nQD'
      _ ≤ _ := by linarith
  rw [hgT] at hDg
  obtain ⟨q0, hq0, nq0⟩ := g2 R N _ _ hDg e0
  set X := W ^ 2 * a + l * b + D with hX
  have X0 : 0 ≤ X := by positivity
  have ne : ‖ex 0 fA + ex 0 fB' - ex 0 fC‖ ≤ X := by
    rw [add_sub_assoc]
    refine (norm_add_le _ _).trans ?_
    have := ha 0 (by norm_num)
    have := hD 0 (by norm_num)
    linarith
  refine ⟨q0, QB, hq0, ?_, hQB, ?_, ?_⟩
  · refine nq0.trans ((mul_le_mul_of_nonneg_left (add_le_add nh ne) hK2.le).trans ?_)
    have k1 : 0 ≤ K2 * X := by positivity
    have k2 : 0 ≤ K * X := by positivity
    calc K2 * ((12 * K + 2) * X + X) = (K2 * (12 * K + 4)) * X - K2 * X := by ring
      _ ≤ (K2 * (12 * K + 4) + 6 * K + 2) * X := by linarith
  · refine nQB'.trans ?_
    have k1 : 0 ≤ K2 * (12 * K + 4) * b := by positivity
    linarith
  · have hE : W • ((1 + Ev J * L) * Ev aA) + (1 + Ev J * L) * Ev aB = 0 := by
      have : Ev g = W • ((1 + Ev J * L) * Ev aA) + (1 + Ev J * L) * Ev aB - Ev aC := by
        rw [hg]; simp only [map_sub, map_add, map_smul, map_mul, map_one, hL]
      rw [e1, e2, sub_zero] at this; exact this.symm
    have hB : Ev aB = -(W • ((1 + Ev J * L) * Ev aA)) - Ev J * (L * Ev aB) := by linear_combination hE
    have nEJ : ‖Ev J‖ ≤ 1 := (Ev_nm _).trans nJ
    have nER : ‖1 + Ev J * L‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      have := nm_mul (Ev J) L nEJ hL1
      linarith [nm_one (R := R) (N := N)]
    have h1 : ‖Ev aB‖ ≤ W * (2 * a) + 1 * (l * b) := by
      calc ‖Ev aB‖ = ‖-(W • ((1 + Ev J * L) * Ev aA)) - Ev J * (L * Ev aB)‖ := congrArg _ hB
        _ ≤ ‖W • ((1 + Ev J * L) * Ev aA)‖ + ‖Ev J * (L * Ev aB)‖ := by
            refine (norm_sub_le _ _).trans_eq ?_
            rw [norm_neg]
        _ ≤ _ := by
            refine add_le_add ?_ (nm_mul _ _ nEJ (nm_mul _ _ le_rfl nEB))
            rw [Wn]; exact mul_le_mul_of_nonneg_left (nm_mul _ _ nER nEA) (by linarith)
    refine h1.trans ?_
    have k1 : 0 ≤ (K2 * (12 * K + 4) + 6 * K) * (W * a + l * b) := by positivity
    linarith

end tay

end Laws1

namespace Laws1

section fold

open Par (fr)
variable {R : Rd fx} {N : ℕ}

section ev

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

theorem ez (z n : B) : evF z n ze = z := by
  change ∑' q : ℕ × ℕ, cf zeR q.1 q.2 • (z ^ q.1 * n ^ q.2) = z
  rw [tsum_eq_single (1, 0)]
  · rw [zeR, cf_mkF]; simp
  · rintro ⟨a, b⟩ h
    rw [zeR, cf_mkF, ite_eq_right, zero_smul]
    rintro ⟨h1, h2⟩; exact h (by simp only at h1 h2; rw [h1, h2])
theorem en (z n : B) : evF z n et = n := by
  change ∑' q : ℕ × ℕ, cf etR q.1 q.2 • (z ^ q.1 * n ^ q.2) = n
  rw [tsum_eq_single (0, 1)]
  · rw [etR, cf_mkF]; simp
  · rintro ⟨a, b⟩ h
    rw [etR, cf_mkF, ite_eq_right, zero_smul]
    rintro ⟨h1, h2⟩; exact h (by simp only at h1 h2; rw [h1, h2])
theorem evK {α : Type} [CommRing α] [Algebra ℝ α] (φ : α →ₐ[ℝ] B) (N : ℕ) (m : B) (hm : m ^ N = 0) (hN : 0 < N) (a : α) : evN φ N m hm (K0 a) = φ a := by
  rw [evN_apply, Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, K0, PowerSeries.coeff_zero_C]
  · intro k _ hk; rw [K0, PowerSeries.coeff_C, ite_eq_right hk, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hN) h
theorem radial (z n : B) : evF z n fx.b.ch = evF 1 (z * n) fx.b.ch := by
  change ∑' q : ℕ × ℕ, cf fx.b.ch.1 q.1 q.2 • (z ^ q.1 * n ^ q.2) = ∑' q : ℕ × ℕ, cf fx.b.ch.1 q.1 q.2 • (1 ^ q.1 * (z * n) ^ q.2)
  refine tsum_congr fun q => ?_
  by_cases h : q.1 = q.2
  · rw [h, one_pow, one_mul, mul_pow]
  · rw [fx.b.ch_rad _ _ h, zero_smul, zero_smul]

end ev

/-! ### The path in the sup algebra -/

def toS (R : Rd fx) : R.LP →ₐ[ℝ] SL R := LA.map (Algebra.ofId ℝ CI) 1 fun j c => by
  show om R.Ro R.ri j * pw 3 j * ‖algebraMap ℝ CI c‖ ≤ 1 * (om R.Ro R.ri j * pw 5 j * |c|)
  rw [norm_algebraMap', Real.norm_eq_abs, one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by rw [Real.one_le_sqrt]; linarith [abs_nonneg (j:ℝ)]) (by norm_num))
    ((om_laws R.ri_pos R.ri_le).1 j).le) (abs_nonneg _)
theorem toS_co (f : R.LP) (j : ℤ) : (toS R f).co j = algebraMap ℝ CI (f.co j) := map_co _ _ _ f j
theorem toS_nm (f : R.LP) : ‖toS R f‖ ≤ ‖f‖ := (map_nm (Algebra.ofId ℝ CI) 1 _ f).trans_eq (one_mul _)
theorem iL_toS (p : Par fx) (f : p.LP) : iL p.toRd (toS p.toRd f) = p.toPA 3 le_rfl f := LA.ext' fun j => by
  rw [iL_co, toS_co, Par.Ctx.toPA_co]
theorem iL_sgl (i : ℤ) (c : CI) : iL R (LA.sgl i c) = LA.sgl i c := map_sgl _ _ _ i c
def sr (N : ℕ) (ν : ℝ) (c : ℕ → R.LP) : SB R N := Tr.ser N fun k => ν ^ k • toS R (c k)
def phS (R : Rd fx) (N : ℕ) (ϖ ν : ℝ) (u : Pth R) : Mu Fld →ₐ[ℝ] SB R N :=
  Homs.evP N ϖ ν (LA.sgl 0 Par.xf) (LA.sgl 1 1) (LA.sgl (-1) 1) (fun k => toS R (u.l k)) (fun k => toS R (u.g k)) fun k => toS R (u.gi k)
theorem io_ph (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) : io p (phS p.toRd p.N p.ϖ p.ν u F) = p.ph u 3 le_rfl F := by
  refine (Homs.tmap_evP (iL p.toRd) 3 (iL_nm _) p.N p.ϖ p.ν _ _ _ _ _ _ F).trans ?_
  simp only [iL_sgl, iL_toS]; rfl
theorem cc_ph (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (q : Ix) (j : ℤ) : cc (phS p.toRd p.N p.ϖ p.ν u F) q j = p.h u F q j := by
  rw [← io_raw, io_ph]; rfl

/-! ### The jets -/

theorem ex0_dk (f : SB R N) : ex 0 (dk f) = ex 1 f := Tr.ext' fun q _ => by
  rw [ex_co, ex_co]; split_ifs
  · rw [dk_co]; simp
  · rfl
theorem ex1_dk (f : SB R N) : ex 1 (dk f) = (2:ℝ) • ex 2 f := Tr.ext' fun q _ => by
  rw [ex_co, Tr.co_smul, ex_co]; split_ifs
  · rw [dk_co]; norm_num
  · rw [smul_zero]
def rS (ϖ : ℝ) (L : SB R N) : SB R N := 1 + fB jf * (L + Tr.k1 N ϖ)
theorem ex0_rS (ϖ : ℝ) {L : SB R N} (hL : Fr L) (f : SB R N) : ex 0 (rS ϖ L * f) = (1 + fB jf * L) * ex 0 f := by
  have : rS ϖ L * f = (1 + fB jf * L) * f + Tr.k1 N ϖ * (fB jf * f) := by unfold rS; ring
  rw [this, map_add, ex0_k1, add_zero, ex_free 0 (by norm_num) (Fr.one.add ((Fr.fB _).mul hL))]
theorem ex1_rS (ϖ : ℝ) {L : SB R N} (hL : Fr L) (f : SB R N) : ex 1 (rS ϖ L * f) = (1 + fB jf * L) * ex 1 f + ϖ • (fB jf * ex 0 f) := by
  have : rS ϖ L * f = (1 + fB jf * L) * f + Tr.k1 N ϖ * (fB jf * f) := by unfold rS; ring
  rw [this, map_add, ex1_k1, ex_free 1 (by norm_num) (Fr.one.add ((Fr.fB _).mul hL)), ex_free 0 (by norm_num) (Fr.fB _)]
theorem Jets_of {ϖ : ℝ} (hϖ : 0 < ϖ) {L f : SB R N} (hL : Fr L)
    (h : ∀ q : Ix, q.1 + q.2.1 < 2 → ∀ j, ∀ x ∈ Ioo (0:ℝ) 1, ∃ D : ℝ, HasDerivAt (fr (cc f q j)) D x ∧
      ϖ * (x * (1 - x)) * D = fr (cc (rS ϖ L * dk f) q j) x) : Jets ϖ L f := by
  have main : ∀ i < 2, ∀ g : SB R N, Fr g → (∀ q : Ix, ∀ j, cc g q j = ϖ⁻¹ • cc (ex i (rS ϖ L * dk f)) q j) → DD (ex i f) g :=
    fun i hi g hg h1 q j x hx => by
    by_cases hq : q.1 = 0 ∧ q.2.1 = 0
    · obtain ⟨D, hD, h2⟩ := h (i, 0, q.2.2) (by show i + 0 < 2; omega) j x hx
      have e1 : cc (ex i f) q j = cc f (i, 0, q.2.2) j := by rw [ex_cc, ite_eq_left hq]
      rw [e1, h1 q j, ex_cc, ite_eq_left hq]
      refine ⟨D, hD, ?_⟩
      show _ = ϖ⁻¹ * fr (cc (rS ϖ L * dk f) (i, 0, q.2.2) j) x
      rw [← h2]; field_simp
    · have e1 : ∀ g : SB R N, Fr g → cc g q j = 0 := fun g hg => by unfold cc; rw [hg.co hq]; rfl
      rw [e1 _ (Fr.ex i f), e1 g hg]
      exact ⟨0, hasDerivAt_const x 0, by rw [mul_zero]; rfl⟩
  have hR : Fr (1 + fB jf * L) := Fr.one.add ((Fr.fB _).mul hL)
  refine ⟨main 0 (by norm_num) _ ((hR.mul (Fr.ex 1 f)).smul _) fun q j => ?_, main 1 (by norm_num) _ ?_ fun q j => ?_⟩
  · rw [ex0_rS ϖ hL, ex0_dk]; rfl
  · exact (((hR.mul (Fr.ex 2 f)).smul _).smul _).add ((Fr.fB _).mul (Fr.ex 1 f))
  · rw [ex1_rS ϖ hL, ex1_dk, ex0_dk, ← cc_smul]
    congr 1
    have h2 : ϖ⁻¹ • (ϖ • (fB jf * ex 1 f)) = fB jf * ex 1 f := by rw [smul_smul, inv_mul_cancel₀ hϖ.ne', one_smul ℝ]
    have h3 : (1 + fB jf * L) * ((2:ℝ) • ex 2 f) = (2:ℝ) • ((1 + fB jf * L) * ex 2 f) := by simp only [sm_def]; ring
    rw [h3, smul_add, h2]
theorem io_co (p : Par fx) (f : SB p.toRd p.N) (q : Ix) : (io p f).co q = iL p.toRd (f.co q) := Homs.tmap_co (iL p.toRd) 3 (iL_nm _) f q
theorem io_dk (p : Par fx) (f : SB p.toRd p.N) : io p (dk f) = dk (io p f) := Tr.ext' fun q _ => by
  rw [dk_co, io_co, io_co, dk_co, map_smul]
theorem io_fB (p : Par fx) (f : CI) : io p (fB f) = p.fn 3 le_rfl f :=
  (Homs.tmap_cst (iL p.toRd) 3 (iL_nm _) _).trans (by rw [iL_sgl]; rfl)
theorem io_rS (p : Par fx) (u : Pth p.toRd) : io p (rS p.ϖ (sr p.N p.ν u.l)) = p.rd u 3 le_rfl := by
  have a2 : io p (sr p.N p.ν u.l) = Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.l k) :=
    (Homs.tmap_ser (iL p.toRd) 3 (iL_nm _) _).trans (by simp only [map_smul, iL_toS])
  have a3 : io p (Tr.k1 p.N p.ϖ) = Tr.k1 p.N p.ϖ := Homs.tmap_k1 _ _ _ _
  unfold rS
  rw [map_add, map_one, map_mul, map_add, io_fB, a2, a3]; rfl
theorem jetsP (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) : Jets p.ϖ (sr p.N p.ν u.l) (phS p.toRd p.N p.ϖ p.ν u F) := by
  refine Jets_of p.ϖpos (Fr.ser _) fun q hq j x hx => ?_
  obtain ⟨D, h1, h2⟩ := jet_x p u F q hq j x hx
  rw [cc_ph]
  refine ⟨D, h1, h2.trans (congrArg (fun c => fr c x) ?_)⟩
  rw [← io_raw, map_mul, io_rS, io_dk, io_ph]; rfl
theorem Jets.tw {ϖ : ℝ} {L f : SB R N} (h : Jets ϖ L f) (c : ℝ) (i : ℤ) : Jets ϖ L (c • (Tr.cst N (LA.sgl i 1) * f)) := by
  have e : ∀ k ≤ 2, ex k (c • (Tr.cst N (LA.sgl i 1) * f)) = c • (Tr.cst N (LA.sgl i 1) * ex k f) := fun k hk => by
    rw [map_smul, ex_free k hk (Fr.cst _)]
  refine ⟨?_, ?_⟩
  · rw [e 0 (by norm_num), e 1 (by norm_num)]
    convert (h.j0.shift i).smul c using 1
    simp only [sm_def]; ring
  · rw [e 1 (by norm_num), e 2 (by norm_num)]
    convert (h.j1.shift i).smul c using 1
    simp only [sm_def]; ring

/-- `ϖ = 1`, and the path `0`. -/
def p1 (p : Par fx) : Par fx := { p with ϖ := 1, ϖpos := one_pos, ϖle := le_rfl }
def u0 (R : Rd fx) : Pth R := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun n => by simp, fun n j _ => ⟨rfl, rfl, rfl⟩⟩
theorem sr0 (ν : ℝ) : (sr N ν (fun _ => 0) : SB R N) = 0 := Tr.ext' fun q _ => by
  simp only [sr, Tr.ser, map_zero, smul_zero, ite_self]; rfl

/-! ### Norms of the path -/

theorem nm_ts (q0 : Ix) (d : SL R) : ‖(Tr.sgl q0 d : SB R N)‖ ≤ ‖d‖ := by
  show ∑ q ∈ liveS N, ‖(Tr.sgl q0 d : SB R N).co q‖ ≤ _
  calc _ ≤ ∑ q ∈ liveS N, if q = q0 then ‖d‖ else 0 := Finset.sum_le_sum fun q _ => by
        by_cases h : q = q0
        · rw [ite_eq_left h]; simp only [Tr.sgl]
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
        · rw [ite_eq_right h]; simp [Tr.sgl, h]
    _ ≤ _ := by
        rw [Finset.sum_ite_eq']; split_ifs
        · exact le_rfl
        · exact norm_nonneg _
theorem sr_nm (p : Par fx) (u : Pth p.toRd) (c : ℕ → p.LP) (h : ∀ k, ‖c k‖ₑ ≤ ‖u.l k‖ₑ + ‖u.g k‖ₑ + ‖u.gi k‖ₑ) :
    ENNReal.ofReal ‖(sr p.N p.ν c : SB p.toRd p.N)‖ ≤ p.pN u := by
  have h1 : ‖(sr p.N p.ν c : SB p.toRd p.N)‖ ≤ ∑ k ∈ Finset.range p.N, p.ν ^ k * ‖c k‖ := by
    unfold sr; rw [ser_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (nm_ts _ _).trans ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg p.νnn _)]
    exact mul_le_mul_of_nonneg_left (toS_nm _) (pow_nonneg p.νnn _)
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (pow_nonneg p.νnn _) (norm_nonneg _)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.ofReal_mul (pow_nonneg p.νnn _), ofReal_norm_eq_enorm]
  exact mul_le_mul' le_rfl (h k)

theorem sm2 {A : Type} [CommRing A] [Algebra ℝ A] (a b : A) (c d : ℝ) : (c • a) * (d • b) = (c * d) • (a * b) := by
  simp only [Algebra.smul_def, map_mul]; ring
theorem ser_mul (c d : ℕ → SL R) : (Tr.ser N c * Tr.ser N d : SB R N) = Tr.ser N fun k => ∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, c y.1 * d y.2 := by
  refine Tr.ext' fun q hq => ?_
  by_cases h : q.1 = 0 ∧ q.2.1 = 0
  · obtain ⟨a, b, k⟩ := q
    simp only at h; obtain ⟨rfl, rfl⟩ := h
    have es : ∀ (e : ℕ → SL R) (i : ℕ), i < N → (Tr.ser N e : SB R N).co (0, 0, i) = e i := fun e i hi => ite_eq_left ⟨rfl, rfl, hi⟩
    rw [Tr.co_mul _ _ _ hq, anti_free 0 k (fun x => (Tr.ser N c : SB R N).co x.1 * (Tr.ser N d : SB R N).co x.2) fun x hx => by
      show _ * _ = _; rw [(Fr.ser c).co hx, zero_mul], es _ k hq.2]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hy
    have h2 : k < N := hq.2
    show (Tr.ser N c : SB R N).co (0, 0, y.1) * (Tr.ser N d : SB R N).co (0, 0, y.2) = _
    rw [es _ _ (by omega), es _ _ (by omega)]
  · rw [((Fr.ser c).mul (Fr.ser d)).co h, (Fr.ser _).co h]
theorem g_inv (ν : ℝ) (u : Pth R) : (1 + sr N ν u.g : SB R N) * (1 + sr N ν u.gi) = 1 := by
  have h : (sr N ν u.g + sr N ν u.gi + sr N ν u.g * sr N ν u.gi : SB R N) = 0 := by
    unfold sr; rw [ser_mul]
    refine Tr.ext' fun q _ => ?_
    rw [Tr.co_add, Tr.co_add]
    by_cases h : q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N
    · simp only [Tr.ser, ite_eq_left h]
      have h1 := congrArg (toS R) (u.inv q.2.2)
      rw [map_add, map_add, map_sum, map_zero] at h1
      have h2 : ∑ y ∈ Finset.HasAntidiagonal.antidiagonal q.2.2, ν ^ y.1 • toS R (u.g y.1) * ν ^ y.2 • toS R (u.gi y.2) =
          ν ^ q.2.2 • ∑ y ∈ Finset.HasAntidiagonal.antidiagonal q.2.2, toS R (u.g y.1 * u.gi y.2) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hy, pow_add, map_mul]
        exact sm2 _ _ _ _
      rw [h2, ← smul_add, ← smul_add, h1, smul_zero]; rfl
    · simp only [Tr.ser, ite_eq_right h, add_zero]; rfl
  linear_combination h

/-! ### Algebra of the path -/

theorem sgl_dead {i : Ix} (h : ¬ live N i) (d : SL R) : (Tr.sgl i d : SB R N) = 0 := Tr.ext' fun q _ => by
  show ite _ _ _ = _; rw [ite_eq_right (fun h' : q = i ∧ live N q => h (h'.1 ▸ h'.2))]; rfl
theorem k2_cube (ϖ : ℝ) : (Tr.k2 N ϖ : SB R N) ^ 3 = 0 := by
  rw [pow_succ, pow_two]; unfold Tr.k2
  rw [Tr.sgl_mul, Tr.sgl_mul]; exact sgl_dead (fun h => absurd h.1 (by norm_num)) _
def IK (ϖ : ℝ) : SB R N := 1 - Tr.k2 N ϖ + Tr.k2 N ϖ ^ 2
theorem IK_mul (ϖ : ℝ) : (1 + Tr.k2 N ϖ : SB R N) * IK ϖ = 1 := by unfold IK; linear_combination k2_cube (R := R) (N := N) ϖ
theorem cs_mul (i j : ℤ) : (Tr.cst N (LA.sgl i 1) * Tr.cst N (LA.sgl j 1) : SB R N) = Tr.cst N (LA.sgl (i + j) 1) := by
  unfold Tr.cst; rw [Tr.sgl_mul, LA.sgl_mul, mul_one]; rfl

theorem path_alg {A : Type} [CommRing A] {s si k I g gi r z n : A} (h1 : s * si = 1) (h2 : (1 + k) * I = 1) (h3 : (1 + g) * (1 + gi) = 1)
    (hz : z = si * I * (1 + gi)) (hn : n = r * s * (1 + k) * (1 + g)) : z * n = r ∧ si ^ 2 * (z - n) ^ 2 = (1 + k) ^ 2 * (1 + g) ^ 2 * (z ^ 2 - r) ^ 2 := by
  have e : s * (1 + k) * (1 + g) * z = 1 := by
    rw [hz]; linear_combination ((1 + k) * I * (1 + g) * (1 + gi)) * h1 + ((1 + g) * (1 + gi)) * h2 + h3
  have a1 : z * n = r := by rw [hn]; linear_combination r * e
  refine ⟨a1, ?_⟩
  have a2 : z - n = s * (1 + k) * (1 + g) * (z ^ 2 - r) := by rw [hn]; linear_combination (-z) * e
  rw [a2]; linear_combination ((1 + k) ^ 2 * (1 + g) ^ 2 * (z ^ 2 - r) ^ 2 * (s * si + 1)) * h1

def zS (R : Rd fx) (N : ℕ) (ϖ ν : ℝ) (u : Pth R) : SB R N := Tr.zP N ϖ (LA.sgl (-1) 1) fun k => ν ^ k • toS R (u.gi k)
def nS (R : Rd fx) (N : ℕ) (ϖ ν : ℝ) (u : Pth R) : SB R N := Tr.nP N ϖ (LA.sgl 0 Par.xf) (LA.sgl 1 1) (fun k => ν ^ k • toS R (u.l k)) fun k => ν ^ k • toS R (u.g k)
/-- `r = x + x (1-x) (ℓ + ϖ κ₁)`. -/
def rr (ϖ : ℝ) (L : SB R N) : SB R N := fB Par.xf + fB (Par.xf * (1 - Par.xf)) * (L + Tr.k1 N ϖ)
theorem phS_K (hN : 0 < N) (ϖ ν : ℝ) (u : Pth R) (a : Fld) : phS R N ϖ ν u (K0 a) = evF (zS R N ϖ ν u) (nS R N ϖ ν u) a := evK _ N (Tr.km N ν) (Tr.km_pow _ _) hN a
theorem rP_eq (ϖ ν : ℝ) (u : Pth R) : (Tr.rP N ϖ (LA.sgl 0 Par.xf) (fun k => ν ^ k • toS R (u.l k)) : SB R N) = rr ϖ (sr N ν u.l) := by
  have e1 : (1 - LA.sgl 0 Par.xf : SL R) = LA.sgl 0 (1 - Par.xf) := LA.ext' fun i => by
    rw [sub_eq_add_neg]
    show (LA.sgl 0 (1 : CI) : SL R).co i + -(LA.sgl 0 Par.xf : SL R).co i = _
    by_cases hi : i = 0 <;> simp [LA.sgl, hi, sub_eq_add_neg]
  unfold Tr.rP; rw [e1, LA.sgl_mul, add_zero]; rfl
theorem path (ϖ ν : ℝ) (u : Pth R) : zS R N ϖ ν u * nS R N ϖ ν u = rr ϖ (sr N ν u.l) ∧
    Tr.cst N (LA.sgl (-2) 1) * (zS R N ϖ ν u - nS R N ϖ ν u) ^ 2 =
      (1 + Tr.k2 N ϖ) ^ 2 * (1 + sr N ν u.g) ^ 2 * (zS R N ϖ ν u ^ 2 - rr ϖ (sr N ν u.l)) ^ 2 ∧
    zS R N ϖ ν u ^ 2 = Tr.cst N (LA.sgl (-2) 1) * ((IK ϖ * IK ϖ) * ((1 + sr N ν u.gi) * (1 + sr N ν u.gi))) := by
  have h1 : (Tr.cst N (LA.sgl 1 1) * Tr.cst N (LA.sgl (-1) 1) : SB R N) = 1 := cs_mul 1 (-1)
  have h4 : (Tr.cst N (LA.sgl (-2) 1) : SB R N) = Tr.cst N (LA.sgl (-1) 1) ^ 2 := by rw [pow_two, cs_mul]; rfl
  have hz : zS R N ϖ ν u = Tr.cst N (LA.sgl (-1) 1) * IK ϖ * (1 + sr N ν u.gi) := rfl
  have hn : nS R N ϖ ν u = rr ϖ (sr N ν u.l) * Tr.cst N (LA.sgl 1 1) * (1 + Tr.k2 N ϖ) * (1 + sr N ν u.g) := by rw [← rP_eq]; rfl
  obtain ⟨a, b⟩ := path_alg h1 (IK_mul ϖ) (g_inv ν u) hz hn
  refine ⟨a, by rw [h4]; exact b, ?_⟩
  rw [h4, hz]; ring

/-! ### Bounds of the path -/

theorem sm_sub (c : ℝ) (f g : SB R N) : c • f - c • g = c • (f - g) := by simp only [sm_def]; ring
theorem nm_add (f g : SB R N) {a b : ℝ} (hf : ‖f‖ ≤ a) (hg : ‖g‖ ≤ b) : ‖f + g‖ ≤ a + b := (norm_add_le _ _).trans (add_le_add hf hg)
theorem nm_sub (f g : SB R N) {a b : ℝ} (hf : ‖f‖ ≤ a) (hg : ‖g‖ ≤ b) : ‖f - g‖ ≤ a + b := (norm_sub_le _ _).trans (add_le_add hf hg)
theorem nm_sm (c : ℝ) (f : SB R N) {a : ℝ} (hf : ‖f‖ ≤ a) : ‖c • f‖ ≤ |c| * a := by
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)
theorem nm_cs2 (R : Rd fx) (N : ℕ) : ‖(Tr.cst N (LA.sgl (-2) 1) : SB R N)‖ ≤ 12 / fx.θ * R.Ro⁻¹ ∧ ‖(Tr.cst N (LA.sgl (-2) 1) : SB R N)‖ ≤ 2 := by
  have h := nm_sgl (R := R) (N := N) (0, 0, 0) (-2) 1
  have hr : 2 ≤ R.ri := by have := R.Zge; unfold Rd.ri; linarith
  have h0 : 0 < R.ri := R.ri_pos
  have e1 : om R.Ro R.ri (-2) = (R.ri ^ 2)⁻¹ := by
    unfold om; rw [ite_eq_right (by norm_num)]; exact zpow_neg _ _ |>.trans (by norm_cast)
  have e2 : pw 3 (-2) ≤ 8 := by
    have : Real.sqrt (1 + |((-2:ℤ):ℝ)|) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc pw 3 (-2) ≤ 2 ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 3
      _ = 8 := by norm_num
  have e3 : ‖(1 : CI)‖ = 1 := norm_one
  rw [e1, e3, mul_one] at h
  have e4 : (R.ri ^ 2)⁻¹ * pw 3 (-2) ≤ 4 * R.ri⁻¹ := by
    calc _ ≤ (R.ri ^ 2)⁻¹ * 8 := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ ≤ _ := by
        rw [show (R.ri ^ 2)⁻¹ * 8 = 4 * R.ri⁻¹ * (2 * R.ri⁻¹) by rw [pow_two, mul_inv]; ring]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [← div_eq_mul_inv, div_le_one h0]; exact hr
  refine ⟨(h.trans e4).trans (le_of_eq ?_), (h.trans e4).trans ?_⟩
  · unfold Rd.ri Rd.Z; rw [inv_div, div_eq_mul_inv, mul_inv]; ring
  · have : R.ri⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hr
    linarith
theorem nm_xf : ‖Par.xf‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
  show |(x:ℝ)| ≤ 1; exact abs_le.2 ⟨by linarith [x.2.1], x.2.2⟩
theorem nm_xf' : ‖Par.xf * (1 - Par.xf)‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
  show |(x:ℝ) * (1 - x)| ≤ 1; exact abs_le.2 ⟨by nlinarith [x.2.1, x.2.2], by nlinarith [x.2.1, x.2.2]⟩
theorem nm_rr {ϖ : ℝ} (h0 : 0 ≤ ϖ) (h1 : ϖ ≤ 1) {L : SB R N} (hL : ‖L‖ ≤ 1) : ‖rr ϖ L‖ ≤ 3 := by
  have := nm_add _ _ ((nm_fB (R := R) (N := N) Par.xf).trans nm_xf) (nm_mul _ _ ((nm_fB (R := R) (N := N) (Par.xf * (1 - Par.xf))).trans nm_xf')
    (nm_add L _ hL ((nm_k1 h0).trans h1)))
  exact this.trans (by norm_num)
theorem nm_IK {ϖ : ℝ} (h0 : 0 ≤ ϖ) (h1 : ϖ ≤ 1) : ‖(IK ϖ : SB R N)‖ ≤ 3 := by
  have hk := (nm_k2 (R := R) (N := N) h0).trans h1
  have := nm_add _ _ (nm_sub _ _ (nm_one (R := R) (N := N)) hk) (nm_mul _ _ hk hk)
  unfold IK; rw [pow_two]; exact this.trans (by norm_num)
theorem nm_z2 {ϖ ν : ℝ} (h0 : 0 ≤ ϖ) (h1 : ϖ ≤ 1) (u : Pth R) (hg : ‖(sr N ν u.gi : SB R N)‖ ≤ 1) :
    ‖zS R N ϖ ν u ^ 2‖ ≤ 432 / fx.θ * R.Ro⁻¹ ∧ ‖zS R N ϖ ν u ^ 2‖ ≤ 72 := by
  rw [(path ϖ ν u).2.2]
  have hI := nm_IK (R := R) (N := N) h0 h1
  have h2 := nm_add _ _ (nm_one (R := R) (N := N)) hg
  have h3 := nm_mul _ _ (nm_mul _ _ hI hI) (nm_mul _ _ h2 h2)
  exact ⟨(nm_mul _ _ (nm_cs2 R N).1 h3).trans (le_of_eq (by ring)), (nm_mul _ _ (nm_cs2 R N).2 h3).trans (by norm_num)⟩

/-- `Y = y/ς²` on the family. -/
theorem Y_bd (hN : 0 < N) {ϖ ν : ℝ} (h0 : 0 ≤ ϖ) (h1 : ϖ ≤ 1) (u : Pth R) (hl : ‖(sr N ν u.l : SB R N)‖ ≤ 1) (hg : ‖(sr N ν u.g : SB R N)‖ ≤ 1)
    (hi : ‖(sr N ν u.gi : SB R N)‖ ≤ 1) : ‖Tr.cst N (LA.sgl (-2) 1) * phS R N ϖ ν u (K0 yF)‖ ≤ 22500 := by
  have e : Tr.cst N (LA.sgl (-2) 1) * phS R N ϖ ν u (K0 yF) = (-1 / 4 : ℝ) • (((1 + Tr.k2 N ϖ) * (1 + Tr.k2 N ϖ)) * ((1 + sr N ν u.g) * (1 + sr N ν u.g)) *
      ((zS R N ϖ ν u ^ 2 - rr ϖ (sr N ν u.l)) * (zS R N ϖ ν u ^ 2 - rr ϖ (sr N ν u.l)))) := by
    rw [phS_K hN, yF, map_smul, map_pow, map_sub, ez, en]
    have := (path (N := N) ϖ ν u).2.1
    simp only [sm_def]
    linear_combination (algebraMap ℝ (SB R N) (-1 / 4)) * this
  rw [e]
  have a1 := nm_add _ _ (nm_one (R := R) (N := N)) ((nm_k2 (R := R) (N := N) h0).trans h1)
  have a2 := nm_add _ _ (nm_one (R := R) (N := N)) hg
  have a3 := nm_sub _ _ (nm_z2 h0 h1 u hi).2 (nm_rr h0 h1 hl)
  refine (nm_sm _ _ (nm_mul _ _ (nm_mul _ _ (nm_mul _ _ a1 a1) (nm_mul _ _ a2 a2)) (nm_mul _ _ a3 a3))).trans (le_of_eq ?_)
  rw [abs_of_neg (by norm_num)]; norm_num

/-- The radial function `χ₀`. -/
theorem P_bd (F : Fld) : ∃ K : ℝ, 0 < K ∧ ∀ (R : Rd fx) (N : ℕ) (r r0 : SB R N), ‖r‖ ≤ 3 → ‖r0‖ ≤ 3 →
    ‖evF 1 r F‖ ≤ K ∧ ‖evF 1 r F - evF 1 r0 F‖ ≤ K * ‖r - r0‖ := by
  have hs : Summable fun q : ℕ × ℕ => |cf F.1 q.1 q.2| * 6 ^ (q.1 + q.2) := (show FinE F.1 from F.2).2 6
  have hK : 0 ≤ ∑' q : ℕ × ℕ, |cf F.1 q.1 q.2| * (6:ℝ) ^ (q.1 + q.2) := tsum_nonneg fun q => by positivity
  refine ⟨(∑' q : ℕ × ℕ, |cf F.1 q.1 q.2| * 6 ^ (q.1 + q.2)) + 1, by linarith, fun R N r r0 hr hr0 => ?_⟩
  have pb : ∀ s : SB R N, ‖s‖ ≤ 3 → ∀ b : ℕ, ‖s ^ b‖ ≤ 3 ^ b := fun s hs b => by
    induction b with
    | zero => rw [pow_zero, pow_zero]; exact nm_one
    | succ b ih => rw [pow_succ, pow_succ]; exact nm_mul _ _ ih hs
  have pd : ∀ b : ℕ, ‖r ^ b - r0 ^ b‖ ≤ 6 ^ b * ‖r - r0‖ := fun b => by
    induction b with
    | zero => rw [pow_zero, pow_zero, sub_self, norm_zero]; positivity
    | succ b ih =>
      have e : r ^ (b + 1) - r0 ^ (b + 1) = r * (r ^ b - r0 ^ b) + (r - r0) * r0 ^ b := by ring
      rw [e]
      refine (nm_add _ _ (nm_mul _ _ hr ih) (nm_mul _ _ le_rfl (pb r0 hr0 b))).trans ?_
      have h1 : (3:ℝ) ^ b ≤ 6 ^ b := pow_le_pow_left₀ (by norm_num) (by norm_num) b
      have h2 := norm_nonneg (r - r0)
      rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right h1 h2, mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 6) b) h2]
  have h6 : ∀ a b : ℕ, (6:ℝ) ^ b ≤ 6 ^ (a + b) := fun a b => pow_le_pow_right₀ (by norm_num) (by omega)
  have hsm : ∀ s : SB R N, Summable fun q : ℕ × ℕ => cf F.1 q.1 q.2 • ((1 : SB R N) ^ q.1 * s ^ q.2) := fun s => ((evR_laws (1 : SB R N) s).2.2.2 F.1 F.2).of_norm
  constructor
  · change ‖∑' q : ℕ × ℕ, cf F.1 q.1 q.2 • ((1 : SB R N) ^ q.1 * r ^ q.2)‖ ≤ _
    refine (tsum_of_norm_bounded hs.hasSum fun q => ?_).trans (by linarith)
    rw [one_pow, one_mul]
    refine nm_sm _ _ ((pb r hr _).trans ((pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (h6 q.1 q.2)))
  · change ‖∑' q : ℕ × ℕ, cf F.1 q.1 q.2 • ((1 : SB R N) ^ q.1 * r ^ q.2) - ∑' q : ℕ × ℕ, cf F.1 q.1 q.2 • ((1 : SB R N) ^ q.1 * r0 ^ q.2)‖ ≤ _
    rw [← (hsm r).tsum_sub (hsm r0)]
    refine (tsum_of_norm_bounded (hs.hasSum.mul_right ‖r - r0‖) fun q => ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    rw [one_pow, one_mul, one_mul, sm_sub, mul_assoc]
    exact nm_sm _ _ ((pd q.2).trans (mul_le_mul_of_nonneg_right (h6 q.1 q.2) (norm_nonneg _)))

end fold

end Laws1

namespace Laws1

section fold

open Par (fr)
variable {R : Rd fx} {N : ℕ}

/-! ### Comparison with `m` -/

theorem sm_add (c : ℝ) (f g : SB R N) : c • f + c • g = c • (f + g) := by simp only [sm_def]; ring
theorem dg_ph (ϖ ν : ℝ) (h0 : 0 ≤ ϖ) (h1 : ϖ ≤ 1) (u : Pth R) (F : Mu Fld) : Homs.dg ϖ ϖ 1 (phS R N 1 ν u F) = phS R N ϖ ν u F := by
  have h := Homs.dg_evP N 1 ν (LA.sgl 0 Par.xf : SL R) (LA.sgl 1 1) (LA.sgl (-1) 1) (fun k => toS R (u.l k)) (fun k => toS R (u.g k))
    (fun k => toS R (u.gi k)) ϖ 1 (abs_le.2 ⟨by linarith, h1⟩) (by norm_num) F
  rw [mul_one, one_mul] at h; exact h
theorem ex_dg (ϖ : ℝ) (i : ℕ) (f : SB R N) : ex i (Homs.dg ϖ ϖ 1 f) = ϖ ^ i • ex i f := Tr.ext' fun q _ => by
  rw [ex_co, Tr.co_smul, ex_co]; split_ifs
  · rw [Homs.dg_co]; simp
  · rw [smul_zero]
theorem ex_k2 (i : ℕ) (ϖ : ℝ) (h : SB R N) : ex i (Tr.k2 N ϖ * h) = 0 := Tr.ext' fun q hq => by
  rw [ex_co]; split_ifs with h1
  · by_cases hl : live N (i, 0, q.2.2)
    · rw [Tr.co_mul _ _ _ hl]
      refine Finset.sum_eq_zero fun x hx => ?_
      obtain ⟨-, h2, -⟩ := Homs.anti.1 hx
      have : (Tr.k2 N ϖ : SB R N).co x.1 = 0 := by
        show ite _ _ _ = _; rw [ite_eq_right]; rintro ⟨h3, -⟩; rw [h3] at h2; simp at h2
      rw [this, zero_mul]
    · exact (Tr.k2 N ϖ * h).van _ hl
  · rfl
theorem ex_IK (i : ℕ) (ϖ : ℝ) (h : SB R N) : ex i (IK ϖ ^ 2 * h) = ex i h := by
  have : IK ϖ ^ 2 * h = h + Tr.k2 N ϖ * ((-1 + Tr.k2 N ϖ) * (2 - Tr.k2 N ϖ + Tr.k2 N ϖ ^ 2) * h) := by unfold IK; ring
  rw [this, map_add, ex_k2, add_zero]
theorem ex0_Eq1 {f g : SB R N} (h : Eq1 f g) : ex 0 f = ex 0 g := Tr.ext' fun q _ => by
  rw [ex_co, ex_co]; split_ifs
  · exact h _ (by norm_num)
  · rfl
theorem k1_mul (i : ℕ) (c : SL R) {g : SB R N} (hg : Fr g) (q : Ix) (hq : live N q) :
    (Tr.sgl (i, 0, 0) c * g).co q = if q.1 = i ∧ q.2.1 = 0 then c * g.co (0, 0, q.2.2) else 0 := by
  split_ifs with h
  · have e : q = ((i, 0, 0) : Ix) + (0, 0, q.2.2) := Prod.ext (by simp [h.1]) (Prod.ext (by simp [h.2]) (by simp))
    have := tr_sgl_mul (i, 0, 0) c g (0, 0, q.2.2) (by rw [← e]; exact hq)
    rw [← e] at this; exact this
  · rw [Tr.co_mul _ _ _ hq]
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨h1, h2, -⟩ := Homs.anti.1 hx
    by_cases h3 : x.1 = (i, 0, 0)
    · rw [hg.co (q := x.2), mul_zero]
      rintro ⟨h4, h5⟩
      rw [h3] at h1 h2
      exact h ⟨by simp only at h1; omega, by simp only at h2; omega⟩
    · have : (Tr.sgl (i, 0, 0) c : SB R N).co x.1 = 0 := ite_eq_right fun h' => h3 h'.1
      rw [this, zero_mul]
theorem kap (ϖ : ℝ) (f : SB R N) : Homs.dg ϖ ϖ 1 (Homs.dg 1 0 1 f) = ex 0 f + Tr.k1 N ϖ * ex 1 f + (Tr.k1 N ϖ * Tr.k1 N ϖ) * ex 2 f := by
  have e : (Tr.k1 N ϖ * Tr.k1 N ϖ : SB R N) = Tr.sgl (2, 0, 0) (algebraMap ℝ (SL R) (ϖ ^ 2)) := by
    unfold Tr.k1; rw [Tr.sgl_mul, ← map_mul, ← pow_two]; rfl
  refine Tr.ext' fun q hq => ?_
  rw [e, Tr.co_add, Tr.co_add, ex_co]
  unfold Tr.k1
  rw [k1_mul 1 _ (Fr.ex 1 f) q hq, k1_mul 2 _ (Fr.ex 2 f) q hq, Homs.dg_co, Homs.dg_co]
  obtain ⟨a, b, k⟩ := q
  have hl : a + b < 3 := hq.1
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [ex_co, Algebra.smul_def]
  · have hb' : b ≠ 0 := by omega
    simp [hb']
theorem dg_small {ϖ : ℝ} (h0 : 0 ≤ ϖ) (h1 : ϖ ≤ 1) {y : SB R N} (hy : ex 0 y = 0) : ‖Homs.dg ϖ ϖ 1 y‖ ≤ ϖ * ‖y‖ := by
  show ∑ q ∈ liveS N, ‖(Homs.dg ϖ ϖ 1 y).co q‖ ≤ ϖ * ∑ q ∈ liveS N, ‖y.co q‖
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Homs.dg_co]
  by_cases h : q.1 = 0 ∧ q.2.1 = 0
  · have h2 := congrArg (fun f : SB R N => f.co q) hy
    simp only [ex_co, ite_eq_left h] at h2
    rw [show ((0, 0, q.2.2) : Ix) = q from Prod.ext h.1.symm (Prod.ext h.2.symm rfl)] at h2
    rw [h2]; show ‖_ • (0 : SL R)‖ ≤ ϖ * ‖(0 : SL R)‖
    rw [smul_zero, norm_zero, mul_zero]
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [one_pow, mul_one, ← pow_add, Real.norm_of_nonneg (pow_nonneg h0 _)]
    exact pow_le_of_le_one h0 h1 fun h3 => h ⟨by omega, by omega⟩
theorem JJ_io (p : Par fx) {f : SB p.toRd p.N} (h : ex 0 f = 0) : p.JJ (io p f) := fun q h1 h2 => by
  have h3 := congrArg (fun f : SB p.toRd p.N => f.co q) h
  simp only [ex_co, ite_eq_left (And.intro h1 h2)] at h3
  rw [show ((0, 0, q.2.2) : Ix) = q from Prod.ext h1.symm (Prod.ext h2.symm rfl)] at h3
  rw [io_co, h3]; exact map_zero _

theorem Lp (fx : Fx) : 0 < fx.Λ ∧ 0 < Analytic.M fx.t fx.ρs := by
  have ha : 0 < Analytic.Amp fx.t := by
    have := Real.sqrt_pos.2 fx.ht.1
    unfold Analytic.Amp Analytic.lam; positivity
  obtain ⟨_, _, _, hG, _⟩ := Analytic.profile_facts' fx.ht
  have hM : 0 < Analytic.M fx.t fx.ρs := mul_pos (pow_pos fx.hs.1 2) (hG _ ⟨fx.hs.1.le, fx.hs.2⟩)
  exact ⟨div_pos (mul_pos ha hM) (by norm_num), hM⟩

/-- The part of `χ₀`, and its limit `m`. -/
def fBd (R : Rd fx) (N : ℕ) (ν : ℝ) (u : Pth R) : SB R N := (-1 / fx.Λ) • (Tr.cst N (LA.sgl (-2) 1) * phS R N 1 ν u (K0 yF * K0 fx.b.ch))
def fCd (R : Rd fx) (N : ℕ) (ν : ℝ) : SB R N := phS R N 1 ν (u0 R) (K0 ((1 / (4 * fx.Λ)) • (rhF ^ 2 * fx.b.ch)))
theorem w_eq (hN : 0 < N) (ν : ℝ) (u : Pth R) : IK 1 ^ 2 * fBd R N ν u = (1 / (4 * fx.Λ)) • ((1 + sr N ν u.g) ^ 2 *
    (zS R N 1 ν u ^ 2 - rr 1 (sr N ν u.l)) ^ 2 * evF 1 (rr 1 (sr N ν u.l)) fx.b.ch) := by
  have hP : phS R N 1 ν u (K0 yF * K0 fx.b.ch) = (-1 / 4 : ℝ) • (zS R N 1 ν u - nS R N 1 ν u) ^ 2 * evF 1 (rr 1 (sr N ν u.l)) fx.b.ch := by
    rw [map_mul, phS_K hN, phS_K hN, yF, map_smul, map_pow, map_sub, ez, en, radial, (path 1 ν u).1]
  have h1 := (path (N := N) 1 ν u).2.1
  have h2 := IK_mul (R := R) (N := N) 1
  have h3 : algebraMap ℝ (SB R N) (-1 / fx.Λ) * algebraMap ℝ (SB R N) (-1 / 4) = algebraMap ℝ (SB R N) (1 / (4 * fx.Λ)) := by
    rw [← map_mul]; congr 1
    have := (Lp fx).1.ne'
    field_simp
  unfold fBd; rw [hP]
  simp only [sm_def]
  generalize evF 1 (rr 1 (sr N ν u.l)) fx.b.ch = P at *
  generalize zS R N 1 ν u = z at *
  generalize nS R N 1 ν u = n at *
  generalize rr 1 (sr N ν u.l) = r at *
  generalize sr N ν u.g = G at *
  generalize algebraMap ℝ (SB R N) (-1 / fx.Λ) = a at *
  generalize algebraMap ℝ (SB R N) (-1 / 4) = b at *
  generalize algebraMap ℝ (SB R N) (1 / (4 * fx.Λ)) = c at *
  generalize (IK 1 : SB R N) = I at *
  linear_combination (I ^ 2 * a * b * P) * h1 + (a * b * (1 + G) ^ 2 * (z ^ 2 - r) ^ 2 * P * ((1 + Tr.k2 N 1) * I + 1)) * h2 + ((1 + G) ^ 2 * (z ^ 2 - r) ^ 2 * P) * h3
theorem fC_eq (hN : 0 < N) (ν : ℝ) : fCd R N ν = (1 / (4 * fx.Λ)) • (rr 1 0 ^ 2 * evF 1 (rr 1 0) fx.b.ch) := by
  have h : (sr N ν (u0 R).l : SB R N) = 0 := sr0 ν
  unfold fCd
  rw [phS_K hN, map_smul, map_mul, map_pow, rhF, map_mul, ez, en, radial, (path 1 ν (u0 R)).1, h]

theorem wB_abs {c K cz ρ : ℝ} (c0 : 0 < c) (hK : 0 < K) (cz0 : 0 < cz) (R0 : 0 < ρ) {w fC G L z2 r r0 P P0 : SB R N}
    (hw : w = c • ((1 + G) ^ 2 * (z2 - r) ^ 2 * P)) (hf : fC = c • (r0 ^ 2 * P0)) (nd : ‖r - r0‖ ≤ 1 * ‖L‖) (hg : ‖G‖ ≤ 1)
    (n1 : ‖z2‖ ≤ cz * ρ) (n2 : ‖z2‖ ≤ 72) (nr : ‖r‖ ≤ 3) (nr0 : ‖r0‖ ≤ 3) (nP : ‖P‖ ≤ K) (nPd : ‖P - P0‖ ≤ K * ‖r - r0‖)
    (dr : Homs.dg 1 0 1 r = r) (dG : Homs.dg 1 0 1 G = G) (dP : Homs.dg 1 0 1 P = P) :
    ‖w‖ ≤ c * K * (22500 + 624 * cz) ∧ ‖w - fC‖ ≤ c * K * (22500 + 624 * cz) * (‖G‖ + ‖L‖ + ρ) ∧
    ‖w - Homs.dg 1 0 1 w‖ ≤ c * K * (22500 + 624 * cz) * ρ := by
  have nG := nm_add _ _ (nm_one (R := R) (N := N)) hg
  have nS := nm_sub _ _ n2 nr
  have nzr : ‖z2 - (r + r)‖ ≤ 78 := (nm_sub _ _ n2 (nm_add _ _ nr nr)).trans (by norm_num)
  have ac : |c| = c := abs_of_pos c0
  have g0 := norm_nonneg G
  have l0 := norm_nonneg L
  refine ⟨?_, ?_, ?_⟩
  · have e : w = c • (((1 + G) * (1 + G)) * ((z2 - r) * (z2 - r)) * P) := by rw [hw]; exact congrArg (fun f => c • f) (by ring)
    rw [e]
    refine (nm_sm _ _ (nm_mul _ _ (nm_mul _ _ (nm_mul _ _ nG nG) (nm_mul _ _ nS nS)) nP)).trans ?_
    rw [ac]
    have : 0 ≤ c * K * (624 * cz) := by positivity
    linarith
  · have e : w - fC = c • ((G * (1 + 1 + G)) * (((z2 - r) * (z2 - r)) * P) + (z2 * (z2 - (r + r))) * P +
        ((r - r0) * (r + r0)) * P + (r0 * r0) * (P - P0)) := by
      rw [hw, hf, sm_sub]; exact congrArg (fun f => c • f) (by ring)
    have t1 := nm_mul _ _ (nm_mul G _ le_rfl (nm_add _ _ (nm_add _ _ (nm_one (R := R) (N := N)) nm_one) hg)) (nm_mul _ _ (nm_mul _ _ nS nS) nP)
    have t2 := nm_mul _ _ (nm_mul _ _ n1 nzr) nP
    have t3 := nm_mul _ _ (nm_mul _ _ nd (nm_add _ _ nr nr0)) nP
    have t4 := nm_mul _ _ (nm_mul _ _ nr0 nr0) (nPd.trans (mul_le_mul_of_nonneg_left nd hK.le))
    rw [e]
    refine (nm_sm _ _ (nm_add _ _ (nm_add _ _ (nm_add _ _ t1 t2) t3) t4)).trans ?_
    rw [ac]
    have k1 : 0 ≤ c * K * ‖G‖ := by positivity
    have k2 : 0 ≤ c * K * ‖L‖ := by positivity
    have k3 : 0 ≤ c * K * ρ := by positivity
    have k4 : 0 ≤ cz * (c * K * ‖G‖) := by positivity
    have k5 : 0 ≤ cz * (c * K * ‖L‖) := by positivity
    have k6 : 0 ≤ cz * (c * K * ρ) := by positivity
    linarith
  · have e : w = c • (((1 + G) * (1 + G)) * (z2 * (z2 - (r + r))) * P) + c • (((1 + G) * (1 + G)) * (r * r) * P) := by
      rw [hw, sm_add]; exact congrArg (fun f => c • f) (by ring)
    have dn : ∀ f : SB R N, ‖Homs.dg 1 0 1 f‖ ≤ ‖f‖ := Homs.dg_norm (by norm_num) (by norm_num) (by norm_num)
    have dv' : Homs.dg 1 0 1 (c • (((1 + G) * (1 + G)) * (r * r) * P)) = c • (((1 + G) * (1 + G)) * (r * r) * P) := by
      simp only [map_smul, map_mul, map_add, map_one, dr, dG, dP]
    have nv := nm_sm c _ (nm_mul _ _ (nm_mul _ _ (nm_mul _ _ nG nG) (nm_mul _ _ n1 nzr)) nP)
    have e2 : ∀ v v' : SB R N, w = v + v' → Homs.dg 1 0 1 v' = v' → w - Homs.dg 1 0 1 w = v - Homs.dg 1 0 1 v := fun v v' h1 h2 => by
      rw [h1, map_add, h2]; ring
    rw [e2 _ _ e dv']
    refine (nm_sub _ _ nv ((dn _).trans nv)).trans ?_
    rw [ac]
    have : 0 ≤ c * K * ρ := by positivity
    linarith
theorem wB (fx : Fx) : ∃ B : ℝ, 0 < B ∧ ∀ (R : Rd fx) (N : ℕ) (ν : ℝ) (u : Pth R), 0 < N → ‖(sr N ν u.l : SB R N)‖ ≤ 1 → ‖(sr N ν u.g : SB R N)‖ ≤ 1 →
    ‖(sr N ν u.gi : SB R N)‖ ≤ 1 → ‖IK 1 ^ 2 * fBd R N ν u‖ ≤ B ∧
    ‖IK 1 ^ 2 * fBd R N ν u - fCd R N ν‖ ≤ B * (‖(sr N ν u.g : SB R N)‖ + ‖(sr N ν u.l : SB R N)‖ + R.Ro⁻¹) ∧
    ‖IK 1 ^ 2 * fBd R N ν u - Homs.dg 1 0 1 (IK 1 ^ 2 * fBd R N ν u)‖ ≤ B * R.Ro⁻¹ := by
  obtain ⟨K, hK, hP⟩ := P_bd (fx := fx) fx.b.ch
  have hΛ := (Lp fx).1
  have hθ := fx.θpos
  have c0 : 0 < 1 / (4 * fx.Λ) := by positivity
  have cz0 : 0 < 432 / fx.θ := by positivity
  refine ⟨1 / (4 * fx.Λ) * K * (22500 + 624 * (432 / fx.θ)), by positivity, fun R N ν u hN hl hg hi => ?_⟩
  have R0 : 0 < R.Ro⁻¹ := inv_pos.2 R.Ro_pos
  obtain ⟨n1, n2⟩ := nm_z2 (R := R) (N := N) (ϖ := 1) (ν := ν) zero_le_one le_rfl u hi
  have nr : ‖rr 1 (sr N ν u.l : SB R N)‖ ≤ 3 := nm_rr zero_le_one le_rfl hl
  have nr0 : ‖(rr 1 0 : SB R N)‖ ≤ 3 := nm_rr zero_le_one le_rfl (by rw [norm_zero]; norm_num)
  obtain ⟨nP, nPd⟩ := hP R N (rr 1 (sr N ν u.l)) (rr 1 0) nr nr0
  have nd : ‖rr 1 (sr N ν u.l : SB R N) - rr 1 0‖ ≤ 1 * ‖(sr N ν u.l : SB R N)‖ := by
    have : ∀ L : SB R N, rr 1 L - rr 1 0 = fB (Par.xf * (1 - Par.xf)) * L := fun L => by unfold rr; ring
    rw [this]; exact nm_mul _ _ ((nm_fB _).trans nm_xf') le_rfl
  have dG : ∀ c : ℕ → R.LP, Homs.dg 1 0 1 (sr N ν c : SB R N) = sr N ν c := fun c => by unfold sr; rw [Homs.dg_ser]; simp
  have dr : Homs.dg 1 0 1 (rr 1 (sr N ν u.l) : SB R N) = rr 1 (sr N ν u.l) := by
    unfold rr fB; rw [map_add, map_mul, map_add, Homs.dg_cst, Homs.dg_cst, Homs.dg_k1, dG, mul_one]
  have dP : Homs.dg 1 0 1 (evF 1 (rr 1 (sr N ν u.l) : SB R N) fx.b.ch) = evF 1 (rr 1 (sr N ν u.l)) fx.b.ch := by
    rw [Homs.hom_evF (Homs.dg 1 0 1 : SB R N →ₐ[ℝ] SB R N) 1 (fun f : SB R N => by
      rw [one_mul]; exact Homs.dg_norm (by norm_num) (by norm_num) (by norm_num) f), map_one, dr]
  exact wB_abs c0 hK cz0 R0 (w_eq hN ν u) (fC_eq hN ν) nd hg n1 n2 nr nr0 nP nPd dr (dG _) dP

/-- The profile. -/
theorem prof (fx : Fx) : evF (1 : CI) Par.xf fx.b.ch = ⟨fun x : I01 => Analytic.Amp fx.t * Analytic.G fx.t x, by
    have hG := (Analytic.Profile_G_contDiff fx.t).continuous
    exact continuous_const.mul (hG.comp continuous_subtype_val)⟩ := by
  refine ContinuousMap.ext fun x => ?_
  have hs : Summable fun q : ℕ × ℕ => cf fx.b.ch.1 q.1 q.2 • ((1 : CI) ^ q.1 * Par.xf ^ q.2) := ((evR_laws (1 : CI) Par.xf).2.2.2 _ fx.b.ch.2).of_norm
  let e : CI →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have h1 : e (evF (1 : CI) Par.xf fx.b.ch) = ∑' q : ℕ × ℕ, cf fx.b.ch.1 q.1 q.2 * (x:ℝ) ^ q.2 := by
    show e (∑' q : ℕ × ℕ, cf fx.b.ch.1 q.1 q.2 • ((1 : CI) ^ q.1 * Par.xf ^ q.2)) = _
    rw [e.map_tsum hs]
    refine tsum_congr fun q => ?_
    rw [map_smul, one_pow, one_mul]; rfl
  refine h1.trans ?_
  show _ = Analytic.Amp fx.t * Analytic.G fx.t x
  rw [← fx.b.ch_val]
  have hinj : Function.Injective fun a : ℕ => ((a, a) : ℕ × ℕ) := fun a b h => congrArg Prod.fst h
  rw [← hinj.tsum_eq (f := fun q : ℕ × ℕ => cf fx.b.ch.1 q.1 q.2 * (x:ℝ) ^ q.2)]
  rintro ⟨a, b⟩ hx
  by_cases h : a = b
  · exact ⟨a, by rw [h]⟩
  · exact absurd (by show cf fx.b.ch.1 a b * _ = 0; rw [fx.b.ch_rad a b h, zero_mul]) hx
theorem fC0 (hN : 0 < N) (ν : ℝ) : ex 0 (fCd R N ν) = fB (Par.mf fx) := by
  have d1 : ∀ f : SB R N, ‖Homs.dg 0 0 1 f‖ ≤ 1 * ‖f‖ := fun f => by
    rw [one_mul]; exact Homs.dg_norm (by norm_num) (by norm_num) (by norm_num) f
  have k0 : (Tr.k1 N 0 : SB R N) = 0 := Tr.ext' fun q _ => by simp [Tr.k1, Tr.sgl]
  have dr : Homs.dg 0 0 1 (rr 1 0 : SB R N) = fB Par.xf := by
    unfold rr fB; rw [map_add, map_mul, map_add, Homs.dg_cst, Homs.dg_cst, Homs.dg_k1, zero_mul, k0, map_zero, add_zero, mul_zero, add_zero]
  have hb : evF 1 (fB Par.xf : SB R N) fx.b.ch = fB (evF (1 : CI) Par.xf fx.b.ch) := by
    have := Homs.hom_evF (fBH : CI →ₐ[ℝ] SB R N) 1 (fun f => by rw [one_mul]; exact nm_fB f) 1 Par.xf fx.b.ch
    rw [map_one] at this; exact this.symm
  have hm : (1 / (4 * fx.Λ)) • (Par.xf ^ 2 * evF (1 : CI) Par.xf fx.b.ch) = Par.mf fx := by
    rw [prof]
    refine ContinuousMap.ext fun x => ?_
    show 1 / (4 * fx.Λ) * ((x:ℝ) ^ 2 * (Analytic.Amp fx.t * Analytic.G fx.t x)) = (x:ℝ) ^ 2 * Analytic.G fx.t x / Analytic.M fx.t fx.ρs
    have h1 := (Lp fx).2
    have h2 : Analytic.Amp fx.t ≠ 0 := fun h => (Lp fx).1.ne' (by unfold Fx.Λ Fx.A; rw [h]; simp)
    unfold Fx.Λ Fx.A; field_simp
  rw [ex0_eq, fC_eq hN, map_smul, map_mul, map_pow, Homs.hom_evF (Homs.dg 0 0 1 : SB R N →ₐ[ℝ] SB R N) 1 d1, map_one, dr, hb, ← hm]
  rw [← fBH_eq, ← fBH_eq, ← fBH_eq, map_smul, map_mul, map_pow]
theorem Ev_mf : Ev (fB (Par.mf fx) : SB R N) = 1 := by
  have h : Par.mf fx (rp fx) = 1 := div_self (Lp fx).2.ne'
  rw [Ev_fB, h, map_one]; rfl
theorem mf_deriv (fx : Fx) : HasDerivAt (fr (Par.mf fx)) 0 fx.ρs := by
  have h := Analytic.Profile_M_hasDerivAt fx.ht fx.ρs
  rw [← h.deriv, fx.hcrit] at h
  have h1 := h.div_const (Analytic.M fx.t fx.ρs)
  rw [zero_div] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds fx.hs.1 fx.hs.2] with x hx
  show fx.m ((projIcc 0 1 zero_le_one x : I01) : ℝ) = _
  rw [projIcc_of_mem _ ⟨hx.1.le, hx.2.le⟩]; rfl
theorem Ev_fC1 {f : SB R N} (hj : Jets 1 0 f) (h0 : ex 0 f = fB (Par.mf fx)) : Ev (ex 1 f) = 0 := cc_ext fun q j => by
  have hD := hj.j0
  rw [inv_one, one_smul ℝ, mul_zero, add_zero, one_mul, h0] at hD
  obtain ⟨D, h1, h2⟩ := hD q j fx.ρs fx.hs
  have h3 : D = 0 := by
    rw [fB_cc] at h1; split_ifs at h1
    · exact h1.unique (mf_deriv fx)
    · exact h1.unique (hasDerivAt_const _ _)
  rw [h3, mul_zero, fr_rp] at h2
  rw [Ev_cc, ← h2, map_zero]; rfl

end fold

end Laws1

namespace Laws1

section fold

open Par (fr)
variable {R : Rd fx} {N : ℕ}

/-! ### The conditions at `ρ_*` -/

theorem sm_zero (c : ℝ) : c • (0 : SB R N) = 0 := by rw [sm_def, mul_zero]
def mS (p : Par fx) (u : Pth p.toRd) (w : St) : SB p.toRd p.N := (-1 / fx.Λ) • (Tr.cst p.N (LA.sgl (-2) 1) * phS p.toRd p.N p.ϖ p.ν u w.s)
theorem io_mS (p : Par fx) (u : Pth p.toRd) (w : St) : io p (mS p u w) = p.mh u w := by
  have h1 : io p (Tr.cst p.N (LA.sgl (-2) 1)) = Tr.cst p.N (LA.sgl (-2) 1) := (Homs.tmap_cst (iL p.toRd) 3 (iL_nm _) _).trans (by rw [iL_sgl])
  unfold mS; rw [map_smul, map_mul, io_ph, h1]; rfl
theorem adp_ph (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (q : Ix) (j : ℤ) :
    ((p.at_ u 3 (by norm_num) fx.ρs F).co q).co j = cc (phS p.toRd p.N p.ϖ p.ν u F) q j (rp fx) := by
  rw [cc_ph]; exact p.at_ph u 3 (by norm_num) F (rp fx) q j
theorem Ev_m0 (p : Par fx) (u : Pth p.toRd) (w : St) (h : p.Adp u w) : Ev (ex 0 (mS p u w)) = 1 := cc_ext fun q j => by
  rw [Ev_cc, ex_cc, ← fB_one, fB_cc]
  by_cases hq : q.1 = 0 ∧ q.2.1 = 0
  · have h0 : ((0, 0, q.2.2) : Ix) = q := Prod.ext hq.1.symm (Prod.ext hq.2.symm rfl)
    rw [ite_eq_left hq, h0]
    have h1 := h.1 q hq (j - -2)
    rw [adp_ph] at h1
    have h2 : cc (mS p u w) q j (rp fx) = (-1 / fx.Λ) * cc (phS p.toRd p.N p.ϖ p.ν u w.s) q (j - -2) (rp fx) := by
      unfold mS; rw [cc_smul, cst_mul, one_mul]; rfl
    rw [h2, h1]
    by_cases h3 : q.2.2 = 0 ∧ j = 0
    · obtain ⟨h4, rfl⟩ := h3
      have h5 : q = (0, 0, 0) := by rw [← h0, h4]
      have hl : live p.N q := by rw [h5]; exact ⟨by norm_num, p.Npos⟩
      rw [ite_eq_left ⟨h4, by norm_num⟩, ite_eq_left ⟨h5, hl, rfl⟩, show -1 / fx.Λ * -fx.Λ = 1 by have := (Lp fx).1.ne'; field_simp, map_one]
    · rw [ite_eq_right fun h4 => h3 ⟨h4.1, by have := h4.2; omega⟩, ite_eq_right fun h4 => h3 ⟨by rw [h4.1], h4.2.2⟩, mul_zero, map_zero]
  · rw [ite_eq_right hq, ite_eq_right fun h4 => hq (by rw [h4.1]; exact ⟨rfl, rfl⟩)]
    exact map_zero _
theorem Ev_m1 (p : Par fx) (u : Pth p.toRd) (w : St) (h : p.Adp u w) : Ev (ex 1 (mS p u w)) = 0 := by
  have h1 : Eq1 (dk (phS p.toRd p.N p.ϖ p.ν u w.s)) (dk (nS p.toRd p.N p.ϖ p.ν u) * phS p.toRd p.N p.ϖ p.ν u (mc Dn w.s)) :=
    dk_evN (zS p.toRd p.N p.ϖ p.ν u) (nS p.toRd p.N p.ϖ p.ν u) (dk_zP _ _ _) p.ν w.s
  have h2 : Ev (ex 0 (phS p.toRd p.N p.ϖ p.ν u (mc Dn w.s))) = 0 := cc_ext fun q j => by
    rw [Ev_cc, ex_cc]
    by_cases hq : q.1 = 0 ∧ q.2.1 = 0
    · rw [ite_eq_left hq, ← adp_ph, h.2 (0, 0, q.2.2) ⟨rfl, rfl⟩ j, map_zero]; rfl
    · rw [ite_eq_right hq]; exact map_zero _
  unfold mS
  rw [map_smul, ex_free 1 (by norm_num) (Fr.cst _), ← ex0_dk, ex0_Eq1 h1, ex0_mul, map_smul, map_mul, map_mul, h2, mul_zero, mul_zero, smul_zero]
theorem Ev_sr (ν : ℝ) (c : ℕ → R.LP) : Ev (sr N ν c : SB R N) = sr N ν c := by
  unfold sr
  refine (Homs.tmap_ser (evL R) 1 (evL_nm R) _).trans ?_
  congr 1; funext k
  rw [map_smul]; congr 1
  refine LA.ext' fun j => ?_
  rw [evL_co, toS_co]; rfl

set_option maxHeartbeats 1600000 in
theorem fold0 (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ u → p.Adp u w → p.eta u w ≤ δ →
    ∃ q0 q1 q2 : p.PA 3 le_rfl, p.mh u w = (1 + Tr.k2 p.N p.ϖ) ^ 2 * (p.fn 3 le_rfl (Par.mf fx) + p.fn 3 le_rfl (Par.tf fx ^ 2) * q0
        + p.fn 3 le_rfl (Par.tf fx) * q1 + q2) ∧ p.JJ q1 ∧ p.JJ q2 ∧ p.sN 3 (p.raw q0) ≤ C * p.eta u w ∧
      p.sN 3 (p.raw q1) ≤ C * ENNReal.ofReal p.ϖ ∧ p.sN 3 (p.raw q2) ≤ C * p.eta u w * ENNReal.ofReal p.ϖ := by
  obtain ⟨T, hT, tay⟩ := taylor fx
  obtain ⟨B, hB, hwB⟩ := wB fx
  have hΛ := (Lp fx).1
  set A := 22500 / fx.Λ with hA
  have A0 : 0 < A := by positivity
  set Cr := T * (A + 4 * B) + 18 * A + T * (A + B) + 2 * B with hCr
  have C0 : 0 < Cr := by positivity
  refine ⟨Cr.toNNReal, 1, one_pos, fun p u w hSm hAd hη => ?_⟩
  -- the small number
  set E := (p.eta u w).toReal with hE
  have hηE : p.eta u w = ENNReal.ofReal E := (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hη)).symm
  have E0 : 0 ≤ E := ENNReal.toReal_nonneg
  have E1 : E ≤ 1 := by
    rw [hηE] at hη; exact (ENNReal.ofReal_le_one).1 (by simpa using hη)
  have rd : ∀ {x : ℝ}, ENNReal.ofReal x ≤ p.eta u w → x ≤ E := fun h => by
    rw [hηE] at h; exact (ENNReal.ofReal_le_ofReal_iff E0).1 h
  have e1 : p.Ro⁻¹ ≤ E := rd (le_self_add.trans (le_self_add.trans le_self_add))
  have e2 : p.ϖ ≤ E := rd ((le_add_self).trans (le_self_add.trans le_self_add))
  have e3 : p.pN u ≤ p.eta u w := le_add_self.trans le_self_add
  have ϖ0 := p.ϖpos
  have ϖ1 := p.ϖle
  set L : SB p.toRd p.N := sr p.N p.ν u.l with hL
  have nL : ‖L‖ ≤ E := rd ((sr_nm p u u.l fun k => le_self_add.trans le_self_add).trans e3)
  have nG : ‖(sr p.N p.ν u.g : SB p.toRd p.N)‖ ≤ E := rd ((sr_nm p u u.g fun k => le_add_self.trans le_self_add).trans e3)
  have nGi : ‖(sr p.N p.ν u.gi : SB p.toRd p.N)‖ ≤ E := rd ((sr_nm p u u.gi fun k => le_add_self).trans e3)
  set χ := phS p.toRd p.N p.ϖ p.ν u (w.dch fx) with hχ
  have nχ : p.ϖ⁻¹ ^ 2 * ‖χ‖ ≤ E := rd (by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans ?_ (le_add_self : _ ≤ p.eta u w)
    refine mul_le_mul' le_rfl ?_
    rw [← io_norm, hχ, io_ph]
    exact le_self_add.trans (le_self_add.trans le_self_add))
  -- the pieces
  set fA : SB p.toRd p.N := (-1 / fx.Λ) • (Tr.cst p.N (LA.sgl (-2) 1) * phS p.toRd p.N p.ϖ p.ν u (K0 yF * w.dch fx)) with hfA
  set fB' := fBd p.toRd p.N p.ν u with hfB
  set fC := fCd p.toRd p.N p.ν with hfC
  set w1 := IK 1 ^ 2 * fB' with hw1
  obtain ⟨b1, b2, b3⟩ := hwB p.toRd p.N p.ν u p.Npos (nL.trans E1) (nG.trans E1) (nGi.trans E1)
  have hm : mS p u w = fA + Homs.dg p.ϖ p.ϖ 1 fB' := by
    have h1 : w.s = K0 yF * w.dch fx + K0 yF * K0 fx.b.ch := by unfold St.s St.dch; ring
    rw [hfA, hfB]; unfold mS fBd
    have h2 : Homs.dg p.ϖ p.ϖ 1 (Tr.cst p.N (LA.sgl (-2) 1) * phS p.toRd p.N 1 p.ν u (K0 yF * K0 fx.b.ch)) =
        Tr.cst p.N (LA.sgl (-2) 1) * phS p.toRd p.N p.ϖ p.ν u (K0 yF * K0 fx.b.ch) := by rw [map_mul, Homs.dg_cst, dg_ph _ _ ϖ0.le ϖ1]
    rw [h1, map_add, map_smul, h2, mul_add, sm_add]
  set a := A * ‖χ‖ with ha
  have a0 : 0 ≤ a := by positivity
  have nfA : ‖fA‖ ≤ a := by
    have h1 : fA = (-1 / fx.Λ) • ((Tr.cst p.N (LA.sgl (-2) 1) * phS p.toRd p.N p.ϖ p.ν u (K0 yF)) * χ) := by rw [hfA, map_mul, mul_assoc]
    rw [h1]
    refine (nm_sm _ _ (nm_mul _ _ (Y_bd p.Npos ϖ0.le ϖ1 u (nL.trans E1) (nG.trans E1) (nGi.trans E1)) le_rfl)).trans (le_of_eq ?_)
    rw [abs_div, abs_neg, abs_one, abs_of_pos hΛ, ha, hA]; ring
  have aE : p.ϖ⁻¹ ^ 2 * a ≤ A * E := by
    calc _ = A * (p.ϖ⁻¹ ^ 2 * ‖χ‖) := by rw [ha]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left nχ A0.le
  have exB : ∀ i, ex i fB' = ex i w1 := fun i => (ex_IK i 1 fB').symm
  have jA : Jets p.ϖ L fA := (jetsP p u _).tw _ _
  have jB : Jets 1 L fB' := (jetsP (p1 p) u (K0 yF * K0 fx.b.ch)).tw (-1 / fx.Λ) (-2)
  have jC : Jets 1 0 fC := by
    have h1 := jetsP (p1 p) (u0 p.toRd) (K0 ((1 / (4 * fx.Λ)) • (rhF ^ 2 * fx.b.ch)))
    have h2 : (sr (p1 p).N (p1 p).ν (u0 p.toRd).l : SB p.toRd p.N) = 0 := sr0 _
    have h3 : Jets 1 (sr (p1 p).N (p1 p).ν (u0 p.toRd).l : SB p.toRd p.N) fC := h1
    rwa [h2] at h3
  have c0 : ex 0 fC = fB (Par.mf fx) := fC0 p.Npos p.ν
  have c1 : Ev (ex 1 fC) = 0 := Ev_fC1 jC c0
  have m0 : ex 0 (mS p u w) = ex 0 fA + ex 0 fB' := by rw [hm, map_add, ex_dg, pow_zero, one_smul ℝ]
  have m1 : ex 1 (mS p u w) = ex 1 fA + p.ϖ • ex 1 fB' := by rw [hm, map_add, ex_dg, pow_one]
  have v0 : Ev (ex 0 fA + ex 0 fB' - ex 0 fC) = 0 := by rw [← m0, map_sub, Ev_m0 p u w hAd, c0, Ev_mf, sub_self]
  have v1 : Ev (p.ϖ⁻¹ • ((1 + fB jf * L) * ex 1 fA) + (1 + fB jf * L) * ex 1 fB' - ex 1 fC) = 0 := by
    have h1 : p.ϖ⁻¹ • ((1 + fB jf * L) * ex 1 fA) + (1 + fB jf * L) * ex 1 fB' = (1 + fB jf * L) * (p.ϖ⁻¹ • ex 1 (mS p u w)) := by
      rw [m1, smul_add, smul_smul, inv_mul_cancel₀ ϖ0.ne', one_smul ℝ]; simp only [sm_def]; ring
    rw [h1, map_sub, c1, map_mul, map_smul, Ev_m1 p u w hAd, sm_zero, mul_zero, sub_zero]
  obtain ⟨q0, Q1, h0, n0, h1, n1, nE⟩ := tay p.toRd p.N p.ϖ L fA fB' fC a B (B * (3 * E)) ϖ0 ϖ1 (Ev_sr _ _) (nL.trans E1) jA jB jC
    (fun i hi => (ex_norm i hi _).trans nfA) (fun i hi => by rw [exB]; exact (ex_norm i hi _).trans b1)
    (fun i hi => by
      rw [exB, ← map_sub]
      refine (ex_norm i hi _).trans (b2.trans (mul_le_mul_of_nonneg_left ?_ hB.le))
      linarith) v0 v1 c1
  set W := IK p.ϖ ^ 2 * fA with hW
  set κ : SB p.toRd p.N := Tr.k1 p.N p.ϖ with hκ
  have nκ : ‖κ‖ ≤ p.ϖ := nm_k1 ϖ0.le
  set y := w1 - Homs.dg 1 0 1 w1 with hy
  set q2 := (W - ex 0 W) + κ * Ev (ex 1 fB') + (κ * κ) * ex 2 w1 + Homs.dg p.ϖ p.ϖ 1 y with hq2
  have xW : ex 0 W = ex 0 fA := ex_IK 0 p.ϖ fA
  have xy : ex 0 y = 0 := by
    have h3 : ex 0 (Homs.dg 1 0 1 w1) = ex 0 w1 := Tr.ext' fun q _ => by
      rw [ex_co, ex_co]; split_ifs
      · rw [Homs.dg_co]; simp
      · rfl
    rw [hy, map_sub, h3, sub_self]
  have xκ : ∀ f, ex 0 (κ * f) = 0 := fun f => ex0_k1 p.ϖ f
  have x2 : ex 0 q2 = 0 := by
    rw [hq2, map_add, map_add, map_add, map_sub, xκ, mul_assoc, xκ, ex_dg, xy, sm_zero, add_zero, add_zero, add_zero]
    rw [show ex 0 (ex 0 W) = ex 0 W from Fr.ex 0 W, sub_self]
  -- the identity
  have key : mS p u w = (1 + Tr.k2 p.N p.ϖ) ^ 2 * (fB (Par.mf fx) + fB (Par.tf fx ^ 2) * q0 + fB (Par.tf fx) * (κ * Q1) + q2) := by
    have hI := IK_mul (R := p.toRd) (N := p.N) p.ϖ
    have dI : Homs.dg p.ϖ p.ϖ 1 (IK 1 : SB p.toRd p.N) = IK p.ϖ := by
      unfold IK; rw [map_add, map_sub, map_one, map_pow, Homs.dg_k2, mul_one]
    have d1 : Homs.dg p.ϖ p.ϖ 1 w1 = IK p.ϖ ^ 2 * Homs.dg p.ϖ p.ϖ 1 fB' := by rw [hw1, map_mul, map_pow, dI]
    have d2 : Homs.dg p.ϖ p.ϖ 1 y = Homs.dg p.ϖ p.ϖ 1 w1 - (ex 0 w1 + κ * ex 1 w1 + (κ * κ) * ex 2 w1) := by rw [hy, map_sub, kap]
    have d3 : fB (Par.mf fx) + fB (Par.tf fx ^ 2) * q0 + fB (Par.tf fx) * (κ * Q1) + q2 = IK p.ϖ ^ 2 * (fA + Homs.dg p.ϖ p.ϖ 1 fB') := by
      rw [hq2, d2, d1, xW, ← exB 0, ← exB 1, ← c0, hW]
      linear_combination (-1 : SB p.toRd p.N) * h0 - κ * h1
    rw [d3, hm]
    linear_combination (-(fA + Homs.dg p.ϖ p.ϖ 1 fB') * ((1 + Tr.k2 p.N p.ϖ) * IK p.ϖ + 1)) * hI
  -- the bounds
  have t1 : p.ϖ⁻¹ * a ≤ A * E := by
    refine le_trans ?_ aE
    have : 1 ≤ p.ϖ⁻¹ := (one_le_inv₀ ϖ0).2 ϖ1
    exact mul_le_mul_of_nonneg_right (by nlinarith) a0
  have t2 : a ≤ p.ϖ * (A * E) := by
    calc a = p.ϖ * (p.ϖ⁻¹ * a) := by rw [← mul_assoc, mul_inv_cancel₀ ϖ0.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left t1 ϖ0.le
  have LB : ‖L‖ * B ≤ B * E := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left nL hB.le
  have r0 : ‖q0‖ ≤ Cr * E := by
    refine n0.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add aE LB) le_rfl) hT.le).trans ?_)
    have : 0 ≤ (18 * A + T * (A + B) + 2 * B) * E := by positivity
    calc T * (A * E + B * E + B * (3 * E)) = T * (A + 4 * B) * E := by ring
      _ ≤ _ := by rw [hCr]; linarith
  have r1 : ‖κ * Q1‖ ≤ Cr * p.ϖ := by
    refine (nm_mul _ _ nκ n1).trans ?_
    have : 0 ≤ (T * (2 * A + 4 * B) + 18 * A + 2 * B) * p.ϖ := by positivity
    calc p.ϖ * (T * B) = Cr * p.ϖ - (T * (2 * A + 4 * B) + 18 * A + 2 * B) * p.ϖ := by rw [hCr]; ring
      _ ≤ _ := by linarith
  have r2 : ‖q2‖ ≤ Cr * E * p.ϖ := by
    have nI := nm_IK (R := p.toRd) (N := p.N) ϖ0.le ϖ1
    have s1 : ‖W‖ ≤ 9 * a := by
      rw [hW, pow_two]; exact (nm_mul _ _ (nm_mul _ _ nI nI) nfA).trans (by linarith)
    have s2 : ‖W - ex 0 W‖ ≤ 9 * a + 9 * a := nm_sub _ _ s1 ((ex_norm 0 (by norm_num) W).trans s1)
    have s3 : ‖κ * Ev (ex 1 fB')‖ ≤ p.ϖ * (T * (A * E + B * E)) :=
      nm_mul _ _ nκ (nE.trans (mul_le_mul_of_nonneg_left (add_le_add t1 LB) hT.le))
    have s4 : ‖(κ * κ) * ex 2 w1‖ ≤ (p.ϖ * p.ϖ) * B := nm_mul _ _ (nm_mul _ _ nκ nκ) ((ex_norm 2 le_rfl _).trans b1)
    have s5 : ‖Homs.dg p.ϖ p.ϖ 1 y‖ ≤ p.ϖ * (B * E) :=
      (dg_small ϖ0.le ϖ1 xy).trans (mul_le_mul_of_nonneg_left (b3.trans (mul_le_mul_of_nonneg_left e1 hB.le)) ϖ0.le)
    refine (nm_add _ _ (nm_add _ _ (nm_add _ _ s2 s3) s4) s5).trans ?_
    have s6 : (p.ϖ * p.ϖ) * B ≤ (p.ϖ * E) * B := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 ϖ0.le) hB.le
    have s7 : 0 ≤ T * (A + 4 * B) * E * p.ϖ := by positivity
    calc _ ≤ 18 * (p.ϖ * (A * E)) + p.ϖ * (T * (A * E + B * E)) + (p.ϖ * E) * B + p.ϖ * (B * E) := by linarith
      _ = Cr * E * p.ϖ - T * (A + 4 * B) * E * p.ϖ := by rw [hCr]; ring
      _ ≤ _ := by linarith
  have cC : ((Cr.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal Cr := rfl
  refine ⟨io p q0, io p (κ * Q1), io p q2, ?_, JJ_io p (xκ _), JJ_io p x2, ?_, ?_, ?_⟩
  · have hk : io p (Tr.k2 p.N p.ϖ) = Tr.k2 p.N p.ϖ := Homs.tmap_k2 _ _ _ _
    rw [← io_mS, key, map_mul, map_pow, map_add, map_one, hk, map_add, map_add, map_add, map_mul, map_mul, io_fB, io_fB, io_fB]
  · rw [io_norm, cC, hηE, ← ENNReal.ofReal_mul C0.le]; exact ENNReal.ofReal_le_ofReal r0
  · rw [io_norm, cC, ← ENNReal.ofReal_mul C0.le]; exact ENNReal.ofReal_le_ofReal r1
  · rw [io_norm, cC, hηE, ← ENNReal.ofReal_mul C0.le, ← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal r2

end fold

end Laws1

end

/-- **The fold on the family.** `m̂ = (1+ϖκ₂)² (m + t² q₀ + t q₁ + q₂)`. -/
theorem fold_decomp (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ u → p.Adp u w → p.eta u w ≤ δ →
    ∃ q0 q1 q2 : p.PA 3 le_rfl, p.mh u w = (1 + Tr.k2 p.N p.ϖ) ^ 2 * (p.fn 3 le_rfl (Par.mf fx) + p.fn 3 le_rfl (Par.tf fx ^ 2) * q0
        + p.fn 3 le_rfl (Par.tf fx) * q1 + q2) ∧ p.JJ q1 ∧ p.JJ q2 ∧ p.sN 3 (p.raw q0) ≤ C * p.eta u w ∧
      p.sN 3 (p.raw q1) ≤ C * ENNReal.ofReal p.ϖ ∧ p.sN 3 (p.raw q2) ≤ C * p.eta u w * ENNReal.ofReal p.ϖ := Laws1.fold0 fx

namespace Laws1

theorem geo2 {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) (n : ℕ) : ∑ i ∈ Finset.range n, z ^ i ≤ 2 :=
  (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ h0 h1 i).trans (sum_geometric_two_le n)
theorem ofReal_nn (a b : ℝ≥0) : ((a : ℝ≥0∞) * b) = ENNReal.ofReal (a * b) := by
  rw [ENNReal.ofReal_mul a.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
theorem U_pow (p : Par fx) (a : ℕ) (ha : a ≤ 3) (q0 G : P3 p) {x : ℝ} (hx : 0 ≤ x) (h : p.sN 3 (p.raw q0) ≤ ENNReal.ofReal x) (i : ℕ) :
    p.sN a (p.raw (q0 ^ i * G)) ≤ ENNReal.ofReal (x ^ i) * p.sN a (p.raw G) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, pow_succ', ENNReal.ofReal_mul hx, mul_assoc]
    exact (sN_mul p a ha _ _).1.trans (mul_le_mul' ((p.sN_mono ha _).trans h) ih)

theorem A_expand (p : Par fx) (q0 : P3 p) (r s : ℕ) (G : P3 p) :
    (p.fn 3 le_rfl (Par.mf fx) + p.fn 3 le_rfl (Par.tf fx ^ 2) * q0) ^ r * p.fn 3 le_rfl (Par.tf fx ^ s) * G =
      ∑ i ∈ Finset.range (r + 1), p.fn 3 le_rfl (bf fx r i s) * (q0 ^ i * G) := by
  simp only [← fnH_eq, bf]
  rw [add_comm, add_pow, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, map_natCast]
  ring

/-- Powers of `m + t² q₀`. -/
theorem A_pow (fx : Fx) (C1 : ℝ≥0) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (q0 : P3 p) (η : ℝ≥0), η ≤ δ →
    p.sN 3 (p.raw q0) ≤ C1 * η → ∀ a ≤ 3, ∀ n r s : ℕ, r ≤ n → n ≤ r + 2 → s ≤ 2 → ∀ G : P3 p,
    let A := p.fn 3 le_rfl (Par.mf fx) + p.fn 3 le_rfl (Par.tf fx ^ 2) * q0
    let σ := 1 / Real.sqrt (n + 1)
    p.sN a (p.raw (A ^ r * p.fn 3 le_rfl (Par.tf fx ^ s) * G)) ≤ ENNReal.ofReal (C * σ ^ s) * p.sN a (p.raw G) ∧
    p.iN a (p.raw (A ^ r * p.fn 3 le_rfl (Par.tf fx ^ s) * G)) ≤ ENNReal.ofReal (C * σ ^ s) * ENNReal.ofReal σ * p.sN a (p.raw G) ∧
    p.iN a (p.raw ((A ^ n - p.fn 3 le_rfl (Par.mf fx ^ n)) * G)) ≤ ENNReal.ofReal (C * η) * ENNReal.ofReal σ * p.sN a (p.raw G) := by
  obtain ⟨K, c, hK, hc, hb⟩ := bf_bound fx
  have c1 : 0 < 1 / c := by positivity
  refine ⟨Real.toNNReal (2 * K + 2 * K * (C1 / c)), Real.toNNReal (c / (2 * (C1 + 1))), by
    rw [Real.toNNReal_pos]; positivity, fun p q0 η hη hq a ha n r s hr hn hs G => ?_⟩
  intro A σ
  have hσ : 0 < σ := by positivity
  rw [Real.coe_toNNReal _ (by positivity)]
  have hη' : (η:ℝ) ≤ c / (2 * (C1 + 1)) := by
    have : (η:ℝ) ≤ (Real.toNNReal (c / (2 * (C1 + 1))) : ℝ) := by exact_mod_cast hη
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  set x : ℝ := C1 * η with hx
  have x0 : 0 ≤ x := by positivity
  rw [ofReal_nn, ← hx] at hq
  set z : ℝ := 1 / c * x with hz
  have z0 : 0 ≤ z := by positivity
  have z1 : z ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hη'
    have h1 : 1 / c * x * (2 * c) ≤ 1 / 2 * (2 * c) := by
      rw [show 1 / c * x * (2 * c) = 2 * x by field_simp]
      nlinarith [η.2]
    exact le_of_mul_le_mul_right h1 (by positivity)
  have e1 : ∀ i (B : ℝ), 0 ≤ B → ENNReal.ofReal ((1 / c) ^ i * B) * (ENNReal.ofReal (x ^ i) * p.sN a (p.raw G)) =
      ENNReal.ofReal (z ^ i * B) * p.sN a (p.raw G) := fun i B hB => by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hz, mul_pow]; congr 2; ring
  have e2 : ∀ (B : ℝ) (m : ℕ), 0 ≤ B → ∑ i ∈ Finset.range m, ENNReal.ofReal (z ^ i * B) * p.sN a (p.raw G) ≤
      ENNReal.ofReal (2 * B) * p.sN a (p.raw G) := fun B m hB => by
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← Finset.sum_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (geo2 z0 z1 m) hB)) _
  have hKσ : 0 ≤ K * σ ^ s := by positivity
  have c2 : 2 * (K * σ ^ s) ≤ (2 * K + 2 * K * (C1 / c)) * σ ^ s := by
    have : 0 ≤ 2 * K * (C1 / c) * σ ^ s := by positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [A_expand]
    refine (sN_sum p a _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans ((e2 _ (r + 1) hKσ).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal c2) _)))
    rw [← e1 i _ hKσ]
    exact (U_fn p a ha _ _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (hb n r i s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hr hn hs).1) (U_pow p a ha q0 G x0 hq i))
  · rw [A_expand, ← ENNReal.ofReal_mul (by positivity)]
    refine (iN_sum p a _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans ((e2 _ (r + 1) (mul_nonneg hKσ hσ.le)).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)))
    · rw [← e1 i _ (mul_nonneg hKσ hσ.le)]
      refine (I_fn p a ha _ _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (U_pow p a ha q0 G x0 hq i))
      rw [← mul_assoc]
      exact (hb n r i s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hr hn hs).2
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right c2 hσ.le
  · have h := A_expand p q0 n 0 G
    have h1 : p.fn 3 le_rfl (Par.tf fx ^ 0) = 1 := by rw [pow_zero]; exact map_one (fnH p)
    have h2 : bf fx n 0 0 = Par.mf fx ^ n := by simp [bf]
    rw [h1, mul_one, Finset.sum_range_succ', h2, pow_zero, one_mul] at h
    rw [sub_mul, h, add_sub_cancel_right, ← ENNReal.ofReal_mul (by positivity)]
    have hB : 0 ≤ z * (K * σ) := by positivity
    refine (iN_sum p a _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans ((e2 _ n hB).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)))
    · rw [show z ^ i * (z * (K * σ)) = z ^ (i + 1) * (K * σ) by ring, ← e1 (i + 1) _ (by positivity)]
      refine (I_fn p a ha _ _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (U_pow p a ha q0 G x0 hq _))
      have := (hb n n (i + 1) 0 (Finset.mem_range.1 hi) le_rfl (by omega) (by omega)).2
      rwa [pow_zero, mul_one, mul_assoc] at this
    · have : z = C1 / c * η := by rw [hz, hx]; ring
      rw [this]
      have h3 : 0 ≤ 2 * K * η * σ := by positivity
      nlinarith

/-- The algebra of the assembly. -/
theorem assemble_alg {R : Type} [CommRing R] [Algebra ℝ R] (k A A1 A2 An t q1 q2 P0 : R) (a b c : ℝ)
    (h1 : k * (t * q1 + q2) ^ 2 = 0) (h2 : k ^ 2 * (t * q1 + q2) = 0) :
    P0 * (1 + algebraMap ℝ R a * k + algebraMap ℝ R b * k ^ 2) * (An + algebraMap ℝ R c * (A1 * (t * q1 + q2)) + algebraMap ℝ R (c * (c - 1) / 2) * (A2 * (t * q1 + q2) ^ 2)) =
    (An * P0 + a • (An * (k * P0)) + b • (An * (k * (k * P0)))) +
    (c • (A1 * t * (q1 * P0)) + c • (A1 * 1 * (q2 * P0)) + (a * c) • (A1 * t * (k * (q1 * P0))) + (a * c) • (A1 * 1 * (k * (q2 * P0)))) +
    ((c * (c - 1) / 2) • (A2 * t ^ 2 * (q1 * (q1 * P0))) + (c * (c - 1)) • (A2 * t * (q1 * (q2 * P0))) +
      (c * (c - 1) / 2) • (A2 * 1 * (q2 * (q2 * P0)))) := by
  obtain ⟨d, hd⟩ : ∃ d, c * (c - 1) = 2 * d := ⟨c * (c - 1) / 2, by ring⟩
  rw [hd, show 2 * d / 2 = d by ring]
  simp only [Algebra.smul_def, map_mul, map_ofNat]
  linear_combination (P0 * algebraMap ℝ R a * algebraMap ℝ R d * A2 + P0 * algebraMap ℝ R b * algebraMap ℝ R d * A2 * k) * h1 +
    (P0 * algebraMap ℝ R b * algebraMap ℝ R c * A1) * h2

theorem real1 {v σ η C C1 : ℝ} (hv : 0 ≤ v) (s0 : 0 ≤ σ) (s1 : σ ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    C * (1 + 2 * v + 2 * v ^ 2 + (v * C1 * σ + v * C1 * η + 2 * v ^ 2 * C1 * σ + 2 * v ^ 2 * C1 * η) +
      (v ^ 2 * C1 ^ 2 * σ ^ 2 + 2 * v ^ 2 * C1 ^ 2 * σ * η + v ^ 2 * C1 ^ 2 * η ^ 2)) ≤ C * (5 + 6 * C1 + 4 * C1 ^ 2) * (1 + v) ^ 2 := by
  have a1 : v * C1 * σ ≤ v * C1 := mul_le_of_le_one_right (by positivity) s1
  have a2 : v * C1 * η ≤ v * C1 := mul_le_of_le_one_right (by positivity) h1
  have a3 : 2 * v ^ 2 * C1 * σ ≤ 2 * v ^ 2 * C1 := mul_le_of_le_one_right (by positivity) s1
  have a4 : 2 * v ^ 2 * C1 * η ≤ 2 * v ^ 2 * C1 := mul_le_of_le_one_right (by positivity) h1
  have a5 : v ^ 2 * C1 ^ 2 * σ ^ 2 ≤ v ^ 2 * C1 ^ 2 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ s0 s1)
  have a6 : 2 * v ^ 2 * C1 ^ 2 * σ * η ≤ 2 * v ^ 2 * C1 ^ 2 := by
    rw [mul_assoc _ σ η]; exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ s1 h0 h1)
  have a7 : v ^ 2 * C1 ^ 2 * η ^ 2 ≤ v ^ 2 * C1 ^ 2 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1)
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have b1 : 0 ≤ C1 * v := by positivity
  have b2 : 0 ≤ C1 ^ 2 * v := by positivity
  have b3 : 0 ≤ C1 * v ^ 2 := by positivity
  nlinarith [sq_nonneg v, sq_nonneg C1]

theorem real2 {v σ η n ϖ sϖ C C1 : ℝ} (hv : v = n * ϖ) (hn : 0 ≤ n) (s0 : 0 ≤ σ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hσ : σ ^ 2 * (n + 1) = 1) (w0 : 0 ≤ ϖ) (w1 : ϖ ≤ 1) (hw : sϖ ^ 2 = ϖ) (hw0 : 0 ≤ sϖ) :
    C * (η * (1 + 2 * v + 2 * v ^ 2) + (v * C1 * σ + v * C1 * η + 2 * v ^ 2 * C1 * σ + 2 * v ^ 2 * C1 * η) +
      (v ^ 2 * C1 ^ 2 * σ ^ 2 + 2 * v ^ 2 * C1 ^ 2 * σ * η + v ^ 2 * C1 ^ 2 * η ^ 2)) ≤
      C * (2 + 8 * C1 + 4 * C1 ^ 2) * (η + sϖ) * (1 + v) ^ 2 := by
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have sw1 : sϖ ≤ 1 := by nlinarith
  have key : v * σ ≤ sϖ * (1 + v) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have : (v * σ) ^ 2 ≤ ϖ * (1 + v) := by
      have e : (v * σ) ^ 2 * (n + 1) = v ^ 2 := by linear_combination v ^ 2 * hσ
      have : (v * σ) ^ 2 * (n + 1) ≤ ϖ * (1 + v) * (n + 1) := by
        rw [e]; nth_rewrite 1 [hv]; rw [hv]
        have : 0 ≤ n * ϖ ^ 2 * n := by positivity
        have h2 : 0 ≤ ϖ * (1 + n * ϖ + n) := by positivity
        nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    calc _ ≤ ϖ * (1 + v) := this
      _ ≤ ϖ * (1 + v) * (1 + v) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by rw [← hw]; ring
  set V := 1 + v with hV
  have V1 : 1 ≤ V := by linarith
  have vV : v ≤ V := by linarith
  have VV : V ≤ V ^ 2 := by nlinarith
  have hvs : 0 ≤ v * σ := by positivity
  have a0 : η * (1 + 2 * v + 2 * v ^ 2) ≤ 2 * η * V ^ 2 := by rw [hV]; nlinarith [mul_nonneg h0 v0]
  have a1 : v * C1 * σ ≤ C1 * (sϖ * V ^ 2) := by
    calc _ = C1 * (v * σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans (mul_le_mul_of_nonneg_left VV hw0)) hC1
  have a2 : v * C1 * η ≤ C1 * (η * V ^ 2) := by
    calc _ = C1 * (η * v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (vV.trans VV) h0) hC1
  have a3 : 2 * v ^ 2 * C1 * σ ≤ 2 * (C1 * (sϖ * V ^ 2)) := by
    calc _ = 2 * (C1 * (v * σ * v)) := by ring
      _ ≤ 2 * (C1 * (sϖ * V * V)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul key vV v0 (by positivity)) hC1) (by norm_num)
      _ = _ := by ring
  have v2 : v ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ v0 vV 2
  have a4 : 2 * v ^ 2 * C1 * η ≤ 2 * (C1 * (η * V ^ 2)) := by
    calc _ = 2 * (C1 * (η * v ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v2 h0) hC1) (by norm_num)
  have a5 : v ^ 2 * C1 ^ 2 * σ ^ 2 ≤ C1 ^ 2 * (sϖ * V ^ 2) := by
    calc _ = C1 ^ 2 * (v * σ) ^ 2 := by ring
      _ ≤ C1 ^ 2 * (sϖ * V) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvs key 2) (by positivity)
      _ = C1 ^ 2 * (sϖ * (sϖ * V ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) sw1) (by positivity)
  have a6 : 2 * v ^ 2 * C1 ^ 2 * σ * η ≤ 2 * (C1 ^ 2 * (sϖ * V ^ 2)) := by
    calc _ = 2 * (C1 ^ 2 * (v * σ * v * η)) := by ring
      _ ≤ 2 * (C1 ^ 2 * (sϖ * V * V * 1)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul key vV v0 (by positivity)) h1 h0 (by positivity)) (by positivity)) (by norm_num)
      _ = _ := by ring
  have a7 : v ^ 2 * C1 ^ 2 * η ^ 2 ≤ C1 ^ 2 * (η * V ^ 2) := by
    calc _ = C1 ^ 2 * (η * (η * v ^ 2)) := by ring
      _ ≤ C1 ^ 2 * (η * (1 * V ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul h1 v2 (by positivity) zero_le_one) h0) (by positivity)
      _ = _ := by ring
  rw [mul_assoc C, mul_assoc C]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have b1 : 0 ≤ C1 * (η * V ^ 2) := by positivity
  have b2 : 0 ≤ C1 * (sϖ * V ^ 2) := by positivity
  have b3 : 0 ≤ C1 ^ 2 * (η * V ^ 2) := by positivity
  have b4 : 0 ≤ C1 ^ 2 * (sϖ * V ^ 2) := by positivity
  have b5 : 0 ≤ sϖ * V ^ 2 := by positivity
  have : (2 + 8 * C1 + 4 * C1 ^ 2) * (η + sϖ) * V ^ 2 = 2 * η * V ^ 2 + 2 * (sϖ * V ^ 2) + 8 * (C1 * (η * V ^ 2)) + 8 * (C1 * (sϖ * V ^ 2))
    + 4 * (C1 ^ 2 * (η * V ^ 2)) + 4 * (C1 ^ 2 * (sϖ * V ^ 2)) := by ring
  rw [this]
  linarith

section asm

variable {p : Par fx} (T U : P3 p → ℝ≥0∞) (P0 : P3 p)

def PP' (X : P3 p) (x : ℝ) : Prop := 0 ≤ x ∧ T X ≤ ENNReal.ofReal x * U P0
theorem PP'.add {T U : P3 p → ℝ≥0∞} {P0 : P3 p} (hadd : ∀ f g, T (f + g) ≤ T f + T g) {X Y : P3 p} {x y : ℝ} (hX : PP' T U P0 X x) (hY : PP' T U P0 Y y) :
    PP' T U P0 (X + Y) (x + y) := by
  refine ⟨add_nonneg hX.1 hY.1, (hadd _ _).trans ?_⟩
  rw [ENNReal.ofReal_add hX.1 hY.1, add_mul]
  exact add_le_add hX.2 hY.2
theorem PP'.term {T U : P3 p → ℝ≥0∞} {P0 : P3 p} (hsm : ∀ (c : ℝ) f, 0 ≤ c → T (c • f) ≤ ENNReal.ofReal c * T f) {E G : P3 p} {c D g : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hE : T (E * G) ≤ ENNReal.ofReal D * U G) (hG : PP' U U P0 G g) : PP' T U P0 (c • (E * G)) (c * (D * g)) := by
  refine ⟨mul_nonneg hc (mul_nonneg hD hG.1), (hsm _ _ hc).trans ?_⟩
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hD, mul_assoc, mul_assoc]
  exact mul_le_mul_right (hE.trans (mul_le_mul_right hG.2 _)) _
theorem PP'.mul {U : P3 p → ℝ≥0∞} {P0 : P3 p} (hmul : ∀ f g, U (f * g) ≤ U f * U g) {x G : P3 p} {α g : ℝ} (hα : 0 ≤ α) (hx : U x ≤ ENNReal.ofReal α)
    (hG : PP' U U P0 G g) : PP' U U P0 (x * G) (α * g) := by
  refine ⟨mul_nonneg hα hG.1, (hmul _ _).trans ?_⟩
  rw [ENNReal.ofReal_mul hα, mul_assoc]
  exact mul_le_mul' hx hG.2

end asm

/-- The ten terms. -/
theorem assemble0 (p : Par fx) (A q1 q2 P0 An : P3 p) (T U : P3 p → ℝ≥0∞) (η : ℝ) (n : ℕ) (C C0 C1 σ : ℝ)
    (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hη : 0 ≤ η) (hσ : 0 ≤ σ) (h1 : p.JJ q1) (h2 : p.JJ q2)
    (hadd : ∀ f g, T (f + g) ≤ T f + T g) (hsm : ∀ (c : ℝ) f, 0 ≤ c → T (c • f) ≤ ENNReal.ofReal c * T f) (hmul : ∀ f g, U (f * g) ≤ U f * U g)
    (uk : U (Tr.k2 p.N p.ϖ) ≤ ENNReal.ofReal p.ϖ) (u1 : U q1 ≤ ENNReal.ofReal (C1 * p.ϖ)) (u2 : U q2 ≤ ENNReal.ofReal (C1 * η * p.ϖ))
    (hT : ∀ r s, r ≤ n → n ≤ r + 2 → s ≤ 2 → ∀ G, T (A ^ r * p.fn 3 le_rfl (Par.tf fx ^ s) * G) ≤ ENNReal.ofReal (C * σ ^ s) * U G)
    (hAn : ∀ G, T (An * G) ≤ ENNReal.ofReal C0 * U G) :
    let v := n * p.ϖ
    T (P0 * (1 + Tr.k2 p.N p.ϖ) ^ (2 * n) * (An + ((A + p.fn 3 le_rfl (Par.tf fx) * q1 + q2) ^ n - A ^ n))) ≤
      ENNReal.ofReal (C0 * (1 + 2 * v + 2 * v ^ 2) + C * ((v * C1 * σ + v * C1 * η + 2 * v ^ 2 * C1 * σ + 2 * v ^ 2 * C1 * η) +
      (v ^ 2 * C1 ^ 2 * σ ^ 2 + 2 * v ^ 2 * C1 ^ 2 * σ * η + v ^ 2 * C1 ^ 2 * η ^ 2))) * U P0 := by
  intro v
  set k : P3 p := Tr.k2 p.N p.ϖ with hk
  set t : P3 p := p.fn 3 le_rfl (Par.tf fx) with ht
  have jk : p.JJ k := JJ_k2 p
  have jB : p.JJ (t * q1 + q2) := JJ_add p (JJ_mul p _ h1) h2
  have k3 : k ^ 3 = 0 := by rw [pow_succ, pow_two]; exact JJ3 p jk jk jk
  have B3 : (t * q1 + q2) ^ 3 = 0 := by rw [pow_succ, pow_two]; exact JJ3 p jB jB jB
  have kB : k * (t * q1 + q2) ^ 2 = 0 := by rw [pow_two, ← mul_assoc]; exact JJ3 p jk jB jB
  have kkB : k ^ 2 * (t * q1 + q2) = 0 := by rw [pow_two]; exact JJ3 p jk jk jB
  have ch : ∀ m : ℕ, ((m.choose 2 : ℕ) : P3 p) = algebraMap ℝ (P3 p) ((m:ℝ) * (m - 1) / 2) := fun m => by
    rw [← Nat.cast_choose_two, map_natCast]
  have ek : (1 + k) ^ (2 * n) = 1 + algebraMap ℝ (P3 p) (2 * n) * k + algebraMap ℝ (P3 p) (2 * n * (2 * n - 1) / 2) * k ^ 2 := by
    rw [add_pow3 1 k k3, ch, ← map_natCast (algebraMap ℝ (P3 p))]
    simp only [one_pow, one_mul]; push_cast; rfl
  have eM : An + ((A + t * q1 + q2) ^ n - A ^ n) = An + algebraMap ℝ (P3 p) n * (A ^ (n - 1) * (t * q1 + q2)) +
      algebraMap ℝ (P3 p) ((n:ℝ) * (n - 1) / 2) * (A ^ (n - 2) * (t * q1 + q2) ^ 2) := by
    rw [add_assoc A, add_pow3 A _ B3, ch, ← map_natCast (algebraMap ℝ (P3 p))]; ring
  rw [ek, eM, assemble_alg k A (A ^ (n - 1)) (A ^ (n - 2)) An t q1 q2 P0 (2 * n) _ n kB kkB]
  have w0 := p.ϖpos.le
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have nn : 0 ≤ (n:ℝ) * (n - 1) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1:ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have nn2 : 0 ≤ 2 * (n:ℝ) * (2 * n - 1) / 2 := by nlinarith
  have t0 : p.fn 3 le_rfl (Par.tf fx ^ 0) = 1 := by rw [pow_zero]; exact map_one (fnH p)
  have t1 : p.fn 3 le_rfl (Par.tf fx ^ 1) = t := by rw [pow_one]
  have t2 : p.fn 3 le_rfl (Par.tf fx ^ 2) = t ^ 2 := map_pow (fnH p) _ _
  have T10 : ∀ G, T (A ^ (n - 1) * 1 * G) ≤ ENNReal.ofReal C * U G := fun G => by
    have := hT (n - 1) 0 (by omega) (by omega) (by omega) G
    rwa [t0, pow_zero, mul_one C] at this
  have T11 : ∀ G, T (A ^ (n - 1) * t * G) ≤ ENNReal.ofReal (C * σ) * U G := fun G => by
    have := hT (n - 1) 1 (by omega) (by omega) (by omega) G
    rwa [t1, pow_one] at this
  have T20 : ∀ G, T (A ^ (n - 2) * 1 * G) ≤ ENNReal.ofReal C * U G := fun G => by
    have := hT (n - 2) 0 (by omega) (by omega) (by omega) G
    rwa [t0, pow_zero, mul_one C] at this
  have T21 : ∀ G, T (A ^ (n - 2) * t * G) ≤ ENNReal.ofReal (C * σ) * U G := fun G => by
    have := hT (n - 2) 1 (by omega) (by omega) (by omega) G
    rwa [t1, pow_one] at this
  have T22 : ∀ G, T (A ^ (n - 2) * t ^ 2 * G) ≤ ENNReal.ofReal (C * σ ^ 2) * U G := fun G => by
    have := hT (n - 2) 2 (by omega) (by omega) (by omega) G
    rwa [t2] at this
  have Q0 : PP' U U P0 P0 1 := ⟨zero_le_one, by simp⟩
  have cs : 0 ≤ C * σ := mul_nonneg hC hσ
  have cs2 : 0 ≤ C * σ ^ 2 := mul_nonneg hC (sq_nonneg _)
  have c1 : 0 ≤ C1 * p.ϖ := mul_nonneg hC1 w0
  have c2 : 0 ≤ C1 * η * p.ϖ := mul_nonneg (mul_nonneg hC1 hη) w0
  have Qk := Q0.mul hmul w0 uk
  have Qkk := Qk.mul hmul w0 uk
  have Q1 := Q0.mul hmul c1 u1
  have Q2 := Q0.mul hmul c2 u2
  have Qk1 := Q1.mul hmul w0 uk
  have Qk2 := Q2.mul hmul w0 uk
  have Q11 := Q1.mul hmul c1 u1
  have Q12 := Q2.mul hmul c1 u1
  have Q22 := Q2.mul hmul c2 u2
  have a0 : (0:ℝ) ≤ 2 * n := by positivity
  have a1 : (0:ℝ) ≤ 2 * n * n := by positivity
  have F0 : PP' T U P0 (An * P0) (C0 * 1) := ⟨by rw [mul_one]; exact hC0, by rw [mul_one]; exact hAn P0⟩
  have fin := (((F0.add hadd (PP'.term hsm a0 hC0 (hAn _) Qk)).add hadd (PP'.term hsm nn2 hC0 (hAn _) Qkk)).add hadd
    ((((PP'.term hsm n0 cs (T11 _) Q1).add hadd (PP'.term hsm n0 hC (T10 _) Q2)).add hadd (PP'.term hsm a1 cs (T11 _) Qk1)).add hadd
      (PP'.term hsm a1 hC (T10 _) Qk2))).add hadd
    (((PP'.term hsm (by linarith : 0 ≤ (n:ℝ) * (n - 1) / 2) cs2 (T22 _) Q11).add hadd (PP'.term hsm nn cs (T21 _) Q12)).add hadd
      (PP'.term hsm (by linarith : 0 ≤ (n:ℝ) * (n - 1) / 2) hC (T20 _) Q22))
  refine fin.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have n1 : (n:ℝ) * (n - 1) ≤ n ^ 2 := by nlinarith
  have n2 : 2 * (n:ℝ) * (2 * n - 1) / 2 ≤ 2 * n ^ 2 := by nlinarith
  have b1 : 2 * (n:ℝ) * (2 * n - 1) / 2 * (C0 * (p.ϖ * (p.ϖ * 1))) ≤ 2 * n ^ 2 * (C0 * (p.ϖ * (p.ϖ * 1))) := mul_le_mul_of_nonneg_right n2 (by positivity)
  have b2 : (n:ℝ) * (n - 1) / 2 * (C * σ ^ 2 * (C1 * p.ϖ * (C1 * p.ϖ * 1))) ≤ n ^ 2 * (C * σ ^ 2 * (C1 * p.ϖ * (C1 * p.ϖ * 1))) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have b3 : (n:ℝ) * (n - 1) * (C * σ * (C1 * p.ϖ * (C1 * η * p.ϖ * 1))) ≤ 2 * n ^ 2 * (C * σ * (C1 * p.ϖ * (C1 * η * p.ϖ * 1))) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have b4 : (n:ℝ) * (n - 1) / 2 * (C * (C1 * η * p.ϖ * (C1 * η * p.ϖ * 1))) ≤ n ^ 2 * (C * (C1 * η * p.ϖ * (C1 * η * p.ϖ * 1))) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have E : C0 * (1 + 2 * v + 2 * v ^ 2) + C * ((v * C1 * σ + v * C1 * η + 2 * v ^ 2 * C1 * σ + 2 * v ^ 2 * C1 * η) +
      (v ^ 2 * C1 ^ 2 * σ ^ 2 + 2 * v ^ 2 * C1 ^ 2 * σ * η + v ^ 2 * C1 ^ 2 * η ^ 2)) =
      C0 * 1 + 2 * n * (C0 * (p.ϖ * 1)) + 2 * n ^ 2 * (C0 * (p.ϖ * (p.ϖ * 1))) +
      (n * (C * σ * (C1 * p.ϖ * 1)) + n * (C * (C1 * η * p.ϖ * 1)) + 2 * n * n * (C * σ * (p.ϖ * (C1 * p.ϖ * 1))) +
        2 * n * n * (C * (p.ϖ * (C1 * η * p.ϖ * 1)))) +
      (n ^ 2 * (C * σ ^ 2 * (C1 * p.ϖ * (C1 * p.ϖ * 1))) + 2 * n ^ 2 * (C * σ * (C1 * p.ϖ * (C1 * η * p.ϖ * 1))) +
        n ^ 2 * (C * (C1 * η * p.ϖ * (C1 * η * p.ϖ * 1)))) := by
    show C0 * (1 + 2 * (n * p.ϖ) + 2 * (n * p.ϖ) ^ 2) + C * ((n * p.ϖ * C1 * σ + n * p.ϖ * C1 * η + 2 * (n * p.ϖ) ^ 2 * C1 * σ + 2 * (n * p.ϖ) ^ 2 * C1 * η) +
      ((n * p.ϖ) ^ 2 * C1 ^ 2 * σ ^ 2 + 2 * (n * p.ϖ) ^ 2 * C1 ^ 2 * σ * η + (n * p.ϖ) ^ 2 * C1 ^ 2 * η ^ 2)) = _
    ring
  rw [E]
  linarith

theorem pw_two (a n : ℕ) (ha : a ≤ 3) : pw a (2 * (n:ℤ)) ≤ 4 * pw a n := by
  have h1 : Real.sqrt (1 + |((2 * (n:ℤ) : ℤ):ℝ)|) ≤ Real.sqrt 2 * Real.sqrt (1 + |((n:ℤ):ℝ)|) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    rw [abs_mul, abs_two, Nat.abs_cast]
    linarith
  unfold pw
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 a).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h2 : (1:ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have h3 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc Real.sqrt 2 ^ a ≤ Real.sqrt 2 ^ 4 := pow_le_pow_right₀ h2 (by omega)
    _ = 4 := by rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, h3]; norm_num

end Laws1

/-- **Powers, without loss.** `e k` is the coefficient of `μ^k x^n` of the law, with the factors `(-Λ)^n ν^k`. -/
theorem fold_pow (fx : Fx) (C1 : ℝ≥0) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (q0 q1 q2 : p.PA 3 le_rfl) (η : ℝ≥0), η ≤ δ → p.ϖ ≤ η →
    p.JJ q1 → p.JJ q2 → p.sN 3 (p.raw q0) ≤ C1 * η → p.sN 3 (p.raw q1) ≤ C1 * ENNReal.ofReal p.ϖ →
    p.sN 3 (p.raw q2) ≤ C1 * η * ENNReal.ofReal p.ϖ → ∀ (n : ℕ) (e : ℕ → ℝ),
    let M := p.fn 3 le_rfl (Par.mf fx) + p.fn 3 le_rfl (Par.tf fx ^ 2) * q0 + p.fn 3 le_rfl (Par.tf fx) * q1 + q2
    let P : p.PA 3 le_rfl := Tr.cst p.N (LA.sgl (2 * (n:ℤ)) 1) * Tr.ser p.N (fun k => algebraMap ℝ _ (e k)) * (1 + Tr.k2 p.N p.ϖ) ^ (2 * n)
    let B := ENNReal.ofReal (p.Ro ^ (2 * n) * (1 + n * p.ϖ) ^ 2 * ∑ k ∈ Finset.range p.N, |e k|)
    (∀ a ≤ 3, p.sN a (p.raw (P * M ^ n)) ≤ C * ENNReal.ofReal (pw a n) * B) ∧
    (∀ a ≤ 2, p.iN (a + 1) (p.raw (P * M ^ n)) ≤ C * ENNReal.ofReal (pw a n) * B) ∧
    ∀ a ≤ 2, p.iN (a + 1) (p.raw (P * (M ^ n - p.fn 3 le_rfl (Par.mf fx ^ n)))) ≤
      C * (η + ENNReal.ofReal (Real.sqrt p.ϖ)) * ENNReal.ofReal (pw a n) * B := by
  obtain ⟨C, δ, hδ, h⟩ := Laws1.A_pow fx C1
  refine ⟨4 * C * (5 + 8 * C1 + 4 * C1 ^ 2), min δ 1, lt_min hδ one_pos, ?_⟩
  intro p q0 q1 q2 η hη hϖ j1 j2 h0 h1 h2 n e M P B
  have hη1 : (η:ℝ) ≤ 1 := by exact_mod_cast hη.trans (min_le_right _ _)
  have hA := h p q0 η (hη.trans (min_le_left _ _)) h0
  set A := p.fn 3 le_rfl (Par.mf fx) + p.fn 3 le_rfl (Par.tf fx ^ 2) * q0 with hAdef
  set P0 : p.PA 3 le_rfl := Tr.cst p.N (LA.sgl (2 * (n:ℤ)) 1) * Tr.ser p.N (fun k => algebraMap ℝ _ (e k)) with hP0
  set S := ∑ k ∈ Finset.range p.N, |e k| with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  set σ : ℝ := 1 / Real.sqrt (n + 1) with hσ
  have sq0 : 0 < Real.sqrt ((n:ℝ) + 1) := Real.sqrt_pos.2 hn
  have σ0 : 0 < σ := by positivity
  have σ1 : σ ≤ 1 := by rw [hσ, div_le_one sq0, Real.one_le_sqrt]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have σ2 : σ ^ 2 * (n + 1) = 1 := by rw [hσ, div_pow, one_pow, Real.sq_sqrt hn.le]; field_simp
  have σ3 : Real.sqrt ((n:ℝ) + 1) * σ = 1 := by rw [hσ]; field_simp
  have w0 := p.ϖpos.le
  set v : ℝ := n * p.ϖ with hv
  have v0 : 0 ≤ v := by positivity
  have R0 : 0 ≤ p.Ro ^ (2 * n) := pow_nonneg p.Ro_pos.le _
  have u1 : ∀ a ≤ 3, p.sN a (p.raw q1) ≤ ENNReal.ofReal (C1 * p.ϖ) := fun a ha => (p.sN_mono ha _).trans (h1.trans (by
    rw [ENNReal.ofReal_mul C1.coe_nonneg, ENNReal.ofReal_coe_nnreal]))
  have u2 : ∀ a ≤ 3, p.sN a (p.raw q2) ≤ ENNReal.ofReal (C1 * η * p.ϖ) := fun a ha => (p.sN_mono ha _).trans (h2.trans (by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul C1.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]))
  have eP : ∀ X, P * X = P0 * (1 + Tr.k2 p.N p.ϖ) ^ (2 * n) * X := fun X => rfl
  have e1 : M ^ n = A ^ n + (M ^ n - A ^ n) := by ring
  have e2 : M ^ n - p.fn 3 le_rfl (Par.mf fx ^ n) = (A ^ n - p.fn 3 le_rfl (Par.mf fx ^ n)) + (M ^ n - A ^ n) := by ring
  have r1 := Laws1.real1 v0 σ0.le σ1 η.coe_nonneg hη1 C.coe_nonneg C1.coe_nonneg
  have r2 := Laws1.real2 (sϖ := Real.sqrt p.ϖ) hv (Nat.cast_nonneg n) σ0.le η.coe_nonneg hη1 C.coe_nonneg C1.coe_nonneg σ2 w0 p.ϖle (Real.sq_sqrt w0) (Real.sqrt_nonneg _)
  have t0 : p.fn 3 le_rfl (Par.tf fx ^ 0) = 1 := by rw [pow_zero]; exact map_one (Laws1.fnH p)
  have cc : ((4 * C * (5 + 8 * C1 + 4 * C1 ^ 2) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (4 * C * (5 + 8 * C1 + 4 * C1 ^ 2)) := by
    rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
  have pwp : ∀ a : ℕ, 0 < pw a (n:ℤ) := fun a => Par.pw_pos a _
  -- the final step, for a bound `D` in front
  have last : ∀ (a : ℕ) (_ : a ≤ 3) (D pp : ℝ), 0 ≤ D → 0 ≤ pp → ∀ x : ℝ≥0∞, x ≤ ENNReal.ofReal (D * (1 + v) ^ 2) * p.sN a (p.raw P0) →
      x ≤ ENNReal.ofReal (4 * D) * ENNReal.ofReal (pw a n) * B := fun a ha D pp hD _ x hx => by
    refine hx.trans ((mul_le_mul_right (Laws1.U_P0 p a ha n e) _).trans ?_)
    show _ ≤ _ * ENNReal.ofReal (p.Ro ^ (2 * n) * (1 + v) ^ 2 * S)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pwp a).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (Laws1.pw_two a n ha) (show 0 ≤ D * (1 + v) ^ 2 * p.Ro ^ (2 * n) * S by positivity)
    calc _ = D * (1 + v) ^ 2 * p.Ro ^ (2 * n) * S * pw a (2 * (n:ℤ)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have pws : ∀ a : ℕ, pw (a + 1) (n:ℤ) = pw a n * Real.sqrt (n + 1) := fun a => by
    unfold pw; rw [pow_succ]; congr 2; push_cast; rw [Nat.abs_cast]; ring
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · have h3 := Laws1.assemble0 p A q1 q2 P0 (A ^ n) (fun f => p.sN a (p.raw f)) (fun f => p.sN a (p.raw f)) η n C C C1 σ C.2 C.2 C1.2 η.2 σ0.le
      j1 j2 (fun f g => p.sN_add a _ _) (fun c f hc => by
        show p.sN a (c • p.raw f) ≤ _
        rw [p.sN_smul, abs_of_nonneg hc]) (fun f g => (sN_mul p a ha f g).1) (Laws1.U_k2 p a) (u1 a ha) (u2 a ha)
      (fun r s hr hn' hs G => (hA a ha n r s hr hn' hs G).1) (fun G => by
        have := (hA a ha n n 0 le_rfl (by omega) (by omega) G).1
        rwa [t0, mul_one, pow_zero, mul_one] at this)
    rw [eP, e1, cc]
    refine (last a ha (C * (5 + 6 * C1 + 4 * C1 ^ 2)) 1 (by positivity) zero_le_one _ (h3.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _))).trans ?_
    · refine le_trans (le_of_eq ?_) r1; rw [hv]; ring
    · refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
      have : 0 ≤ (C:ℝ) * C1 := by positivity
      nlinarith
  · have ha3 : a + 1 ≤ 3 := by omega
    have h3 := Laws1.assemble0 p A q1 q2 P0 (A ^ n) (fun f => ENNReal.ofReal (Real.sqrt (n + 1)) * p.iN (a + 1) (p.raw f)) (fun f => p.sN (a + 1) (p.raw f))
      η n C C C1 σ C.2 C.2 C1.2 η.2 σ0.le
      j1 j2 (fun f g => by rw [← mul_add]; exact mul_le_mul_right (p.iN_add (a + 1) _ _) _) (fun c f hc => by
        show _ * p.iN (a + 1) (c • p.raw f) ≤ _
        rw [p.iN_smul, abs_of_nonneg hc]; exact le_of_eq (by ring)) (fun f g => (sN_mul p (a + 1) ha3 f g).1) (Laws1.U_k2 p (a + 1)) (u1 _ ha3) (u2 _ ha3)
      (fun r s hr hn' hs G => by
        refine (mul_le_mul_right (hA (a + 1) ha3 n r s hr hn' hs G).2.1 _).trans (le_of_eq ?_)
        rw [mul_comm (ENNReal.ofReal (C * _)) (ENNReal.ofReal σ), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul sq0.le, σ3, ENNReal.ofReal_one, one_mul]; try rfl) (fun G => by
        have := (hA (a + 1) ha3 n n 0 le_rfl (by omega) (by omega) G).2.1
        rw [t0, mul_one, pow_zero, mul_one] at this
        refine (mul_le_mul_right this _).trans (le_of_eq ?_)
        rw [mul_comm (ENNReal.ofReal (C:ℝ)) (ENNReal.ofReal σ), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul sq0.le, σ3, ENNReal.ofReal_one, one_mul]; try rfl)
    rw [eP, e1, cc]
    have h4 := last (a + 1) ha3 (C * (5 + 6 * C1 + 4 * C1 ^ 2)) 1 (by positivity) zero_le_one _ (h3.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
      refine le_trans (le_of_eq ?_) r1; rw [hv]; ring)) _))
    rw [pws, ENNReal.ofReal_mul (pwp a).le] at h4
    have h5 := mul_le_mul_right h4 (ENNReal.ofReal σ)
    rw [← mul_assoc, ← ENNReal.ofReal_mul σ0.le, mul_comm σ, σ3, ENNReal.ofReal_one, one_mul] at h5
    refine h5.trans ?_
    have e5 : ENNReal.ofReal σ * ENNReal.ofReal (Real.sqrt (n + 1)) = 1 := by
      rw [← ENNReal.ofReal_mul σ0.le, mul_comm σ, σ3, ENNReal.ofReal_one]
    calc _ = (ENNReal.ofReal σ * ENNReal.ofReal (Real.sqrt (n + 1))) * (ENNReal.ofReal (4 * (C * (5 + 6 * C1 + 4 * C1 ^ 2))) * ENNReal.ofReal (pw a n) * B) := by ring
      _ ≤ _ := by
        rw [e5, one_mul]
        refine mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
        have : 0 ≤ (C:ℝ) * C1 := by positivity
        nlinarith
  · have ha3 : a + 1 ≤ 3 := by omega
    have h3 := Laws1.assemble0 p A q1 q2 P0 (A ^ n - p.fn 3 le_rfl (Par.mf fx ^ n)) (fun f => ENNReal.ofReal (Real.sqrt (n + 1)) * p.iN (a + 1) (p.raw f))
      (fun f => p.sN (a + 1) (p.raw f))
      η n C (C * η) C1 σ C.2 (by positivity) C1.2 η.2 σ0.le
      j1 j2 (fun f g => by rw [← mul_add]; exact mul_le_mul_right (p.iN_add (a + 1) _ _) _) (fun c f hc => by
        show _ * p.iN (a + 1) (c • p.raw f) ≤ _
        rw [p.iN_smul, abs_of_nonneg hc]; exact le_of_eq (by ring)) (fun f g => (sN_mul p (a + 1) ha3 f g).1) (Laws1.U_k2 p (a + 1)) (u1 _ ha3) (u2 _ ha3)
      (fun r s hr hn' hs G => by
        refine (mul_le_mul_right (hA (a + 1) ha3 n r s hr hn' hs G).2.1 _).trans (le_of_eq ?_)
        rw [mul_comm (ENNReal.ofReal (C * _)) (ENNReal.ofReal σ), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul sq0.le, σ3, ENNReal.ofReal_one, one_mul]; try rfl) (fun G => by
        refine (mul_le_mul_right (hA (a + 1) ha3 n n 0 le_rfl (by omega) (by omega) G).2.2 _).trans (le_of_eq ?_)
        rw [mul_comm (ENNReal.ofReal (C * η)) (ENNReal.ofReal σ), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul sq0.le, σ3, ENNReal.ofReal_one, one_mul]; try rfl)
    rw [eP, e2, cc]
    have h4 := last (a + 1) ha3 (C * (2 + 8 * C1 + 4 * C1 ^ 2) * (η + Real.sqrt p.ϖ)) 1 (by positivity) zero_le_one _ (h3.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by refine le_trans (le_of_eq ?_) r2; rw [hv]; ring)) _))
    rw [pws, ENNReal.ofReal_mul (pwp a).le] at h4
    have h5 := mul_le_mul_right h4 (ENNReal.ofReal σ)
    rw [← mul_assoc, ← ENNReal.ofReal_mul σ0.le, mul_comm σ, σ3, ENNReal.ofReal_one, one_mul] at h5
    refine h5.trans ?_
    have e5 : ENNReal.ofReal σ * ENNReal.ofReal (Real.sqrt (n + 1)) = 1 := by
      rw [← ENNReal.ofReal_mul σ0.le, mul_comm σ, σ3, ENNReal.ofReal_one]
    calc _ = (ENNReal.ofReal σ * ENNReal.ofReal (Real.sqrt (n + 1))) * (ENNReal.ofReal (4 * (C * (2 + 8 * C1 + 4 * C1 ^ 2) * (η + Real.sqrt p.ϖ))) * ENNReal.ofReal (pw a n) * B) := by ring
      _ ≤ _ := by
        rw [e5, one_mul]
        refine mul_le_mul_left (mul_le_mul_left ?_ _) _
        rw [← ENNReal.ofReal_coe_nnreal (p := η), ← ENNReal.ofReal_add η.coe_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [C.2]

end

end ExA

end KerrPerfectFluid
