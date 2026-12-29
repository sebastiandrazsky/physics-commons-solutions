import KerrSource.Core.Algebra.WeightedSeries
import KerrSource.Core.Algebra.Truncated
import KerrSource.Core.Setup.State

/-! # The algebras of functions on the path, the path, the norms

`ς = σ^{1/2}`. On the path `ζ = ς⁻¹ γ⁻¹`, `η = r ς γ`, `r = x + x(1-x)(ℓ + ϖ κ₁)`, `γ = (1 + g)(1 + ϖ κ₂)`, `0 ≤ x ≤ 1`.
`σ`-radius of the laws: `Ro²`; `ζ`-radius of the fields: `Z = θ Ro`; inner radius of `ς`: `Z/3`. -/

open Polynomial Set
open scoped ENNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false

noncomputable section

/-- Absolute constants: the profile, its maximum, and `θ`. -/
structure Fx where
  (t ρs θ : ℝ)
  b : Base t
  ht : Analytic.IsT1 t
  hs : ρs ∈ Ioo (0:ℝ) 1
  hcrit : deriv (Analytic.M t) ρs = 0
  hmax : ∀ ρ ∈ Icc (0:ℝ) 1, Analytic.M t ρ ≤ Analytic.M t ρs
  lead : b.Lead
  θpos : 0 < θ
  θle : θ ≤ 1 / 4
  /-- `|s| ≤ Λ Ro²/2` in the norm of the core -/
  θlaw : θ ^ 2 * (1 + ∑' a : ℕ, |cf b.ch.1 a a| * 6 ^ a) ≤ Analytic.Amp t * Analytic.M t ρs / 8

namespace Fx

variable (fx : Fx)

def A : ℝ := Analytic.Amp fx.t
def lam : ℝ := Analytic.lam fx.t
def Λ : ℝ := fx.A * Analytic.M fx.t fx.ρs / 4
/-- `m = M/M_*`. -/
def m (x : ℝ) : ℝ := Analytic.M fx.t x / Analytic.M fx.t fx.ρs

end Fx

/-- The radius `Ro` of `ς`. -/
structure Rd (fx : Fx) where
  Ro : ℝ
  hR : 6 ≤ fx.θ * Ro

/-- Radii: `ϖ` of `κ`, `ν` of `μ`; `μ^N = 0`. -/
structure Par (fx : Fx) extends Rd fx where
  (ϖ ν : ℝ) (N : ℕ)
  ϖpos : 0 < ϖ
  ϖle : ϖ ≤ 1
  νnn : 0 ≤ ν
  νle : ν ≤ 1
  Npos : 0 < N

/-! ## Weights -/

/-- `ω_j` for the annulus `ri ≤ |ς| ≤ R`. -/
def om (R ri : ℝ) (j : ℤ) : ℝ := if 0 ≤ j then R ^ j else ri ^ j
/-- `(1 + |j|)^{a/2}`. -/
def pw (a : ℕ) (j : ℤ) : ℝ := Real.sqrt (1 + |(j:ℝ)|) ^ a

abbrev I01 := Icc (0:ℝ) 1
abbrev CI := C(I01, ℝ)
/-- `∫₀¹ |f|`. -/
def intA (f : CI) : ℝ := ∫ x in (0:ℝ)..1, |f (projIcc 0 1 zero_le_one x)|

private theorem zpow_anti {R ri : ℝ} (h0 : 0 < ri) (h : ri ≤ R) {j : ℤ} (hj : j ≤ 0) : R ^ j ≤ ri ^ j := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hj)
  rw [show j = -(n : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos h0 n) (pow_le_pow_left₀ h0.le h n)

private theorem intA_cont (f : CI) : Continuous fun x => |f (projIcc 0 1 zero_le_one x)| :=
  (f.continuous.comp continuous_projIcc).abs

private theorem intA_mono {f : CI} {F : ℝ → ℝ} (hF : Continuous F) (h : ∀ x, |f (projIcc 0 1 zero_le_one x)| ≤ F x) :
    intA f ≤ ∫ x in (0:ℝ)..1, F x :=
  intervalIntegral.integral_mono_on zero_le_one ((intA_cont f).intervalIntegrable _ _) (hF.intervalIntegrable _ _) fun x _ => h x

theorem om_laws {R ri : ℝ} (h0 : 0 < ri) (h : ri ≤ R) : (∀ j, 0 < om R ri j) ∧ (∀ i j, om R ri (i + j) ≤ om R ri i * om R ri j) ∧
    om R ri 0 = 1 := by
  have hR : 0 < R := h0.trans_le h
  refine ⟨fun j => ?_, fun i j => ?_, by simp [om]⟩
  · unfold om; split_ifs
    · exact zpow_pos hR _
    · exact zpow_pos h0 _
  · have key : ∀ i j : ℤ, 0 ≤ i → j < 0 → om R ri (i + j) ≤ R ^ i * ri ^ j := fun i j hi hj => by
      unfold om; split_ifs
      · rw [zpow_add₀ hR.ne']
        exact mul_le_mul_of_nonneg_left (zpow_anti h0 h hj.le) (zpow_pos hR _).le
      · rw [zpow_add₀ h0.ne']
        exact mul_le_mul_of_nonneg_right (zpow_le_zpow_left₀ hi h0.le h) (zpow_pos h0 _).le
    have e1 : ∀ j : ℤ, 0 ≤ j → om R ri j = R ^ j := fun j hj => ite_eq_left hj
    have e2 : ∀ j : ℤ, j < 0 → om R ri j = ri ^ j := fun j hj => ite_eq_right (not_le.2 hj)
    rcases le_or_gt 0 i with hi | hi <;> rcases le_or_gt 0 j with hj | hj
    · rw [e1 _ hi, e1 _ hj, e1 _ (add_nonneg hi hj), zpow_add₀ hR.ne']
    · rw [e1 _ hi, e2 _ hj]; exact key i j hi hj
    · rw [e2 _ hi, e1 _ hj, add_comm, mul_comm]; exact key j i hj hi
    · rw [e2 _ hi, e2 _ hj, e2 _ (add_neg hi hj), zpow_add₀ h0.ne']
theorem pw_laws (a : ℕ) : (∀ j, 1 ≤ pw a j) ∧ (∀ i j, pw a (i + j) ≤ pw a i * pw a j) ∧
    (a ≤ 3 → ∀ i j, pw a (i + j) ≤ 2 * (pw a i + pw a j)) ∧ pw a 0 = 1 := by
  have h1 : ∀ j : ℤ, 1 ≤ Real.sqrt (1 + |(j:ℝ)|) := fun j =>
    Real.one_le_sqrt.2 (le_add_of_nonneg_right (abs_nonneg _))
  have hsq : ∀ j : ℤ, Real.sqrt (1 + |(j:ℝ)|) ^ 2 = 1 + |(j:ℝ)| := fun j =>
    Real.sq_sqrt (add_nonneg zero_le_one (abs_nonneg _))
  refine ⟨fun j => one_le_pow₀ (h1 j), fun i j => ?_, fun ha i j => ?_, by simp [pw]⟩
  · unfold pw
    rw [← mul_pow]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ a
    rw [← Real.sqrt_mul (add_nonneg zero_le_one (abs_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    push_cast
    nlinarith [abs_add_le (i:ℝ) j, mul_nonneg (abs_nonneg (i:ℝ)) (abs_nonneg (j:ℝ))]
  · unfold pw
    have hw := h1 (i + j)
    have hu := h1 i
    have hv := h1 j
    have h2 : Real.sqrt (1 + |((i + j : ℤ):ℝ)|) ^ 2 ≤ Real.sqrt (1 + |(i:ℝ)|) ^ 2 + Real.sqrt (1 + |(j:ℝ)|) ^ 2 := by
      rw [hsq, hsq, hsq]; push_cast; linarith [abs_add_le (i:ℝ) j]
    generalize Real.sqrt (1 + |((i + j : ℤ):ℝ)|) = w at *
    generalize Real.sqrt (1 + |(i:ℝ)|) = u at *
    generalize Real.sqrt (1 + |(j:ℝ)|) = v at *
    have hu0 : 0 < u := by linarith
    have hv0 : 0 < v := by linarith
    interval_cases a
    · norm_num
    · rw [pow_one, pow_one, pow_one]; nlinarith [mul_pos hu0 hv0]
    · nlinarith [sq_nonneg u, sq_nonneg v]
    · refine le_of_sq_le_sq ?_ (by positivity)
      have h3 : (w ^ 2) ^ 3 ≤ (u ^ 2 + v ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) h2 3
      have h4 : 0 ≤ (u ^ 2 - v ^ 2) ^ 2 * (u ^ 2 + v ^ 2) := by positivity
      have h5 : 0 ≤ u ^ 3 * v ^ 3 := by positivity
      nlinarith [h3, h4, h5]
theorem intA_laws : (∀ f, 0 ≤ intA f ∧ intA f ≤ ‖f‖) ∧ (∀ f g, intA (f + g) ≤ intA f + intA g) ∧
    (∀ (c : ℝ) f, intA (c • f) = |c| * intA f) ∧ ∀ f g, intA (f * g) ≤ ‖f‖ * intA g ∧ intA (f * g) ≤ intA f * ‖g‖ := by
  have hn : ∀ (f : CI) x, |f x| ≤ ‖f‖ := fun f x => f.norm_coe_le_norm x
  refine ⟨fun f => ⟨intervalIntegral.integral_nonneg zero_le_one fun x _ => abs_nonneg _, ?_⟩, fun f g => ?_, fun c f => ?_,
    fun f g => ⟨?_, ?_⟩⟩
  · refine (intA_mono continuous_const fun x => hn f _).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  · have h := intervalIntegral.integral_add ((intA_cont f).intervalIntegrable 0 1) ((intA_cont g).intervalIntegrable 0 1)
      (μ := MeasureTheory.volume)
    refine (intA_mono ((intA_cont f).add (intA_cont g)) fun x => ?_).trans (le_of_eq h)
    exact abs_add_le _ _
  · unfold intA
    rw [← intervalIntegral.integral_const_mul]
    refine congrArg (fun F : ℝ → ℝ => ∫ x in (0:ℝ)..1, F x) (funext fun x => ?_)
    rw [ContinuousMap.smul_apply, smul_eq_mul, abs_mul]
  · refine (intA_mono (continuous_const.mul (intA_cont g)) fun x => ?_).trans
      (le_of_eq (intervalIntegral.integral_const_mul ‖f‖ _))
    rw [ContinuousMap.mul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_right (hn f _) (abs_nonneg _)
  · refine (intA_mono ((intA_cont f).mul continuous_const) fun x => ?_).trans
      (le_of_eq (intervalIntegral.integral_mul_const ‖g‖ _))
    rw [ContinuousMap.mul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left (hn g _) (abs_nonneg _)

/-- `ω_j (1+|j|)^{a/2} |c|` on Laurent series with real coefficients. -/
def Wpt (R ri : ℝ) (h0 : 0 < ri) (h : ri ≤ R) (a : ℕ) : Wgt ℤ ℝ where
  n j c := om R ri j * pw a j * |c|
  c j := om R ri j * pw a j
  C j := om R ri j * pw a j
  c_pos j := mul_pos ((om_laws h0 h).1 j) (zero_lt_one.trans_le ((pw_laws a).1 j))
  lo j a := by rw [Real.norm_eq_abs]
  hi j a := by rw [Real.norm_eq_abs]
  add j x y := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _)
      (mul_pos ((om_laws h0 h).1 j) (zero_lt_one.trans_le ((pw_laws a).1 j))).le
  smul j c x := by rw [smul_eq_mul, abs_mul]; ring
  mul i j x y := by
    have h1 := (om_laws h0 h).2.1 i j
    have h2 := (pw_laws a).2.1 i j
    have h3 := (om_laws h0 h).1 (i + j)
    have h4 : 0 < pw a (i + j) := zero_lt_one.trans_le ((pw_laws a).1 _)
    calc om R ri (i + j) * pw a (i + j) * |x * y| ≤ (om R ri i * om R ri j) * (pw a i * pw a j) * |x * y| :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h4.le (h3.le.trans h1)) (abs_nonneg _)
      _ = _ := by rw [abs_mul]; ring

/-- `ω_j (2 sup|f| + (1+|j|)^{a/2} ∫|f|)`: first-order expressions of the state are bounded in this algebra. -/
theorem Wpa_mul {R ri : ℝ} (h0 : 0 < ri) (h : ri ≤ R) {a : ℕ} (ha : a ≤ 3) (i j : ℤ) (f g : CI) :
    om R ri (i + j) * (2 * ‖f * g‖ + pw a (i + j) * intA (f * g)) ≤
      om R ri i * (2 * ‖f‖ + pw a i * intA f) * (om R ri j * (2 * ‖g‖ + pw a j * intA g)) := by
  obtain ⟨hp, hm, -⟩ := om_laws h0 h
  obtain ⟨w1, -, w3, -⟩ := pw_laws a
  obtain ⟨i1, -, -, i4⟩ := intA_laws
  have hwi := zero_le_one.trans (w1 i)
  have hwj := zero_le_one.trans (w1 j)
  have hw := w3 ha i j
  have hf := norm_nonneg f
  have hg := norm_nonneg g
  have hf' := (i1 f).1
  have hg' := (i1 g).1
  have hI := (i1 (f * g)).1
  obtain ⟨h1, h2⟩ := i4 f g
  have key : 2 * ‖f * g‖ + pw a (i + j) * intA (f * g) ≤
      (2 * ‖f‖ + pw a i * intA f) * (2 * ‖g‖ + pw a j * intA g) := by
    have e1 : pw a (i + j) * intA (f * g) ≤ 2 * (pw a i + pw a j) * intA (f * g) := mul_le_mul_of_nonneg_right hw hI
    have e2 := mul_le_mul_of_nonneg_left h2 hwi
    have e3 := mul_le_mul_of_nonneg_left h1 hwj
    have e4 := mul_nonneg (mul_nonneg hwi hf') (mul_nonneg hwj hg')
    have e5 := mul_nonneg hf hg
    have e6 := norm_mul_le f g
    nlinarith [e1, e2, e3, e4, e5, e6]
  have hz : 0 ≤ 2 * ‖f * g‖ + pw a (i + j) * intA (f * g) :=
    add_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) (mul_nonneg (zero_le_one.trans (w1 _)) hI)
  calc _ ≤ (om R ri i * om R ri j) * ((2 * ‖f‖ + pw a i * intA f) * (2 * ‖g‖ + pw a j * intA g)) :=
        mul_le_mul (hm i j) key hz (mul_pos (hp i) (hp j)).le
    _ = _ := by ring

def Wpa (R ri : ℝ) (h0 : 0 < ri) (h : ri ≤ R) (a : ℕ) (ha : a ≤ 3) : Wgt ℤ CI where
  n j f := om R ri j * (2 * ‖f‖ + pw a j * intA f)
  c j := om R ri j
  C j := om R ri j * (2 + pw a j)
  c_pos := (om_laws h0 h).1
  lo j f := mul_le_mul_of_nonneg_left (by
    have h1 := (intA_laws.1 f).1; have h2 := (pw_laws a).1 j; have h3 := norm_nonneg f
    nlinarith [mul_nonneg (zero_le_one.trans h2) h1]) ((om_laws h0 h).1 j).le
  hi j f := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      have h1 := (intA_laws.1 f).2; have h2 := (pw_laws a).1 j
      nlinarith [mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h2)]) ((om_laws h0 h).1 j).le
  add j f g := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by
      have h1 := intA_laws.2.1 f g; have h2 := (pw_laws a).1 j; have h3 := norm_add_le f g
      nlinarith [mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h2)]) ((om_laws h0 h).1 j).le
  smul j c f := by rw [norm_smul, Real.norm_eq_abs, intA_laws.2.2.1]; ring
  mul := Wpa_mul h0 h ha

/-- The weight of the core: `|ζ|, |η| ≤ Z`, `|ρ| ≤ q`. -/
theorem Wco_mul {q Z : ℝ} (hq : 1 ≤ q) (hZ : q ≤ Z ^ 2) (h0 : 0 < Z) (i j : ℤ × ℤ) :
    q ^ (min (i + j).1 (i + j).2) * Z ^ |(i + j).1 - (i + j).2| ≤
      q ^ (min i.1 i.2) * Z ^ |i.1 - i.2| * (q ^ (min j.1 j.2) * Z ^ |j.1 - j.2|) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨d, hd, e1, e2⟩ : ∃ d : ℤ, 0 ≤ d ∧ min (i + j).1 (i + j).2 = min i.1 i.2 + min j.1 j.2 + d ∧
      |(i + j).1 - (i + j).2| + 2 * d = |i.1 - i.2| + |j.1 - j.2| := by
    refine ⟨min (i + j).1 (i + j).2 - min i.1 i.2 - min j.1 j.2, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, abs_eq_max_neg] <;> omega
  have h1 : q ^ d ≤ Z ^ (2 * d) := by
    rw [zpow_mul]; exact zpow_le_zpow_left₀ hd hq0.le (by exact_mod_cast hZ)
  have h2 : 0 < Z ^ |(i + j).1 - (i + j).2| := zpow_pos h0 _
  calc q ^ (min (i + j).1 (i + j).2) * Z ^ |(i + j).1 - (i + j).2|
      = q ^ (min i.1 i.2) * q ^ (min j.1 j.2) * Z ^ |(i + j).1 - (i + j).2| * q ^ d := by
        rw [e1, zpow_add₀ hq0.ne', zpow_add₀ hq0.ne']; ring
    _ ≤ q ^ (min i.1 i.2) * q ^ (min j.1 j.2) * Z ^ |(i + j).1 - (i + j).2| * Z ^ (2 * d) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = q ^ (min i.1 i.2) * q ^ (min j.1 j.2) * Z ^ (|i.1 - i.2| + |j.1 - j.2|) := by
        rw [← e2, zpow_add₀ h0.ne' _ (2 * d)]; ring
    _ = _ := by rw [zpow_add₀ h0.ne']; ring

def Wco (q Z : ℝ) (hq : 1 ≤ q) (hZ : q ≤ Z ^ 2) (h0 : 0 < Z) : Wgt (ℤ × ℤ) ℝ where
  n j c := q ^ (min j.1 j.2) * Z ^ |j.1 - j.2| * |c|
  c j := q ^ (min j.1 j.2) * Z ^ |j.1 - j.2|
  C j := q ^ (min j.1 j.2) * Z ^ |j.1 - j.2|
  c_pos j := mul_pos (zpow_pos (zero_lt_one.trans_le hq) _) (zpow_pos h0 _)
  lo j a := by rw [Real.norm_eq_abs]
  hi j a := by rw [Real.norm_eq_abs]
  add j x y := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _)
      (mul_pos (zpow_pos (zero_lt_one.trans_le hq) _) (zpow_pos h0 _)).le
  smul j c x := by rw [smul_eq_mul, abs_mul]; ring
  mul i j x y := by
    have h := mul_le_mul_of_nonneg_right (Wco_mul hq hZ h0 i j) (abs_nonneg (x * y))
    refine h.trans (le_of_eq ?_)
    rw [abs_mul]; ring

namespace Rd

variable {fx : Fx} (p : Rd fx)

def Z : ℝ := fx.θ * p.Ro
def ri : ℝ := p.Z / 3
theorem Zge : 6 ≤ p.Z := p.hR
theorem ri_pos : 0 < p.ri := by have := p.Zge; unfold ri; linarith
theorem Ro_pos : 0 < p.Ro := by
  have h := p.Zge; have h1 := fx.θpos; unfold Z at h
  by_contra h2; nlinarith [mul_nonneg h1.le (not_lt.mp h2 |> neg_nonneg.mpr)]
theorem ri_le : p.ri ≤ p.Ro := by
  have h := p.Ro_pos; have h1 := fx.θle; unfold ri Z; nlinarith
/-- Coefficients of the path. -/
abbrev LP := LA (Wpt p.Ro p.ri p.ri_pos p.ri_le 5)

end Rd

namespace Par

variable {fx : Fx} (p : Par fx)

/-- Values at one point of the path (`a = 1, 3`) and functions along the path. -/
abbrev PT (a : ℕ) := Tr p.N (LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a))
abbrev PA (a : ℕ) (ha : a ≤ 3) := Tr p.N (LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha))
/-- The core. -/
abbrev CO := Tr p.N (LA (Wco 6 p.Z (by norm_num) (by have := p.Zge; nlinarith) (by have := p.Zge; linarith)))

end Par

end

end ExA

end KerrPerfectFluid
