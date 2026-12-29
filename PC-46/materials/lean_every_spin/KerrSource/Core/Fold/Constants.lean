import KerrSource.Core.Fold.Equations

/-! # The constants of the fold and the contraction -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

/-! ## Operations on entire series -/

def sh (c : ℕ → ℝ) : ℕ → ℝ := fun a => match a with | 0 => 0 | a + 1 => c a
def nn (c : ℕ → ℝ) : ℕ → ℝ := fun a => a * c a

theorem Ent.pos {c : ℕ → ℝ} (h : ∀ Z : ℝ, 0 ≤ Z → Summable fun a => |c a| * Z ^ a) : Ent c := fun Z =>
  Summable.of_norm_bounded (h |Z| (abs_nonneg _)) fun a => by rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
theorem Ent.sh {c : ℕ → ℝ} (h : Ent c) : Ent (sh c) := fun Z => by
  rw [← summable_nat_add_iff 1]
  refine ((h Z).mul_right Z).congr fun a => ?_
  show |c a| * Z ^ a * Z = |c a| * Z ^ (a + 1); ring
theorem Ent.nn {c : ℕ → ℝ} (h : Ent c) : Ent (nn c) := Ent.pos fun Z hZ =>
  Summable.of_nonneg_of_le (fun a => by positivity) (fun a => by
    show |(a:ℝ) * c a| * Z ^ a ≤ |c a| * (2 * Z) ^ a
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg a), mul_pow]
    have : (a:ℝ) ≤ 2 ^ a := by exact_mod_cast (Nat.lt_two_pow_self (n := a)).le
    have h1 : 0 ≤ |c a| * Z ^ a := by positivity
    nlinarith) (h (2 * Z))
theorem Ent.add {c d : ℕ → ℝ} (h : Ent c) (h' : Ent d) : Ent (c + d) := Ent.pos fun Z hZ =>
  Summable.of_nonneg_of_le (fun a => by positivity) (fun a => by
    show |c a + d a| * Z ^ a ≤ |c a| * Z ^ a + |d a| * Z ^ a
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)) ((h Z).add (h' Z))
theorem Ent.smul {c : ℕ → ℝ} (h : Ent c) (r : ℝ) : Ent (r • c) := fun Z => ((h Z).mul_left |r|).congr fun a => by
  show |r| * (|c a| * Z ^ a) = |r * c a| * Z ^ a; rw [abs_mul]; ring

section ops

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

theorem sr_sh {c : ℕ → ℝ} (h : Ent c) (r : B) : sr (sh c) r = r * sr c r := by
  refine (sr_sum h.sh r).unique ?_
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton]
  rw [show sh c 0 • r ^ 0 = 0 from zero_smul ℝ _, sub_zero]
  refine ((sr_sum h r).mul_left r).congr_fun fun a => ?_
  show c a • r ^ (a + 1) = r * c a • r ^ a
  rw [mul_smul_comm, pow_succ']
theorem sr_add {c d : ℕ → ℝ} (h : Ent c) (h' : Ent d) (r : B) : sr (c + d) r = sr c r + sr d r :=
  (sr_sum (h.add h') r).unique (((sr_sum h r).add (sr_sum h' r)).congr_fun fun a => add_smul _ _ _)
theorem sr_smul {c : ℕ → ℝ} (h : Ent c) (x : ℝ) (r : B) : sr (x • c) r = x • sr c r :=
  (sr_sum (h.smul x) r).unique (((sr_sum h r).const_smul x).congr_fun fun a => mul_smul _ _ _)

end ops

theorem dr_sh {c : ℕ → ℝ} (h : Ent c) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : dr (sh c) ρ = sr c ρ + sr (nn c) ρ := by
  refine (dr_sum h.sh h0 h1).unique ?_
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  refine ((sr_sum h ρ).add (sr_sum h.nn ρ)).congr_fun fun a => ?_
  show c a * (((a + 1 : ℕ) : ℝ) * ρ ^ a) = c a * ρ ^ a + a * c a * ρ ^ a
  push_cast; ring
theorem nn_sh (c : ℕ → ℝ) : nn (sh c) = sh (c + nn c) := by
  funext a
  rcases a with _ | a
  · show ((0 : ℕ) : ℝ) * 0 = 0; simp
  · show ((a + 1 : ℕ) : ℝ) * c a = c a + a * c a; push_cast; ring
theorem nn_add (c d : ℕ → ℝ) : nn (c + d) = nn c + nn d := funext fun a => mul_add _ _ _
theorem nn_smul (x : ℝ) (c : ℕ → ℝ) : nn (x • c) = x • nn c := funext fun a => by show (a:ℝ) * (x * c a) = x * (a * c a); ring

/-! ## Radial fields -/

def dg (F : Fld) : ℕ → ℝ := fun a => cf F.1 a a
theorem dg_ent (F : Fld) : Ent (dg F) := Ent.pos fun Z hZ => by
  have h := (F.2.2 (Z + 1)).comp_injective (i := fun a : ℕ => (a, a)) fun a b h => by simpa using h
  refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) h
  show |cf F.1 a a| * Z ^ a ≤ |cf F.1 a a| * (Z + 1) ^ (a + a)
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc Z ^ a ≤ (Z + 1) ^ a := by gcongr; linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
theorem dg_Vb (F : Fld) : dg (Vb F) = nn (dg F) := funext fun a => by show cf (VbR F.1) a a = _; rw [VbR, cf_mkF]; rfl
theorem ev_rad {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B] {F : Fld} (h : Rad F) (z n : B) :
    evF z n F = sr (dg F) (z * n) := by
  refine (ev_hasSum z n F).unique ?_
  have hi : Function.Injective fun a : ℕ => (a, a) := fun a b h => by simpa using h
  rw [← hi.hasSum_iff]
  · refine (sr_sum (dg_ent F) (z * n)).congr_fun fun a => ?_
    show cf F.1 a a • (z ^ a * n ^ a) = dg F a • (z * n) ^ a
    rw [mul_pow]; rfl
  · rintro ⟨a, b⟩ hab
    rw [h a b fun e => hab ⟨a, by rw [e]⟩, zero_smul]

/-! ## The constants -/

section const

variable (fx : Fx)

/-- `χ₀`, `ρχ₀'`, `(ρ∂)²χ₀`, `ρ(2χ₀+ρχ₀')`, `ρ²χ₀`. -/
def c0 : ℕ → ℝ := dg fx.b.ch
def c1 : ℕ → ℝ := nn (c0 fx)
def c2 : ℕ → ℝ := nn (c1 fx)
def cN : ℕ → ℝ := sh ((2:ℝ) • c0 fx + c1 fx)
def cM : ℕ → ℝ := sh (sh (c0 fx))
theorem c0_ent : Ent (c0 fx) := dg_ent _
theorem c1_ent : Ent (c1 fx) := (c0_ent fx).nn
theorem c2_ent : Ent (c2 fx) := (c1_ent fx).nn
theorem cN_ent : Ent (cN fx) := (((c0_ent fx).smul 2).add (c1_ent fx)).sh
theorem cM_ent : Ent (cM fx) := (c0_ent fx).sh.sh
theorem ch_rad : Rad fx.b.ch := fx.b.ch_rad

theorem cN_sr {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B] (r : B) :
    sr (cN fx) r = r * (2 * sr (c0 fx) r + sr (c1 fx) r) := by
  rw [cN, sr_sh (((c0_ent fx).smul 2).add (c1_ent fx)), sr_add ((c0_ent fx).smul 2) (c1_ent fx), sr_smul (c0_ent fx), Algebra.smul_def, map_ofNat]
theorem cM_sr {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B] (r : B) :
    sr (cM fx) r = r ^ 2 * sr (c0 fx) r := by
  rw [cM, sr_sh (c0_ent fx).sh, sr_sh (c0_ent fx)]; ring

/-- `k = (ρ²χ₀)''(ρ_*)`, `4Λ = ρ_*²χ₀(ρ_*)`. -/
def kk0 : ℝ := dr (cN fx) fx.ρs
def x0 : ℝ := sr (c0 fx) fx.ρs

theorem dcM {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : dr (cM fx) ρ = sr (cN fx) ρ := by
  rw [cM, dr_sh (c0_ent fx).sh h0 h1, nn_sh, sr_sh (c0_ent fx), sr_sh ((c0_ent fx).add (c0_ent fx).nn), sr_add (c0_ent fx) (c0_ent fx).nn,
    cN_sr, c1]; ring

theorem facts : sr (cN fx) fx.ρs = 0 ∧ sr (c1 fx) fx.ρs = -2 * x0 fx ∧ kk0 fx = sr (c2 fx) fx.ρs - 4 * x0 fx ∧ kk0 fx ≠ 0 ∧
    4 * fx.Λ = fx.ρs ^ 2 * x0 fx ∧ 0 < x0 fx ∧ 0 < fx.Λ := by
  have ha : 0 < Analytic.Amp fx.t := by
    have := Real.sqrt_pos.2 fx.ht.1
    unfold Analytic.Amp Analytic.lam; positivity
  obtain ⟨_, _, _, hG, _, ρ', hρ', hc, hm, hn⟩ := Analytic.profile_facts' fx.ht
  have hs : fx.ρs = ρ' := (hc fx.ρs fx.hs).1 fx.hcrit
  have cv : ∀ ρ, sr (c0 fx) ρ = Analytic.Amp fx.t * Analytic.G fx.t ρ := fun ρ => by
    rw [← fx.b.ch_val ρ]; exact tsum_congr fun a => rfl
  have cMv : (fun x : ℝ => sr (cM fx) x) = fun x => Analytic.Amp fx.t * Analytic.M fx.t x := funext fun x => by
    rw [cM_sr, cv]; unfold Analytic.M; ring
  have hN : ∀ ρ ∈ Icc (0:ℝ) 1, sr (cN fx) ρ = Analytic.Amp fx.t * deriv (Analytic.M fx.t) ρ := fun ρ h => by
    have h1 := dr_deriv (cM_ent fx) h.1 h.2
    rw [cMv, dcM fx h.1 h.2] at h1
    have h2 := (Analytic.Profile_M_hasDerivAt fx.ht ρ)
    rw [h2.deriv]
    exact h1.unique (h2.const_mul _)
  have r1 : sr (cN fx) fx.ρs = 0 := by rw [hN _ ⟨fx.hs.1.le, fx.hs.2.le⟩, fx.hcrit, mul_zero]
  have x0p : 0 < x0 fx := by unfold x0; rw [cv]; exact mul_pos ha (hG _ ⟨fx.hs.1.le, fx.hs.2⟩)
  have r2 : sr (c1 fx) fx.ρs = -2 * x0 fx := by
    have h := cN_sr fx fx.ρs
    rw [r1] at h
    have := (mul_eq_zero.1 h.symm).resolve_left fx.hs.1.ne'
    unfold x0; linarith
  refine ⟨r1, r2, ?_, ?_, ?_, x0p, ?_⟩
  · unfold kk0 cN
    rw [dr_sh (((c0_ent fx).smul 2).add (c1_ent fx)) fx.hs.1.le fx.hs.2.le, nn_add, nn_smul, sr_add ((c0_ent fx).smul 2) (c1_ent fx),
      sr_smul (c0_ent fx), show (2:ℝ) • nn (c0 fx) + nn (c1 fx) = (2:ℝ) • c1 fx + c2 fx from rfl, sr_add ((c1_ent fx).smul 2) (c2_ent fx),
      sr_smul (c1_ent fx), r2]
    show 2 * x0 fx + _ + (2 * (-2 * x0 fx) + _) = _; ring
  · have h1 := (dr_deriv (cN_ent fx) fx.hs.1.le fx.hs.2.le).deriv
    have h2 : (fun x : ℝ => sr (cN fx) x) =ᶠ[nhds fx.ρs] fun x => Analytic.Amp fx.t * deriv (Analytic.M fx.t) x := by
      filter_upwards [Ioo_mem_nhds fx.hs.1 fx.hs.2] with x hx using hN x ⟨hx.1.le, hx.2.le⟩
    rw [h2.deriv_eq, deriv_const_mul_field] at h1
    show dr (cN fx) fx.ρs ≠ 0
    rw [← h1, hs]; exact (mul_neg_of_pos_of_neg ha hn).ne
  · unfold Fx.Λ Fx.A x0; rw [cv]; unfold Analytic.M; ring
  · unfold Fx.Λ Fx.A
    have := mul_pos (pow_pos fx.hs.1 2) (hG _ ⟨fx.hs.1.le, fx.hs.2⟩)
    have h' : 0 < Analytic.M fx.t fx.ρs := this
    positivity

end const

/-! ## Two calculi of estimates -/

section calc_

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormOneClass B]

/-- `f = x + O(m)`. -/
def Nr (f : B) (x K m : ℝ) : Prop := ‖f - algebraMap ℝ B x‖ ≤ K * m ∧ |x| ≤ K
theorem Nr.nn {f : B} {x K m : ℝ} (h : Nr f x K m) : 0 ≤ K := (abs_nonneg _).trans h.2
theorem Nr.bd {f : B} {x K m : ℝ} (h : Nr f x K m) (m1 : m ≤ 1) : ‖f‖ ≤ 2 * K := by
  have h1 := norm_add_le (f - algebraMap ℝ B x) (algebraMap ℝ B x)
  rw [sub_add_cancel, norm_algebraMap', Real.norm_eq_abs] at h1
  have := mul_le_mul_of_nonneg_left m1 h.nn
  linarith [h.1, h.2]
theorem Nr.mul {f g : B} {x y K K' m : ℝ} (hf : Nr f x K m) (hg : Nr g y K' m) (m0 : 0 ≤ m) (m1 : m ≤ 1) : Nr (f * g) (x * y) (3 * K * K') m := by
  have k0 := hf.nn; have k0' := hg.nn
  constructor
  · rw [show f * g - algebraMap ℝ B (x * y) = (f - algebraMap ℝ B x) * g + algebraMap ℝ B x * (g - algebraMap ℝ B y) by rw [map_mul]; ring]
    have h1 : ‖(f - algebraMap ℝ B x) * g‖ ≤ (K * m) * (2 * K') := (norm_mul_le _ _).trans
      (mul_le_mul hf.1 (hg.bd m1) (norm_nonneg _) (by positivity))
    have h2 : ‖algebraMap ℝ B x * (g - algebraMap ℝ B y)‖ ≤ K * (K' * m) := (norm_mul_le _ _).trans
      (mul_le_mul (by rw [norm_algebraMap', Real.norm_eq_abs]; exact hf.2) hg.1 (norm_nonneg _) k0)
    exact (norm_add_le _ _).trans (by linarith)
  · rw [abs_mul]
    have := mul_le_mul hf.2 hg.2 (abs_nonneg _) k0
    nlinarith [mul_nonneg k0 k0']
theorem Nr.add {f g : B} {x y K K' m : ℝ} (hf : Nr f x K m) (hg : Nr g y K' m) : Nr (f + g) (x + y) (K + K') m :=
  ⟨by rw [map_add, add_sub_add_comm, add_mul]; exact (norm_add_le _ _).trans (add_le_add hf.1 hg.1), (abs_add_le _ _).trans (add_le_add hf.2 hg.2)⟩
theorem Nr.sub {f g : B} {x y K K' m : ℝ} (hf : Nr f x K m) (hg : Nr g y K' m) : Nr (f - g) (x - y) (K + K') m :=
  ⟨by rw [map_sub, sub_sub_sub_comm, add_mul]; exact (norm_sub_le _ _).trans (add_le_add hf.1 hg.1), (abs_sub _ _).trans (add_le_add hf.2 hg.2)⟩

theorem Nr.cst (x : ℝ) {m : ℝ} (m0 : 0 ≤ m) : Nr (algebraMap ℝ B x) x |x| m := ⟨by rw [sub_self, norm_zero]; positivity, le_rfl⟩
theorem Nr.one {m : ℝ} (m0 : 0 ≤ m) : Nr (1 : B) 1 1 m := ⟨by rw [map_one, sub_self, norm_zero, one_mul]; exact m0, by simp⟩
theorem Nr.small {f : B} {K m : ℝ} (hK : 0 ≤ K) (h : ‖f‖ ≤ K * m) : Nr f 0 K m := ⟨by rw [map_zero, sub_zero]; exact h, by simpa using hK⟩
theorem Nr.ser {c : ℕ → ℝ} (hc : Ent c) {ρ m : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (m1 : m ≤ 1) {w : B} (hw : ‖w‖ ≤ m) :
    Nr (sr c (algebraMap ℝ B ρ + w)) (sr c ρ) (|dr c ρ| + (∑' a, |c a| * 4 ^ a) + |sr c ρ|) m := by
  have m0 : 0 ≤ m := (norm_nonneg _).trans hw
  have hS : 0 ≤ ∑' a, |c a| * 4 ^ a := tsum_nonneg fun a => by positivity
  constructor
  · have h := sr_lip hc h0 h1 m1 hw (w' := (0:B)) (by simpa using m0)
    rw [add_zero, sub_zero, sr_real hc] at h
    have h2 := norm_add_le (sr c (algebraMap ℝ B ρ + w) - algebraMap ℝ B (sr c ρ) - dr c ρ • w) (dr c ρ • w)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h2
    have h3 : (∑' a, |c a| * 4 ^ a) * m * ‖w‖ ≤ (∑' a, |c a| * 4 ^ a) * m * 1 := mul_le_mul_of_nonneg_left (hw.trans m1) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hw (abs_nonneg (dr c ρ))
    have h5 := mul_nonneg (abs_nonneg (FoldT.sr c ρ)) m0
    nlinarith
  · have := abs_nonneg (dr c ρ); linarith

/-- `f, f'` are bounded by `K` and differ by `K D`. -/
def Lb (f f' : B) (K D : ℝ) : Prop := ‖f‖ ≤ K ∧ ‖f'‖ ≤ K ∧ ‖f - f'‖ ≤ K * D
theorem Lb.nn {f f' : B} {K D : ℝ} (h : Lb f f' K D) : 0 ≤ K := (norm_nonneg _).trans h.1
theorem Lb.mul {f f' g g' : B} {K K' D : ℝ} (hf : Lb f f' K D) (hg : Lb g g' K' D) (D0 : 0 ≤ D) : Lb (f * g) (f' * g') (2 * K * K') D := by
  have k0 := hf.nn; have k0' := hg.nn
  have hk := mul_nonneg k0 k0'
  refine ⟨(norm_mul_le _ _).trans ?_, (norm_mul_le _ _).trans ?_, ?_⟩
  · nlinarith [mul_le_mul hf.1 hg.1 (norm_nonneg _) k0]
  · nlinarith [mul_le_mul hf.2.1 hg.2.1 (norm_nonneg _) k0]
  · rw [show f * g - f' * g' = (f - f') * g + f' * (g - g') by ring]
    have h1 := (norm_mul_le (f - f') g).trans (mul_le_mul hf.2.2 hg.1 (norm_nonneg _) (by positivity))
    have h2 := (norm_mul_le f' (g - g')).trans (mul_le_mul hf.2.1 hg.2.2 (norm_nonneg _) k0)
    exact (norm_add_le _ _).trans (by linarith)

theorem Lb.sub {f f' g g' : B} {K K' D : ℝ} (hf : Lb f f' K D) (hg : Lb g g' K' D) : Lb (f - g) (f' - g') (K + K') D :=
  ⟨(norm_sub_le _ _).trans (add_le_add hf.1 hg.1), (norm_sub_le _ _).trans (add_le_add hf.2.1 hg.2.1), by
    rw [sub_sub_sub_comm, add_mul]; exact (norm_sub_le _ _).trans (add_le_add hf.2.2 hg.2.2)⟩
theorem Lb.cst {f : B} {K D : ℝ} (h : ‖f‖ ≤ K) (D0 : 0 ≤ D) : Lb f f K D :=
  ⟨h, h, by rw [sub_self, norm_zero]; exact mul_nonneg ((norm_nonneg _).trans h) D0⟩

end calc_

end FoldT

end

end ExA

end KerrPerfectFluid
