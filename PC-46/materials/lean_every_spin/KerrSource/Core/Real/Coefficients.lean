import KerrSource.Core.Real.Evaluation
import KerrSource.Core.Equation.SurfaceValues
import KerrSource.Core.Real.PointValues

/-! # The coefficients of all unknowns for every small `μ` -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.deprecated false
set_option linter.unusedVariables false

noncomputable section

open Ids

/-- `e = μ² ε'(μ)`. -/
def eμ (μ : ℝ) : ℝ := μ ^ 2 * (5 / 8 - 5 / 16 * μ ^ 2)
/-- The array `a` is the field `F` at `μ`, with derivatives, on the closed half ball. -/
def IsEv (μ : ℝ) (a : ExB.Arr) (F : Mu Fld) : Prop := ExB.WS (3 / 2) a ∧
  ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 → let e := ce μ (zt p) (starRingEnd ℂ (zt p))
    (ExB.ev a p : ℂ) = e F ∧ (dy (ExB.ev a) p : ℂ) = e (mc dY F) ∧ (dz (ExB.ev a) p : ℂ) = e (mc Dz F) + e (mc Dn F) ∧
    (rad (ExB.ev a) p : ℂ) = 2 * (e (mc V F)).re ∧ ∀ n : ℕ, (Lap n (ExB.ev a) p : ℂ) = e (mc (La n) F)

/-- What is known about the formal solution after the bootstrap. -/
structure Bds (w : St) (Z ν r : ℝ) (B0 : ℝ≥0) : Prop where
  hZ : 6 ≤ Z
  ν0 : 0 < ν
  ν1 : ν ≤ 1
  r0 : 0 < r
  i : Nq 6 Z ν w.ch ≤ B0 ∧ Nq 6 Z ν w.al ≤ B0 ∧ Nq 6 Z ν w.bs ≤ B0 ∧ Nq 6 Z ν w.ks ≤ B0 ∧ Nq 6 Z ν w.vs ≤ B0
  h : Nq 6 Z ν w.hz ≤ B0 ∧ Nq 6 Z ν w.hn ≤ B0
  b : Nq 6 Z ν w.Xs ≤ B0 ∧ Nq 6 Z ν w.rr ≤ B0
  l : Nl r ν w.E ≤ B0 ∧ Nl r ν w.be ≤ B0
  s : Nq 6 Z ν w.s ≤ ENNReal.ofReal (r / 2)
  th : ∑' k : ℕ, ENNReal.ofReal (ν ^ k * |PowerSeries.coeff k w.th|) ≤ B0
  sym : ∀ k, Sym (PowerSeries.coeff k w.ch) ∧ Sym (PowerSeries.coeff k w.al) ∧ Sym (PowerSeries.coeff k w.bs) ∧
    Sym (PowerSeries.coeff k w.ks) ∧ Sym (PowerSeries.coeff k w.vs)

namespace RealRaw

/-- Fields without mixed terms are determined by their boundary values. -/
theorem mix_ext {F G : Fld} (hF : ∀ a b, 0 < a → 0 < b → cf F.1 a b = 0) (hG : ∀ a b, 0 < a → 0 < b → cf G.1 a b = 0)
    (h : ∀ d, rS F.1 d = rS G.1 d) : F = G := by
  have e : ∀ {F : Fld}, (∀ a b, 0 < a → 0 < b → cf F.1 a b = 0) → ∀ d : ℤ, rS F.1 d = cf F.1 (0 + (-d).toNat) (0 + d.toNat) := fun {F} hF d => by
    rw [rS_eq, tsum_eq_single 0]
    intro m hm; exact hF _ _ (by omega) (by omega)
  refine Subtype.ext (FR.ext fun a b => ?_)
  by_cases h0 : 0 < a ∧ 0 < b
  · rw [hF a b h0.1 h0.2, hG a b h0.1 h0.2]
  · have h1 := h ((b:ℤ) - a)
    rw [e hF, e hG, show 0 + (-((b:ℤ) - a)).toNat = a by omega, show 0 + ((b:ℤ) - a).toNat = b by omega] at h1
    exact h1
/-- `Σ_k ν^k Σ_d |F_{k,d}| Z^|d|`. -/
def bS1 (Z ν : ℝ) (F : Mu Fld) : ℝ≥0∞ := ∑' x : ℕ × ℤ, ENNReal.ofReal (ν ^ x.1 * |rS (PowerSeries.coeff x.1 F).1 x.2| * Z ^ x.2.natAbs)
theorem bS1_add {Z ν : ℝ} (hZ : 0 ≤ Z) (hν : 0 ≤ ν) (F G : Mu Fld) : bS1 Z ν (F + G) ≤ bS1 Z ν F + bS1 Z ν G := by
  rw [bS1, bS1, bS1, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), map_add, rS_add, ← add_mul, ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) (by positivity))
/-- From `C5` for all `N`. -/
theorem bS1_le {fx : Fx} (R : Rd fx) {ϖ ν : ℝ} (h1 : 0 < ϖ) (h2 : ϖ ≤ 1) (h3 : 0 < ν) (h4 : ν ≤ 1) (F : Mu Fld) (B : ℝ≥0∞)
    (h : ∀ N (h5 : 0 < N), Par.bC ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ F ≤ B) : bS1 R.Z ν F ≤ B := by
  have hZ : 0 ≤ R.Z := by have := R.hR; show 0 ≤ fx.θ * R.Ro; linarith
  rw [bS1, ENNReal.tsum_prod', ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · refine le_trans (Finset.sum_le_sum fun k _ => ?_) (h N hN)
    show _ ≤ ENNReal.ofReal (ν ^ k) * ∑' d : ℤ, ENNReal.ofReal ((1 + |(d:ℝ)|) * |rS (PowerSeries.coeff k F).1 d| * R.Z ^ d.natAbs)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun d => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : |rS (PowerSeries.coeff k F).1 d| ≤ (1 + |(d:ℝ)|) * |rS (PowerSeries.coeff k F).1 d| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg (d:ℝ)])
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity)
/-- Scalars from the norm of the core. -/
theorem th_sum {fx : Fx} (R : Rd fx) {ϖ ν : ℝ} (h1 : 0 < ϖ) (h2 : ϖ ≤ 1) (h3 : 0 < ν) (h4 : ν ≤ 1) (w : St) (B : ℝ≥0∞)
    (h : ∀ N (h5 : 0 < N), ‖Par.co ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ (w.dth fx)‖ₑ ≤ B) :
    ∑' k : ℕ, ENNReal.ofReal (ν ^ k * |PowerSeries.coeff k w.th|) ≤ B + ENNReal.ofReal |fx.b.th| := by
  have c0 : ∀ k, cf (PowerSeries.coeff k (w.dth fx)).1 0 0 = PowerSeries.coeff k w.th - if k = 0 then fx.b.th else 0 := fun k => by
    rw [St.dth, map_sub, cM, coeff_mc, cF, PowerSeries.coeff_C]
    show cf (algebraMap ℝ FR _ - (if k = 0 then algebraMap ℝ Fld fx.b.th else 0 : Fld).1) 0 0 = _
    rw [cf_sub, cf_alg, if_pos ⟨rfl, rfl⟩]
    split
    · show _ - cf (algebraMap ℝ FR _) 0 0 = _
      rw [cf_alg, if_pos ⟨rfl, rfl⟩]
    · show _ - cf 0 0 0 = _
      rw [cf_zero]
  have e1 : ∑' k : ℕ, ENNReal.ofReal (ν ^ k * |cf (PowerSeries.coeff k (w.dth fx)).1 0 0|) ≤ B := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · refine le_trans (Finset.sum_le_sum fun k _ => ?_) ((co_norm ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, hN⟩ (w.dth fx)).symm.trans_le (h N hN))
      rw [ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_right ((ENNReal.le_tsum ((0, 0) : ℕ × ℕ)).trans' (ENNReal.ofReal_le_ofReal ?_)) _
      simp
  calc _ ≤ ∑' k : ℕ, (ENNReal.ofReal (ν ^ k * |cf (PowerSeries.coeff k (w.dth fx)).1 0 0|) + ENNReal.ofReal (if k = 0 then |fx.b.th| else 0)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by split <;> positivity), c0]
        refine ENNReal.ofReal_le_ofReal ?_
        split
        · next hk =>
          subst hk
          rw [pow_zero, one_mul, one_mul]
          have := abs_add_le (PowerSeries.coeff 0 w.th - fx.b.th) fx.b.th
          rwa [sub_add_cancel] at this
        · rw [sub_zero, add_zero]
    _ ≤ B + ENNReal.ofReal |fx.b.th| := by
        rw [ENNReal.tsum_add]
        refine add_le_add e1 (le_of_eq ?_)
        rw [tsum_eq_single 0 (fun k hk => by rw [if_neg hk, ENNReal.ofReal_zero]), if_pos rfl]
theorem cf_T (a b : ℕ) : cf (et ^ 2 + ze ^ 2 : Fld).1 a b = (if b = 2 ∧ a = 0 then 1 else 0) + if a = 2 ∧ b = 0 then 1 else 0 := by
  show cf (etR ^ 2 + zeR ^ 2) a b = _
  rw [cf_add, ← sw_ze, ← map_pow, cf_sw, cf_ze_pow, cf_ze_pow]
theorem Sy_T : Sy (K0 (et ^ 2) + K0 (ze ^ 2)) := by
  rw [K0, K0, ← map_add]
  refine Sy.K0 ⟨fun a b => ?_, fun a b h => ?_⟩
  · rw [cf_T, cf_T, add_comm]
  · rw [cf_T, if_neg, if_neg, add_zero]
    · rintro ⟨rfl, rfl⟩; exact absurd h (by decide)
    · rintro ⟨rfl, rfl⟩; exact absurd h (by decide)
theorem Sy_rr0 {t : ℝ} (b : Base t) : Sy b.st.rr :=
  (((Sy.cF _).add ((Sy.cF _).mul Sy_T)).add (Sy.cF _)).add ((Sy.cF _).mul Sy_T)
theorem rr0_mix {t : ℝ} (b : Base t) (a c : ℕ) (ha : 0 < a) (hc : 0 < c) : cf (PowerSeries.coeff 0 b.st.rr).1 a c = 0 := by
  have e : PowerSeries.coeff 0 b.st.rr = algebraMap ℝ Fld (1 - Spin.j ^ 2 / 4) + algebraMap ℝ Fld (Spin.j ^ 2 / 8) * (et ^ 2 + ze ^ 2) + algebraMap ℝ Fld b.h1 +
      algebraMap ℝ Fld (b.h3 / 2) * (et ^ 2 + ze ^ 2) := by
    show PowerSeries.coeff 0 (cF (1 - Spin.j ^ 2 / 4) + cF (Spin.j ^ 2 / 8) * (K0 (et ^ 2) + K0 (ze ^ 2)) + cF (b.h1) + cF (b.h3 / 2) * (K0 (et ^ 2) + K0 (ze ^ 2))) = _
    simp only [map_add, coeff_cF]
    simp only [cF, PowerSeries.coeff_C, if_true]
  have h1 : ∀ x : ℝ, cf (algebraMap ℝ Fld x).1 a c = 0 := fun x => by
    show cf (algebraMap ℝ FR x) a c = 0
    rw [cf_alg, if_neg (by omega)]
  have h2 : ∀ x : ℝ, cf (algebraMap ℝ Fld x * (et ^ 2 + ze ^ 2)).1 a c = 0 := fun x => by
    rw [← Algebra.smul_def]
    show cf (x • (et ^ 2 + ze ^ 2 : Fld).1) a c = 0
    rw [cf_smul, cf_T, if_neg (by omega), if_neg (by omega)]; ring
  rw [e]
  show cf ((algebraMap ℝ Fld (1 - Spin.j ^ 2 / 4)).1 + (algebraMap ℝ Fld (Spin.j ^ 2 / 8) * (et ^ 2 + ze ^ 2)).1 + (algebraMap ℝ Fld b.h1).1 +
      (algebraMap ℝ Fld (b.h3 / 2) * (et ^ 2 + ze ^ 2)).1) a c = 0
  rw [cf_add, cf_add, cf_add, h1, h1, h2, h2]; ring
theorem sz_parts {fx : Fx} (p : Par fx) (u : Pth p.toRd) (w : St) : ‖p.bd u 0 (by norm_num) (w.dX fx)‖ₑ ≤ p.sz u w ∧
    ‖p.bd u 0 (by norm_num) (w.drr fx)‖ₑ ≤ p.sz u w ∧ ‖p.co (w.dth fx)‖ₑ ≤ p.sz u w := by
  have h1 := p.bd_mono u (Nat.zero_le 1) (by norm_num) (w.dX fx)
  have h2 := p.bd_mono u (Nat.zero_le 3) (by norm_num) (w.drr fx)
  unfold Par.sz
  exact ⟨h1.trans ((le_self_add.trans le_self_add).trans le_add_self), h2.trans ((le_add_self.trans le_self_add).trans le_add_self),
    le_add_self.trans le_add_self⟩

end RealRaw

/-- The bounds, with new representatives of `X`, `rr`. The laws lose nothing.
The path must be small (`Sm δ`): without it the values on `S` cannot be recovered from the path. -/
theorem bds_of_sz (fx : Fx) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (w : St) (ho : w.Over fx.b) (hw : ∀ n, w.Sol fx.t n) (R : Rd fx) (ϖ ν : ℝ) (h1 : 0 < ϖ)
    (h2 : ϖ ≤ 1) (h3 : 0 < ν) (h4 : ν ≤ 1) (u : Pth R) (r0 : ℝ≥0) (hr : r0 ≤ 1)
    (hb : ∀ N (h5 : 0 < N), Par.sz ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ u w ≤ r0 ∧ Par.Sm ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ δ u),
    ∃ (w' : St) (B0 : ℝ≥0), w'.Over fx.b ∧
      (∀ n, w'.Sol fx.t n) ∧ Bds w' R.Z ν (fx.Λ * R.Ro ^ 2) B0 ∧ Nl (fx.Λ * R.Ro ^ 2) ν w'.E ≤ r0 := by
  obtain ⟨C, δ, hδ, HC⟩ := bd_recover fx
  refine ⟨δ, hδ, fun w ho hw R ϖ ν h1 h2 h3 h4 u r0 hr hb => ?_⟩
  obtain ⟨X', r', n1, n2, n3, n4⟩ := normal_rep fx.t w hw
  obtain ⟨B1, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := sums_of_sz fx w ho R ϖ ν h1 h2 h3 h4 u r0 hr (fun N h5 => (hb N h5).1) hw
  have Z6 : 6 ≤ R.Z := R.hR
  have Z0 : 0 ≤ R.Z := by linarith
  have SX : RealRaw.Sy w.Xs := fun k => ((hw (k + 1)).sym k k.lt_succ_self).2.2.2.2.2.1
  have Sr : RealRaw.Sy w.rr := fun k => ((hw (k + 1)).sym k k.lt_succ_self).2.2.2.2.2.2
  -- values on `S`
  have key : ∀ F : Mu Fld, RealRaw.Sy F → (∀ N (h5 : 0 < N), ‖Par.bd ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ u 0 (by norm_num) F‖ₑ ≤ r0) →
      RealRaw.bS1 R.Z ν F ≤ C * r0 := fun F hF h => RealRaw.bS1_le R h1 h2 h3 h4 F _ fun N h5 =>
    (HC _ u (hb N h5).2 F (symS_of_sym fun k _ => hF k)).trans (by gcongr; exact h N h5)
  have k1 := key (w.dX fx) (SX.sub (RealRaw.Sy.cF _)) fun N h5 =>
    (RealRaw.sz_parts ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ u w).1.trans (hb N h5).1
  have k2 := key (w.drr fx) (Sr.sub (RealRaw.Sy_rr0 fx.b)) fun N h5 =>
    (RealRaw.sz_parts ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ u w).2.1.trans (hb N h5).1
  have H1 : Ra 1 R.Z ν := ⟨le_rfl, by nlinarith, by linarith, h3, h4⟩
  have mX : cF fx.b.X0 ∈ SA H1 := RealRaw.m_cF H1 _
  have mT : K0 (et ^ 2) + K0 (ze ^ 2) ∈ SA H1 := add_mem (RealRaw.m_K0 H1 _) (RealRaw.m_K0 H1 _)
  have mr : fx.b.st.rr ∈ SA H1 := add_mem (add_mem (add_mem (RealRaw.m_cF H1 _) (mul_mem (RealRaw.m_cF H1 _) mT)) (RealRaw.m_cF H1 _))
    (mul_mem (RealRaw.m_cF H1 _) mT)
  have fX : RealRaw.bS1 R.Z ν w.Xs < ⊤ := by
    have h := RealRaw.bS1_add Z0 h3.le (w.dX fx) (cF fx.b.X0)
    rw [St.dX, sub_add_cancel] at h
    refine h.trans_lt (ENNReal.add_lt_top.2 ⟨k1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top), ?_⟩)
    exact (RealRaw.rS_sum Z0 h3.le _).trans_lt mX
  have fr : RealRaw.bS1 R.Z ν w.rr < ⊤ := by
    have h := RealRaw.bS1_add Z0 h3.le (w.drr fx) fx.b.st.rr
    rw [St.drr, sub_add_cancel] at h
    refine h.trans_lt (ENNReal.add_lt_top.2 ⟨k2.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top), ?_⟩)
    exact (RealRaw.rS_sum Z0 h3.le _).trans_lt mr
  have ft := RealRaw.th_sum R h1 h2 h3 h4 w r0 fun N h5 =>
    (RealRaw.sz_parts ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ u w).2.2.trans (hb N h5).1
  let T : ℝ≥0∞ := B1 + RealRaw.bS1 R.Z ν w.Xs + RealRaw.bS1 R.Z ν w.rr + (r0 + ENNReal.ofReal |fx.b.th|)
  have Tf : T < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, fX⟩, fr⟩,
    ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩⟩
  have T1 : (B1 : ℝ≥0∞) ≤ T := (le_self_add.trans le_self_add).trans le_self_add
  have T2 : RealRaw.bS1 R.Z ν w.Xs ≤ T := (le_add_self.trans le_self_add).trans le_self_add
  have T3 : RealRaw.bS1 R.Z ν w.rr ≤ T := le_add_self.trans le_self_add
  have T4 : (r0 + ENNReal.ofReal |fx.b.th|) ≤ T := le_add_self
  have T5 : (r0 : ℝ≥0∞) ≤ T := le_self_add.trans T4
  have TB : ((T.toNNReal : ℝ≥0) : ℝ≥0∞) = T := ENNReal.coe_toNNReal Tf.ne
  have rp : 0 < fx.Λ * R.Ro ^ 2 := by
    have h1 : 0 < R.Ro := by
      by_contra h; have := R.hR; nlinarith [fx.θpos]
    have h2 : 0 < Analytic.G fx.t fx.ρs := (Analytic.profile_facts' fx.ht).2.2.2.1 fx.ρs ⟨fx.hs.1.le, fx.hs.2⟩
    have h3 := RealRaw.lam_gt fx.ht
    have h4 := fx.hs.1
    have : 0 < fx.Λ := by unfold Fx.Λ Fx.A Analytic.Amp Analytic.M; positivity
    positivity
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := ho
  refine ⟨{ w with Xs := X', rr := r' }, T.toNNReal, ⟨o1, o2, o3, o4, o5, ?_, ?_, o8, o9, o10, o11⟩, n1, ?_, b8⟩
  · refine RealRaw.mix_ext (fun a b ha hb => (n3 0 a b ha hb).1) (fun a b ha hb => ?_) fun d => (n2 0 d).1.trans (by rw [o6])
    show cf (algebraMap ℝ FR _) a b = 0
    rw [cf_alg, if_neg (by omega)]
  · exact RealRaw.mix_ext (fun a b ha hb => (n3 0 a b ha hb).2) (RealRaw.rr0_mix fx.b) fun d => (n2 0 d).2.trans (by rw [o7])
  · constructor
    · exact Z6
    · exact h3
    · exact h4
    · exact rp
    · rw [TB]; exact ⟨b1.trans T1, b2.trans T1, b3.trans T1, b4.trans T1, b5.trans T1⟩
    · rw [TB]; exact ⟨b6.trans T1, b7.trans T1⟩
    · rw [TB]; exact ⟨(n4 6 R.Z ν (by norm_num) (by linarith) h3.le).1.trans T2, (n4 6 R.Z ν (by norm_num) (by linarith) h3.le).2.trans T3⟩
    · rw [TB]; exact ⟨b8.trans T5, b9.trans T5⟩
    · exact b10
    · rw [TB]; exact ft.trans T4
    · exact fun k => ⟨((hw (k + 1)).sym k k.lt_succ_self).1, ((hw (k + 1)).sym k k.lt_succ_self).2.1, ((hw (k + 1)).sym k k.lt_succ_self).2.2.1,
        ((hw (k + 1)).sym k k.lt_succ_self).2.2.2.1, ((hw (k + 1)).sym k k.lt_succ_self).2.2.2.2.1⟩

/-- The relations between the raw data and the formal solution. -/
structure RVal (t : ℝ) (w : St) (μ r : ℝ) (W : ExB.Raw) (au : ExB.Arr) : Prop where
  u : IsEv μ W.u (U1F + eps * w.uu) ∧ IsEv μ au w.uu
  a : IsEv μ W.α w.al
  b : IsEv μ W.b w.bb
  k : IsEv μ W.k w.kk
  ch : IsEv μ W.χ w.ch
  /-- `f(ζ) = ζ + e² Σ (A_k ζ^k + A'_k ζ^{-k})` on the unit circle, and `f'` -/
  f : ∀ z : ℂ, ‖z‖ = 1 → (∑' k : ℕ, (W.A k : ℂ) * z ^ k) + (∑' k : ℕ, (W.A' k : ℂ) * z⁻¹ ^ k) = z * ce μ z z⁻¹ w.ba.p1' ∧
    (∑' k : ℕ, (k * W.A k : ℂ) * z ^ k) - (∑' k : ℕ, (k * W.A' k : ℂ) * z⁻¹ ^ k) = z * ce μ z z⁻¹ w.ba.q1'
  l : ∀ x, |x| ≤ r → ExB.ev1 W.l x = x * le_ μ (w.L1 t) x
  /-- `q² = q₀² + 2 e² B` with `q = q₀ + e² Q` -/
  B : ∀ x, |x| ≤ r → ExB.ev1 W.B x = Real.exp (-eμ μ) * (1 + eμ μ ^ 3 * ∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th) *
      le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) x
    + eμ μ ^ 2 / 2 * le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) x ^ 2
  τ : W.τ = 2 * (∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th) + eμ μ ^ 3 * (∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th) ^ 2

/-- **The raw data.** `c = 3/2`; `r` is the radius of the laws. Rotation: `|E(s)| ≤ B₁ < λ` and `χ₀ > 0`. -/
theorem raw_exists (fx : Fx) (w : St) (ho : w.Over fx.b) (Z ν r : ℝ) (B0 : ℝ≥0) (hB : Bds w Z ν r B0) (hE : Nl r ν w.E ≤ 1) :
    ∃ C ν1 : ℝ, 0 < ν1 ∧ ν1 < ν ∧ ∀ μ, 0 < μ → μ ≤ ν1 → ∃ (W : ExB.Raw) (au : ExB.Arr), W.Ok C (3 / 2) r ∧ RVal fx.t w μ r W au := by
  have b1 : RealRaw.Bd1 w Z ν B0 := ⟨hB.hZ, hB.ν0, hB.ν1, hB.i, hB.h, hB.sym⟩
  have R4 := RealRaw.Ra43 hB.ν0 hB.ν1
  have fld : ∀ F : Mu Fld, F ∈ SA R4 → RealRaw.Sy F → ∀ μ, 0 < μ → μ ≤ ν →
      ∃ a : ExB.Arr, ExB.wn (3 / 2) a ≤ 2 * (Nq 4 3 ν F).toReal ∧ IsEv μ a F := fun F hF hs μ h0 hμ => by
    obtain ⟨a, a1, a2, a3⟩ := arr_of (q := 4) (Z := 3) le_rfl le_rfl F hs hF h0.le hμ
    exact ⟨a, a2, a1, a3⟩
  have fu := fld _ (RealRaw.m_u2 b1) (RealRaw.Sy.U1F.add (RealRaw.Sy.eps.mul (RealRaw.Sy_uu w fun k => (hB.sym k).2.2.2.2)))
  have fv := fld _ (RealRaw.m_uu b1) (RealRaw.Sy_uu w fun k => (hB.sym k).2.2.2.2)
  have fa := fld _ (RealRaw.m43 b1 hB.i.2.1) fun k => (hB.sym k).2.1
  have fb := fld _ (RealRaw.m_bb b1) (RealRaw.Sy_bb w fun k => (hB.sym k).2.2.1)
  have fk := fld _ (RealRaw.m_kk b1) (RealRaw.Sy_kk w fun k => (hB.sym k).2.2.2.1)
  have fc := fld _ (RealRaw.m43 b1 hB.i.1) fun k => (hB.sym k).1
  obtain ⟨C1, hf⟩ := RealRaw.conf b1
  let θ : ℝ → ℝ := fun μ => ∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th
  have hθ : ∀ μ, 0 < μ → μ ≤ ν → |θ μ| ≤ B0 := fun μ h0 hμ => RealRaw.th_le h0.le hμ w.th B0 hB.th
  have he : ∀ μ, 0 < μ → μ ≤ ν → 0 ≤ eμ μ ∧ eμ μ ≤ 1 := fun μ h0 hμ => by
    have h1 : μ ≤ 1 := hμ.trans hB.ν1
    have h2 : μ ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
    unfold eμ
    constructor
    · have : 0 ≤ 5 / 8 - 5 / 16 * μ ^ 2 := by linarith
      positivity
    · nlinarith [sq_nonneg μ]
  obtain ⟨C2, hL⟩ := RealRaw.laws fx.t w hB.r0 hB.ν0 B0 (hB.l.1.trans_lt ENNReal.coe_lt_top) (hB.l.2.trans_lt ENNReal.coe_lt_top) eμ he θ hθ
  -- the rotation
  set X0 : ℝ := Analytic.Amp fx.t * Analytic.G fx.t fx.ρs with hX0
  have lam1 := RealRaw.lam_gt fx.ht
  have X0p : 0 < X0 := by
    refine mul_pos ?_ ((Analytic.profile_facts' fx.ht).2.2.2.1 fx.ρs ⟨fx.hs.1.le, fx.hs.2⟩)
    unfold Analytic.Amp; positivity
  set M : ℝ := (Nq 6 Z ν (w.ch - K0 fx.b.ch)).toReal with hM
  have M0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hν := hB.ν0
  have M1 : 0 < M + 1 := by linarith
  refine ⟨2 * ((Nq 4 3 ν (U1F + eps * w.uu)).toReal + (Nq 4 3 ν w.al).toReal + (Nq 4 3 ν w.bb).toReal + (Nq 4 3 ν w.kk).toReal +
    (Nq 4 3 ν w.ch).toReal) + |C1| + |C2| + (2 * B0 + (B0:ℝ) ^ 2), min (ν / 2) (ν * (X0 / (2 * (M + 1)))), by positivity,
    (min_le_left _ _).trans_lt (by linarith), fun μ h0 hμ => ?_⟩
  have hμν : μ ≤ ν := hμ.trans ((min_le_left _ _).trans (by linarith))
  obtain ⟨au, u1, u2⟩ := fu μ h0 hμν
  obtain ⟨av, -, v2⟩ := fv μ h0 hμν
  obtain ⟨aa, a1, a2⟩ := fa μ h0 hμν
  obtain ⟨ab, b1', b2⟩ := fb μ h0 hμν
  obtain ⟨ak, k1, k2⟩ := fk μ h0 hμν
  obtain ⟨ac, c1, c2⟩ := fc μ h0 hμν
  obtain ⟨A, A', A1, A2, A3⟩ := hf μ h0 hμν
  obtain ⟨l, B, l1, l2, l3, l4, l5⟩ := hL μ h0 hμν
  have t1 := hθ μ h0 hμν
  obtain ⟨e0, e1⟩ := he μ h0 hμν
  have T : ∀ F, 0 ≤ (Nq 4 3 ν F).toReal := fun F => ENNReal.toReal_nonneg
  have t1' := T (U1F + eps * w.uu); have t2 := T w.al; have t3 := T w.bb; have t4 := T w.kk; have t5 := T w.ch
  have t6 := abs_nonneg C1; have t7 := abs_nonneg C2; have t8 := le_abs_self C1; have t9 := le_abs_self C2
  have t10 : 0 ≤ (B0:ℝ) := B0.2
  have t11 : 0 ≤ (B0:ℝ) ^ 2 := sq_nonneg _
  have rg : ∀ p ∈ ExB.ball, |p.1 * ExB.ev ac p| ≤ r / 2 := fun p hp => by
    obtain ⟨s1, s2⟩ := RealRaw.s_val b1 h0 hμν hp.1 hp.2
    have h3 := s2.trans hB.s
    rw [s1, ← (c2.2 p hp.1 hp.2).1, ← Complex.ofReal_mul, ← ofReal_norm_eq_enorm, Complex.norm_real] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hB.r0])).1 h3
  have h23 : (2:ℝ) * (3 / 2) = 3 := by norm_num
  refine ⟨⟨au, aa, ab, ak, ac, A, A', l, B, 2 * θ μ + eμ μ ^ 3 * θ μ ^ 2⟩, av, ?_, ?_⟩
  · refine ⟨⟨u2.1, by linarith⟩, ⟨a2.1, by linarith⟩, ⟨b2.1, by linarith⟩, ⟨k2.1, by linarith⟩, ⟨c2.1, by linarith⟩, ?_, ?_,
      ⟨l1.1, by linarith [l1.2]⟩, ⟨l2.1, by linarith [l2.2]⟩, ?_, l3, rg, ?_⟩
    · rw [h23]; exact ⟨A1.1, by linarith [A1.2]⟩
    · rw [h23]; exact ⟨A2.1, by linarith [A2.2]⟩
    · have h1 : |eμ μ ^ 3 * θ μ ^ 2| ≤ (B0:ℝ) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg e0 3), abs_pow]
        calc _ ≤ 1 * (B0:ℝ) ^ 2 := mul_le_mul (pow_le_one₀ e0 e1) (pow_le_pow_left₀ (abs_nonneg _) t1 2) (by positivity) zero_le_one
          _ = _ := one_mul _
      have h2 : |2 * θ μ| ≤ 2 * B0 := by rw [abs_mul, abs_two]; linarith
      have h3 := abs_add_le (2 * θ μ) (eμ μ ^ 3 * θ μ ^ 2)
      show |2 * θ μ + eμ μ ^ 3 * θ μ ^ 2| ≤ _
      linarith
    · have hp : ((fx.ρs, 0) : Pt) ∈ ExB.ball := ⟨fx.hs.1.le, by show fx.ρs + 0 ^ 2 ≤ 1; linarith [fx.hs.2]⟩
      refine ⟨(fx.ρs, 0), fx.hs.1, by show fx.ρs + 0 ^ 2 < 1; linarith [fx.hs.2], ?_⟩
      have n := RealRaw.ch_near b1 h0 hμν fx.b ho.1 fx.hs.1.le fx.hs.2.le
      rw [← (c2.2 _ hp.1 hp.2).1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at n
      have n1 : μ / ν * M ≤ X0 / 2 := by
        have h1 : μ / ν ≤ X0 / (2 * (M + 1)) := by
          rw [div_le_iff₀ hν]; linarith [hμ.trans (min_le_right _ _)]
        calc μ / ν * M ≤ X0 / (2 * (M + 1)) * (M + 1) := mul_le_mul h1 (by linarith) M0 (by positivity)
          _ = X0 / 2 := by field_simp
      have cp : 0 < ExB.ev ac (fx.ρs, 0) := by
        have := (abs_le.1 (n.trans n1)).1; linarith
      have sp : 0 < fx.ρs * ExB.ev ac (fx.ρs, 0) := mul_pos fx.hs.1 cp
      have sr : |fx.ρs * ExB.ev ac (fx.ρs, 0)| ≤ r := (rg _ hp).trans (by linarith [hB.r0])
      show ExB.ev1 l (fx.ρs * ExB.ev ac (fx.ρs, 0)) ≠ 0
      rw [l4 _ sr]
      have := RealRaw.le_L1 fx.t w hB.r0 h0 hμν hE sr
      exact (mul_pos sp (by linarith)).ne'
  · exact ⟨⟨u2, v2⟩, a2, b2, k2, c2, A3, l4, l5, rfl⟩

/-- Every small `e` occurs. -/
theorem eμ_onto (ν1 : ℝ) (h : 0 < ν1) (h1 : ν1 < 1) : ∃ e1 > 0, e1 < 1 / 100 ∧ ∀ e, 0 < e → e < e1 → ∃ μ, 0 < μ ∧ μ ≤ ν1 ∧ eμ μ = e := by
  have hp : 0 < eμ ν1 := by
    unfold eμ
    have : 0 < 5 / 8 - 5 / 16 * ν1 ^ 2 := by nlinarith
    positivity
  refine ⟨min (eμ ν1) (1 / 200), lt_min hp (by norm_num), (min_le_right _ _).trans_lt (by norm_num), fun e he he1 => ?_⟩
  have hc : ContinuousOn eμ (Icc 0 ν1) := by unfold eμ; fun_prop
  have h0 : eμ 0 = 0 := by simp [eμ]
  obtain ⟨μ, hμ, e2⟩ := intermediate_value_Icc h.le hc (show e ∈ Icc (eμ 0) (eμ ν1) from ⟨by rw [h0]; exact he.le, (he1.trans_le (min_le_left _ _)).le⟩)
  refine ⟨μ, lt_of_le_of_ne hμ.1 fun h => ?_, hμ.2, e2⟩
  rw [← h, h0] at e2; exact he.ne e2

end

end ExA

end KerrPerfectFluid
