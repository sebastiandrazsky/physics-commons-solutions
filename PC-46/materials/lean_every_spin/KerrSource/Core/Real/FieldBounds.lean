import KerrSource.Core.Real.SurfaceSums

/-! # Bounds, symmetry and boundary values of the fields at a real `μ` -/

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

/-! ## Bounds -/

theorem Nq_mono {q1 q2 Z1 Z2 ν : ℝ} (h1 : 0 ≤ q1) (h2 : q1 ≤ q2) (h3 : 0 ≤ Z1) (h4 : Z1 ≤ Z2) (h5 : 0 ≤ ν) (F : Mu Fld) :
    Nq q1 Z1 ν F ≤ Nq q2 Z2 ν F :=
  ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (by have := h1.trans h2; gcongr)
theorem Nq_K0 {q Z ν : ℝ} (hq : 0 ≤ q) (hZ : 0 ≤ Z) (a : Fld) : Nq q Z ν (K0 a) < ⊤ := by
  let M := max 1 (max q Z)
  have M1 : 1 ≤ M := le_max_left _ _
  have Mq : q ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have MZ : Z ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  rw [Nq, ENNReal.tsum_prod', tsum_eq_single 0]
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun x : ℕ × ℕ => ENNReal.ofReal (|cf a.1 x.1 x.2| * M ^ (x.1 + x.2))) fun x => ?_) ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [PowerSeries.coeff_C, if_pos rfl, pow_zero, one_mul]
      have e1 : q ^ min x.1 x.2 ≤ M ^ min x.1 x.2 := pow_le_pow_left₀ hq Mq _
      have e2 : Z ^ ((x.1 - x.2) + (x.2 - x.1)) ≤ M ^ ((x.1 - x.2) + (x.2 - x.1)) := pow_le_pow_left₀ hZ MZ _
      have e3 : M ^ min x.1 x.2 * M ^ ((x.1 - x.2) + (x.2 - x.1)) ≤ M ^ (x.1 + x.2) := by
        rw [← pow_add]; exact pow_le_pow_right₀ M1 (by omega)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul e1 e2 (pow_nonneg hZ _) (by positivity)).trans e3) (abs_nonneg _)
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity) (a.2.2 M)]; exact ENNReal.ofReal_lt_top
  · intro k hk
    rw [ENNReal.tsum_eq_zero]
    intro x
    rw [PowerSeries.coeff_C, if_neg hk]
    simp [cf_zero]

section mem

variable {q Z ν : ℝ} (h : Ra q Z ν)

theorem m_K0 (a : Fld) : K0 a ∈ SA h := Nq_K0 (zero_le_one.trans h.q1) h.Z0.le a
theorem m_cF (c : ℝ) : cF c ∈ SA h := m_K0 h _
theorem m_mu : (mu : Mu Fld) ∈ SA h := by
  show Nq q Z ν mu < ⊤
  rw [(Nq_alg h).2.2.2]; exact ENNReal.ofReal_lt_top
theorem m_eps : (eps : Mu Fld) ∈ SA h :=
  mul_mem (pow_mem (m_mu h) 2) (sub_mem (m_K0 h _) (mul_mem (m_K0 h _) (pow_mem (m_mu h) 2)))

end mem

/-- Bounds of `hsL`. -/
theorem cf_hs (F : FR) (d : ℤ) (m : ℕ) : cf (hsR F) (m + (-d).toNat) (m + d.toNat) =
    if m = 0 ∧ Even d then (rS F d - rS F (d - 2)) / (1 - d) else 0 := by
  rw [hsR, cf_mkF]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [zero_add, true_and]
    by_cases hd : 0 ≤ d
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
      have e1 : (-(n:ℤ)).toNat = 0 := by omega
      simp only [e1, Int.toNat_natCast, true_and, Int.even_coe_nat]
      by_cases hn : Even n
      · rw [if_pos hn, if_pos hn]; push_cast; rfl
      · rw [if_neg hn, if_neg hn, if_neg]
        rintro ⟨h1, -⟩; exact hn (by rw [h1]; exact Even.zero)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -d by omega)
      obtain rfl : d = -n := by omega
      have e1 : (-(n:ℤ)).toNat = 0 := by omega
      have n0 : n ≠ 0 := by omega
      simp only [e1, neg_neg, Int.toNat_natCast, n0, false_and, if_false, true_and, even_neg, Int.even_coe_nat]
      by_cases hn : Even n
      · rw [if_pos hn, if_pos hn]; push_cast; rw [sub_neg_eq_add]
      · rw [if_neg hn, if_neg hn]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem rS_hs (F : FR) (d : ℤ) : rS (hsR F) d = if Even d then (rS F d - rS F (d - 2)) / (1 - d) else 0 := by
  rw [rS_eq, tsum_eq_single 0]
  · rw [cf_hs]; simp only [true_and]
  · intro m hm; rw [cf_hs, if_neg (fun h => hm h.1)]
theorem hs_le (F : FR) (d : ℤ) : |cf (hsR F) (0 + (-d).toNat) (0 + d.toNat)| ≤ |rS F d| + |rS F (d - 2)| := by
  rw [cf_hs]; simp only [true_and]
  split
  · next h =>
    have h1 : (1:ℝ) ≤ |1 - (d:ℝ)| := by
      have : (1:ℤ) ≤ |1 - d| := Int.one_le_abs (fun h0 => by obtain ⟨n, hn⟩ := h; omega)
      exact_mod_cast this
    rw [abs_div]
    exact (div_le_self (abs_nonneg _) h1).trans (abs_sub _ _)
  · rw [abs_zero]; positivity
/-- The boundary values are bounded by the norm. -/
theorem rS_sum {Z ν : ℝ} (hZ : 0 ≤ Z) (hν : 0 ≤ ν) (F : Mu Fld) :
    ∑' x : ℕ × ℤ, ENNReal.ofReal (ν ^ x.1 * |rS (PowerSeries.coeff x.1 F).1 x.2| * Z ^ x.2.natAbs) ≤ Nq 1 Z ν F := by
  rw [Nq_eq, ENNReal.tsum_prod', ENNReal.tsum_comm, ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun d => ?_
  rw [ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [mul_right_comm, ENNReal.ofReal_mul (by positivity), ← Real.enorm_eq_ofReal_abs, rS_eq]
  refine (mul_le_mul_right enorm_tsum_le_tsum_enorm _).trans_eq ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun m => by rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), one_pow, mul_one, mul_right_comm]
theorem Nq_hs (ν : ℝ) (hν : 0 ≤ ν) (F : Mu Fld) : Nq 1 3 ν (mc hsL F) ≤ 10 * Nq 1 3 ν F := by
  let B : ℤ → ℝ≥0∞ := fun d => ∑' k : ℕ, ENNReal.ofReal (ν ^ k * |rS (PowerSeries.coeff k F).1 d|)
  have b1 : ∑' d : ℤ, B d * 3 ^ d.natAbs ≤ Nq 1 3 ν F := by
    rw [Nq_eq, ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun d => ?_
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun k => ?_
    calc ENNReal.ofReal (ν ^ k * |rS (PowerSeries.coeff k F).1 d|) * 3 ^ d.natAbs ≤
          (∑' m : ℕ, ENNReal.ofReal (ν ^ k * |cf (PowerSeries.coeff k F).1 (m + (-d).toNat) (m + d.toNat)|)) * 3 ^ d.natAbs := by
          refine mul_le_mul_left ?_ _
          rw [ENNReal.ofReal_mul (pow_nonneg hν k), ← Real.enorm_eq_ofReal_abs, rS_eq]
          refine (mul_le_mul_right enorm_tsum_le_tsum_enorm _).trans_eq ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun m => by rw [ENNReal.ofReal_mul (pow_nonneg hν k), ← Real.enorm_eq_ofReal_abs]
      _ = _ := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_congr fun m => ?_
          rw [show (3:ℝ≥0∞) ^ d.natAbs = ENNReal.ofReal (3 ^ d.natAbs) by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
            ← ENNReal.ofReal_mul (by positivity), one_pow, mul_one]
  have b2 : Nq 1 3 ν (mc hsL F) ≤ ∑' d : ℤ, (B d + B (d - 2)) * 3 ^ d.natAbs := by
    rw [Nq_eq, ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun d => ?_
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_add, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [tsum_eq_single 0]
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add,
        show (3:ℝ≥0∞) ^ d.natAbs = ENNReal.ofReal (3 ^ d.natAbs) by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_pow, mul_one, coeff_mc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs_le _ d) (by positivity)) (by positivity)
    · intro m hm
      rw [coeff_mc]
      show ENNReal.ofReal (ν ^ k * |cf (hsR _) (m + (-d).toNat) (m + d.toNat)| * 1 ^ m * 3 ^ d.natAbs) = 0
      rw [cf_hs, if_neg (fun h => hm h.1)]; simp
  have b3 : ∑' d : ℤ, B (d - 2) * 3 ^ d.natAbs ≤ 9 * ∑' d : ℤ, B d * 3 ^ d.natAbs := by
    rw [← (Equiv.subRight (2:ℤ)).tsum_eq (fun d : ℤ => B d * 3 ^ d.natAbs), ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun d => ?_
    show B (d - 2) * 3 ^ d.natAbs ≤ 9 * (B (d - 2) * 3 ^ (d - 2).natAbs)
    calc B (d - 2) * 3 ^ d.natAbs ≤ B (d - 2) * 3 ^ (2 + (d - 2).natAbs) :=
          mul_le_mul_right (pow_le_pow_right₀ (by norm_num) (by omega)) _
      _ = _ := by rw [pow_add]; ring
  refine b2.trans ?_
  simp only [add_mul]
  rw [ENNReal.tsum_add]
  calc _ ≤ Nq 1 3 ν F + 9 * Nq 1 3 ν F := add_le_add b1 (b3.trans (mul_le_mul_right b1 _))
    _ = _ := by ring

/-! ## Symmetry -/

theorem Sym_mul {F G : Fld} (hF : Sym F) (hG : Sym G) : Sym (F * G) := by
  have e : ∀ {F : Fld}, Sym F → sw F.1 = F.1 := fun h => FR.ext fun a b => by rw [cf_sw, h.1]
  refine ⟨fun a b => ?_, fun a b h => ?_⟩
  · rw [← cf_sw, sw_mul (e hF) (e hG)]
  · show cf (F.1 * G.1) a b = 0
    rw [cf_mul]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
    by_cases h1 : Odd (q.1 + p.1)
    · rw [hF.2 _ _ h1, zero_mul]
    · rw [hG.2, mul_zero]
      rw [Nat.not_odd_iff_even] at h1
      obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm⟩ := h
      exact ⟨m - n, by omega⟩
theorem Sym_add {F G : Fld} (hF : Sym F) (hG : Sym G) : Sym (F + G) :=
  ⟨fun a b => by show cf (F.1 + G.1) a b = cf (F.1 + G.1) b a; rw [cf_add, cf_add, hF.1, hG.1],
    fun a b h => by show cf (F.1 + G.1) a b = 0; rw [cf_add, hF.2 _ _ h, hG.2 _ _ h, add_zero]⟩
theorem Sym_zero : Sym 0 := ⟨fun a b => by show cf 0 a b = cf 0 b a; rw [cf_zero, cf_zero], fun a b _ => cf_zero a b⟩
theorem Sym_alg (c : ℝ) : Sym (algebraMap ℝ Fld c) :=
  ⟨fun a b => by show cf (algebraMap ℝ FR c) a b = cf (algebraMap ℝ FR c) b a; rw [cf_alg, cf_alg]; simp only [and_comm],
    fun a b h => by
      show cf (algebraMap ℝ FR c) a b = 0
      rw [cf_alg, if_neg]; rintro ⟨rfl, rfl⟩; exact absurd h (by decide)⟩
theorem Sym_rh : Sym rhF := by
  refine ⟨fun a b => by rw [← cf_sw, sw_rh], fun a b h => ?_⟩
  show cf (zeR * etR) a b = 0
  cases a with
  | zero => exact cf_ze_zero _ _
  | succ a => rw [cf_ze_succ, etR, cf_mkF, if_neg]; rintro ⟨rfl, rfl⟩; exact absurd h (by decide)
theorem Sym_sum {ι : Type} (s : Finset ι) (f : ι → Fld) (h : ∀ i ∈ s, Sym (f i)) : Sym (∑ i ∈ s, f i) :=
  Finset.sum_induction f Sym (fun _ _ => Sym_add) Sym_zero h
/-- Symmetric in all orders. -/
def Sy (F : Mu Fld) : Prop := ∀ k, Sym (PowerSeries.coeff k F)
theorem Sy.add {F G : Mu Fld} (hF : Sy F) (hG : Sy G) : Sy (F + G) := fun k => by rw [map_add]; exact Sym_add (hF k) (hG k)
theorem Sy.mul {F G : Mu Fld} (hF : Sy F) (hG : Sy G) : Sy (F * G) := fun k => by
  rw [PowerSeries.coeff_mul]; exact Sym_sum _ _ fun i _ => Sym_mul (hF _) (hG _)
theorem Sy.K0 {a : Fld} (h : Sym a) : Sy (K0 a) := fun k => by
  rw [PowerSeries.coeff_C]; split
  · exact h
  · exact Sym_zero
theorem Sy.cF (c : ℝ) : Sy (cF c) := Sy.K0 (Sym_alg c)
theorem Sy.neg {F : Mu Fld} (hF : Sy F) : Sy (-F) := by
  have : -F = ExA.cF (-1) * F := by rw [cF_eq, map_neg, map_one]; ring
  rw [this]; exact (Sy.cF _).mul hF
theorem Sy.sub {F G : Mu Fld} (hF : Sy F) (hG : Sy G) : Sy (F - G) := by rw [sub_eq_add_neg]; exact hF.add hG.neg
theorem Sy.mu : Sy mu := fun k => by
  rw [ExA.mu, PowerSeries.coeff_X]; split
  · rw [← map_one (algebraMap ℝ Fld)]; exact Sym_alg 1
  · exact Sym_zero
theorem Sy.eps : Sy eps := by
  have h2 : Sy (ExA.mu ^ 2) := by rw [sq]; exact Sy.mu.mul Sy.mu
  exact h2.mul ((Sy.cF _).sub ((Sy.cF _).mul h2))
theorem Sy.be1 : Sy be1 := by
  have := Sy.K0 Sym_rh
  exact ((Sy.cF _).mul this).sub ((Sy.cF _).mul (by rw [sq]; exact this.mul this))
theorem Sy.U1F : Sy U1F := by
  have := Sy.K0 Sym_rh
  exact (((Sy.cF _).mul this).sub ((Sy.cF _).mul (by rw [sq]; exact this.mul this))).sub (Sy.cF _)

section state

variable (w : St)

theorem coeff_Fh (k : ℕ) : PowerSeries.coeff k w.Fh = aeval (ze ^ 2) (PowerSeries.coeff k w.hh) + aeval (et ^ 2) (PowerSeries.coeff k w.hh) := by
  rw [St.Fh, map_add, St.hn, St.hz, coeff_mc, coeff_mc]
theorem Sy_Fh : Sy w.Fh := fun k => by
  rw [coeff_Fh]
  refine ⟨fun a b => ?_, fun a b h => ?_⟩
  · show cf (_ + _) a b = cf (_ + _) b a
    rw [cf_add, cf_add, cf_z, cf_n, cf_z, cf_n, add_comm]
  · show cf (_ + _) a b = 0
    rw [cf_add, cf_z, cf_n, if_neg, if_neg, add_zero]
    · rintro ⟨rfl, h1⟩; rw [zero_add] at h; exact (Nat.not_odd_iff_even.2 h1) h
    · rintro ⟨rfl, h1⟩; rw [add_zero] at h; exact (Nat.not_odd_iff_even.2 h1) h
theorem Sy_ra {F : Mu Fld} (h : Sy F) : Sy (mc V F + mc Vb F) := fun k => by
  rw [map_add, coeff_mc, coeff_mc]
  have e : ∀ a b, cf (V (PowerSeries.coeff k F) + Vb (PowerSeries.coeff k F)).1 a b = (a + b) * cf (PowerSeries.coeff k F).1 a b := fun a b => by
    show cf (VR _ + VbR _) a b = _
    rw [cf_add, VR, VbR, cf_mkF, cf_mkF]; ring
  refine ⟨fun a b => by rw [e, e, (h k).1]; ring, fun a b hab => by rw [e, (h k).2 _ _ hab, mul_zero]⟩
theorem Sy_kah : Sy w.kah := by
  rw [(harm_id w).1, add_assoc]; exact (Sy.cF _).mul ((Sy_Fh w).add (Sy_ra (Sy_Fh w)))
theorem Sy_bhh : Sy w.bhh := fun k => by
  have cb : PowerSeries.coeff k w.bhh = dv (et * aeval (et ^ 2) (PowerSeries.coeff k w.hh) - ze * aeval (ze ^ 2) (PowerSeries.coeff k w.hh)) := by
    rw [St.bhh, coeff_mc, map_sub, coeff_K0, coeff_K0, St.hn, St.hz, coeff_mc, coeff_mc]
  rw [cb]
  have hs := (hK (PowerSeries.coeff k w.hh)).1
  refine ⟨fun a b => by rw [← cf_sw, hs], fun a b h => ?_⟩
  have g : ∀ a b, Even (a + b) → cf (et * aeval (et ^ 2) (PowerSeries.coeff k w.hh) - ze * aeval (ze ^ 2) (PowerSeries.coeff k w.hh) : Fld).1 a b = 0 := by
    intro a b hab
    show cf (etR * _ - zeR * _) a b = 0
    rw [cf_sub]
    have z1 : cf (etR * (aeval (et ^ 2) (PowerSeries.coeff k w.hh) : Fld).1) a b = 0 := by
      cases b with
      | zero => exact cf_et_zero _ _
      | succ b =>
        rw [cf_et_succ, cf_n, if_neg]; rintro ⟨rfl, h1⟩
        obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := hab; omega
    have z2 : cf (zeR * (aeval (ze ^ 2) (PowerSeries.coeff k w.hh) : Fld).1) a b = 0 := by
      cases a with
      | zero => exact cf_ze_zero _ _
      | succ a =>
        rw [cf_ze_succ, cf_z, if_neg]; rintro ⟨rfl, h1⟩
        obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := hab; omega
    rw [z1, z2, sub_zero]
  show cf (dvR _) a b = 0
  rw [dvR, cf_mkF, Finset.sum_eq_zero, mul_zero]
  intro i hi
  have hi' : i ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e2 : Even (a + 1 + i + (b - i)) := by
    rw [show a + 1 + i + (b - i) = a + b + 1 by omega]; exact h.add_one
  rw [g _ _ e2, g _ _ (by rw [add_comm]; exact e2), sub_zero]
theorem Sy_uu (h : Sy w.vs) : Sy w.uu := ((Sy.cF _).mul ((Sy.K0 Sym_rh).mul (Sy_Fh w))).add h
theorem Sy_bb (h : Sy w.bs) : Sy w.bb := (Sy.be1.add (Sy_bhh w)).add h
theorem Sy_kk (h : Sy w.ks) : Sy w.kk := (Sy.be1.add (Sy_kah w)).add h

end state

end RealRaw

end

end ExA

end KerrPerfectFluid
