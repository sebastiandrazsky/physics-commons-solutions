import KerrSource.Core.Equation.OneEquation
import KerrSource.Core.Estimate.Identities

/-! # The harmonic part of the fields and the function `h_*` of the conformal map -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace Harm

open RestrAux

/-! ### Sizes -/

section sizes

variable (p : Par fx) (u : Pth p.toRd)

theorem e0 : ‖p.co (0 : Mu Fld)‖ₑ = 0 := by rw [map_zero, ← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
theorem en_mul (a : ℕ) (x y : p.PT a) : ‖x * y‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_mul_le x y)
theorem K_neg (F : Mu Fld) : p.K (-F) = p.K F := by
  unfold Par.K; rw [mcL_neg, mcL_neg, map_neg, map_neg, map_neg, enorm_neg, enorm_neg, enorm_neg]
theorem sz3_sub (F G : Mu Fld) : p.sz3 u (F - G) ≤ p.sz3 u F + p.sz3 u G := by
  have hK : p.K (F - G) ≤ p.K F + p.K G := by
    rw [sub_eq_add_neg]; exact (p.K_add _ _).trans_eq (by rw [K_neg])
  unfold Par.sz3 Par.szF
  rw [mcL_sub, mcL_sub, p.h_sub, p.h_sub, p.h_sub]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (p.sN_sub 3 _ _) (p.sN_sub 3 _ _)) (p.iN_sub 3 _ _)) hK) (p.sN_sub 1 _ _)).trans_eq ?_
  ring
theorem sN_zero (a : ℕ) : p.sN a (0 : Par.Cf) = 0 := by
  have h := p.sN_smul a 0 0
  rwa [smul_zero, abs_zero, ENNReal.ofReal_zero, zero_mul] at h
theorem iN_zero (a : ℕ) : p.iN a (0 : Par.Cf) = 0 := le_antisymm ((p.iN_le_sN a 0).trans_eq (sN_zero p a)) zero_le

/-- A series of numbers along the path and in the core. -/
theorem cM_path (x : Mu ℝ) : p.sN 3 (p.h u (cM x)) ≤ ‖p.co (cM x)‖ₑ := by
  have hg := gnrm p 3 (by norm_num)
  have h1 : p.sN 3 (p.h u (cM x)) ≤ ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ENNReal.ofReal |PowerSeries.coeff k x| := by
    show gN (wo p 3) nrm (p.ph u 3 le_rfl (cM x)) ≤ _
    rw [ph_eq, evN_apply]
    refine (gN_sum hg.w0 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [cM, coeff_mc, AlgHom.commutes, mul_comm, ← Algebra.smul_def, gN_smul, Core.km_pw, mul_comm]
    exact mul_le_mul' (gN_k hg _ _ (pow_nonneg p.νnn k)) le_rfl
  refine h1.trans ?_
  rw [co_norm]
  refine Finset.sum_le_sum fun k _ => mul_le_mul' le_rfl ?_
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum ((0, 0) : ℕ × ℕ))
  have : cf (PowerSeries.coeff k (cM x)).1 0 0 = PowerSeries.coeff k x := by
    rw [cM, coeff_mc]
    exact (Ids.cf_alg _ 0 0).trans (ite_eq_left ⟨rfl, rfl⟩)
  simp only [this]; simp

end sizes

/-! ### The two halves of `F_h` -/

section halves

variable (w : St)

theorem V_hn : mc V w.hn = 0 := by
  ext k : 1
  rw [coeff_mc, St.hn, coeff_mc, Ids.V_eq, Ids.Dz_n, mul_zero, map_zero]
theorem Vb_hz : mc Vb w.hz = 0 := by
  ext k : 1
  rw [coeff_mc, St.hz, coeff_mc, Ids.Vb_eq, Ids.Dn_z, mul_zero, map_zero]
theorem Vb_hn : mc Vb w.hn = mc Vb w.Fh := by rw [St.Fh, mcL_add, Vb_hz, zero_add]
/-- Twice the constant term of `h`. -/
def h0 : Mu Fld := cM (mc (fun q : ℝ[X] => q.coeff 0) w.hh)
theorem hn_eq : w.hn = mc po w.Fh - h0 w := by rw [(harm_id w).2.2.2.2.2.2.2.2]; unfold h0 cM; ring
theorem co_h0 (p : Par fx) : ‖p.co (h0 w)‖ₑ ≤ ‖p.co w.Fh‖ₑ := by
  refine co_mono p _ _ fun k _ a b => ?_
  have e1 : cf (PowerSeries.coeff k (h0 w)).1 a b = if a = 0 ∧ b = 0 then (PowerSeries.coeff k w.hh).coeff 0 else 0 := by
    rw [h0, cM, coeff_mc, coeff_mc]; exact Ids.cf_alg _ a b
  have e2 : cf (PowerSeries.coeff k w.Fh).1 a b = cf (aeval (ze ^ 2) (PowerSeries.coeff k w.hh) : Fld).1 a b
      + cf (aeval (et ^ 2) (PowerSeries.coeff k w.hh) : Fld).1 a b := by
    rw [St.Fh, map_add, St.hz, St.hn, coeff_mc, coeff_mc]; exact cf_add _ _ a b
  rw [e1, e2, Ids.cf_z, Ids.cf_n]
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true, Even.zero, Nat.zero_div]
    rw [← two_mul, abs_mul]
    nlinarith [abs_nonneg ((PowerSeries.coeff k w.hh).coeff 0), abs_two (α := ℝ)]
  · rw [ite_eq_right h, abs_zero]; exact abs_nonneg _

end halves

theorem hn_bound (fx : Fx) : Unif fx fun C p u => ∀ w : St, p.sz3 u w.hn ≤ C * p.sz3 u w.Fh := by
  obtain ⟨C, δ, hδ, h⟩ := restr_neg fx
  refine ⟨C + 5, δ, hδ, fun p u hs w => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = p.sz3 u w.Fh := ⟨_, rfl⟩
  rw [← hS]
  have a1 : p.sN 3 (p.h u w.Fh) ≤ S := by
    rw [hS]; exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))
  have a2 : p.iN 3 (p.h u (mc Vb w.Fh)) + p.K w.Fh + p.sN 1 (p.h u (mc Vb w.Fh)) ≤ S := by
    rw [hS]; exact add_le_add (add_le_add le_add_self le_rfl) le_rfl
  have aK : p.K w.Fh ≤ S := by rw [hS]; exact le_add_self.trans le_self_add
  have c1 : ‖p.co w.Fh‖ₑ ≤ S := (p.co_le_K _).1.trans aK
  have c2 : p.sN 3 (p.h u w.hn) ≤ (C + 2) * S := by
    have e : w.hn = w.Fh - (w.Fh - mc po w.Fh) - h0 w := by rw [hn_eq]; ring
    rw [e, p.h_sub, p.h_sub]
    refine (p.sN_sub 3 _ _).trans ((add_le_add (p.sN_sub 3 _ _) ((cM_path p u _).trans ((co_h0 w p).trans c1))).trans ?_)
    calc _ ≤ S + C * 1 * S + S := by
          refine add_le_add (add_le_add a1 ((h p u hs _).trans (mul_le_mul' (mul_le_mul' le_rfl (Ro_inv_le p)) c1))) le_rfl
      _ = _ := by ring
  have c3 : p.K w.hn ≤ p.K w.Fh + S := by
    unfold Par.K
    rw [V_hn, Vb_hn, e0, add_zero]
    have : ‖p.co w.hn‖ₑ ≤ ‖p.co w.Fh‖ₑ + S := by
      rw [hn_eq, map_sub]
      exact (enorm_sub_le).trans (add_le_add (co_po p _) ((co_h0 w p).trans c1))
    calc _ ≤ ‖p.co w.Fh‖ₑ + S + ‖p.co (mc Vb w.Fh)‖ₑ := add_le_add this le_rfl
      _ = ‖p.co w.Fh‖ₑ + 0 + ‖p.co (mc Vb w.Fh)‖ₑ + S := by ring
      _ ≤ _ := by gcongr; exact zero_le
  unfold Par.sz3 Par.szF
  rw [V_hn, Vb_hn, p.h_zero, sN_zero, add_zero]
  calc _ ≤ (C + 2) * S + p.iN 3 (p.h u (mc Vb w.Fh)) + (p.K w.Fh + S) + p.sN 1 (p.h u (mc Vb w.Fh)) :=
        add_le_add (add_le_add (add_le_add c2 le_rfl) c3) le_rfl
    _ = (C + 2) * S + S + (p.iN 3 (p.h u (mc Vb w.Fh)) + p.K w.Fh + p.sN 1 (p.h u (mc Vb w.Fh))) := by ring
    _ ≤ (C + 2) * S + S + S := add_le_add le_rfl a2
    _ ≤ (C + 2) * S + S + S + S := le_self_add
    _ = _ := by push_cast; ring

/-! ### `b_h` -/

/-- `ζ` is small at the end of the path. -/
theorem ze_small (p : Par fx) (u : Pth p.toRd) {δ : ℝ≥0} (hs : p.Sm δ u) (h1 : (δ:ℝ) ≤ 1) (h2 : (δ:ℝ) ≤ fx.θ / 108) :
    ‖p.bd u 3 (by norm_num) (K0 ze)‖ₑ ≤ 1 / 2 := by
  refine (p.bd_le_sN u 3 (by norm_num) _).trans ?_
  show gN (wo p 3) nrm (p.ph u 3 le_rfl (K0 ze)) ≤ _
  rw [ph_ze]
  refine (Pz_le (gnrm p 3 (by norm_num)) (cst_toPA p 3 le_rfl) hs h1).trans ?_
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 := δ.coe_nonneg
  have hθ := fx.θpos
  have h3 : 9 / p.Z ≤ 1 / 12 := by
    have h4 : 9 / p.Z = 9 / fx.θ * p.Ro⁻¹ := by unfold Rd.Z; rw [div_mul_eq_div_div]; rfl
    rw [h4]
    calc _ ≤ 9 / fx.θ * (fx.θ / 108) := mul_le_mul_of_nonneg_left (hs.R.trans h2) (by positivity)
      _ = 1 / 12 := by field_simp; norm_num
  calc _ ≤ 1 / 12 * ((1 + 2 * 1) * (1 + 1)) :=
        mul_le_mul ((wo_neg1 p 3 le_rfl).trans h3) (mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)) (by positivity) (by norm_num)
    _ = _ := by norm_num
theorem rh_one (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5) : p.bd u a ha (K0 rhF) = 1 := by
  have h := bd_VS p u a ha (K0 rhF - 1) fun k _ => Ids.VS_rh 1 (mul_one _).symm k
  rwa [map_sub, map_one, sub_eq_zero] at h
theorem bh_sym (w : St) (N : ℕ) : SymN N w.bhh := fun k _ => by
  have cb : PowerSeries.coeff k w.bhh = dv (et * aeval (et ^ 2) (PowerSeries.coeff k w.hh) - ze * aeval (ze ^ 2) (PowerSeries.coeff k w.hh)) := by
    rw [St.bhh, coeff_mc, map_sub, Ids.coeff_K0, Ids.coeff_K0, St.hn, St.hz, coeff_mc, coeff_mc]
  have h := (Ids.hK (PowerSeries.coeff k w.hh)).1
  rw [cb]
  constructor
  · intro a b
    conv_lhs => rw [← h]
    exact Ids.cf_sw _ a b
  · intro a b hab
    have od : ∀ a b, Even (a + b) → cf (etR * (aeval (et ^ 2) (PowerSeries.coeff k w.hh) : Fld).1 - zeR * (aeval (ze ^ 2) (PowerSeries.coeff k w.hh) : Fld).1) a b = 0 := by
      intro a b hab
      rw [Ids.cf_sub]
      have t1 : cf (etR * (aeval (et ^ 2) (PowerSeries.coeff k w.hh) : Fld).1) a b = 0 := by
        rcases b with _ | b
        · exact Ids.cf_et_zero _ _
        · rw [Ids.cf_et_succ, Ids.cf_n, ite_eq_right]
          rintro ⟨rfl, h2⟩
          rw [zero_add] at hab
          exact (Nat.not_even_iff_odd.2 h2.add_one) hab
      have t2 : cf (zeR * (aeval (ze ^ 2) (PowerSeries.coeff k w.hh) : Fld).1) a b = 0 := by
        rcases a with _ | a
        · exact Ids.cf_ze_zero _ _
        · rw [Ids.cf_ze_succ, Ids.cf_z, ite_eq_right]
          rintro ⟨rfl, h2⟩
          rw [add_zero] at hab
          exact (Nat.not_even_iff_odd.2 h2.add_one) hab
      rw [t1, t2, sub_zero]
    show cf (dvR (etR * (aeval (et ^ 2) (PowerSeries.coeff k w.hh) : Fld).1 - zeR * (aeval (ze ^ 2) (PowerSeries.coeff k w.hh) : Fld).1)) a b = 0
    rw [RestrAux.cf_dv, RestrAux.sH, Finset.sum_eq_zero, mul_zero]
    intro i hi
    have hi' : i ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have e1 : a + 1 + i + (b - i) = a + b + 1 := by omega
    have e2 : b - i + (a + 1 + i) = a + b + 1 := by omega
    exact (congrArg₂ (· - ·) (od _ _ (by rw [e1]; exact hab.add_one)) (od _ _ (by rw [e2]; exact hab.add_one))).trans (sub_zero _)

end Harm

/-- `b_h` and `V_{b_h}` are of class II, `V̄_{b_h}` is integrable with the same weight; the two parts of `F_h`. -/
theorem harm_bound (fx : Fx) : Unif fx fun C p u => ∀ w : St,
    p.sz3 u w.bhh ≤ C * p.sz3 u w.Fh ∧ p.sz3 u w.hz ≤ C * p.sz3 u w.Fh ∧ p.sz3 u w.hn ≤ C * p.sz3 u w.Fh := by
  obtain ⟨C1, δ1, d1, h1⟩ := Harm.hn_bound fx
  obtain ⟨C2, δ2, d2, h2⟩ := one_eq fx
  have hθ := fx.θpos
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, δ = min (min δ1 δ2) (min 1 (Real.toNNReal (fx.θ / 108))) := ⟨_, rfl⟩
  have l1 : δ ≤ δ1 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have l2 : δ ≤ δ2 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have l3 : δ ≤ 1 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have l4 : δ ≤ Real.toNNReal (fx.θ / 108) := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have l4' : (δ:ℝ) ≤ fx.θ / 108 := by
    have := NNReal.coe_le_coe.2 l4
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  refine ⟨C2 * (2 * (2 * C1 + 1)) + (C1 + 1), δ, by rw [hδ]; have : 0 < Real.toNNReal (fx.θ / 108) := Real.toNNReal_pos.2 (by positivity); positivity,
    fun p u hs w => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = p.sz3 u w.Fh := ⟨_, rfl⟩
  have k1 : p.sz3 u w.hn ≤ C1 * S := by rw [hS]; exact h1 p u (hs.mono l1) w
  have k2 : p.sz3 u w.hz ≤ (C1 + 1 : ℝ≥0) * S := by
    have e : w.hz = w.Fh - w.hn := by unfold St.Fh; ring
    rw [e]
    refine (Harm.sz3_sub p u _ _).trans ((add_le_add hS.ge k1).trans_eq ?_)
    push_cast; ring
  rw [← hS]
  have big : ∀ {c : ℝ≥0} {x : ℝ≥0∞}, x ≤ c * S → c ≤ C2 * (2 * (2 * C1 + 1)) + (C1 + 1) → x ≤ (C2 * (2 * (2 * C1 + 1)) + (C1 + 1) : ℝ≥0) * S :=
    fun h h' => h.trans (mul_le_mul' (by exact_mod_cast h') le_rfl)
  refine ⟨?_, big k2 le_add_self, big k1 (le_self_add.trans le_add_self)⟩
  have hv : ∀ F, ‖p.bd u 3 (by norm_num) F‖ₑ ≤ p.sz3 u F := fun F =>
    (p.bd_le_sN u 3 (by norm_num) F).trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))
  -- the values on `S`
  have hb : ‖p.bd u 3 (by norm_num) w.bhh‖ₑ ≤ ((2 * (2 * C1 + 1) : ℝ≥0) : ℝ≥0∞) * S := by
    have e0 := congrArg (fun F => p.bd u 3 (by norm_num) (K0 ze * F)) (harm_id w).2.2.2.2.2.1
    have e1 : K0 ze * ((K0 ze - K0 et) * w.bhh) = K0 ze * K0 ze * w.bhh - K0 rhF * w.bhh := by rw [show (K0 rhF : Mu Fld) = K0 ze * K0 et from map_mul _ _ _]; ring
    have e2 : K0 ze * (K0 ze * w.hz - K0 et * w.hn) = K0 ze * K0 ze * w.hz - K0 rhF * w.hn := by rw [show (K0 rhF : Mu Fld) = K0 ze * K0 et from map_mul _ _ _]; ring
    simp only [e1, e2, map_sub, map_mul, Harm.rh_one, one_mul] at e0
    have hz := Harm.ze_small p u hs (by exact_mod_cast l3) l4'
    set z := p.bd u 3 (by norm_num) (K0 ze)
    set b := p.bd u 3 (by norm_num) w.bhh
    have e3 : b = p.bd u 3 (by norm_num) w.hn - z * z * p.bd u 3 (by norm_num) w.hz + z * z * b := by linear_combination -e0
    have hzz : ‖z * z‖ₑ ≤ 1 / 2 := by
      calc _ ≤ ‖z‖ₑ * ‖z‖ₑ := Harm.en_mul p 3 _ _
        _ ≤ 1 / 2 * 1 := mul_le_mul' hz (hz.trans (by rw [one_div]; exact ENNReal.inv_le_one.2 one_le_two))
        _ = _ := mul_one _
    have hzz1 : ‖z * z‖ₑ ≤ 1 := hzz.trans (by rw [one_div]; exact ENNReal.inv_le_one.2 one_le_two)
    have h5 : ‖b‖ₑ ≤ (C1 * S + (C1 + 1 : ℝ≥0) * S) + 1 / 2 * ‖b‖ₑ := by
      conv_lhs => rw [e3]
      refine (enorm_add_le _ _).trans (add_le_add ((enorm_sub_le).trans (add_le_add ((hv _).trans k1) ?_)) ((Harm.en_mul p 3 _ _).trans (mul_le_mul' hzz le_rfl)))
      exact (Harm.en_mul p 3 _ _).trans ((mul_le_mul' hzz1 ((hv _).trans k2)).trans_eq (one_mul _))
    refine (absorb enorm_lt_top le_rfl h5).trans (le_of_eq ?_)
    push_cast; ring
  refine big (c := C2 * (2 * (2 * C1 + 1))) ?_ le_self_add
  refine ((h2 p u (hs.mono l2) 4 (by norm_num) (by norm_num) w.bhh (Harm.bh_sym w _)).1).trans ?_
  rw [(harm_id w).2.2.1, p.h_zero, Harm.iN_zero, Harm.e0, zero_add, zero_add, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' le_rfl hb

namespace Harm

open RestrAux

section coeff

variable {W : Wgt ℤ CI}

theorem LA_co_sum {ι : Type*} (s : Finset ι) (f : ι → LA W) (j : ℤ) : (∑ i ∈ s, f i).co j = ∑ i ∈ s, (f i).co j := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, LA.co_add, ih]

/-! ### Parity -/

/-- Only modes `j ≡ e mod 2`. -/
def QQ (e : ℕ) (g : LA W) : Prop := ∀ j : ℤ, Odd (j + e) → g.co j = 0
def PP2 {N : ℕ} (e : ℕ) (f : Tr N (LA W)) : Prop := ∀ q, QQ e (f.co q)
theorem QQ.mul {e e' : ℕ} {f g : LA W} (hf : QQ e f) (hg : QQ e' g) : QQ (e + e') (f * g) := fun j hj => by
  rw [LA.co_mul]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rcases Int.even_or_odd (i + e) with h | h
  · rw [hg (j - i) (by
      have : j - i + (e':ℤ) = (j + ((e + e' : ℕ):ℤ)) - (i + e) := by push_cast; ring
      rw [this]; exact hj.sub_even h), mul_zero]
  · rw [hf i h, zero_mul]
theorem PP2.mul {N e e' : ℕ} {f g : Tr N (LA W)} (hf : PP2 e f) (hg : PP2 e' g) : PP2 (e + e') (f * g) := fun q j hj => by
  by_cases h : live N q
  · rw [Tr.co_mul _ _ _ h, LA_co_sum]
    exact Finset.sum_eq_zero fun x _ => (hf x.1).mul (hg x.2) j hj
  · rw [(f * g).van q h]; rfl
theorem PP2.add {N e : ℕ} {f g : Tr N (LA W)} (hf : PP2 e f) (hg : PP2 e g) : PP2 e (f + g) := fun q j hj => by
  rw [Tr.co_add, LA.co_add, hf q j hj, hg q j hj, add_zero]
theorem PP2.sub {N e : ℕ} {f g : Tr N (LA W)} (hf : PP2 e f) (hg : PP2 e g) : PP2 e (f - g) := fun q j hj => by
  rw [sub_eq_add_neg, Tr.co_add, LA.co_add, Tr.co_neg, LA.co_neg, hf q j hj, hg q j hj, neg_zero, add_zero]
theorem QQ_sgl {i : ℤ} {e : ℕ} (h : Even (i + e)) (c : CI) : QQ e (LA.sgl i c : LA W) := fun j hj => by
  unfold LA.sgl
  refine ite_eq_right ?_
  rintro rfl; exact (Int.not_even_iff_odd.2 hj) h
theorem PP2_sgl {N e : ℕ} (i : Ix) {c : LA W} (h : QQ e c) : PP2 e (Tr.sgl i c : Tr N (LA W)) := fun q j hj => by
  show (if q = i ∧ live N q then c else 0 : LA W).co j = 0
  split
  · exact h j hj
  · rfl
theorem PP2_one {N : ℕ} : PP2 0 (1 : Tr N (LA W)) := PP2_sgl _ (QQ_sgl (by norm_num) _)
theorem PP2.pow {N e : ℕ} {f : Tr N (LA W)} (hf : PP2 e f) (n : ℕ) : PP2 (n * e) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, zero_mul]; exact PP2_one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem PP2_ser {N : ℕ} {c : ℕ → LA W} (h : ∀ k, QQ 0 (c k)) : PP2 0 (Tr.ser N c) := fun q j hj => by
  show (if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N then c q.2.2 else 0 : LA W).co j = 0
  split
  · exact h _ j hj
  · rfl
theorem QQ_alg (r : ℝ) : QQ 0 (algebraMap ℝ (LA W) r) := fun j hj => by
  rw [Algebra.algebraMap_eq_smul_one, LA.co_smul, show (1 : LA W) = LA.sgl 0 1 from rfl, QQ_sgl (by norm_num) _ j hj, smul_zero]

end coeff

theorem toPA_co (p : Par fx) (a : ℕ) (ha : a ≤ 3) (f : p.LP) (j : ℤ) : (p.toPA a ha f).co j = Algebra.ofId ℝ CI (f.co j) :=
  (LA.map_laws (Algebra.ofId ℝ CI) 3 (p.toPA_le a ha)).choose_spec.1 f j
theorem QQ_toPA (p : Par fx) (a : ℕ) (ha : a ≤ 3) (r : ℝ) (f : p.LP) (h : ∀ j, Odd j → f.co j = 0) : QQ 0 (r • p.toPA a ha f) := fun j hj => by
  rw [LA.co_smul, toPA_co, h j (by simpa using hj), map_zero, smul_zero]
theorem coeff_zN {N : ℕ} {W : Wgt ℤ CI} {z n : Tr N (LA W)} (hz : PP2 1 z) (hn : PP2 1 n) (F : Fld)
    (hF : ∀ a b, Odd (a + b) → cf F.1 a b = 0) : PP2 0 (evF z n F) := fun q j hj => by
  have hs := Summable.of_norm ((evR_laws z n).2.2.2 F F.2)
  show (((∑' x : ℕ × ℕ, cf F.1 x.1 x.2 • (z ^ x.1 * n ^ x.2)) : Tr N (LA W)).co q).co j = 0
  rw [← coL_apply, (coL q j).map_tsum hs]
  refine (tsum_congr fun x => ?_).trans tsum_zero
  rw [map_smul, coL_apply]
  rcases Nat.even_or_odd (x.1 + x.2) with h | h
  · rw [((hz.pow x.1).mul (hn.pow x.2)) q j (by
      rw [mul_one, mul_one]
      have h1 : Even ((x.1 + x.2 : ℕ) : ℤ) := by exact_mod_cast h
      have h2 : Odd j := by simpa using hj
      exact h2.add_even h1), smul_zero]
  · rw [hF _ _ h, zero_smul]

/-- Even fields have only even modes along the path. -/
theorem h_odd (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (hF : ∀ k < p.N, ∀ a b, Odd (a + b) → cf (PowerSeries.coeff k F).1 a b = 0)
    (q : Ix) (j : ℤ) (hj : Odd j) : p.h u F q j = 0 := by
  have hm : PP2 1 (Tr.cst p.N (LA.sgl (-1) 1) : p.PA 3 le_rfl) := PP2_sgl _ (QQ_sgl (by decide) _)
  have hp : PP2 1 (Tr.cst p.N (LA.sgl 1 1) : p.PA 3 le_rfl) := PP2_sgl _ (QQ_sgl (by decide) _)
  have hz : PP2 1 (Tr.zP p.N p.ϖ (LA.sgl (-1) 1) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.gi k)) :=
    (hm.mul ((PP2_one.sub (PP2_sgl _ (QQ_alg _))).add ((PP2_sgl _ (QQ_alg _)).pow 2))).mul
      (PP2_one.add (PP2_ser fun k => QQ_toPA p 3 le_rfl _ _ fun j hj => (u.ev k j hj).2.2))
  have hx : QQ 0 (LA.sgl 0 Par.xf : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) := QQ_sgl (by norm_num) _
  have hx1 : QQ 0 (LA.sgl 0 Par.xf * (1 - LA.sgl 0 Par.xf) : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) :=
    hx.mul (g := 1 - LA.sgl 0 Par.xf) fun j hj => by
      rw [sub_eq_add_neg, LA.co_add, LA.co_neg, hx j hj, show (1 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) = LA.sgl 0 1 from rfl,
        QQ_sgl (by norm_num) _ j hj, neg_zero, add_zero]
  have hr : PP2 0 (Tr.rP p.N p.ϖ (LA.sgl 0 Par.xf) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.l k)) :=
    (PP2_sgl _ hx).add ((PP2_sgl _ hx1).mul ((PP2_ser fun k => QQ_toPA p 3 le_rfl _ _ fun j hj => (u.ev k j hj).1).add (PP2_sgl _ (QQ_alg _))))
  have hn : PP2 1 (Tr.nP p.N p.ϖ (LA.sgl 0 Par.xf) (LA.sgl 1 1) (fun k => p.ν ^ k • p.toPA 3 le_rfl (u.l k)) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)) :=
    ((hr.mul hp).mul (PP2_one.add (PP2_sgl _ (QQ_alg _)))).mul
      (PP2_one.add (PP2_ser fun k => QQ_toPA p 3 le_rfl _ _ fun j hj => (u.ev k j hj).2.1))
  show ((p.ph u 3 le_rfl F).co q).co j = 0
  rw [Par.ph, evN_apply, ← coL_apply, map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [coL_apply]
  have h1 : PP2 0 (Tr.km p.N p.ν : p.PA 3 le_rfl) := PP2_sgl _ (QQ_alg _)
  exact ((h1.pow k).mul (coeff_zN hz hn _ (hF k (Finset.mem_range.1 hk)))) q j (by simpa using hj)

/-! ### Values on `S` -/

theorem diag_sm (F : Fld) (n : ℕ) : Summable fun a : ℕ => cf F.1 (a + n) a := by
  have h1 : Summable fun q : ℕ × ℕ => cf F.1 q.1 q.2 := by
    have := F.2.2 1; simp only [one_pow, mul_one] at this; exact this.of_abs
  exact h1.comp_injective (i := fun a : ℕ => (a + n, a)) fun a b h => (Prod.mk.inj h).2
theorem rS_et (F : Fld) (d : ℤ) : rS (et * F).1 d = rS F.1 (d - 1) := by
  have pos : ∀ n : ℕ, rS (et * F).1 ((n + 1 : ℕ) : ℤ) = rS F.1 n := fun n => by
    rw [Core.rS_nat, Core.rS_nat]
    exact tsum_congr fun a => Ids.cf_et_succ F.1 a (a + n)
  have neg : ∀ n : ℕ, rS (et * F).1 (-(n : ℤ)) = rS F.1 (-((n + 1 : ℕ) : ℤ)) := fun n => by
    rw [Core.rS_neg, Core.rS_neg, (diag_sm (et * F) n).tsum_eq_zero_add]
    rw [show cf (et * F).1 (0 + n) 0 = 0 from Ids.cf_et_zero F.1 _, zero_add]
    exact tsum_congr fun a => (Ids.cf_et_succ F.1 (a + 1 + n) a).trans (by rw [show a + 1 + n = a + (n + 1) by ring])
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rcases n with _ | n
    · have h := neg 0
      simpa using h
    · rw [pos]; congr 1; push_cast; ring
  · rw [neg]; congr 1; push_cast; ring
theorem rS_dl (F : Fld) (d : ℤ) : rS (Vb F - V F).1 d = d * rS F.1 d := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [Core.rS_nat, Core.rS_nat, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [cf_subF, cf_V, cf_Vb]; push_cast; ring
  · rw [Core.rS_neg, Core.rS_neg, ← tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [cf_subF, cf_V, cf_Vb]; push_cast; ring
theorem cf_hs (F : Fld) (a b : ℕ) : cf (hsL F).1 a b = if a = 0 ∧ Even b then (rS F.1 b - rS F.1 (b - 2)) / (1 - b)
    else if b = 0 ∧ Even a then (rS F.1 (-a) - rS F.1 (-a - 2)) / (1 + a) else 0 :=
  cf_mkF (fun a b => if a = 0 ∧ Even b then (rS F.1 b - rS F.1 (b - 2)) / (1 - b)
    else if b = 0 ∧ Even a then (rS F.1 (-a) - rS F.1 (-a - 2)) / (1 + a) else 0) a b
/-- The equation of `h_*`. -/
theorem rS_hs (F : Fld) (h : ∀ d, Odd d → rS F.1 d = 0) (d : ℤ) : (1 - d) * rS (hsL F).1 d = rS F.1 d - rS F.1 (d - 2) := by
  have pos : ∀ n : ℕ, (1 - (n:ℝ)) * rS (hsL F).1 n = rS F.1 n - rS F.1 (n - 2) := fun n => by
    rw [Core.rS_nat, tsum_eq_single 0]
    · rw [cf_hs, zero_add]
      by_cases hn : Even n
      · rw [ite_eq_left ⟨rfl, hn⟩, mul_div_cancel₀]
        intro h1
        have h2 : (n:ℝ) = 1 := by linarith
        have h3 : n = 1 := by exact_mod_cast h2
        subst h3; exact absurd hn (by decide)
      · have h1 : Odd (n:ℤ) := by exact_mod_cast Nat.not_even_iff_odd.1 hn
        rw [ite_eq_right fun h => hn h.2, ite_eq_right fun h => hn (by rw [h.1]; exact Even.zero), mul_zero, h _ h1, h _ (h1.sub_even (by decide)), sub_zero]
    · intro a ha
      rw [cf_hs]
      rw [ite_eq_right fun h => ha h.1, ite_eq_right fun h => ha (by omega)]
  have neg : ∀ n : ℕ, (1 + ((n + 1 : ℕ):ℝ)) * rS (hsL F).1 (-((n + 1 : ℕ):ℤ)) = rS F.1 (-((n + 1 : ℕ):ℤ)) - rS F.1 (-((n + 1 : ℕ):ℤ) - 2) := fun n => by
    rw [Core.rS_neg (hsL F).1, tsum_eq_single 0]
    · rw [cf_hs, zero_add]
      by_cases hn : Even (n + 1)
      · rw [ite_eq_right fun h => absurd h.1 (by omega), ite_eq_left ⟨rfl, hn⟩, mul_div_cancel₀]
        positivity
      · have h1 : Odd (-((n + 1 : ℕ):ℤ)) := Odd.neg (by exact_mod_cast Nat.not_even_iff_odd.1 hn)
        rw [ite_eq_right fun h => absurd h.1 (by omega), ite_eq_right fun h => hn h.2, mul_zero, h _ h1, h _ (h1.sub_even (by decide)), sub_zero]
    · intro a ha
      rw [cf_hs]
      rw [ite_eq_right fun h => ha (by omega), ite_eq_right fun h => ha h.1]
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · exact_mod_cast pos n
  · rcases n with _ | n
    · simpa using pos 0
    · rw [← neg n]; push_cast; ring
theorem hs_VS {N : ℕ} (F : Mu Fld) (hF : SymS N F) (k : ℕ) (hk : k < N) :
    VS (PowerSeries.coeff k (mc hsL F - (mc Vb (mc hsL F) - mc V (mc hsL F)) - (1 - K0 (et ^ 2)) * F)) := fun d => by
  have e : PowerSeries.coeff k (mc hsL F - (mc Vb (mc hsL F) - mc V (mc hsL F)) - (1 - K0 (et ^ 2)) * F) =
      hsL (PowerSeries.coeff k F) - (Vb (hsL (PowerSeries.coeff k F)) - V (hsL (PowerSeries.coeff k F))) -
        (PowerSeries.coeff k F - et * (et * PowerSeries.coeff k F)) := by
    rw [sub_mul, one_mul, map_sub, map_sub, map_sub, map_sub, Ids.coeff_K0]
    simp only [coeff_mc]; ring
  rw [e, Ids.rS_sub, Ids.rS_sub, rS_dl, Ids.rS_sub, rS_et, rS_et]
  have h := rS_hs (PowerSeries.coeff k F) (hF k hk).2 d
  rw [show d - 1 - 1 = d - 2 by ring]
  linear_combination h
theorem hs_odd (F : Fld) (a b : ℕ) (h : Odd (a + b)) : cf (hsL F).1 a b = 0 := by
  rw [cf_hs]
  rw [ite_eq_right, ite_eq_right]
  · rintro ⟨rfl, h2⟩; exact (Nat.not_even_iff_odd.2 h) (by simpa using h2)
  · rintro ⟨rfl, h2⟩; exact (Nat.not_even_iff_odd.2 h) (by simpa using h2)

/-! ### At the end of the path -/

def pt1 : I01 := ⟨1, by norm_num⟩
/-- `|f(1)|`. -/
def e1 : Sn CI := ⟨fun f => |f pt1|, fun _ => abs_nonneg _, fun _ _ => abs_add_le _ _, fun _ _ => abs_mul _ _, fun a => a.norm_coe_le_norm pt1⟩
theorem gN_e1 (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) : gN (wo p a) e1 (p.ph u 3 le_rfl F) = ‖p.bd u a ha F‖ₑ :=
  (p.at_norm u a ha F pt1).symm
/-- The equation at the end of the path. -/
theorem hs_eq (p : Par fx) (u : Pth p.toRd) (hu : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)) (F : Mu Fld) (hF : SymS p.N F) (q : Ix) (j : ℤ) :
    (1 - (j:ℝ)) * p.h u (mc hsL F) q j pt1 = p.h u ((1 - K0 (et ^ 2)) * F) q j pt1
      - p.raw (p.og u 3 le_rfl * p.ph u 3 le_rfl (mc Vb (mc hsL F) - mc V (mc hsL F))) q j pt1 := by
  set f := mc hsL F
  set G := mc Vb f - mc V f with hG
  have h1 : p.h u f q j pt1 - p.h u G q j pt1 - p.h u ((1 - K0 (et ^ 2)) * F) q j pt1 = 0 := by
    have h := bd_VS p u 3 (by norm_num) (f - G - (1 - K0 (et ^ 2)) * F) (hs_VS F hF)
    have h2 := p.at_ph u 3 (by norm_num) (f - G - (1 - K0 (et ^ 2)) * F) pt1 q j
    rw [show p.at_ u 3 (by norm_num) (pt1 : ℝ) (f - G - (1 - K0 (et ^ 2)) * F) = 0 from h, p.h_sub, p.h_sub] at h2
    exact h2.symm
  have h2 := congrArg (fun c : CI => c pt1) (p.h_dsig u f hu q j)
  have h3 : -((1 + p.og u 3 le_rfl) * p.ph u 3 le_rfl (mc V f))
      + (1 + p.og u 3 le_rfl + p.fn 3 le_rfl (1 - Par.xf) * p.dlt u 3 le_rfl * p.di u 3 le_rfl) * p.ph u 3 le_rfl (mc Vb f) =
      p.ph u 3 le_rfl G + p.og u 3 le_rfl * p.ph u 3 le_rfl G + p.fn 3 le_rfl (1 - Par.xf) * (p.dlt u 3 le_rfl * p.di u 3 le_rfl * p.ph u 3 le_rfl (mc Vb f)) := by
    rw [hG, map_sub]; ring
  have h4 : p.raw (p.fn 3 le_rfl (1 - Par.xf) * (p.dlt u 3 le_rfl * p.di u 3 le_rfl * p.ph u 3 le_rfl (mc Vb f))) q j pt1 = 0 := by
    have h5 := congrArg (fun c : CI => c pt1) (cst_mul_co (1 - Par.xf) (p.dlt u 3 le_rfl * p.di u 3 le_rfl * p.ph u 3 le_rfl (mc Vb f)) q j)
    refine h5.trans ?_
    show (1 - (pt1:ℝ)) * _ = 0
    rw [show (pt1 : ℝ) = 1 from rfl, sub_self, zero_mul]
  rw [h3, p.raw_add, p.raw_add] at h2
  have h6 : (j:ℝ) * p.h u f q j pt1 = p.h u G q j pt1 + p.raw (p.og u 3 le_rfl * p.ph u 3 le_rfl G) q j pt1
      + p.raw (p.fn 3 le_rfl (1 - Par.xf) * (p.dlt u 3 le_rfl * p.di u 3 le_rfl * p.ph u 3 le_rfl (mc Vb f))) q j pt1 := h2
  rw [h4] at h6
  linear_combination h1 - h6
theorem hs_pt (p : Par fx) (u : Pth p.toRd) (hu : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)) (F : Mu Fld) (hF : SymS p.N F) (q : Ix) (j : ℤ) :
    |p.h u (mc hsL F) q j pt1| ≤ |p.h u ((1 - K0 (et ^ 2)) * F) q j pt1|
      + |p.raw (p.og u 3 le_rfl * p.ph u 3 le_rfl (mc Vb (mc hsL F) - mc V (mc hsL F))) q j pt1| := by
  by_cases hj : j = 1
  · rw [h_odd p u (mc hsL F) (fun k _ a b h => by rw [coeff_mc]; exact hs_odd _ a b h) q j (by rw [hj]; exact odd_one)]
    rw [ContinuousMap.zero_apply, abs_zero]; positivity
  · have h1 : (1:ℝ) ≤ |1 - (j:ℝ)| := by
      have : 1 ≤ |1 - j| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h2 := congrArg abs (hs_eq p u hu F hF q j)
    rw [abs_mul] at h2
    calc _ ≤ |1 - (j:ℝ)| * |p.h u (mc hsL F) q j pt1| := le_mul_of_one_le_left (abs_nonneg _) h1
      _ ≤ _ := h2.le.trans (abs_sub _ _)

end Harm

/-- `h_*` is bounded by `(1 - T) V_{b_*}`, and its defining equation. -/
theorem hs_bound (fx : Fx) : Unif fx fun C p u => ∀ (a : ℕ) (ha : a ≤ 3) (F : Mu Fld), SymS p.N F →
    ‖p.bd u a (ha.trans (by norm_num)) (mc hsL F)‖ₑ ≤ C * ‖p.bd u a (ha.trans (by norm_num)) ((1 - K0 (et ^ 2)) * F)‖ₑ := by
  refine ⟨3, 1 / 12, by norm_num, fun p u hs a ha F hF => ?_⟩
  have hd : (((1 / 12 : ℝ≥0)) : ℝ) ≤ 1 / 12 := by norm_num
  have hu := (RestrAux.di_le p u hs hd).1
  have ha5 : a ≤ 5 := ha.trans (by norm_num)
  have hw : ∀ j, 0 ≤ RestrAux.wo p a j := (RestrAux.gnrm p a ha5).w0
  obtain ⟨A, hA⟩ : ∃ A, A = ‖p.bd u a ha5 (mc hsL F)‖ₑ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ‖p.bd u a ha5 ((1 - K0 (et ^ 2)) * F)‖ₑ := ⟨_, rfl⟩
  have hAt : A < ⊤ := by rw [hA]; exact enorm_lt_top
  have g1 : ‖p.bd u a ha5 (mc Vb (mc hsL F) - mc V (mc hsL F))‖ₑ ≤ A + B := by
    have h := bd_VS p u a ha5 _ (Harm.hs_VS F hF)
    rw [map_sub, map_sub] at h
    have e : p.bd u a ha5 (mc Vb (mc hsL F) - mc V (mc hsL F)) = p.bd u a ha5 (mc hsL F) - p.bd u a ha5 ((1 - K0 (et ^ 2)) * F) := by
      linear_combination -h
    rw [e, hA, hB]; exact enorm_sub_le
  have g2 : RestrAux.gN (RestrAux.wo p a) Harm.e1 (p.og u 3 le_rfl) ≤ 1 / 2 := by
    refine (RestrAux.gN_mono (w' := RestrAux.wo p 3) (s' := RestrAux.nrm) hw (fun j => mul_le_mul_of_nonneg_left (Par.pw_mono ha j) (p.om_pos j).le) Harm.e1.le _).trans ?_
    refine (RestrAux.og_le p u).trans ?_
    have h1 : p.pN u ≤ 1 / 4 := hs.path.trans (by
      rw [show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by rw [ENNReal.coe_div (by norm_num)]; rfl]
      exact ENNReal.coe_le_coe.2 (by rw [← NNReal.coe_le_coe]; push_cast; norm_num))
    calc _ ≤ 1 / 4 * (1 + 1 : ℝ≥0∞) := mul_le_mul' h1 (add_le_add le_rfl (h1.trans (by rw [one_div]; exact ENNReal.inv_le_one.2 (by norm_num))))
      _ = 1 / 2 := by
        rw [one_add_one_eq_two, one_div, one_div, show (4:ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), mul_assoc,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  have g3 : A ≤ B + 1 / 2 * (A + B) := by
    have h1 : A ≤ B + RestrAux.gN (RestrAux.wo p a) Harm.e1 (p.og u 3 le_rfl * p.ph u 3 le_rfl (mc Vb (mc hsL F) - mc V (mc hsL F))) := by
      rw [hA, hB, ← Harm.gN_e1, ← Harm.gN_e1]
      unfold RestrAux.gN
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun q => ?_
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun j => ?_
      unfold RestrAux.nn
      rw [← ENNReal.ofReal_add (mul_nonneg (hw j) (Harm.e1.nonneg _)) (mul_nonneg (hw j) (Harm.e1.nonneg _)), ← mul_add]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Harm.hs_pt p u hu F hF q j) (hw j))
    refine h1.trans (add_le_add le_rfl ?_)
    refine (RestrAux.gN_mul (s1 := Harm.e1) (s2 := Harm.e1) hw (RestrAux.wo_sub p a) (fun a b => (abs_mul _ _).le) _ _).trans (mul_le_mul' g2 ?_)
    rw [Harm.gN_e1 p u a ha5]; exact g1
  have g4 : A ≤ (B + 1 / 2 * B) + 1 / 2 * A := g3.trans_eq (by ring)
  rw [← hA, ← hB]
  refine (absorb hAt le_rfl g4).trans (le_of_eq ?_)
  rw [mul_add, ← mul_assoc, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  push_cast; ring

end

end ExA

end KerrPerfectFluid
