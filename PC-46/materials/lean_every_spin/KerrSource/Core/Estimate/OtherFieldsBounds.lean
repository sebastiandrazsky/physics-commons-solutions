import KerrSource.Core.Estimate.OtherFieldsSetup

/-! # The estimates of the other unknowns -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace Chain2

/-! ## Homomorphisms and norms -/

section hom

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B]

omit [NormedAlgebra ℝ B] in
theorem mulE (a b : B) : ‖a * b‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ := by
  simp only [enorm_eq_nnnorm]; exact_mod_cast nnnorm_mul_le a b
theorem numE (m : ℕ) [m.AtLeastTwo] (a : B) : ‖(OfNat.ofNat m : B) * a‖ₑ = (OfNat.ofNat m : ℝ≥0∞) * ‖a‖ₑ := by
  have : (OfNat.ofNat m : B) * a = (OfNat.ofNat m : ℝ) • a := by rw [Algebra.smul_def, map_ofNat]
  rw [this, enorm_smul, ← ofReal_norm (OfNat.ofNat m : ℝ), Real.norm_ofNat, ENNReal.ofReal_ofNat]

variable (φ : Mu Fld →ₐ[ℝ] B)

theorem numH (m : ℕ) [m.AtLeastTwo] (F : Mu Fld) : ‖φ ((OfNat.ofNat m : Mu Fld) * F)‖ₑ = (OfNat.ofNat m : ℝ≥0∞) * ‖φ F‖ₑ := by
  rw [map_mul, map_ofNat, numE]
theorem cFH (c : ℝ) (F : Mu Fld) : ‖φ (cF c * F)‖ₑ = ‖c‖ₑ * ‖φ F‖ₑ := by rw [cF_mul, map_smul, enorm_smul]
theorem addH (F G : Mu Fld) : ‖φ (F + G)‖ₑ ≤ ‖φ F‖ₑ + ‖φ G‖ₑ := by rw [map_add]; exact enorm_add_le _ _
theorem subH (F G : Mu Fld) : ‖φ (F - G)‖ₑ ≤ ‖φ F‖ₑ + ‖φ G‖ₑ := by rw [map_sub]; exact enorm_sub_le
theorem mulH (F G : Mu Fld) : ‖φ (F * G)‖ₑ ≤ ‖φ F‖ₑ * ‖φ G‖ₑ := by rw [map_mul]; exact mulE _ _
/-- `(1 + T) F`, `(1 - T) F`. -/
theorem oneP (T F : Mu Fld) {C : ℝ≥0} (h : ‖φ T‖ₑ ≤ C) : ‖φ ((1 + T) * F)‖ₑ ≤ (1 + C) * ‖φ F‖ₑ := by
  rw [show (1 + T) * F = F + T * F by ring, add_mul, one_mul]
  exact (addH φ _ _).trans (add_le_add le_rfl ((mulH φ _ _).trans (mul_le_mul' h le_rfl)))
theorem oneM (T F : Mu Fld) {C : ℝ≥0} (h : ‖φ T‖ₑ ≤ C) : ‖φ ((1 - T) * F)‖ₑ ≤ (1 + C) * ‖φ F‖ₑ := by
  rw [show (1 - T) * F = F - T * F by ring, add_mul, one_mul]
  exact (subH φ _ _).trans (add_le_add le_rfl ((mulH φ _ _).trans (mul_le_mul' h le_rfl)))
theorem half {F G : Mu Fld} (h : 2 * F = G) : ‖φ F‖ₑ ≤ ‖φ G‖ₑ := by
  rw [← h, numH, two_mul]; exact le_self_add
theorem third {F G : Mu Fld} (h : 3 * F = G) : ‖φ F‖ₑ ≤ ‖φ G‖ₑ := by
  rw [← h, numH, show (3:ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add

end hom

section

variable (p : Par fx) (u : Pth p.toRd)

theorem iN_num (a : ℕ) (m : ℕ) [m.AtLeastTwo] (F : Mu Fld) : p.iN a (p.h u ((OfNat.ofNat m : Mu Fld) * F)) = (OfNat.ofNat m : ℝ≥0∞) * p.iN a (p.h u F) := by
  rw [← cF_num, cF_mul, p.h_smul, p.iN_smul, Nat.abs_ofNat, ENNReal.ofReal_ofNat]
theorem iN_cF (a : ℕ) (c : ℝ) (F : Mu Fld) : p.iN a (p.h u (cF c * F)) = ‖c‖ₑ * p.iN a (p.h u F) := by
  rw [cF_mul, p.h_smul, p.iN_smul, ← ofReal_norm, Real.norm_eq_abs]
theorem iN_half {a : ℕ} {F G : Mu Fld} (h : 2 * F = G) : p.iN a (p.h u F) ≤ p.iN a (p.h u G) := by
  rw [← h, iN_num, two_mul]; exact le_self_add
theorem iA (a : ℕ) (F G : Mu Fld) : p.iN a (p.h u (F + G)) ≤ p.iN a (p.h u F) + p.iN a (p.h u G) := by rw [p.h_add]; exact p.iN_add _ _ _
theorem iS (a : ℕ) (F G : Mu Fld) : p.iN a (p.h u (F - G)) ≤ p.iN a (p.h u F) + p.iN a (p.h u G) := by rw [p.h_sub]; exact p.iN_sub _ _ _
theorem iN_0 (a : ℕ) : p.iN a (p.h u 0) = 0 := by
  have h := p.iN_smul a 0 (p.h u 0)
  rwa [abs_zero, ENNReal.ofReal_zero, zero_mul, zero_smul, ← p.h_zero u] at h
theorem iN_ph (F : Mu Fld) : p.iN 3 (p.h u F) ≤ ‖p.ph u 3 le_rfl F‖ₑ := by rw [(p.raw_ph u 3 le_rfl F).2]; exact le_add_self

/-! ## Parts of the sizes -/

theorem z_s (F : Mu Fld) : p.sN 3 (p.h u F) ≤ p.sz3 u F := ((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add
theorem z_V (F : Mu Fld) : p.sN 3 (p.h u (mc V F)) ≤ p.sz3 u F := ((le_add_self.trans le_self_add).trans le_self_add).trans le_self_add
theorem z_K (F : Mu Fld) : p.K F ≤ p.sz3 u F := le_add_self.trans le_self_add
theorem z_b (F : Mu Fld) : ‖p.bd u 3 (by norm_num) F‖ₑ ≤ p.sz3 u F := (p.bd_le_sN u 3 _ F).trans (z_s p u F)
theorem z_bV (F : Mu Fld) : ‖p.bd u 3 (by norm_num) (mc V F)‖ₑ ≤ p.sz3 u F := (p.bd_le_sN u 3 _ _).trans (z_V p u F)
theorem mc_ra (F : Mu Fld) : mc ra F = mc V F + mc Vb F := by ext k : 1; rw [map_add, coeff_mc, coeff_mc, coeff_mc]; rfl
theorem z_ra (F : Mu Fld) : p.iN 3 (p.h u (mc ra F)) ≤ p.sz3 u F ∧ ‖p.co (mc ra F)‖ₑ ≤ p.sz3 u F := by
  rw [mc_ra]
  refine ⟨(iA p u _ _ _).trans ?_, (addH _ _ _).trans (le_trans ?_ (z_K p u F))⟩
  · unfold Par.sz3 Par.szF
    calc _ ≤ p.sN 3 (p.h u (mc V F)) + p.iN 3 (p.h u (mc Vb F)) := add_le_add (p.iN_le_sN _ _) le_rfl
      _ ≤ p.sN 3 (p.h u F) + p.sN 3 (p.h u (mc V F)) + p.iN 3 (p.h u (mc Vb F)) := add_le_add le_add_self le_rfl
      _ ≤ _ := le_self_add.trans le_self_add
  · unfold Par.K
    exact add_le_add le_add_self le_rfl
theorem k_i (F : Mu Fld) : p.iN 3 (p.h u F) ≤ p.szk u F ∧ ‖p.co F‖ₑ ≤ p.szk u F :=
  ⟨le_add_self, (p.co_le_K F).1.trans (le_add_self.trans le_self_add)⟩
theorem c_i (F : Mu Fld) : ‖p.ph u 3 le_rfl F‖ₑ ≤ 3 * p.szc u F ∧ ‖p.co F‖ₑ ≤ p.szc u F := by
  have h : p.sN 3 (p.h u F) ≤ p.szc u F := (le_self_add.trans le_self_add).trans le_self_add
  refine ⟨?_, (p.co_le_K F).1.trans le_add_self⟩
  rw [(p.raw_ph u 3 le_rfl F).2, show (3:ℝ≥0∞) = 2 + 1 by norm_num, add_mul, one_mul]
  exact add_le_add (mul_le_mul' le_rfl ((p.sN_mono (by norm_num) _).trans h)) ((p.iN_le_sN _ _).trans h)
theorem bd_eq (a : ℕ) (ha : a ≤ 5) {A B : Mu Fld} (h : ∀ k, VS (PowerSeries.coeff k (A - B))) : p.bd u a ha A = p.bd u a ha B :=
  sub_eq_zero.1 (by rw [← map_sub]; exact bd_VS p u a ha _ fun k _ => h k)

end

/-! ## The chain -/

section chain

variable {C : ℝ≥0} {p : Par fx} {u : Pth p.toRd} {w : St}

def K1 (C : ℝ≥0) : ℝ≥0 := C * (C + C)
def K2 (C : ℝ≥0) : ℝ≥0 := C * ((1 + C) * K1 C)
def K3 (C : ℝ≥0) : ℝ≥0 := C * (C + C + (C + (2 + C + C) * K1 C))
def KQ (q C : ℝ≥0) : ℝ≥0 := q * (C * (3 * C)) + C * (C * C)
def KL (q C : ℝ≥0) : ℝ≥0 := C + 12 * KQ q C + 6 * K3 C + K1 C
def K5 (q C : ℝ≥0) : ℝ≥0 := C * (KL q C + KL q C + (C + C + (1 + C) * K2 C))
def K6 (q C : ℝ≥0) : ℝ≥0 := C * (2 * C + C + 4 * K5 q C + 8 * K5 q C + (1 + 3 * C) * K2 C + 2 * ((1 + C) * K1 C))
def K7 (q C : ℝ≥0) : ℝ≥0 := C + K6 q C + (1 + C) * K2 C

theorem sym_bs (a : p.Ap u w) : SymN p.N w.bs := fun k hk => (a.sol.sym k hk).2.2.1
theorem b_bs (h : Fac C p u w) (a : p.Ap u w) : p.sz3 u w.bs ≤ K1 C * ENNReal.ofReal p.ν := by
  have b0 : ‖p.bd u 3 (by norm_num) w.bs‖ₑ = 0 := by
    rw [show p.bd u 3 (by norm_num) w.bs = 0 from bd_VS _ _ _ _ _ a.sol.bsS]; rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  refine (h.one 4 (by norm_num) (by norm_num) _ (sym_bs a)).1.trans ?_
  rw [i2 fx.t w, b0, add_zero]
  calc _ ≤ C * (C * ENNReal.ofReal p.ν + C * ENNReal.ofReal p.ν) := by
        gcongr
        · exact h.i3 2 (by simp)
        · exact h.co 2
    _ = _ := by unfold K1; push_cast; ring
theorem b_bS (h : Fac C p u w) (a : p.Ap u w) : ‖p.bd u 3 (by norm_num) w.bS‖ₑ ≤ K1 C * ENNReal.ofReal p.ν := (z_bV p u _).trans (b_bs h a)
theorem b_hs (h : Fac C p u w) (a : p.Ap u w) : ‖p.bd u 3 (by norm_num) w.hs‖ₑ ≤ K2 C * ENNReal.ofReal p.ν := by
  refine (h.hsb w.bS (symS_V (sym_bs a) a.sol.bsS)).trans ?_
  calc _ ≤ C * ((1 + C) * (K1 C * ENNReal.ofReal p.ν)) := by
        gcongr; exact (oneM _ _ _ h.T).trans (mul_le_mul' le_rfl (b_bS h a))
    _ = _ := by unfold K2; push_cast; ring
theorem b_ks (h : Fac C p u w) (a : p.Ap u w) : p.szk u w.ks ≤ K3 C * ENNReal.ofReal p.ν := by
  have e := i4 fx.t w
  have b : ‖p.bd u 1 (by norm_num) w.ks‖ₑ ≤ (C + (2 + C + C) * K1 C) * ENNReal.ofReal p.ν := by
    refine (half _ rfl).trans ?_
    have e1 : p.bd u 1 (by norm_num) (2 * w.ks) = p.bd u 1 (by norm_num) (w.ba.lead 5) +
        p.bd u 1 (by norm_num) (2 * w.bS - K0 (et ^ 2) * w.bS - K0 (ze ^ 2) * w.bS) := by
      rw [bd_eq p u 1 (by norm_num) (s4 w), ← map_add]; congr 1; ring
    have s1 : ‖p.bd u 1 (by norm_num) w.bS‖ₑ ≤ K1 C * ENNReal.ofReal p.ν := (p.bd_mono u (by norm_num) (by norm_num) _).trans (b_bS h a)
    have t1 := (p.bd_mono u (a := 1) (b := 3) (by norm_num) (by norm_num) _).trans h.T
    have t2 := (p.bd_mono u (a := 1) (b := 3) (by norm_num) (by norm_num) _).trans h.Ti
    rw [e1]
    calc _ ≤ C * ENNReal.ofReal p.ν + (2 * (K1 C * ENNReal.ofReal p.ν) + C * (K1 C * ENNReal.ofReal p.ν) + C * (K1 C * ENNReal.ofReal p.ν)) := by
          refine (enorm_add_le _ _).trans (add_le_add (h.b1 5) ((subH _ _ _).trans (add_le_add ((subH _ _ _).trans (add_le_add ?_ ?_)) ?_)))
          · rw [numH]; gcongr
          · exact (mulH _ _ _).trans (mul_le_mul' t1 s1)
          · exact (mulH _ _ _).trans (mul_le_mul' t2 s1)
      _ = _ := by ring
  refine (h.one 2 (by norm_num) (by norm_num) _ fun k hk => (a.sol.sym k hk).2.2.2.1).2.trans ?_
  calc _ ≤ C * (C * ENNReal.ofReal p.ν + C * ENNReal.ofReal p.ν + (C + (2 + C + C) * K1 C) * ENNReal.ofReal p.ν) := by
        gcongr
        · exact (iN_half p u e).trans (h.i1 3)
        · exact (half _ e).trans (h.co 3)
    _ = _ := by unfold K3; push_cast; ring

/-- `λ² A`. -/
def q0 (fx : Fx) : ℝ≥0 := ‖Analytic.lam fx.t ^ 2 * Analytic.Amp fx.t‖₊
theorem l_be (h : Fac C p u w) : p.lN 0 w.be ≤ C * ENNReal.ofReal p.ν := ((le_add_self.trans le_self_add).trans le_self_add).trans h.laws
theorem l_ch (h : Fac C p u w) : p.szc u (w.dch fx) ≤ C * ENNReal.ofReal p.ν := (le_add_self.trans le_self_add).trans h.laws
theorem b_dQ (h : Fac C p u w) : p.iN 3 (p.h u (dQ fx w)) ≤ KQ (q0 fx) C * ENNReal.ofReal p.ν ∧ ‖p.co (dQ fx w)‖ₑ ≤ KQ (q0 fx) C * ENNReal.ofReal p.ν := by
  have l : p.lN 2 (mc qop w.be) ≤ C * (C * ENNReal.ofReal p.ν) := h.lq.trans (mul_le_mul' le_rfl (l_be h))
  have e : (KQ (q0 fx) C : ℝ≥0∞) * ENNReal.ofReal p.ν = q0 fx * (C * (3 * (C * ENNReal.ofReal p.ν))) + C * (C * (C * ENNReal.ofReal p.ν)) := by
    unfold KQ; push_cast; ring
  rw [e]
  constructor
  · refine (iA p u _ _ _).trans (add_le_add ?_ ((h.lw _).1.trans (mul_le_mul' le_rfl l)))
    rw [iN_cF]
    refine mul_le_mul' le_rfl ((iN_ph p u _).trans ((mulH _ _ _).trans (mul_le_mul' h.y3 ((c_i p u _).1.trans (mul_le_mul' le_rfl (l_ch h))))))
  · refine (addH _ _ _).trans (add_le_add ?_ ((h.lw _).2.trans (mul_le_mul' le_rfl l)))
    rw [cFH]
    refine mul_le_mul' le_rfl ((mulH _ _ _).trans (mul_le_mul' h.yc (((c_i p u _).2.trans (l_ch h)).trans ?_)))
    rw [show (3:ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add
theorem sym_dvs (a : p.Ap u w) : SymN p.N (w.dvs fx) := symN_sub (fun k hk => (a.sol.sym k hk).2.2.2.2.1) (symN_K0 fx.b.sym.2.2)
theorem b_dvs (h : Fac C p u w) (a : p.Ap u w) : p.sz3 u (w.dvs fx) ≤ K5 (q0 fx) C * ENNReal.ofReal p.ν := by
  have e := i5 (fx := fx) w
  have eL : (KL (q0 fx) C : ℝ≥0∞) * ENNReal.ofReal p.ν = C * ENNReal.ofReal p.ν + 12 * (KQ (q0 fx) C * ENNReal.ofReal p.ν) +
      6 * (K3 C * ENNReal.ofReal p.ν) + K1 C * ENNReal.ofReal p.ν := by unfold KL; push_cast; ring
  have x1 : p.iN 3 (p.h u (mc (La 3) (w.dvs fx))) ≤ KL (q0 fx) C * ENNReal.ofReal p.ν := by
    rw [e, eL]
    refine (iS p u _ _ _).trans (add_le_add ((iA p u _ _ _).trans (add_le_add ((iA p u _ _ _).trans (add_le_add (h.i3 4 (by simp)) ?_)) ?_)) ?_)
    · rw [iN_num]; exact mul_le_mul' le_rfl (b_dQ h).1
    · rw [iN_num]; exact mul_le_mul' le_rfl ((k_i p u _).1.trans (b_ks h a))
    · exact (z_ra p u _).1.trans (b_bs h a)
  have x2 : ‖p.co (mc (La 3) (w.dvs fx))‖ₑ ≤ KL (q0 fx) C * ENNReal.ofReal p.ν := by
    rw [e, eL]
    refine (subH _ _ _).trans (add_le_add ((addH _ _ _).trans (add_le_add ((addH _ _ _).trans (add_le_add (h.co 4) ?_)) ?_)) ?_)
    · rw [numH]; exact mul_le_mul' le_rfl (b_dQ h).2
    · rw [numH]; exact mul_le_mul' le_rfl ((k_i p u _).2.trans (b_ks h a))
    · exact (z_ra p u _).2.trans (b_bs h a)
  have x3 : ‖p.bd u 3 (by norm_num) (w.dvs fx)‖ₑ ≤ (C + C + (1 + C) * K2 C) * ENNReal.ofReal p.ν := by
    refine (half _ rfl).trans ?_
    have e1 : p.bd u 3 (by norm_num) (2 * w.dvs fx) = p.bd u 3 (by norm_num) (w.ba.lead 3 + w.ba.lead 0) +
        p.bd u 3 (by norm_num) ((1 + K0 (ze ^ 2)) * w.hs) := by
      rw [bd_eq p u 3 (by norm_num) (s5 (fx := fx) w), ← map_add, sub_add_cancel]
    rw [e1]
    calc _ ≤ C * ENNReal.ofReal p.ν + C * ENNReal.ofReal p.ν + (1 + C) * (K2 C * ENNReal.ofReal p.ν) :=
          (enorm_add_le _ _).trans (add_le_add ((addH _ _ _).trans (add_le_add (h.b3 3 (by norm_num)) (h.b3 0 (by norm_num))))
            ((oneP _ _ _ h.Ti).trans (mul_le_mul' le_rfl (b_hs h a))))
      _ = _ := by ring
  refine (h.one 3 (by norm_num) (by norm_num) _ (sym_dvs a)).1.trans ?_
  calc _ ≤ C * (KL (q0 fx) C * ENNReal.ofReal p.ν + KL (q0 fx) C * ENNReal.ofReal p.ν + (C + C + (1 + C) * K2 C) * ENNReal.ofReal p.ν) := by gcongr
    _ = _ := by unfold K5; push_cast; ring
theorem b_dFh (h : Fac C p u w) (a : p.Ap u w) : p.sz3 u (w.dFh fx) ≤ K6 (q0 fx) C * ENNReal.ofReal p.ν := by
  have e : mc (La 2) (w.dFh fx) = 0 := by rw [St.dFh, mcL_sub, (harm_id w).2.1, (harm_id fx.b.st).2.1, sub_zero]
  refine (h.one 2 (by norm_num) (by norm_num) _ (sym_dFh w _)).1.trans ?_
  have c0 : ‖p.co (0 : Mu Fld)‖ₑ = 0 := by rw [map_zero]; rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  rw [e, iN_0, c0, add_zero, zero_add]
  have e1 : p.bd u 3 (by norm_num) (3 * w.dFh fx) = p.bd u 3 (by norm_num) (2 * w.ba.lead 4 + w.ba.lead 0 - 4 * mc V (w.dvs fx) - 8 * w.dvs fx
      + (1 + 3 * K0 (ze ^ 2)) * w.hs + 2 * ((1 - K0 (et ^ 2)) * w.bS)) := by
    refine bd_eq p u 3 (by norm_num) fun k => ?_
    have h1 := VS_sub VS_zero (s6 (fx := fx) w k)
    rw [zero_sub, ← map_neg] at h1
    convert h1 using 2; ring
  have t3 : ‖p.bd u 3 (by norm_num) (3 * K0 (ze ^ 2))‖ₑ ≤ ((3 * C : ℝ≥0) : ℝ≥0∞) := by
    rw [numH]; push_cast; exact mul_le_mul' le_rfl h.Ti
  have v := b_dvs h a
  calc _ ≤ C * (2 * (C * ENNReal.ofReal p.ν) + C * ENNReal.ofReal p.ν + 4 * (K5 (q0 fx) C * ENNReal.ofReal p.ν) + 8 * (K5 (q0 fx) C * ENNReal.ofReal p.ν)
        + (1 + (3 * C : ℝ≥0)) * (K2 C * ENNReal.ofReal p.ν) + 2 * ((1 + C) * (K1 C * ENNReal.ofReal p.ν))) := by
        refine mul_le_mul' le_rfl ((third _ rfl).trans ?_)
        rw [e1]
        refine (addH _ _ _).trans (add_le_add ((addH _ _ _).trans (add_le_add ((subH _ _ _).trans (add_le_add ((subH _ _ _).trans
          (add_le_add ((addH _ _ _).trans (add_le_add ?_ (h.b3 0 (by norm_num)))) ?_)) ?_)) ((oneP _ _ _ t3).trans (mul_le_mul' le_rfl (b_hs h a))))) ?_)
        · rw [numH]; exact mul_le_mul' le_rfl (h.b3 4 (by norm_num))
        · rw [numH]; exact mul_le_mul' le_rfl ((z_bV p u _).trans v)
        · rw [numH]; exact mul_le_mul' le_rfl ((z_b p u _).trans v)
        · rw [numH]; exact mul_le_mul' le_rfl ((oneM _ _ _ h.T).trans (mul_le_mul' le_rfl (b_bS h a)))
    _ = _ := by unfold K6; push_cast; ring
theorem b_drr (h : Fac C p u w) (a : p.Ap u w) : ‖p.bd u 3 (by norm_num) (w.drr fx)‖ₑ ≤ K7 (q0 fx) C * ENNReal.ofReal p.ν := by
  refine (half _ (s7 w)).trans ?_
  calc _ ≤ C * ENNReal.ofReal p.ν + K6 (q0 fx) C * ENNReal.ofReal p.ν + (1 + C) * (K2 C * ENNReal.ofReal p.ν) :=
        (addH _ _ _).trans (add_le_add ((addH _ _ _).trans (add_le_add (h.b3 0 (by norm_num)) ((z_b p u _).trans (b_dFh h a))))
          ((oneP _ _ _ h.Ti).trans (mul_le_mul' le_rfl (b_hs h a))))
    _ = _ := by unfold K7; push_cast; ring

/-! ## `ϑ` and `X` -/

def Sth (p : Par fx) (x : Mu ℝ) : ℝ≥0∞ := ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ‖PowerSeries.coeff k x‖ₑ
theorem cM_le {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] (φ : Fld →ₐ[ℝ] Tr p.N E) (h1 : ‖(1:E)‖ ≤ 3) (x : Mu ℝ) :
    ‖evN φ p.N (Tr.km p.N p.ν) (Tr.km_pow _ _) (cM x)‖ₑ ≤ 3 * Sth p x := by
  rw [evN_apply, Sth, Finset.mul_sum]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hk : ‖(Tr.km p.N p.ν : Tr p.N E) ^ k‖ₑ ≤ 3 * ENNReal.ofReal (p.ν ^ k) := by
    rw [Core.km_pw, ← ofReal_norm, show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ((RestrAux.norm_sgl_le _ _).trans ?_)
    rw [norm_algebraMap, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg p.νnn k), mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg p.νnn k)
  rw [cM, coeff_mc, AlgHom.commutes, mul_comm, ← Algebra.smul_def, enorm_smul]
  calc _ ≤ ‖PowerSeries.coeff k x‖ₑ * (3 * ENNReal.ofReal (p.ν ^ k)) := mul_le_mul' le_rfl hk
    _ = _ := by ring
theorem one_PT (a : ℕ) : ‖(1 : LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a))‖ ≤ 3 := by
  rw [show (1 : LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a)) = LA.sgl 0 1 from rfl, LA.norm_sgl]
  change om p.Ro p.ri 0 * pw a 0 * |1| ≤ 3
  rw [(om_laws p.ri_pos p.ri_le).2.2, (pw_laws a).2.2.2]; norm_num
theorem one_CO : ‖(1 : LA (Wco 6 p.Z (by norm_num) (by have := p.Zge; nlinarith) (by have := p.Zge; linarith)))‖ ≤ 3 := by
  rw [show (1 : LA (Wco 6 p.Z (by norm_num) (by have := p.Zge; nlinarith) (by have := p.Zge; linarith))) = LA.sgl 0 1 from rfl, LA.norm_sgl]
  change (6:ℝ) ^ (min (0:ℤ × ℤ).1 (0:ℤ × ℤ).2) * p.Z ^ |(0:ℤ × ℤ).1 - (0:ℤ × ℤ).2| * |1| ≤ 3
  simp
theorem e1_bC (F : Mu Fld) : ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ‖e1 (PowerSeries.coeff k F)‖ₑ ≤ p.bC F := by
  refine Finset.sum_le_sum fun k _ => mul_le_mul' le_rfl ((e1_le _).trans (ENNReal.tsum_le_tsum fun d => ENNReal.ofReal_le_ofReal ?_))
  have h1 : 1 ≤ p.Z ^ d.natAbs := one_le_pow₀ (by linarith [p.Zge])
  have h2 : 1 ≤ 1 + |(d:ℝ)| := by linarith [abs_nonneg (d:ℝ)]
  have h3 := abs_nonneg (rS (PowerSeries.coeff k F).1 d)
  calc _ = 1 * |rS (PowerSeries.coeff k F).1 d| * 1 := by ring
    _ ≤ _ := by gcongr
def KS (q C : ℝ≥0) : ℝ≥0 := C * (C + K6 q C + K5 q C)
theorem b_th (h : Fac C p u w) (a : p.Ap u w) : Sth p (w.th - K0 fx.b.th) ≤ KS (q0 fx) C * ENNReal.ofReal p.ν := by
  have r1 := (h.rcv _ (symS_of_sym (sym_lead6 (w := w) (fun k hk => (a.sol.sym k hk).2.2.2.2.1) (fun k hk => (a.sol.sym k hk).2.2.2.2.2.1)))).trans
    (mul_le_mul' le_rfl ((p.bd_mono u (a := 0) (b := 1) (by norm_num) (by norm_num) _).trans (h.b1 6)))
  have r2 := (h.rcv _ (symS_of_sym (sym_dFh (fx := fx) w p.N))).trans
    (mul_le_mul' le_rfl ((p.bd_mono u (a := 0) (b := 3) (by norm_num) (by norm_num) _).trans ((z_b p u _).trans (b_dFh h a))))
  have r3 := (h.rcv _ (symS_of_sym (sym_dvs a))).trans
    (mul_le_mul' le_rfl ((p.bd_mono u (a := 0) (b := 3) (by norm_num) (by norm_num) _).trans ((z_b p u _).trans (b_dvs h a))))
  calc _ ≤ ∑ k ∈ Finset.range p.N, (ENNReal.ofReal (p.ν ^ k) * ‖e1 (PowerSeries.coeff k (w.ba.lead 6))‖ₑ +
        ENNReal.ofReal (p.ν ^ k) * ‖e1 (PowerSeries.coeff k (w.dFh fx))‖ₑ + ENNReal.ofReal (p.ν ^ k) * ‖e1 (PowerSeries.coeff k (w.dvs fx))‖ₑ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← mul_add, ← mul_add, th_val]
        refine mul_le_mul' le_rfl ((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl))
        all_goals
          rw [← ofReal_norm, ← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
    _ ≤ p.bC (w.ba.lead 6) + p.bC (w.dFh fx) + p.bC (w.dvs fx) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact add_le_add (add_le_add (e1_bC _) (e1_bC _)) (e1_bC _)
    _ ≤ _ := add_le_add (add_le_add r1 r2) r3
    _ = _ := by unfold KS; push_cast; ring
/-- `y (X² - X₀²) = W`, `y = ¼(2 - T - t)`, `T t = 1`, `‖t‖ ≤ ¼`. -/
theorem X_alg {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] (t T y d W : B) (X0 : ℝ) (h0 : 0 < X0) (ht : ‖t‖ ≤ 1 / 4) (h1 : T * t = 1)
    (hy : 4 * y = 2 - T - t) (hW : y * ((d + algebraMap ℝ B X0) ^ 2 - algebraMap ℝ B X0 ^ 2) = W) (hd : ‖d‖ ≤ X0) : ‖d‖ ≤ 3 / X0 * ‖W‖ := by
  obtain ⟨G, hG⟩ : ∃ G, G = (d + algebraMap ℝ B X0) ^ 2 - algebraMap ℝ B X0 ^ 2 := ⟨_, rfl⟩
  rw [← hG] at hW
  have e1 : G = (2:ℝ) • (t * G) - t * (t * G) - (4:ℝ) • (t * W) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_ofNat, map_ofNat, ← hW]
    linear_combination (t * G) * hy - G * h1
  have e2 : (2 * X0) • d = G - d * d := by
    rw [Algebra.smul_def, map_mul, map_ofNat, hG]; ring
  have n1 : ‖t * G‖ ≤ 1 / 4 * ‖G‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have n2 : ‖t * (t * G)‖ ≤ 1 / 4 * (1 / 4 * ‖G‖) := (norm_mul_le _ _).trans (mul_le_mul ht n1 (norm_nonneg _) (by norm_num))
  have n3 : ‖t * W‖ ≤ 1 / 4 * ‖W‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have n4 : ‖G‖ ≤ 2 * ‖t * G‖ + ‖t * (t * G)‖ + 4 * ‖t * W‖ := by
    have h2 := norm_sub_le ((2:ℝ) • (t * G) - t * (t * G)) ((4:ℝ) • (t * W))
    have h3 := norm_sub_le ((2:ℝ) • (t * G)) (t * (t * G))
    rw [← e1, norm_smul, Real.norm_ofNat] at h2
    rw [norm_smul, Real.norm_ofNat] at h3
    linarith
  have n5 : ‖G‖ ≤ 3 * ‖W‖ := by linarith [norm_nonneg W]
  have n6 : 2 * X0 * ‖d‖ ≤ ‖G‖ + ‖d‖ * ‖d‖ := by
    have h2 := (norm_sub_le G (d * d)).trans (add_le_add le_rfl (norm_mul_le d d))
    rwa [← e2, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
  have n7 : ‖d‖ * ‖d‖ ≤ X0 * ‖d‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]; linarith
def KW (q C : ℝ≥0) : ℝ≥0 := 2 * (3 * KS q C + (K6 q C + K5 q C)) + C
theorem b_X (h : Fac C p u w) (a : p.Ap u w) : ‖p.bd u 1 (by norm_num) (w.dX fx)‖ₑ + ‖p.co (w.dth fx)‖ₑ ≤
    ((3 / fx.b.X0).toNNReal * KW (q0 fx) C + 3 * KS (q0 fx) C : ℝ≥0) * ENNReal.ofReal p.ν := by
  have hX0 := fx.b.X0_pos
  have t1 : ‖p.co (w.dth fx)‖ₑ ≤ 3 * (KS (q0 fx) C * ENNReal.ofReal p.ν) := by
    rw [dth_eq]; exact (cM_le _ one_CO _).trans (mul_le_mul' le_rfl (b_th h a))
  have t2 : ‖p.bd u 1 (by norm_num) (w.dth fx)‖ₑ ≤ 3 * (KS (q0 fx) C * ENNReal.ofReal p.ν) := by
    rw [dth_eq]; exact (cM_le _ (one_PT 1) _).trans (mul_le_mul' le_rfl (b_th h a))
  have eW : p.bd u 1 (by norm_num) (K0 yT * (w.Xs ^ 2 - cF fx.b.X0 ^ 2)) =
      p.bd u 1 (by norm_num) (cF (5 / 4) * (w.dth fx - (cF (1 / 2) * w.dFh fx + w.dvs fx)) - w.ba.lead 6) := by
    refine bd_eq p u 1 (by norm_num) fun k => ?_
    convert s8 (fx := fx) w k using 2; ring
  have hW : ‖p.bd u 1 (by norm_num) (K0 yT * (w.Xs ^ 2 - cF fx.b.X0 ^ 2))‖ₑ ≤ KW (q0 fx) C * ENNReal.ofReal p.ν := by
    have c1 : ‖(5 / 4 : ℝ)‖ₑ ≤ 2 := by
      rw [← ofReal_norm, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num)
    have c2 : ‖(1 / 2 : ℝ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp]; exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num)
    have m := fun F => p.bd_mono u (a := 1) (b := 3) (by norm_num) (by norm_num) F
    rw [eW]
    calc _ ≤ 2 * (3 * (KS (q0 fx) C * ENNReal.ofReal p.ν) + (1 * (K6 (q0 fx) C * ENNReal.ofReal p.ν) + K5 (q0 fx) C * ENNReal.ofReal p.ν)) + C * ENNReal.ofReal p.ν := by
          refine (subH _ _ _).trans (add_le_add ?_ (h.b1 6))
          rw [cFH]
          refine mul_le_mul' c1 ((subH _ _ _).trans (add_le_add t2 ((addH _ _ _).trans (add_le_add ?_ ((m _).trans ((z_b p u _).trans (b_dvs h a)))))))
          rw [cFH]; exact mul_le_mul' c2 ((m _).trans ((z_b p u _).trans (b_dFh h a)))
      _ = _ := by unfold KW; push_cast; ring
  have eT : p.bd u 1 (by norm_num) (K0 (et ^ 2)) * p.bd u 1 (by norm_num) (K0 (ze ^ 2)) = 1 := by
    rw [← map_mul, ← map_one (p.bd u 1 (by norm_num))]
    refine bd_eq p u 1 (by norm_num) fun k => Ids.VS_rh (K0 rhF + 1) ?_ k
    rw [rhF]; simp only [K0, map_mul, map_pow]; ring
  have ey : 4 * p.bd u 1 (by norm_num) (K0 yT) = 2 - p.bd u 1 (by norm_num) (K0 (et ^ 2)) - p.bd u 1 (by norm_num) (K0 (ze ^ 2)) := by
    have : 4 * K0 yT = 2 - K0 (et ^ 2) - K0 (ze ^ 2) := by
      rw [yT]; simp only [K0, map_sub, map_mul, C_alg, map_ofNat]
      rw [← mul_assoc, show (4 : Mu Fld) = algebraMap ℝ _ 4 by rw [map_ofNat], ← map_mul]; norm_num
    rw [← map_ofNat (p.bd u 1 (by norm_num)) 4, ← map_mul, this, map_sub, map_sub, map_ofNat]
  have eX : p.bd u 1 (by norm_num) (K0 yT) * ((p.bd u 1 (by norm_num) (w.dX fx) + algebraMap ℝ _ fx.b.X0) ^ 2 - algebraMap ℝ _ fx.b.X0 ^ 2) =
      p.bd u 1 (by norm_num) (K0 yT * (w.Xs ^ 2 - cF fx.b.X0 ^ 2)) := by
    have : p.bd u 1 (by norm_num) (cF fx.b.X0) = algebraMap ℝ _ fx.b.X0 := by rw [Ids.cF_eq, AlgHom.commutes]
    rw [← this, ← map_add, St.dX, sub_add_cancel, map_mul, map_sub, map_pow, map_pow]
  have dx : ‖p.bd u 1 (by norm_num) (w.dX fx)‖ ≤ fx.b.X0 := by
    have := h.dx; rw [← ofReal_norm] at this; exact (ENNReal.ofReal_le_ofReal_iff hX0.le).1 this
  have r := X_alg _ _ _ _ _ _ hX0 h.ti eT ey eX dx
  have r' : ‖p.bd u 1 (by norm_num) (w.dX fx)‖ₑ ≤ ((3 / fx.b.X0).toNNReal : ℝ≥0∞) * (KW (q0 fx) C * ENNReal.ofReal p.ν) := by
    refine le_trans ?_ (mul_le_mul' le_rfl hW)
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal r
  calc _ ≤ ((3 / fx.b.X0).toNNReal : ℝ≥0∞) * (KW (q0 fx) C * ENNReal.ofReal p.ν) + 3 * (KS (q0 fx) C * ENNReal.ofReal p.ν) := add_le_add r' t1
    _ = _ := by push_cast; ring

end chain

end Chain2

end

end ExA

end KerrPerfectFluid
