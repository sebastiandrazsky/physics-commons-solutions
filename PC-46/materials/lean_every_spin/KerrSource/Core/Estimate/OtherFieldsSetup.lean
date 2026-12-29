import KerrSource.Core.Estimate.LawsChiAlpha
import KerrSource.Core.Estimate.OtherFieldsIdentities

/-! # Everything that the estimates of the other unknowns use, with one constant -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace Chain2

/-- The facts that enter the chain, with one constant `C`. -/
structure Fac (C : ℝ≥0) (p : Par fx) (u : Pth p.toRd) (w : St) : Prop where
  co : ∀ i, ‖p.co ((w.ia fx.t).lead (K0 rhF) i)‖ₑ ≤ C * ENNReal.ofReal p.ν
  i3 : ∀ i, i = 1 ∨ i = 2 ∨ i = 4 → p.iN 3 (p.h u ((w.ia fx.t).lead (K0 rhF) i)) ≤ C * ENNReal.ofReal p.ν
  i1 : ∀ i, p.iN 1 (p.h u ((w.ia fx.t).lead (K0 rhF) i)) ≤ C * ENNReal.ofReal p.ν
  b3 : ∀ i : Fin 7, i.1 < 5 → ‖p.bd u 3 (by norm_num) (w.ba.lead i)‖ₑ ≤ C * ENNReal.ofReal p.ν
  b1 : ∀ i, ‖p.bd u 1 (by norm_num) (w.ba.lead i)‖ₑ ≤ C * ENNReal.ofReal p.ν
  laws : p.lN 2 w.E + p.lN 0 w.be + p.szc u (w.dch fx) + p.sz3 u (w.dal fx) ≤ C * ENNReal.ofReal p.ν
  T : ‖p.bd u 3 (by norm_num) (K0 (et ^ 2))‖ₑ ≤ C
  Ti : ‖p.bd u 3 (by norm_num) (K0 (ze ^ 2))‖ₑ ≤ C
  y3 : ‖p.ph u 3 le_rfl (K0 yF)‖ₑ ≤ C
  yc : ‖p.co (K0 yF)‖ₑ ≤ C
  one : ∀ n : ℕ, 2 ≤ n → n ≤ 5 → ∀ F, SymN p.N F →
    p.sz3 u F ≤ C * (p.iN 3 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ + ‖p.bd u 3 (by norm_num) F‖ₑ) ∧
    p.szk u F ≤ C * (p.iN 1 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ + ‖p.bd u 1 (by norm_num) F‖ₑ)
  hsb : ∀ F : Mu Fld, SymS p.N F → ‖p.bd u 3 (by norm_num) (mc hsL F)‖ₑ ≤ C * ‖p.bd u 3 (by norm_num) ((1 - K0 (et ^ 2)) * F)‖ₑ
  rcv : ∀ F, SymS p.N F → p.bC F ≤ C * ‖p.bd u 0 (by norm_num) F‖ₑ
  lw : ∀ E, p.iN 3 (p.h u (cpl E w.s)) ≤ C * p.lN 2 E ∧ ‖p.co (cpl E w.s)‖ₑ ≤ C * p.lN 2 E
  lq : p.lN 2 (mc qop w.be) ≤ C * p.lN 0 w.be
  dx : ‖p.bd u 1 (by norm_num) (w.dX fx)‖ₑ ≤ ENNReal.ofReal fx.b.X0
  ti : ‖p.bd u 1 (by norm_num) (K0 (ze ^ 2))‖ ≤ 1 / 4

/-! ## Combination of statements of the form `Chn` -/

abbrev Prd (fx : Fx) := ℝ≥0 → ∀ p : Par fx, Pth p.toRd → St → Prop
def Mon (P : Prd fx) : Prop := ∀ C C' : ℝ≥0, C ≤ C' → ∀ p u w, P C p u w → P C' p u w
theorem in_mono {p : Par fx} {u : Pth p.toRd} {w : St} {δ δ' r r' n n' : ℝ≥0} (h : p.In u δ r n w) (h1 : δ ≤ δ') (h2 : r ≤ r')
    (h3 : n ≤ n') : p.In u δ' r' n' w :=
  ⟨h.toAp, h.toSm.mono h1, h.size.trans (by exact_mod_cast h2), h.hν.trans (by exact_mod_cast h3)⟩
theorem Mon.and {P Q : Prd fx} (mP : Mon P) (mQ : Mon Q) : Mon fun C p u w => P C p u w ∧ Q C p u w :=
  fun C C' h p u w H => ⟨mP C C' h p u w H.1, mQ C C' h p u w H.2⟩
theorem chn_and {P Q : Prd fx} (hP : Chn fx P) (hQ : Chn fx Q) (mP : Mon P) (mQ : Mon Q) : Chn fx fun C p u w => P C p u w ∧ Q C p u w := by
  obtain ⟨d1, p1, H1⟩ := hP
  obtain ⟨d2, p2, H2⟩ := hQ
  refine ⟨min d1 d2, lt_min p1 p2, fun Ro ϖ h0 h1 => ?_⟩
  obtain ⟨C1, r1, n1, a1, b1, K1⟩ := H1 Ro ϖ h0 (h1.trans (by exact_mod_cast min_le_left d1 d2))
  obtain ⟨C2, r2, n2, a2, b2, K2⟩ := H2 Ro ϖ h0 (h1.trans (by exact_mod_cast min_le_right d1 d2))
  refine ⟨C1 + C2, min r1 r2, min n1 n2, lt_min a1 a2, lt_min b1 b2, fun p u w hR hϖ h => ⟨?_, ?_⟩⟩
  · exact mP _ _ le_self_add _ _ _ (K1 p u w hR hϖ (in_mono h (min_le_left _ _) (min_le_left _ _) (min_le_left _ _)))
  · exact mQ _ _ le_add_self _ _ _ (K2 p u w hR hϖ (in_mono h (min_le_right _ _) (min_le_right _ _) (min_le_right _ _)))
theorem chn_imp {P Q : Prd fx} (hP : Chn fx P) (K : ℝ≥0 → ℝ≥0) (h : ∀ C p u w, p.Ap u w → P C p u w → Q (K C) p u w) : Chn fx Q := by
  obtain ⟨d1, p1, H1⟩ := hP
  refine ⟨d1, p1, fun Ro ϖ h0 h1 => ?_⟩
  obtain ⟨C1, r1, n1, a1, b1, K1⟩ := H1 Ro ϖ h0 h1
  exact ⟨K C1, r1, n1, a1, b1, fun p u w hR hϖ H => h _ _ _ _ H.toAp (K1 p u w hR hϖ H)⟩
theorem unif_chn {P : ℝ≥0 → ∀ p : Par fx, Pth p.toRd → Prop} (h : Unif fx P) : Chn fx fun C p u _ => P C p u := by
  obtain ⟨C, d, hd, H⟩ := h
  exact ⟨d, hd, fun _ _ _ _ => ⟨C, 1, 1, one_pos, one_pos, fun p u _ _ _ h => H p u h.toSm⟩⟩
theorem arg_chn {P : ℝ → ∀ p : Par fx, Pth p.toRd → St → Prop} (h : ArgB fx P) : Chn fx fun C p u w => ∃ q : ℝ, q ≤ C ∧ P q p u w := by
  obtain ⟨d, hd, H⟩ := h
  refine ⟨d, hd, fun Ro ϖ h0 _ => ?_⟩
  obtain ⟨q, r0, hr, H⟩ := H Ro ϖ h0
  exact ⟨q.toNNReal, r0, 1, hr, one_pos, fun p u w e1 e2 h => ⟨q, Real.le_coe_toNNReal q, H p u w e1 e2 h⟩⟩
theorem of_q {B : Type} [NormedCommRing B] {b : B} {q : ℝ} {C : ℝ≥0} (h : ‖b‖ ≤ q) (hq : q ≤ C) : ‖b‖ₑ ≤ C := by
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (h.trans hq)

/-! ## The pieces -/

def P1 (C : ℝ≥0) (p : Par fx) (u : Pth p.toRd) (w : St) : Prop :=
  (∀ i, ‖p.co ((w.ia fx.t).lead (K0 rhF) i)‖ₑ ≤ C * ENNReal.ofReal p.ν) ∧
  (∀ i, i = 1 ∨ i = 2 ∨ i = 4 → p.iN 3 (p.h u ((w.ia fx.t).lead (K0 rhF) i)) ≤ C * ENNReal.ofReal p.ν) ∧
  (∀ i, p.iN 1 (p.h u ((w.ia fx.t).lead (K0 rhF) i)) ≤ C * ENNReal.ofReal p.ν) ∧
  (∀ i : Fin 7, i.1 < 5 → ‖p.bd u 3 (by norm_num) (w.ba.lead i)‖ₑ ≤ C * ENNReal.ofReal p.ν) ∧
  (∀ i, ‖p.bd u 1 (by norm_num) (w.ba.lead i)‖ₑ ≤ C * ENNReal.ofReal p.ν)
theorem c1 (fx : Fx) : Chn fx P1 := by
  obtain ⟨d, hd, H⟩ := leads fx
  refine ⟨d, hd, fun Ro ϖ h0 _ => ?_⟩
  obtain ⟨C, r0, n0, a, b, H⟩ := H Ro ϖ h0
  exact ⟨C, r0, n0, a, b, fun p u w e1 e2 h => let ⟨x1, x2, x3, x4, x5, _⟩ := H p u w e1 e2 h; ⟨x1, x2, x3, x4, x5⟩⟩
theorem up {C C' : ℝ≥0} (h : C ≤ C') {X Y : ℝ≥0∞} (H : X ≤ C * Y) : X ≤ C' * Y := H.trans (mul_le_mul' (by exact_mod_cast h) le_rfl)
theorem m1 : Mon (fx := fx) P1 := fun _ _ h _ _ _ ⟨x1, x2, x3, x4, x5⟩ =>
  ⟨fun i => up h (x1 i), fun i hi => up h (x2 i hi), fun i => up h (x3 i), fun i hi => up h (x4 i hi), fun i => up h (x5 i)⟩
def P2 (C : ℝ≥0) (p : Par fx) (u : Pth p.toRd) (_ : St) : Prop :=
  (‖p.bd u 3 (by norm_num) (K0 (et ^ 2))‖ₑ ≤ C ∧ ‖p.bd u 3 (by norm_num) (K0 (ze ^ 2))‖ₑ ≤ C) ∧ ‖p.ph u 3 le_rfl (K0 yF)‖ₑ ≤ C ∧ ‖p.co (K0 yF)‖ₑ ≤ C
theorem m2 : Mon (fx := fx) P2 := fun _ _ h _ _ _ ⟨⟨x1, x2⟩, x3, x4⟩ =>
  have h' := ENNReal.coe_le_coe.2 h
  ⟨⟨x1.trans h', x2.trans h'⟩, x3.trans h', x4.trans h'⟩
theorem c2 (fx : Fx) : Chn fx P2 := by
  have mq : ∀ P : ℝ → ∀ p : Par fx, Pth p.toRd → St → Prop, Mon (fx := fx) fun C p u w => ∃ q : ℝ, q ≤ C ∧ P q p u w :=
    fun P C C' h p u w ⟨q, h1, h2⟩ => ⟨q, h1.trans (by exact_mod_cast h), h2⟩
  refine chn_imp (chn_and (arg_chn (argsS fx)) (chn_and (arg_chn (args3 fx)) (arg_chn (argsC fx)) (mq _) (mq _)) (mq _) ((mq _).and (mq _))) id ?_
  rintro C p u w - ⟨⟨q1, l1, h1⟩, ⟨q2, l2, h2⟩, ⟨q3, l3, h3⟩⟩
  exact ⟨⟨of_q h1.1.1 l1, of_q h1.1.2.1 l1⟩, of_q h2.1.1.1 l2, of_q h3.1.1.1 l3⟩
def P3 (C : ℝ≥0) (p : Par fx) (u : Pth p.toRd) (_ : St) : Prop :=
  (∀ n : ℕ, 2 ≤ n → n ≤ 5 → ∀ F, SymN p.N F →
    p.sz3 u F ≤ C * (p.iN 3 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ + ‖p.bd u 3 (by norm_num) F‖ₑ) ∧
    p.szk u F ≤ C * (p.iN 1 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ + ‖p.bd u 1 (by norm_num) F‖ₑ)) ∧
  (∀ (a : ℕ) (ha : a ≤ 3) (F : Mu Fld), SymS p.N F →
    ‖p.bd u a (ha.trans (by norm_num)) (mc hsL F)‖ₑ ≤ C * ‖p.bd u a (ha.trans (by norm_num)) ((1 - K0 (et ^ 2)) * F)‖ₑ) ∧
  (∀ F, SymS p.N F → p.bC F ≤ C * ‖p.bd u 0 (by norm_num) F‖ₑ)
theorem c3 (fx : Fx) : Chn fx P3 := by
  refine chn_and (unif_chn (one_eq fx)) (chn_and (unif_chn (hs_bound fx)) (unif_chn (bd_recover fx)) ?_ ?_) ?_ (Mon.and ?_ ?_)
  · exact fun C C' h p u w H a ha F hF => up h (H a ha F hF)
  · exact fun C C' h p u w H F hF => up h (H F hF)
  · exact fun C C' h p u w H n h1 h2 F hF => ⟨up h (H n h1 h2 F hF).1, up h (H n h1 h2 F hF).2⟩
  · exact fun C C' h p u w H a ha F hF => up h (H a ha F hF)
  · exact fun C C' h p u w H F hF => up h (H F hF)
theorem m3 : Mon (fx := fx) P3 := fun _ _ h _ _ _ ⟨x1, x2, x3⟩ =>
  ⟨fun n h1 h2 F hF => ⟨up h (x1 n h1 h2 F hF).1, up h (x1 n h1 h2 F hF).2⟩, fun a ha F hF => up h (x2 a ha F hF), fun F hF => up h (x3 F hF)⟩

/-! ## The laws -/

theorem szc_le (p : Par fx) (u : Pth p.toRd) (w : St) : p.szc u (w.dch fx) ≤ p.sz u w := by
  unfold Par.sz
  exact (le_add_self.trans le_self_add).trans (le_self_add.trans le_self_add)
def P4 (C : ℝ≥0) (p : Par fx) (u : Pth p.toRd) (w : St) : Prop :=
  (∀ E, p.iN 3 (p.h u (cpl E w.s)) ≤ C * p.lN 2 E ∧ ‖p.co (cpl E w.s)‖ₑ ≤ C * p.lN 2 E) ∧ p.lN 2 (mc qop w.be) ≤ C * p.lN 0 w.be
theorem m4 : Mon (fx := fx) P4 := fun _ _ h _ _ _ ⟨x1, x2⟩ => ⟨fun E => ⟨up h (x1 E).1, up h (x1 E).2⟩, up h x2⟩
theorem c4 (fx : Fx) : Chn fx P4 := by
  obtain ⟨C1, d, hd, H1⟩ := law_path fx
  obtain ⟨C2, H2⟩ := law_core fx
  obtain ⟨C3, H3⟩ := law_ops fx
  have hd4 : 0 < d / 4 := by positivity
  refine ⟨d / 4, hd4, fun Ro ϖ h0 h1 => ?_⟩
  let W : ℝ≥0 := ⟨ϖ, h0.le⟩
  have Wp : 0 < W := h0
  refine ⟨C1 + C2 + C3 * (Ro ^ 2).toNNReal, min 1 (d / 4 * W ^ 2), 1, lt_min one_pos (by positivity), one_pos, fun p u w eR eϖ h => ?_⟩
  have sc := (szc_le p u w).trans h.size
  have h1 : ‖p.co (w.dch fx)‖ₑ ≤ 1 := by
    refine ((p.co_le_K _).1.trans (show p.K (w.dch fx) ≤ p.szc u (w.dch fx) from le_add_self)).trans (sc.trans ?_)
    exact_mod_cast min_le_left _ _
  have wi : ENNReal.ofReal (p.ϖ⁻¹ ^ 2) = (((W⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; congr 1; rw [eϖ]; push_cast; rfl
  have y2 : ENNReal.ofReal (p.ϖ⁻¹ ^ 2) * p.szc u (w.dch fx) ≤ ((d / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [wi]
    calc (((W⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) * p.szc u (w.dch fx) ≤ (((W⁻¹) ^ 2 : ℝ≥0) : ℝ≥0∞) * ((d / 4 * W ^ 2 : ℝ≥0) : ℝ≥0∞) := by
          gcongr; exact sc.trans (by exact_mod_cast min_le_right _ _)
      _ = (((W⁻¹) ^ 2 * (d / 4 * W ^ 2) : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul _ _).symm
      _ = _ := by congr 1; field_simp
  have z1 : ENNReal.ofReal p.Ro⁻¹ ≤ ((d / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h.R
  have z2 : ENNReal.ofReal p.ϖ ≤ ((d / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h.ϖ
  have et : p.eta u w ≤ d := by
    unfold Par.eta
    calc _ ≤ ((d / 4 : ℝ≥0) : ℝ≥0∞) + ((d / 4 : ℝ≥0) : ℝ≥0∞) + ((d / 4 : ℝ≥0) : ℝ≥0∞) + ((d / 4 : ℝ≥0) : ℝ≥0∞) := by
          gcongr; exact h.path
      _ = ((4 * (d / 4) : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
      _ = d := by congr 1; field_simp
  have sm : p.Sm d u := h.toSm.mono (div_le_self zero_le (by norm_num))
  refine ⟨fun E => ⟨?_, ?_⟩, ?_⟩
  · exact up (le_self_add.trans le_self_add) ((H1 p u w sm h.adp et E).2.1 2 le_rfl)
  · refine up (le_add_self.trans le_self_add) ((H2 p w h1 E).trans ?_)
    gcongr; exact (H3 p E).2.2.2.2
  · refine up le_add_self ((H3 p w.be).2.2.1.trans (le_of_eq ?_))
    rw [ENNReal.coe_mul, eR]; rfl

/-! ## `ζ²` is small on `S` -/

theorem ti_le (p : Par fx) (u : Pth p.toRd) (δ : ℝ≥0) (h : p.Sm δ u) (hd : (δ:ℝ) ≤ fx.θ / 108) :
    ‖p.bd u 1 (by norm_num) (K0 (ze ^ 2))‖ ≤ 1 / 4 := by
  have hθ := fx.θpos
  have hθ1 := fx.θle
  have hZ : 108 ≤ p.Z := by
    have h1 := h.R.trans hd
    have h2 := p.Ro_pos
    rw [inv_le_iff_one_le_mul₀ h2] at h1
    show 108 ≤ fx.θ * p.Ro
    linarith
  have h1 : ‖p.bd u 1 (by norm_num) (K0 ze)‖ₑ ≤ ENNReal.ofReal (1 / 2) := by
    refine (p.bd_le_sN u 1 (by norm_num) _).trans ?_
    have e : p.h u (K0 ze) = p.raw (RestrAux.Pz (p.toPA 3 le_rfl) u) := by
      unfold Par.h
      rw [RestrAux.ph_eq, RestrAux.evN_K0 _ _ p.Npos, RestrAux.evF_ze]
    rw [e, RestrAux.sN_eq]
    refine (RestrAux.Pz_le (RestrAux.gd_wo p 1 (by norm_num) RestrAux.nrm_one (fun a b => norm_mul_le a b)) (RestrAux.cst_toPA p 3 le_rfl) h (by linarith)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h3 := RestrAux.wo_neg1 p 1 (by norm_num)
    have h4 : 9 / p.Z ≤ 1 / 12 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h5 : (0:ℝ) ≤ δ := δ.2
    have h6 : (1 + 2 * (δ:ℝ)) * (1 + δ) ≤ 6 := by nlinarith
    calc _ ≤ 1 / 12 * 6 := mul_le_mul (h3.trans h4) h6 (by positivity) (by norm_num)
      _ = 1 / 2 := by norm_num
  have h2 : ‖p.bd u 1 (by norm_num) (K0 ze)‖ ≤ 1 / 2 := by
    rw [← ofReal_norm] at h1; exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h1
  rw [K0, map_pow, map_pow, sq]
  refine (norm_mul_le _ _).trans ?_
  have := norm_nonneg (p.bd u 1 (by norm_num) (K0 ze))
  calc _ ≤ (1 / 2 : ℝ) * (1 / 2) := mul_le_mul h2 h2 this (by norm_num)
    _ = _ := by norm_num
def P6 (_ : ℝ≥0) (p : Par fx) (u : Pth p.toRd) (w : St) : Prop :=
  ‖p.bd u 1 (by norm_num) (w.dX fx)‖ₑ ≤ ENNReal.ofReal fx.b.X0 ∧ ‖p.bd u 1 (by norm_num) (K0 (ze ^ 2))‖ ≤ 1 / 4
theorem c6 (fx : Fx) : Chn fx P6 := by
  have hθ := fx.θpos
  refine ⟨(fx.θ / 108).toNNReal, by rw [Real.toNNReal_pos]; positivity, fun Ro ϖ h0 h1 => ⟨1, fx.b.X0.toNNReal, 1, by rw [Real.toNNReal_pos]; exact fx.b.X0_pos, one_pos,
    fun p u w _ _ h => ⟨?_, ti_le p u _ h.toSm (Real.coe_toNNReal _ (by positivity)).le⟩⟩⟩
  refine le_trans ?_ h.size
  unfold Par.sz
  exact (le_self_add.trans le_self_add).trans le_add_self
theorem fac (fx : Fx) : Chn fx Fac := by
  have m5 : Mon (fx := fx) fun C p u w => p.lN 2 w.E + p.lN 0 w.be + p.szc u (w.dch fx) + p.sz3 u (w.dal fx) ≤ C * ENNReal.ofReal p.ν :=
    fun C C' h p u w H => up h H
  have m6 : Mon (fx := fx) P6 := fun _ _ _ _ _ _ h => h
  refine chn_imp (chn_and (c1 fx) (chn_and (c2 fx) (chn_and (c3 fx) (chn_and (c4 fx) (chn_and (ch_laws fx) (c6 fx) m5 m6) m4 (m5.and m6))
    m3 (m4.and (m5.and m6))) m2 (m3.and (m4.and (m5.and m6)))) m1 (m2.and (m3.and (m4.and (m5.and m6))))) id ?_
  rintro C p u w - ⟨⟨x1, x2, x3, x4, x5⟩, ⟨⟨y1, y2⟩, y3, y4⟩, ⟨z1, z2, z3⟩, ⟨v1, v2⟩, l, d1, d2⟩
  exact ⟨x1, x2, x3, x4, x5, l, y1, y2, y3, y4, z1, z2 3 le_rfl, z3, v1, v2, d1, d2⟩

end Chain2

end

end ExA

end KerrPerfectFluid
