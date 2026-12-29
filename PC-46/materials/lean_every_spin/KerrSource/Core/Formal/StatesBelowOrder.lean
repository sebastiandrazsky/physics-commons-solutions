import KerrSource.Core.Formal.LinearOperator
import KerrSource.Core.Formal.BelowOrder
import KerrSource.Core.Formal.FieldModes

/-! # The formal solution: the entries of states that agree below some order -/

open Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace Formal1

/-! ### States that agree below order `k` -/

structure StCg (k : ℕ) (w w' : St) : Prop where
  ch : Cg k w.ch w'.ch
  al : Cg k w.al w'.al
  bs : Cg k w.bs w'.bs
  ks : Cg k w.ks w'.ks
  vs : Cg k w.vs w'.vs
  Xs : Cg k w.Xs w'.Xs
  rr : Cg k w.rr w'.rr
  hh : Cg k w.hh w'.hh
  E : Cg k w.E w'.E
  be : Cg k w.be w'.be
  th : Cg k w.th w'.th

macro "cgs" : tactic => `(tactic| repeat (first
  | with_reducible assumption | with_reducible exact Cg.refl _ _
  | with_reducible apply Cg.add | with_reducible apply Cg.sub | with_reducible apply Cg.mul | with_reducible apply Cg.pow
  | with_reducible apply Cg.cpl | with_reducible_and_instances apply Cg.mc | refine Cg.mc _ ?_))

def pr {A : Type} [CommRing A] [Algebra ℝ A] {k : ℕ} {a b : Mu A} (h : Cg k a b) : Pr A k := ⟨(a, b), h⟩

section pair

variable {k : ℕ} {w w' : St} (h : StCg k w w')
include h

theorem cg_hz : Cg k w.hz w'.hz := h.hh.mc _
theorem cg_hn : Cg k w.hn w'.hn := h.hh.mc _
theorem cg_Fh : Cg k w.Fh w'.Fh := (cg_hz h).add (cg_hn h)
theorem cg_bhh : Cg k w.bhh w'.bhh := by
  have h1 := cg_hz h; have h2 := cg_hn h
  unfold St.bhh; cgs
theorem cg_kah : Cg k w.kah w'.kah := by
  have h1 := cg_hz h; have h2 := cg_hn h
  unfold St.kah; cgs
theorem cg_uh : Cg k w.uh w'.uh := by
  have h1 := cg_Fh h
  unfold St.uh; cgs
theorem cg_s : Cg k w.s w'.s := (Cg.refl k _).mul h.ch
theorem cg_L1 (t : ℝ) : Cg k (w.L1 t) (w'.L1 t) := (Cg.refl k _).add h.E
theorem cg_Qp (t : ℝ) : Cg k (w.Qp t) (w'.Qp t) := (Cg.refl k _).add h.be
theorem cg_uu : Cg k w.uu w'.uu := (cg_uh h).add h.vs
theorem cg_bb : Cg k w.bb w'.bb := ((Cg.refl k _).add (cg_bhh h)).add h.bs
theorem cg_kk : Cg k w.kk w'.kk := ((Cg.refl k _).add (cg_kah h)).add h.ks
theorem cg_bS : Cg k w.bS w'.bS := h.bs.mc _
theorem cg_hs : Cg k w.hs w'.hs := (cg_bS h).mc _

theorem ia_pair (t : ℝ) : ∃ Y : IA (Pr Fld k), Y.map (P1 k) = w.ia t ∧ Y.map (P2 k) = w'.ia t := by
  have h1 := cg_uu h; have h2 := cg_bb h; have h3 := cg_kk h; have h4 := cg_s h; have h5 := cg_L1 h t; have h6 := cg_Qp h t
  have h7 := h.al; have h8 := h.ch; have h9 := h.th
  have g : ∀ {a b c d : Mu Fld}, Cg k a b → Cg k c d → Cg k (gM a c) (gM b d) := fun h h' => by unfold gM; cgs
  have g' : ∀ {a b : Mu Fld}, Cg k a b → Cg k (GyM a) (GyM b) := fun h => by
    have := g h h
    unfold GyM; cgs
  have r := fun a : Mu Fld => Cg.refl k a
  refine ⟨⟨pr (r eps), pr (r csM), pr (r (K0 yF)), pr (r U0F), pr (r U1F), pr h1, pr h2, pr h3, pr h7, pr h8,
    pr (h5.cpl h4), pr ((h5.mc (scl fun n => n + 1)).cpl h4), pr ((h6.mc (fun p => X * scl (fun n => 1 / (n + 1)) p)).cpl h4), pr (h6.cpl h4),
    pr ((h6.mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p)).cpl h4), pr ((h5.mc (scl fun n => 1 / (n + 2))).cpl h4), pr (h9.mc (algebraMap ℝ Fld)),
    pr (g h7 (r U0F)), pr (g h7 (r U1F)), pr (g h7 h1), pr (g h7 h2), pr (g h2 (r U0F)), pr (g h2 (r U1F)), pr (g h2 h1), pr (g h8 h2),
    pr (r (gM U0F U0F)), pr (r (gM U0F U1F)), pr (g (r U0F) h1), pr (r (gM U1F U1F)), pr (g (r U1F) h1), pr (g h1 h1), pr (g' h7), pr (g' h8),
    pr (r (mc dY U0F)), pr (r (mc dY U1F)), pr (h1.mc dY), pr (h2.mc dY),
    pr (r (mc (La 3) U0F)), pr (r (mc (La 3) U1F)), pr (h1.mc (La 3)), pr (h2.mc (La 4)), pr (h3.mc (La 2)), pr (h7.mc (La 5)), pr (h8.mc (La 5))⟩, ?_, ?_⟩
  · rfl
  · rfl

theorem ba_pair : ∃ Y : BA (Pr Fld k), Y.map (P1 k) = w.ba ∧ Y.map (P2 k) = w'.ba := by
  have h1 := cg_uu h; have h2 := cg_bhh h; have h3 := cg_kah h; have h4 := cg_hz h; have h5 := cg_hn h; have h6 := cg_bS h
  have h7 := h.al; have h8 := cg_hs h; have h9 := h.th; have h10 := h.rr; have h11 := h.ks; have h12 := h.Xs
  have r := fun a : Mu Fld => Cg.refl k a
  have p1 : Cg k w.ba.p1' w'.ba.p1' := by
    show Cg k (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w.hz + w.hs) (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w'.hz + w'.hs); cgs
  have p2 : Cg k w.ba.p2' w'.ba.p2' := by
    show Cg k (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + w.hn + K0 (ze ^ 2) * w.hs)
      (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + w'.hn + K0 (ze ^ 2) * w'.hs); cgs
  have q1 : Cg k w.ba.q1' w'.ba.q1' := by
    show Cg k (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * w.hz) + (1 - K0 (et ^ 2)) * w.bS)
      (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * w'.hz) + (1 - K0 (et ^ 2)) * w'.bS); cgs
  have q2 : Cg k w.ba.q2' w'.ba.q2' := by
    show Cg k (cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * w.hn) + (1 - K0 (ze ^ 2)) * w.bS)
      (cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * w'.hn) + (1 - K0 (ze ^ 2)) * w'.bS); cgs
  refine ⟨⟨pr (r eps), pr (r csM), pr (r (K0 (et ^ 2))), pr (r (K0 (ze ^ 2))), pr p1, pr p2, pr q1, pr q2, pr h10, pr h2, pr ((h2.mc V).add h6),
    pr h1, pr (h1.mc V), pr (h3.add h11), pr h7, pr (h7.mc V), pr h12, pr (h9.mc (algebraMap ℝ Fld))⟩, ?_, ?_⟩
  · rfl
  · rfl

end pair

theorem pert_cg (w : St) (k : ℕ) (d : Dt) : StCg k w (w.pert k d) :=
  ⟨(Inc.pert k _ _).1, (Inc.pert k _ _).1, (Inc.pert k _ _).1, (Inc.pert k _ _).1, (Inc.pert k _ _).1, (Inc.pert k _ _).1,
    (Inc.pert k _ _).1, (Inc.pert k _ _).1, (Inc.pert k _ _).1, (Inc.pert k _ _).1, (Inc.pert k _ _).1⟩

/-! ### Laws -/

theorem coeff_scl (c : ℕ → ℝ) (p : ℝ[X]) (n : ℕ) : (scl c p).coeff n = c n * p.coeff n := by
  rw [scl, Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' p.support n fun i => c i * p.coeff i]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, mul_zero]
theorem scl_add (c : ℕ → ℝ) (p q : ℝ[X]) : scl c (p + q) = scl c p + scl c q := by
  ext n; simp only [coeff_scl, coeff_add]; ring
theorem scl_C (c : ℕ → ℝ) (a : ℝ) : scl c (C a) = C (c 0 * a) := by
  ext n; rw [coeff_scl, coeff_C, coeff_C]; split_ifs with h
  · rw [h]
  · ring
theorem scl_two (p : ℝ[X]) : scl (fun n => n + 2) p = scl (fun n => n + 1) p + p := by
  ext n; simp only [coeff_scl, coeff_add]; ring

theorem coeff0_cpl {A : Type} [CommRing A] [Algebra ℝ A] (E : Mu ℝ[X]) (s : Mu A) :
    PowerSeries.coeff 0 (cpl E s) = aeval (PowerSeries.coeff 0 s) (PowerSeries.coeff 0 E) := by
  rw [cpl, PowerSeries.coeff_mk, Finset.sum_range_one, Nat.sub_self, coeff0_aeval]

/-! ### Coefficients of order zero -/

theorem z0_add (a b : Mu Fld) : z0 (a + b) = z0 a + z0 b := map_add _ _ _
theorem z0_sub (a b : Mu Fld) : z0 (a - b) = z0 a - z0 b := map_sub _ _ _
theorem z0_mul (a b : Mu Fld) : z0 (a * b) = z0 a * z0 b := by
  simp only [z0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
theorem z0_K0 (a : Fld) : z0 (K0 a) = a := by simp [z0]
theorem z0_cF (c : ℝ) : z0 (cF c) = algebraMap ℝ Fld c := z0_K0 _
theorem z0_mc {A : Type} [Semiring A] (φ : A → Fld) (a : Mu A) : z0 (mc φ a) = φ (PowerSeries.coeff 0 a) := coeff_mc _ _ _
theorem z0_mc' (φ : Fld → Fld) (a : Mu Fld) : z0 (mc φ a) = φ (z0 a) := coeff_mc _ _ _
theorem z0_alg (c : ℝ) : z0 (algebraMap ℝ (Mu Fld) c) = algebraMap ℝ Fld c := by
  rw [PowerSeries.algebraMap_apply]; exact z0_K0 _
theorem z0_one : z0 1 = 1 := by simp [z0]
theorem z0_two : z0 2 = 2 := by
  have := z0_alg 2; rwa [map_ofNat, map_ofNat] at this

theorem coeff_K0 {A : Type} [Semiring A] (a : A) : PowerSeries.coeff 0 (K0 a) = a := by simp

theorem V_ze (F : Fld) : Dz F * ze = V F := by
  rw [mul_comm]
  refine Subtype.ext (FR.ext fun a b => ?_)
  rw [ModeAlg.cf_ze_mul', ModeAlg.cf_V]
  rcases a with _ | a
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero a), Nat.add_sub_cancel, ModeAlg.cf_Dz]; push_cast; ring
theorem Vb_et (F : Fld) : Dn F * et = Vb F := by
  rw [mul_comm]
  refine Subtype.ext (FR.ext fun a b => ?_)
  rw [ModeAlg.cf_et_mul', ModeAlg.cf_Vb]
  rcases b with _ | b
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel, ModeAlg.cf_Dn]; push_cast; ring
theorem Dz_alg (c : ℝ) : Dz (algebraMap ℝ Fld c) = 0 := by
  refine Subtype.ext (FR.ext fun a b => ?_)
  rw [ModeAlg.cf_Dz]; show _ * cf (algebraMap ℝ FR c) (a + 1) b = cf 0 a b
  rw [ModeAlg.cf_alg, ModeAlg.cf_zero, ite_eq_right (by omega), mul_zero]
theorem Dn_alg (c : ℝ) : Dn (algebraMap ℝ Fld c) = 0 := by
  refine Subtype.ext (FR.ext fun a b => ?_)
  rw [ModeAlg.cf_Dn]; show _ * cf (algebraMap ℝ FR c) a (b + 1) = cf 0 a b
  rw [ModeAlg.cf_alg, ModeAlg.cf_zero, ite_eq_right (by omega), mul_zero]
theorem Dz_rh : Dz rhF = et := by
  refine Subtype.ext (FR.ext fun a b => ?_)
  rw [ModeAlg.cf_Dz, rhF, ModeAlg.cf_ze_mul', ModeAlg.cf_et, ModeAlg.cf_et, ite_eq_right (Nat.succ_ne_zero a), Nat.add_sub_cancel]
  split_ifs with h
  · rw [h.1]; simp
  · simp
theorem Dn_rh : Dn rhF = ze := by
  refine Subtype.ext (FR.ext fun a b => ?_)
  rw [ModeAlg.cf_Dn, rhF, mul_comm ze et, ModeAlg.cf_et_mul', ModeAlg.cf_ze, ModeAlg.cf_ze, ite_eq_right (Nat.succ_ne_zero b), Nat.add_sub_cancel]
  split_ifs with h
  · rw [h.2]; simp
  · simp

end Formal1

end

end ExA

end KerrPerfectFluid
