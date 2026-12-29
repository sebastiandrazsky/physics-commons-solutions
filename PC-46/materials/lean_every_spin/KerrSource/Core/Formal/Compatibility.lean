import KerrSource.Core.Formal.Increments
import KerrSource.Core.Formal.Swap
import KerrSource.Core.Formal.CompatibilityAlgebra

/-! # The formal solution: symmetry and compatibility of the rows on `S` -/

open Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace Formal1

open ModeAlg

/-! ### Truncation: a state that is symmetric at every order -/

def tr {α : Type} [Semiring α] (n : ℕ) (a : Mu α) : Mu α := PowerSeries.mk fun k => if k < n then PowerSeries.coeff k a else 0
theorem coeff_tr {α : Type} [Semiring α] (n k : ℕ) (a : Mu α) : PowerSeries.coeff k (tr n a) = if k < n then PowerSeries.coeff k a else 0 := by
  rw [tr, PowerSeries.coeff_mk]
theorem tr_cg {α : Type} [Semiring α] (n : ℕ) (a : Mu α) : Cg n a (tr n a) := fun j hj => by rw [coeff_tr, ite_eq_left hj]
def trS (n : ℕ) (w : St) : St := ⟨tr n w.ch, tr n w.al, tr n w.bs, tr n w.ks, tr n w.vs, tr n w.Xs, tr n w.rr, tr n w.hh, tr n w.E, tr n w.be, tr n w.th⟩
theorem trS_cg (n : ℕ) (w : St) : StCg n w (trS n w) :=
  ⟨tr_cg n _, tr_cg n _, tr_cg n _, tr_cg n _, tr_cg n _, tr_cg n _, tr_cg n _, tr_cg n _, tr_cg n _, tr_cg n _, tr_cg n _⟩

structure StS (w : St) : Prop where
  ch : ∀ k, Sym (PowerSeries.coeff k w.ch)
  al : ∀ k, Sym (PowerSeries.coeff k w.al)
  bs : ∀ k, Sym (PowerSeries.coeff k w.bs)
  ks : ∀ k, Sym (PowerSeries.coeff k w.ks)
  vs : ∀ k, Sym (PowerSeries.coeff k w.vs)
  Xs : ∀ k, Sym (PowerSeries.coeff k w.Xs)
  rr : ∀ k, Sym (PowerSeries.coeff k w.rr)
  bS : ∀ k, VS (PowerSeries.coeff k w.bs)

theorem tr_in {n : ℕ} {F : Mu Fld} (S : Submodule ℝ Fld) (h : ∀ k < n, PowerSeries.coeff k F ∈ S) (k : ℕ) : PowerSeries.coeff k (tr n F) ∈ S := by
  rw [coeff_tr]; split_ifs with hk
  · exact h k hk
  · exact S.zero_mem
theorem tr_sy {n : ℕ} {F : Mu Fld} (h : ∀ k < n, Sym (PowerSeries.coeff k F)) (k : ℕ) : Sym (PowerSeries.coeff k (tr n F)) :=
  tr_in (Subalgebra.toSubmodule symA) h k
theorem trS_S {n : ℕ} {w : St} (h : w.Adm n) : StS (trS n w) where
  ch := tr_sy fun k hk => (h.sym k hk).1
  al := tr_sy fun k hk => (h.sym k hk).2.1
  bs := tr_sy fun k hk => (h.sym k hk).2.2.1
  ks := tr_sy fun k hk => (h.sym k hk).2.2.2.1
  vs := tr_sy fun k hk => (h.sym k hk).2.2.2.2.1
  Xs := tr_sy fun k hk => (h.sym k hk).2.2.2.2.2.1
  rr := tr_sy fun k hk => (h.sym k hk).2.2.2.2.2.2
  bS k := by
    show VS (PowerSeries.coeff k (tr n w.bs))
    rw [coeff_tr]; split_ifs with hk
    · exact h.bsS k hk
    · exact IS.zero_mem

theorem rows_cg (t : ℝ) {k : ℕ} {w w' : St} (h : StCg k w w') (K : ℕ) (i : Fin 5) : Cg k ((w.ia t).rows K i) ((w'.ia t).rows K i) := by
  obtain ⟨Y, y1, y2⟩ := ia_pair h t
  have r1 := ia_mp (P1 k) K Y y1 (map_zero _) i
  have r2 := ia_mp (P2 k) K Y y2 (map_zero _) i
  rw [r1.1, r2.1]; exact Pr_cg _
theorem brows_cg {k : ℕ} {w w' : St} (h : StCg k w w') (K : ℕ) (i : Fin 7) : Cg k (w.ba.rows K epr i) (w'.ba.rows K epr i) := by
  obtain ⟨Y, y1, y2⟩ := ba_pair h
  have r1 := BA.rows_map (P1 k) K Y ⟨(epr, epr), Cg.refl k _⟩ i
  have r2 := BA.rows_map (P2 k) K Y ⟨(epr, epr), Cg.refl k _⟩ i
  rw [y1] at r1; rw [y2] at r2
  intro j hj
  exact (congrArg (PowerSeries.coeff j) r1).trans ((Pr_cg _ j hj).trans (congrArg (PowerSeries.coeff j) r2).symm)

/-! ### Coefficientwise operators -/

def sM : Mu Fld →ₐ[ℝ] Mu Fld :=
  { PowerSeries.map (sw : Fld →+* Fld) with
    commutes' := fun c => by
      show PowerSeries.map (sw : Fld →+* Fld) _ = _
      rw [PowerSeries.algebraMap_apply, PowerSeries.map_C]; congr 1; exact sw.commutes c }
@[simp] theorem coeff_sM (F : Mu Fld) (k : ℕ) : PowerSeries.coeff k (sM F) = sw (PowerSeries.coeff k F) := PowerSeries.coeff_map _ _ _
def dM : Mu Fld →ₗ[ℝ] Mu Fld where
  toFun F := mc dl F
  map_add' F G := by ext1 k; simp
  map_smul' c F := by ext1 k; simp
@[simp] theorem coeff_dM (F : Mu Fld) (k : ℕ) : PowerSeries.coeff k (dM F) = dl (PowerSeries.coeff k F) := coeff_mc (⇑dl) F k
theorem dM_leib (F G : Mu Fld) : dM (F * G) = dM F * G + F * dM G := by
  ext1 k
  rw [coeff_dM, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [dl_leib, coeff_dM, coeff_dM]
theorem sM_K0 (a : Fld) : sM (K0 a) = K0 (sw a) := PowerSeries.map_C _ _
theorem dM_K0 (a : Fld) : dM (K0 a) = K0 (dl a) := by
  ext1 k; rw [coeff_dM, PowerSeries.coeff_C, PowerSeries.coeff_C]; split_ifs <;> simp
theorem sM_mc {φ ψ : Fld → Fld} (h : ∀ F, sw (φ F) = ψ (sw F)) (F : Mu Fld) : sM (mc φ F) = mc ψ (sM F) := by
  ext1 k; rw [coeff_sM, coeff_mc, coeff_mc, coeff_sM, h]
theorem dl_alg (c : ℝ) : dl (algebraMap ℝ Fld c) = 0 := Fld_ext fun a b => by
  rw [cf_dl]; show _ * cf (algebraMap ℝ FR c) a b = cf 0 a b
  rw [cf_alg, cf_zero]; split_ifs with h
  · rw [h.1, h.2]; simp
  · rw [mul_zero]
/-- Series with real coefficients. -/
theorem real_co {F : Mu Fld} (h : ∃ f : Mu ℝ, F = mc (algebraMap ℝ Fld) f) : sM F = F ∧ dM F = 0 := by
  obtain ⟨f, rfl⟩ := h
  constructor
  · ext1 k; rw [coeff_sM, coeff_mc]; exact sw.commutes _
  · ext1 k; rw [coeff_dM, coeff_mc, dl_alg]; rfl
theorem mc_alg (f : Mu ℝ) : mc (algebraMap ℝ Fld) f = PowerSeries.map (algebraMap ℝ Fld) f := by ext1 k; rw [coeff_mc, PowerSeries.coeff_map]
theorem eps_co : (eps : Mu Fld) = mc (algebraMap ℝ Fld) eps := by
  rw [mc_alg]; simp [eps, epr, mu]
theorem epr_co : (epr : Mu Fld) = mc (algebraMap ℝ Fld) epr := by
  rw [mc_alg]; simp [epr, mu]
theorem csM_co : (csM : Mu Fld) = mc (algebraMap ℝ Fld) csM := by
  rw [mc_alg]; simp [csM, mu]
theorem cF_co (c : ℝ) : cF c = mc (algebraMap ℝ Fld) (K0 c) := by rw [mc_alg]; simp [cF]
theorem sM_cF (c : ℝ) : sM (cF c) = cF c := (real_co ⟨_, cF_co c⟩).1
theorem dM_cF (c : ℝ) : dM (cF c) = 0 := (real_co ⟨_, cF_co c⟩).2

/-- Fields that vanish on `S` at every order. -/
def JM : Ideal (Mu Fld) where
  carrier := {F | ∀ k, PowerSeries.coeff k F ∈ IS}
  add_mem' h h' k := by rw [map_add]; exact IS.add_mem (h k) (h' k)
  zero_mem' k := by rw [map_zero]; exact IS.zero_mem
  smul_mem' c F h k := by
    rw [smul_eq_mul, PowerSeries.coeff_mul]; exact IS.sum_mem fun p _ => IS.mul_mem_left _ (h _)

theorem sw_IS {F : Fld} (h : F ∈ IS) : sw F ∈ IS := fun d => by rw [rS_sw]; exact h _
theorem dl_IS {F : Fld} (h : F ∈ IS) : dl F ∈ IS := fun d => by rw [rS_dl, h d, mul_zero]
theorem sM_JM {F : Mu Fld} (h : F ∈ JM) : sM F ∈ JM := fun k => by rw [coeff_sM]; exact sw_IS (h k)
theorem dM_JM {F : Mu Fld} (h : F ∈ JM) : dM F ∈ JM := fun k => by rw [coeff_dM]; exact dl_IS (h k)
theorem sM_dM (F : Mu Fld) : sM (dM F) = -dM (sM F) := by ext1 k; rw [coeff_sM, coeff_dM, map_neg, coeff_dM, coeff_sM, sw_dl]
theorem TTi : K0 (et ^ 2) * K0 (ze ^ 2) - 1 ∈ JM := fun k => by
  rw [← map_mul, ← map_one (PowerSeries.C (R := Fld)), ← map_sub, PowerSeries.coeff_C]
  split_ifs
  · intro d; show rL d _ = 0
    rw [map_sub, rL_et2]
    have := rL_ze2 (d - 2) 1
    rw [mul_one] at this; rw [this, sub_add_cancel, sub_self]
  · exact IS.zero_mem

/-- Even total degree. -/
def evA : Subalgebra ℝ Fld where
  carrier := {F | ∀ a b, Odd (a + b) → cf F.1 a b = 0}
  mul_mem' := by
    intro F G hF hG a b h
    show cf (F.1 * G.1) a b = 0
    rw [cf_mul]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    rcases Nat.even_or_odd (q.1 + p.1) with h3 | h3
    · have : Odd (q.2 + p.2) := by
        rw [← h1, ← h2] at h
        rw [Nat.odd_iff] at h ⊢; rw [Nat.even_iff] at h3; omega
      rw [hG _ _ this, mul_zero]
    · rw [hF _ _ h3, zero_mul]
  add_mem' := by
    intro F G hF hG a b h
    show cf (F.1 + G.1) a b = 0
    rw [cf_add, hF _ _ h, hG _ _ h, add_zero]
  algebraMap_mem' := by
    intro c a b h
    show cf (algebraMap ℝ FR c) a b = 0
    rw [cf_alg, ite_eq_right]
    rintro ⟨rfl, rfl⟩; simp at h
theorem ev_sym {F : Fld} (h : Sym F) : F ∈ evA := h.2
theorem ev_rL {F : Fld} (h : F ∈ evA) {d : ℤ} (hd : Odd d) : rL d F = 0 := by
  rw [rL_def]; rw [Int.odd_iff] at hd
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [rS_nat]
    have h1 : ∀ a, cf F.1 a (a + n) = 0 := fun a => h _ _ (by rw [Nat.odd_iff]; omega)
    simp only [h1]; simp
  · rw [rS_neg]
    have h1 : ∀ a, cf F.1 (a + n) a = 0 := fun a => h _ _ (by rw [Nat.odd_iff]; omega)
    simp only [h1]; simp
theorem ev_V {F : Fld} (h : F ∈ evA) : V F ∈ evA := fun a b hab => by rw [cf_V, h a b hab, mul_zero]
theorem ev_Vb {F : Fld} (h : F ∈ evA) : Vb F ∈ evA := fun a b hab => by rw [cf_Vb, h a b hab, mul_zero]
theorem ev_hs (F : Fld) : hsL F ∈ evA := fun a b hab => by
  show cf (hsR F.1) a b = 0
  rw [hsR, cf_mkF, ite_eq_right, ite_eq_right]
  · rintro ⟨rfl, h⟩; rw [Nat.odd_iff] at hab; rw [Nat.even_iff] at h; omega
  · rintro ⟨rfl, h⟩; rw [Nat.odd_iff] at hab; rw [Nat.even_iff] at h; omega
/-- `dv` maps odd fields to even ones. -/
theorem ev_dv {G : Fld} (h : ∀ a b, Even (a + b) → cf G.1 a b = 0) : dv G ∈ evA := fun a b hab => by
  show cf (dvR G.1) a b = 0
  rw [dvR, cf_mkF, Finset.sum_eq_zero, mul_zero]
  intro i hi
  have := Finset.mem_range.1 hi
  rw [Nat.odd_iff] at hab
  rw [h _ _ (by rw [Nat.even_iff]; omega), h _ _ (by rw [Nat.even_iff]; omega), sub_zero]
theorem od_et {F : Fld} (h : F ∈ evA) (a b : ℕ) (hab : Even (a + b)) : cf (et * F).1 a b = 0 := by
  rw [cf_et_mul']; split_ifs with hb
  · rfl
  · rw [Nat.even_iff] at hab; exact h _ _ (by rw [Nat.odd_iff]; omega)
theorem od_ze {F : Fld} (h : F ∈ evA) (a b : ℕ) (hab : Even (a + b)) : cf (ze * F).1 a b = 0 := by
  rw [cf_ze_mul']; split_ifs with hb
  · rfl
  · rw [Nat.even_iff] at hab; exact h _ _ (by rw [Nat.odd_iff]; omega)
theorem ev_ze2 : ze ^ 2 ∈ evA := fun a b hab => by
  rw [pow_two, cf_ze_mul', cf_ze]; rw [Nat.odd_iff] at hab
  split_ifs with h1 h2 <;> first | rfl | omega
theorem ev_et2 : et ^ 2 ∈ evA := fun a b hab => by
  rw [pow_two, cf_et_mul', cf_et]; rw [Nat.odd_iff] at hab
  split_ifs with h1 h2 <;> first | rfl | omega
theorem ev_rh : rhF ∈ evA := fun a b hab => by
  rw [rhF, cf_ze_mul', cf_et]; rw [Nat.odd_iff] at hab
  split_ifs with h1 h2 <;> first | rfl | omega
theorem ev_z (p : ℝ[X]) : aeval (ze ^ 2) p ∈ evA :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 ev_ze2) (aeval_mem_adjoin_singleton ℝ (ze ^ 2))
theorem ev_n (p : ℝ[X]) : aeval (et ^ 2) p ∈ evA :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 ev_et2) (aeval_mem_adjoin_singleton ℝ (et ^ 2))
/-- Even at every order. -/
def EvM : Subalgebra ℝ (Mu Fld) where
  carrier := {F | ∀ k, PowerSeries.coeff k F ∈ evA}
  mul_mem' h h' k := by rw [PowerSeries.coeff_mul]; exact evA.sum_mem fun p _ => evA.mul_mem (h _) (h' _)
  add_mem' h h' k := by rw [map_add]; exact evA.add_mem (h k) (h' k)
  algebraMap_mem' c k := by
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]; split_ifs
    · exact evA.algebraMap_mem c
    · exact evA.zero_mem
theorem evM_K0 {a : Fld} (h : a ∈ evA) : K0 a ∈ EvM := fun k => by
  rw [PowerSeries.coeff_C]; split_ifs
  · exact h
  · exact evA.zero_mem
theorem evM_co (f : Mu ℝ) : mc (algebraMap ℝ Fld) f ∈ EvM := fun k => by rw [coeff_mc]; exact evA.algebraMap_mem _
theorem evM_cF (c : ℝ) : cF c ∈ EvM := by rw [cF_co]; exact evM_co _

/-! ### The harmonic part -/

section harm

variable (w : St)

theorem sM_hz : sM w.hz = w.hn := by ext1 k; rw [coeff_sM, St.hz, St.hn, coeff_mc, coeff_mc, sw_z]
theorem sM_hn : sM w.hn = w.hz := by ext1 k; rw [coeff_sM, St.hz, St.hn, coeff_mc, coeff_mc, sw_n]
theorem ev_hz : w.hz ∈ EvM := fun k => by rw [St.hz, coeff_mc]; exact ev_z _
theorem ev_hn : w.hn ∈ EvM := fun k => by rw [St.hn, coeff_mc]; exact ev_n _
theorem Dz_hz : mc Dz (K0 ze * w.hz) = w.hz + mc V w.hz := by
  ext1 k; rw [coeff_mc, PowerSeries.coeff_C_mul, Dz_ze_mul, map_add, coeff_mc]
theorem Dn_hn : mc Dn (K0 et * w.hn) = w.hn + mc Vb w.hn := by
  have := congrArg sM (Dz_hz w)
  rwa [sM_mc sw_Dz, map_mul, sM_K0, sw_ze, sM_hz, map_add, sM_hz, sM_mc sw_V, sM_hz] at this
theorem dM_hz : dM w.hz = mc V w.hz := by
  ext1 k; rw [coeff_dM, coeff_mc, St.hz, coeff_mc]; show V _ - Vb _ = _; rw [Vb_z, sub_zero]
theorem sM_bhh : sM w.bhh = w.bhh := by ext1 k; rw [coeff_sM, St.bhh, coeff_mc, sw_dv]
theorem sM_uh : sM w.uh = w.uh := by
  rw [St.uh, St.Fh, map_mul, map_mul, map_add, sM_hz, sM_hn, sM_cF, sM_K0, rhF, map_mul, sw_ze, sw_et, mul_comm et ze, add_comm w.hn]
theorem sM_kah : sM w.kah = w.kah := by
  rw [St.kah, map_mul, map_add, sM_cF, sM_mc sw_Dz, sM_mc sw_Dn, map_mul, map_mul, sM_K0, sM_K0, sw_ze, sw_et, sM_hz, sM_hn, add_comm]
theorem ev_bhh : w.bhh ∈ EvM := fun k => by
  rw [St.bhh, coeff_mc]
  refine ev_dv fun a b hab => ?_
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  show cf ((et * _ : Fld).1 - (ze * _ : Fld).1) a b = 0
  rw [cf_sub, od_et (ev_hn w k) a b hab, od_ze (ev_hz w k) a b hab, sub_zero]
theorem evM_V {F : Mu Fld} (h : F ∈ EvM) : mc V F ∈ EvM := fun k => by rw [coeff_mc]; exact ev_V (h k)
theorem evM_Vb {F : Mu Fld} (h : F ∈ EvM) : mc Vb F ∈ EvM := fun k => by rw [coeff_mc]; exact ev_Vb (h k)
theorem ev_uh : w.uh ∈ EvM := EvM.mul_mem (evM_cF _) (EvM.mul_mem (evM_K0 ev_rh) (EvM.add_mem (ev_hz w) (ev_hn w)))
theorem ev_kah : w.kah ∈ EvM := by
  rw [St.kah, Dz_hz, Dn_hn]
  exact EvM.mul_mem (evM_cF _) (EvM.add_mem (EvM.add_mem (ev_hz w) (evM_V (ev_hz w))) (EvM.add_mem (ev_hn w) (evM_Vb (ev_hn w))))

end harm

/-! ### The relations on `S` -/

section rel

variable {w : St} (h : StS w)
include h

theorem sM_of {F : Mu Fld} (hF : ∀ k, Sym (PowerSeries.coeff k F)) : sM F = F := by ext1 k; rw [coeff_sM, sw_sym (hF k)]
theorem sM_V {F : Mu Fld} (hF : sM F = F) : sM (mc V F) = mc V F - dM F := by
  ext1 k
  have := congrArg (PowerSeries.coeff k) hF
  rw [coeff_sM] at this
  rw [coeff_sM, map_sub, coeff_mc, coeff_dM, sw_V, this]
  show _ = V _ - (V _ - Vb _); ring
theorem q_bS : sM w.bS - w.bS ∈ JM := fun k => by
  rw [map_sub, coeff_sM, St.bS, coeff_mc]; exact r_bS (h.bs k) (h.bS k)
theorem q_hs : sM w.hs - K0 (ze ^ 2) * w.hs ∈ JM := fun k => by
  rw [map_sub, coeff_sM, PowerSeries.coeff_C_mul, St.hs, coeff_mc, St.bS, coeff_mc]; exact r_hs (h.bs k) (h.bS k)
theorem q_dhs : dM w.hs - ((1 - K0 (et ^ 2)) * w.bS - w.hs) ∈ JM := fun k => by
  rw [map_sub, map_sub, coeff_dM, sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul, St.hs, coeff_mc, St.bS, coeff_mc]
  have := r_dhs (h.bs k) (h.bS k)
  rwa [sub_mul, one_mul] at this
theorem K0two : (K0 (2 : Fld) : Mu Fld) = 2 := map_ofNat _ 2
theorem K0neg (a : Fld) : K0 (-a) = -K0 a := map_neg (PowerSeries.C) a
theorem K0mul (a b : Fld) : K0 (a * b) = K0 a * K0 b := map_mul (PowerSeries.C) a b
theorem dl_et2 : dl (et ^ 2) = -(2 * et ^ 2) := by
  have : dl et = -et := Fld_ext fun a b => by
    rw [cf_dl]; show _ = cf (-et.1) a b; rw [cf_neg, cf_et]; split_ifs with h
    · rw [h.1, h.2]; simp
    · simp
  rw [pow_two, dl_leib, this]; ring
theorem dl_ze2 : dl (ze ^ 2) = 2 * ze ^ 2 := by
  have : dl ze = ze := Fld_ext fun a b => by
    rw [cf_dl, cf_ze]; split_ifs with h
    · rw [h.1, h.2]; simp
    · simp
  rw [pow_two, dl_leib, this]; ring

theorem srel : SRel w.ba sM dM JM := by
  have hal := sM_of h h.al
  have huu : sM w.uu = w.uu := by rw [St.uu, map_add, sM_uh, sM_of h h.vs]
  have p1 : sM w.ba.p1' - w.ba.p2' ∈ JM := by
    show sM (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w.hz + w.hs) - (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + w.hn + K0 (ze ^ 2) * w.hs) ∈ JM
    rw [map_add, map_add, map_add, map_mul, sM_cF, sM_cF, sM_K0, map_pow, sw_et, sM_hz]
    convert q_hs h using 1; ring
  have q1 : sM w.ba.q1' - w.ba.q2' ∈ JM := by
    show sM (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * w.hz) + (1 - K0 (et ^ 2)) * w.bS)
      - (cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * w.hn) + (1 - K0 (ze ^ 2)) * w.bS) ∈ JM
    rw [map_add, map_add, map_sub, map_mul, map_mul, map_sub, map_one, sM_cF, sM_cF, sM_K0, map_pow, sw_et, sM_mc sw_Dz, map_mul, sM_K0, sw_ze, sM_hz]
    convert JM.mul_mem_left (1 - K0 (ze ^ 2)) (q_bS h) using 1; ring
  have dp1 : dM w.ba.p1' - (w.ba.q1' - w.ba.p1') ∈ JM := by
    show dM (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w.hz + w.hs) - ((cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * w.hz)
      + (1 - K0 (et ^ 2)) * w.bS) - (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w.hz + w.hs)) ∈ JM
    rw [map_add, map_add, map_add, dM_leib, dM_cF, dM_cF, dM_K0, dl_et2 h, dM_hz, Dz_hz, K0neg h, K0mul h, K0two h]
    convert q_dhs h using 1; ring
  constructor
  · exact dM_leib
  · exact real_co ⟨_, eps_co⟩
  · constructor
    · show sM (K0 (et ^ 2)) = K0 (ze ^ 2); rw [sM_K0, map_pow, sw_et]
    · show sM (K0 (ze ^ 2)) = K0 (et ^ 2); rw [sM_K0, map_pow, sw_ze]
  · constructor
    · show dM (K0 (et ^ 2)) = -2 * K0 (et ^ 2); rw [dM_K0, dl_et2 h, K0neg h, K0mul h, K0two h]; ring
    · show dM (K0 (ze ^ 2)) = 2 * K0 (ze ^ 2); rw [dM_K0, dl_ze2 h, K0mul h, K0two h]
  · refine ⟨p1, ?_⟩
    show sM (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + w.hn + K0 (ze ^ 2) * w.hs) - (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w.hz + w.hs) ∈ JM
    rw [map_add, map_add, map_add, map_mul, map_mul, sM_cF, sM_cF, sM_K0, map_pow, sw_ze, sM_hn]
    convert JM.add_mem (JM.mul_mem_left (K0 (et ^ 2)) (q_hs h)) (JM.mul_mem_left w.hs TTi) using 1; ring
  · refine ⟨q1, ?_⟩
    show sM (cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * w.hn) + (1 - K0 (ze ^ 2)) * w.bS)
      - (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * w.hz) + (1 - K0 (et ^ 2)) * w.bS) ∈ JM
    rw [map_add, map_add, map_sub, map_mul, map_mul, map_sub, map_one, sM_cF, sM_cF, sM_K0, map_pow, sw_ze, sM_mc sw_Dn, map_mul, sM_K0, sw_et, sM_hn]
    convert JM.mul_mem_left (1 - K0 (et ^ 2)) (q_bS h) using 1; ring
  · refine ⟨dp1, ?_⟩
    have a1 := sM_JM dp1
    have a2 := dM_JM p1
    rw [map_sub, map_sub, sM_dM] at a1
    rw [map_sub] at a2
    have := JM.sub_mem (JM.sub_mem (JM.sub_mem (JM.neg_mem a1) a2) q1) (JM.neg_mem p1)
    convert this using 1; ring
  · refine ⟨sM_of h h.rr, sM_bhh w, huu, ?_, hal, sM_of h h.Xs, (real_co ⟨_, rfl⟩).1⟩
    show sM (w.kah + w.ks) = w.kah + w.ks; rw [map_add, sM_kah, sM_of h h.ks]
  · refine ⟨sM_V h hal, sM_V h huu, ?_⟩
    show sM (mc V w.bhh + w.bS) - (mc V w.bhh + w.bS - dM w.bhh) ∈ JM
    rw [map_add, sM_V h (sM_bhh w)]
    convert q_bS h using 1; ring

/-- The rows on `S` are even. -/
theorem brow_even (K : ℕ) (i : Fin 7) : w.ba.rows K epr i ∈ EvM := by
  have hT : K0 (et ^ 2) ∈ EvM := evM_K0 ev_et2
  have hTi : K0 (ze ^ 2) ∈ EvM := evM_K0 ev_ze2
  have hbS : w.bS ∈ EvM := fun k => by rw [St.bS, coeff_mc]; exact ev_V (ev_sym (h.bs k))
  have hhs : w.hs ∈ EvM := fun k => by rw [St.hs, coeff_mc]; exact ev_hs _
  have huu : w.uu ∈ EvM := EvM.add_mem (ev_uh w) fun k => ev_sym (h.vs k)
  have hal : w.al ∈ EvM := fun k => ev_sym (h.al k)
  have a1 : (eps : Mu Fld) ∈ EvM := by rw [eps_co]; exact evM_co _
  have a2 : (csM : Mu Fld) ∈ EvM := by rw [csM_co]; exact evM_co _
  have a3 : (epr : Mu Fld) ∈ EvM := by rw [epr_co]; exact evM_co _
  have q1 : mc Dz (K0 ze * w.hz) ∈ EvM := by rw [Dz_hz]; exact EvM.add_mem (ev_hz w) (evM_V (ev_hz w))
  have q2 : mc Dn (K0 et * w.hn) ∈ EvM := by rw [Dn_hn]; exact EvM.add_mem (ev_hn w) (evM_Vb (ev_hn w))
  let Y : BA EvM := ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, hT⟩, ⟨_, hTi⟩,
    ⟨_, EvM.add_mem (EvM.add_mem (EvM.add_mem (evM_cF (3 / 4)) (EvM.mul_mem (evM_cF (1 / 4)) hT)) (ev_hz w)) hhs⟩,
    ⟨_, EvM.add_mem (EvM.add_mem (EvM.add_mem (evM_cF (3 / 4)) (EvM.mul_mem (evM_cF (1 / 4)) hTi)) (ev_hn w)) (EvM.mul_mem hTi hhs)⟩,
    ⟨_, EvM.add_mem (EvM.add_mem (EvM.sub_mem (evM_cF (3 / 4)) (EvM.mul_mem (evM_cF (1 / 4)) hT)) q1) (EvM.mul_mem (EvM.sub_mem EvM.one_mem hT) hbS)⟩,
    ⟨_, EvM.add_mem (EvM.add_mem (EvM.sub_mem (evM_cF (3 / 4)) (EvM.mul_mem (evM_cF (1 / 4)) hTi)) q2) (EvM.mul_mem (EvM.sub_mem EvM.one_mem hTi) hbS)⟩,
    ⟨w.rr, fun k => ev_sym (h.rr k)⟩, ⟨_, ev_bhh w⟩, ⟨_, EvM.add_mem (evM_V (ev_bhh w)) hbS⟩, ⟨_, huu⟩, ⟨_, evM_V huu⟩,
    ⟨_, EvM.add_mem (ev_kah w) fun k => ev_sym (h.ks k)⟩, ⟨_, hal⟩, ⟨_, evM_V hal⟩, ⟨w.Xs, fun k => ev_sym (h.Xs k)⟩, ⟨_, evM_co w.th⟩⟩
  have hY : Y.map EvM.val = w.ba := rfl
  have := BA.rows_map EvM.val K Y ⟨epr, a3⟩ i
  rw [hY] at this
  rw [show w.ba.rows K epr i = _ from this]
  exact (Y.rows K ⟨epr, a3⟩ i).2

end rel

/-! ### Cancelling `e` -/

theorem epr_unit : IsUnit (epr : Mu Fld) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have : PowerSeries.constantCoeff (epr : Mu Fld) = algebraMap ℝ Fld (5 / 8) := by
    simp [epr, mu]
  rw [this]
  exact (IsUnit.mk0 (5 / 8 : ℝ) (by norm_num)).map (algebraMap ℝ Fld)
theorem mu_cancel {F : Mu Fld} (h : mu * F ∈ JM) : F ∈ JM := fun k => by
  have := h (k + 1)
  rwa [mu, PowerSeries.coeff_succ_X_mul] at this
theorem eps_cancel {F : Mu Fld} (h : eps * F ∈ JM) : F ∈ JM := by
  obtain ⟨u, hu⟩ := epr_unit
  refine mu_cancel (mu_cancel ?_)
  have := JM.mul_mem_left (↑u⁻¹ : Mu Fld) h
  convert this using 1
  rw [eps, ← hu]
  have h2 : (↑u⁻¹ : Mu Fld) * ↑u = 1 := u.inv_mul
  linear_combination (-(mu ^ 2 * F)) * h2
theorem eps_cancel' (n : ℕ) {F : Mu Fld} (h : eps ^ n * F ∈ JM) : F ∈ JM := by
  induction n with
  | zero => rwa [pow_zero, one_mul] at h
  | succ n ih => rw [pow_succ', mul_assoc] at h; exact ih (eps_cancel h)
theorem low_mem {n : ℕ} {G : Mu Fld} (c : Mu Fld) (h : ∀ j < n, PowerSeries.coeff j G ∈ IS) : PowerSeries.coeff n (eps * c * G) ∈ IS := by
  rw [eps, mul_assoc, mul_assoc, mu, PowerSeries.coeff_X_pow_mul']
  split_ifs with hn
  · rw [← mul_assoc, PowerSeries.coeff_mul]
    refine IS.sum_mem fun p hp => IS.mul_mem_left _ (h _ ?_)
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega
  · exact IS.zero_mem
theorem eps_zero {n m : ℕ} (h : n < 2 * m) (c : Mu Fld) : PowerSeries.coeff n (eps ^ m * c) = 0 := by
  rw [eps, mul_pow, ← pow_mul, mul_assoc, mu, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

theorem mk_pair {φ ψ : Fld} (h1 : sw φ - φ ∈ IS) (h2 : ψ - sw ψ - dl φ ∈ IS) (h3 : φ ∈ evA) (h4 : ψ ∈ evA) : Pair φ ψ := by
  refine ⟨⟨fun d => ?_, fun d hd => ev_rL h3 hd⟩, fun d => ?_, fun d hd => ev_rL h4 hd⟩
  · have := h1 d
    change rL d _ = 0 at this
    rw [map_sub, rL_def, rS_sw, rL_def] at this; linarith
  · have := h2 d
    change rL d _ = 0 at this
    rw [map_sub, map_sub, rL_def, rL_def, rL_def, rS_sw, rS_dl] at this; linarith
theorem mk_sys {φ : Fld} (h1 : sw φ - φ ∈ IS) (h3 : φ ∈ evA) : SyS φ := by
  refine ⟨fun d => ?_, fun d hd => ev_rL h3 hd⟩
  have := h1 d
  change rL d _ = 0 at this
  rw [map_sub, rL_def, rS_sw, rL_def] at this; linarith

/-- `J`-membership from an equation in the quotient. -/
theorem jm_of {a b : Mu Fld} (h : Ideal.Quotient.mkₐ ℝ JM a = Ideal.Quotient.mkₐ ℝ JM b) : a - b ∈ JM := by
  refine qmem ?_; rw [map_sub, h, sub_self]

theorem dval3 {w : St} (K : ℕ) : eps ^ 3 * w.ba.rows K epr 3 = (w.ba.rowF K).eval eps ∧ eps ^ 3 * w.ba.rows K epr 4 = (w.ba.rowVF K).eval eps ∧
    eps ^ 2 * w.ba.rows K epr 5 = (w.ba.rowκ K).eval eps := by
  have h1 := b_rowF (x := w.ba) (K := K); have h2 := b_rowVF (x := w.ba) (K := K); have h3 := b_rowκ (x := w.ba) (K := K)
  refine ⟨dval_mul 3 _ _ fun j hj => ?_, dval_mul 3 _ _ fun j hj => ?_, dval_mul 2 _ _ fun j hj => ?_⟩
  · interval_cases j; exacts [h1.1, h1.2.1, h1.2.2.1]
  · interval_cases j; exacts [h2.1, h2.2.1, h2.2.2.1]
  · interval_cases j; exacts [h3.1, h3.2.1]

/-- Symmetry of the rows on `S`, for a symmetric state. -/
theorem sys_rows {w : St} (h : StS w) (K : ℕ) : sM (w.ba.rows K epr 0) - w.ba.rows K epr 0 ∈ JM ∧ sM (w.ba.rows K epr 3) - w.ba.rows K epr 3 ∈ JM ∧
    sM (w.ba.rows K epr 5) - w.ba.rows K epr 5 ∈ JM ∧ sM (w.ba.rows K epr 6) - w.ba.rows K epr 6 ∈ JM := by
  have H := srel h
  obtain ⟨d3, -, d5⟩ := dval3 (w := w) K
  have he : sM eps = eps := (real_co ⟨_, eps_co⟩).1
  refine ⟨jm_of (s_r0 H), eps_cancel' 3 ?_, eps_cancel' 2 ?_, ?_⟩
  · have := jm_of (s_F H K)
    change sM ((w.ba.rowF K).eval eps) - (w.ba.rowF K).eval eps ∈ JM at this
    rw [← d3, map_mul, map_pow, he] at this
    convert this using 1; ring
  · have := jm_of (s_κ H K)
    change sM ((w.ba.rowκ K).eval eps) - (w.ba.rowκ K).eval eps ∈ JM at this
    rw [← d5, map_mul, map_pow, he] at this
    convert this using 1; ring
  · rw [s_p H K epr (real_co ⟨_, epr_co⟩).1, sub_self]; exact JM.zero_mem

/-- `Z = 1 + O(e²)`. -/
theorem Z_one (x : BA (Mu Fld)) : ∃ z : Mu Fld, x.Z.eval x.e = 1 + x.e ^ 2 * z := by
  refine ⟨4 * x.rr + 2 * x.e ^ 2 * x.rr ^ 2 + algebraMap ℝ (Mu Fld) (Spin.j ^ 2 - 1) - x.p1' - x.p2' - x.e ^ 2 * (x.p1' * x.p2'), ?_⟩
  rw [e_Z, e_ro]; ring

/-- Compatibility of the rows on `S`, for a symmetric state whose rows vanish on `S` below order `n`. -/
theorem pair_rows {w : St} (h : StS w) (n K : ℕ) (hK : n + 1 ≤ K)
    (hb : ∀ k < n, ∀ i, PowerSeries.coeff k (w.ba.rows K epr i) ∈ IS) :
    Pair (PowerSeries.coeff n (w.ba.rows K epr 1)) (PowerSeries.coeff n (w.ba.rows K epr 2)) ∧
    Pair (PowerSeries.coeff n (w.ba.rows K epr 3 + w.ba.rows K epr 0))
      (PowerSeries.coeff n (w.ba.rows K epr 4 + cF (1 / 2) * w.ba.rows K epr 0)) := by
  have H := srel h
  obtain ⟨s0, s3, -, -⟩ := sys_rows h K
  obtain ⟨d3, d4, -⟩ := dval3 (w := w) K
  have he : sM eps = eps := (real_co ⟨_, eps_co⟩).1
  have he' : dM eps = 0 := (real_co ⟨_, eps_co⟩).2
  have ev := brow_even h K
  have low : ∀ i, ∀ j < n, PowerSeries.coeff j (dM (w.ba.rows K epr i)) ∈ IS := fun i j hj => by rw [coeff_dM]; exact dl_IS (hb j hj i)
  constructor
  · refine mk_pair ?_ ?_ (ev 1 n) (ev 2 n)
    · have := jm_of (s_α H) n
      rwa [map_sub, coeff_sM] at this
    · have a1 := id_α H
      obtain ⟨z, hz⟩ := Z_one w.ba
      have a2 : (w.ba.rowVα.eval w.ba.e - sM (w.ba.rowVα.eval w.ba.e)) - (w.ba.ro.eval w.ba.e * w.ba.Z.eval w.ba.e * dM (w.ba.rowα.eval w.ba.e)
          - w.ba.e ^ 2 * (2 * w.ba.ro.eval w.ba.e * w.ba.al * w.ba.E.eval w.ba.e + algebraMap ℝ (Mu Fld) Spin.j * w.ba.Q.eval w.ba.e ^ 2) * dM (w.ba.rowr.eval w.ba.e)) ∈ JM := by
        refine jm_of ?_
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, AlgHom.commutes] at a1 ⊢
        exact a1
      replace a2 := a2 n
      rw [hz, e_ro] at a2
      change PowerSeries.coeff n ((w.ba.rows K epr 2 - sM (w.ba.rows K epr 2)) - ((1 + eps ^ 2 * w.ba.rr) * (1 + eps ^ 2 * z) * dM (w.ba.rows K epr 1)
        - eps ^ 2 * (2 * (1 + eps ^ 2 * w.ba.rr) * w.ba.al * w.ba.E.eval eps + algebraMap ℝ (Mu Fld) Spin.j * w.ba.Q.eval eps ^ 2)
          * dM (w.ba.rows K epr 0))) ∈ IS at a2
      have a3 := low_mem (eps * (w.ba.rr + z + eps ^ 2 * w.ba.rr * z)) (low 1)
      have a4 := low_mem (eps * (2 * (1 + eps ^ 2 * w.ba.rr) * w.ba.al * w.ba.E.eval eps + algebraMap ℝ (Mu Fld) Spin.j * w.ba.Q.eval eps ^ 2)) (low 0)
      have a5 := IS.sub_mem (IS.add_mem a2 a3) a4
      rw [← map_add, ← map_sub] at a5
      have a6 : PowerSeries.coeff n (w.ba.rows K epr 2 - sM (w.ba.rows K epr 2) - dM (w.ba.rows K epr 1)) ∈ IS := by
        convert a5 using 2; ring
      rwa [map_sub, map_sub, coeff_sM, coeff_dM] at a6
  · have e1 : PowerSeries.coeff n (w.ba.rows K epr 3 + w.ba.rows K epr 0) ∈ evA := EvM.add_mem (ev 3) (ev 0) n
    have e2 : PowerSeries.coeff n (w.ba.rows K epr 4 + cF (1 / 2) * w.ba.rows K epr 0) ∈ evA :=
      EvM.add_mem (ev 4) (EvM.mul_mem (evM_cF _) (ev 0)) n
    refine mk_pair ?_ ?_ e1 e2
    · have := JM.add_mem s3 s0 n
      rw [← coeff_sM, ← map_sub]
      convert this using 2; rw [map_add]; ring
    · have a1 := id_F H K
      set e : Mu Fld := eps
      set u := w.ba.u
      set ro := w.ba.ro.eval w.ba.e with hro
      set Z : Mu Fld := 2 * dM u * ((1 / (K + 2).factorial : ℝ) • (-2 + 2 * w.ba.e ^ 2 * u) ^ (K + 2)) * w.ba.D.eval w.ba.e * w.ba.Z.eval w.ba.e with hZ
      obtain ⟨z, hz⟩ := Z_one w.ba
      -- the exponential
      obtain ⟨W, hW⟩ : ∃ W : Mu Fld, (w.ba.Fs K).eval w.ba.e = 1 - 2 * w.ba.e + w.ba.e ^ 2 * W := by
        refine ⟨2 * w.ba.e * u + (1 / 2 : ℝ) • (-2 + 2 * w.ba.e ^ 2 * u) ^ 2
          + tE K (-2 * w.ba.e + 2 * w.ba.e ^ 3 * u) * (w.ba.e * (-2 + 2 * w.ba.e ^ 2 * u) ^ 3), ?_⟩
        rw [e_Fs, Ex, show (-2 * w.ba.e + 2 * w.ba.e ^ 3 * u) ^ 2 = w.ba.e ^ 2 * (-2 + 2 * w.ba.e ^ 2 * u) ^ 2 by ring, ← mul_smul_comm]
        ring
      have hr : ro = 1 + w.ba.e ^ 2 * w.ba.rr := e_ro
      obtain ⟨Y, hY⟩ : ∃ Y : Mu Fld, (w.ba.Fs K).eval w.ba.e * (2 * ro ^ 2 + 3 * w.ba.e * ro + w.ba.e ^ 2) - (2 * ro ^ 2 - w.ba.e ^ 2) =
          w.ba.e * (-1 + w.ba.e * Y) := by
        refine ⟨3 * w.ba.e * w.ba.rr + 1 - 4 * (2 * w.ba.e * w.ba.rr + w.ba.e ^ 3 * w.ba.rr ^ 2) - 6 * ro - 2 * w.ba.e + 1
          + W * (2 * ro ^ 2 + 3 * w.ba.e * ro + w.ba.e ^ 2), ?_⟩
        rw [hW, hr]; ring
      have a2 : (w.ba.rowVF K).eval w.ba.e - sM ((w.ba.rowVF K).eval w.ba.e) - (w.ba.Z.eval w.ba.e * dM ((w.ba.rowF K).eval w.ba.e)
          - w.ba.e ^ 2 * (w.ba.e * (-1 + w.ba.e * Y)) * dM (w.ba.rowr.eval w.ba.e) + w.ba.e ^ (K + 5) * Z) ∈ JM := by
        refine jm_of ?_
        rw [← hY]
        simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, AlgHom.commutes] at a1 ⊢
        exact a1
      rw [hz] at a2
      change (w.ba.rowVF K).eval eps - sM ((w.ba.rowVF K).eval eps) - ((1 + eps ^ 2 * z) * dM ((w.ba.rowF K).eval eps)
          - eps ^ 2 * (eps * (-1 + eps * Y)) * dM (w.ba.rows K epr 0) + eps ^ (K + 5) * Z) ∈ JM at a2
      rw [← d3, ← d4, map_mul, map_pow, he, dM_leib, H.p3, he', mul_zero, zero_mul, zero_add] at a2
      have a3 : w.ba.rows K epr 4 - sM (w.ba.rows K epr 4) - dM (w.ba.rows K epr 3) - dM (w.ba.rows K epr 0)
          + eps * Y * dM (w.ba.rows K epr 0) - eps * (eps * z) * dM (w.ba.rows K epr 3) - eps ^ (K + 2) * Z ∈ JM := by
        refine eps_cancel' 3 ?_
        convert a2 using 1; ring
      have a4 := IS.add_mem (IS.sub_mem (a3 n) (low_mem Y (low 0))) (low_mem (eps * z) (low 3))
      have a5 := IS.sub_mem a4 (JM.mul_mem_left (cF (1 / 2)) s0 n)
      rw [← coeff_sM, ← coeff_dM, ← map_sub, ← map_sub]
      rw [map_sub (PowerSeries.coeff n) _ (eps ^ (K + 2) * Z), eps_zero (by omega), sub_zero, ← map_sub, ← map_add, ← map_sub] at a5
      convert a5 using 2
      rw [map_add, map_add, map_mul, sM_cF]; ring

theorem rows_pair {t : ℝ} (b : Base t) (w : St) (ho : w.Over b) (n K : ℕ) (hw : w.Sol t n) (hw' : w.Adm (n + 1)) (hK : n + 1 ≤ K) :
    Pair (PowerSeries.coeff n (w.ba.rows K epr 1)) (PowerSeries.coeff n (w.ba.rows K epr 2)) ∧
    Pair (PowerSeries.coeff n (w.ba.rows K epr 3 + w.ba.rows K epr 0))
      (PowerSeries.coeff n (w.ba.rows K epr 4 + cF (1 / 2) * w.ba.rows K epr 0)) := by
  have c := brows_cg (trS_cg (n + 1) w) K
  have := pair_rows (trS_S hw') n K hK fun k hk i => by
    rw [← c i k (by omega)]; exact hw.bdy K (by omega) k hk i
  have c' : ∀ i, PowerSeries.coeff n (w.ba.rows K epr i) = PowerSeries.coeff n ((trS (n + 1) w).ba.rows K epr i) := fun i => c i n (by omega)
  have c4 : PowerSeries.coeff n (w.ba.rows K epr 4 + cF (1 / 2) * w.ba.rows K epr 0) =
      PowerSeries.coeff n ((trS (n + 1) w).ba.rows K epr 4 + cF (1 / 2) * (trS (n + 1) w).ba.rows K epr 0) := by
    rw [map_add, map_add, cF, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, c', c']
  rw [c4, map_add, c' 1, c' 2, c' 3, c' 0, ← map_add]
  exact this

end Formal1

end

end ExA

end KerrPerfectFluid
