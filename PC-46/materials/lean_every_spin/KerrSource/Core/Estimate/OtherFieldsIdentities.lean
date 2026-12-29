import KerrSource.Core.Estimate.Identities
import KerrSource.Core.Formal.FieldModes
import KerrSource.Core.Equation.CoreNorm

/-! # Exact identities for the estimates of the other unknowns -/

open Polynomial Set

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace Chain2

open Ids

theorem cF_num (n : ℕ) [n.AtLeastTwo] : cF (OfNat.ofNat n) = (OfNat.ofNat n : Mu Fld) := by rw [cF_eq]; exact map_ofNat _ n

/-! ## Laws -/

theorem cpl_add (E E' : Mu ℝ[X]) (s : Mu Fld) : cpl (E + E') s = cpl E s + cpl E' s := by
  ext k : 1
  rw [map_add, cpl, cpl, cpl, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, map_add]
theorem cpl_K0 (P : ℝ[X]) (s : Mu Fld) : cpl (K0 P) s = aeval s P := by
  ext k : 1
  rw [cpl, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · rw [K0, PowerSeries.coeff_zero_C, Nat.sub_zero]
  · intro i _ hi; rw [K0, PowerSeries.coeff_C, ite_eq_right hi, map_zero, map_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos k)) h
theorem cpl_zero (s : Mu Fld) : cpl 0 s = 0 := by
  have h := cpl_add 0 0 s
  rw [add_zero] at h; exact left_eq_add.1 h
/-- The operator of the law `Q`. -/
def qop (p : ℝ[X]) : ℝ[X] := X * scl (fun n => 1 / (n + 1)) p
theorem qop_add (p q : ℝ[X]) : qop (p + q) = qop p + qop q := by
  unfold qop scl
  rw [Polynomial.sum_add_index p q _ (fun i => by simp) (fun i a b => by rw [mul_add, map_add]), mul_add]
theorem qop_zero : qop 0 = 0 := by unfold qop scl; simp
theorem qop_C (r : ℝ) : qop (C r) = X * C r := by
  unfold qop scl; rw [Polynomial.sum_C_index (by simp)]; simp
theorem mc_qop (r : ℝ) (E : Mu ℝ[X]) : mc qop (K0 (C r) + E) = K0 (X * C r) + mc qop E := by
  ext k : 1
  rw [coeff_mc, map_add, map_add, qop_add, coeff_mc, K0, K0, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split
  · rw [qop_C]
  · rw [qop_zero]
theorem Q_eq (t : ℝ) (w : St) : (w.ia t).Q = cF (Analytic.lam t ^ 2 * Analytic.Amp t) * w.s + cpl (mc qop w.be) w.s := by
  show cpl (mc qop (w.Qp t)) w.s = _
  rw [St.Qp, mc_qop, cpl_add, cpl_K0, map_mul, aeval_X, aeval_C, cF_eq, mul_comm]

/-! ## The explicit fields -/

local macro "k0" : tactic => `(tactic| (simp only [K0, cF, map_sub, map_add, map_mul, map_pow, C_alg]))

theorem be1_K : be1 = K0 (algebraMap ℝ Fld (3 / 4) * rhF - algebraMap ℝ Fld (1 / 4) * rhF ^ 2) := by rw [be1]; k0
theorem La4_be1 : mc (La 4) be1 = 6 - 6 * K0 rhF := by
  rw [be1_K, mcK, map_sub, D_alg, D_alg, La_rh, La_rh2]
  simp only [K0, map_sub, map_mul, C_alg]; algebra
theorem La2_be1 : 2 * mc (La 2) be1 = 6 - 8 * K0 rhF := by
  rw [be1_K, mcK, map_sub, D_alg, D_alg, La_rh, La_rh2]
  simp only [K0, map_sub, map_mul, C_alg]; algebra
theorem gM_U0 (F : Mu Fld) : gM F U0F = mc ra F := by
  have u0 : U0F = K0 (algebraMap ℝ Fld (1 / 2) * rhF - algebraMap ℝ Fld (3 / 2)) := by rw [U0F]; k0
  have z0 : mc Dz U0F = cF (1 / 2) * K0 et := by rw [u0, mcK, map_sub, D_alg, Dz_rh, Dz_alg, sub_zero]; k0
  have n0 : mc Dn U0F = cF (1 / 2) * K0 ze := by rw [u0, mcK, map_sub, D_alg, Dn_rh, Dn_alg, sub_zero]; k0
  have e : mc ra F = K0 ze * mc Dz F + K0 et * mc Dn F := by
    ext k : 1
    rw [coeff_mc, map_add, coeff_K0, coeff_K0, coeff_mc, coeff_mc, ← V_eq, ← Vb_eq]; rfl
  rw [gM, z0, n0, e]; simp only [cF_eq]; algebra

/-! ## Rows 3, 4, 5 -/

theorem i2 (t : ℝ) (w : St) : mc (La 4) w.bs = (w.ia t).lead (K0 rhF) 2 := by
  have h := (harm_id w).2.2.1
  show _ = mc (La 4) (be1 + w.bhh + w.bs) + 6 * K0 rhF - 6
  rw [mcL_add, mcL_add, h, La4_be1]; ring
theorem i4 (t : ℝ) (w : St) : 2 * mc (La 2) w.ks = (w.ia t).lead (K0 rhF) 3 := by
  have h := (harm_id w).2.2.2.1
  show _ = 2 * mc (La 2) (be1 + w.kah + w.ks) + 8 * K0 rhF - 6
  rw [mcL_add, mcL_add, h]; linear_combination -La2_be1
/-- `Q(s) - Q₀(s₀)`. -/
def dQ (fx : Fx) (w : St) : Mu Fld := cF (Analytic.lam fx.t ^ 2 * Analytic.Amp fx.t) * (K0 yF * w.dch fx) + cpl (mc qop w.be) w.s
theorem i5a (t : ℝ) (w : St) : (w.ia t).lead (K0 rhF) 4 = mc (La 3) w.vs - 12 * (w.ia t).Q + mc ra w.bs - 6 * w.ks +
    (mc ra be1 - 6 * be1 + algebraMap ℝ (Mu Fld) (27 / 5) + algebraMap ℝ (Mu Fld) (132 / 5) * K0 rhF
      - algebraMap ℝ (Mu Fld) (93 / 5) * K0 rhF ^ 2) := by
  have h := (harm_id w).2.2.2.2.1
  show mc (La 3) (w.uh + w.vs) - 12 * (w.ia t).Q + gM (be1 + w.bhh + w.bs) U0F - 6 * (be1 + w.kah + w.ks) + _ + _ - _ = _
  rw [gM_U0, mcL_add, mcL_add, mcL_add, h, show cF 6 = (6 : Mu Fld) from cF_num _]; ring
theorem i5 (w : St) : mc (La 3) (w.dvs fx) = (w.ia fx.t).lead (K0 rhF) 4 + 12 * dQ fx w + 6 * w.ks - mc ra w.bs := by
  have h0 := fx.lead.int 4
  rw [i5a, Q_eq] at h0
  rw [i5a, Q_eq, St.dvs, mcL_sub]
  have e1 : mc ra fx.b.st.bs = 0 := mcL_zero _
  have e2 : fx.b.st.ks = 0 := rfl
  have e3 : fx.b.st.vs = K0 fx.b.v := rfl
  have e4 : cpl (mc qop fx.b.st.be) fx.b.st.s = 0 := by
    rw [show mc qop fx.b.st.be = 0 by ext k : 1; rw [coeff_mc]; exact qop_zero, cpl_zero]
  rw [e1, e2, e3, e4] at h0
  have e5 : dQ fx w = cF (Analytic.lam fx.t ^ 2 * Analytic.Amp fx.t) * (w.s - fx.b.st.s) + cpl (mc qop w.be) w.s := by
    rw [dQ, St.dch, St.s, St.s, mul_sub]; rfl
  rw [e5]
  linear_combination -h0

/-! ## Vanishing on `S` -/

theorem VS_add {F G : Fld} (hF : VS F) (hG : VS G) : VS (F + G) := fun d => by rw [rS_add, hF, hG, add_zero]
theorem VS_sub {F G : Fld} (hF : VS F) (hG : VS G) : VS (F - G) := fun d => by rw [rS_sub, hF, hG, sub_zero]
theorem VS_zero : VS 0 := fun d => by have := rS_sub 0 0 d; rwa [sub_self, sub_self] at this
theorem VS_K0 {F : Mu Fld} (e : Fld) (h : F = K0 e) (h0 : VS (PowerSeries.coeff 0 F)) (k : ℕ) : VS (PowerSeries.coeff k F) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h0
  · rw [h, K0, PowerSeries.coeff_C, ite_eq_right hk.ne']; exact VS_zero
theorem mc_K0h (φ : ℝ[X] →ₐ[ℝ] Fld) (a : ℝ[X]) : mc φ (K0 a) = K0 (φ a) := by
  ext k : 1
  rw [coeff_mc, K0, K0, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split
  · rfl
  · exact map_zero φ
theorem base_z (b : Base fx.t) : b.st.hz = cF b.h1 + cF b.h3 * K0 (ze ^ 2) := by
  show mc (aeval (ze ^ 2)) (K0 _) = _
  rw [mc_K0h, map_add, map_mul, aeval_C, aeval_C, aeval_X, K0, map_add, map_mul]; rfl
theorem base_n (b : Base fx.t) : b.st.hn = cF b.h1 + cF b.h3 * K0 (et ^ 2) := by
  show mc (aeval (et ^ 2)) (K0 _) = _
  rw [mc_K0h, map_add, map_mul, aeval_C, aeval_C, aeval_X, K0, map_add, map_mul]; rfl
theorem base_bS (b : Base fx.t) : b.st.bS = 0 := mcL_zero _
theorem base_hs (b : Base fx.t) : b.st.hs = 0 := by rw [St.hs, base_bS, mcL_zero]

theorem s4 (w : St) (k : ℕ) : VS (PowerSeries.coeff k (w.ba.lead 5 - (2 * w.ks - (2 - K0 (et ^ 2) - K0 (ze ^ 2)) * w.bS))) := by
  have h := (lead_id w k).1
  rwa [show cF 2 = (2 : Mu Fld) from cF_num _] at h
theorem s5 (w : St) (k : ℕ) : VS (PowerSeries.coeff k (w.ba.lead 3 + w.ba.lead 0 - (2 * w.dvs fx - (1 + K0 (ze ^ 2)) * w.hs))) := by
  have h2 : cF 2 = (2 : Mu Fld) := cF_num _
  have hb := (lead_id fx.b.st 0).2.1
  rw [base_hs] at hb
  have h0 : VS (PowerSeries.coeff 0 (cF 2 * fx.b.st.vs - (1 + K0 (ze ^ 2)) * 0 - cF (4 / 3 + Spin.j ^ 2 / 2) - cF (3 / 4 * Spin.j ^ 2) * (K0 (et ^ 2) + K0 (ze ^ 2)))) := by
    have h := VS_sub (VS_add (fx.lead.bdy 3) (fx.lead.bdy 0)) hb
    rw [← map_add, ← map_sub, sub_sub_cancel] at h; exact h
  have h1 := VS_K0 (F := cF 2 * fx.b.st.vs - (1 + K0 (ze ^ 2)) * 0 - cF (4 / 3 + Spin.j ^ 2 / 2) - cF (3 / 4 * Spin.j ^ 2) * (K0 (et ^ 2) + K0 (ze ^ 2)))
    (algebraMap ℝ Fld 2 * fx.b.v - algebraMap ℝ Fld (4 / 3 + Spin.j ^ 2 / 2) - algebraMap ℝ Fld (3 / 4 * Spin.j ^ 2) * (et ^ 2 + ze ^ 2))
    (by rw [show fx.b.st.vs = K0 fx.b.v from rfl, mul_zero, sub_zero]; simp only [K0, cF, map_sub, map_add, map_mul]) h0 k
  have h := VS_add (lead_id w k).2.1 h1
  rw [← map_add] at h
  convert h using 2
  rw [St.dvs, show fx.b.st.vs = K0 fx.b.v from rfl, h2]; ring
theorem s6 (w : St) (k : ℕ) : VS (PowerSeries.coeff k (2 * w.ba.lead 4 + w.ba.lead 0 - (3 * w.dFh fx + 4 * mc V (w.dvs fx) + 8 * w.dvs fx
      - (1 + 3 * K0 (ze ^ 2)) * w.hs - 2 * (1 - K0 (et ^ 2)) * w.bS))) := by
  have h2 : cF 2 = (2 : Mu Fld) := cF_num _
  have h3 : cF 3 = (3 : Mu Fld) := cF_num _
  have h4 : cF 4 = (4 : Mu Fld) := cF_num _
  have h8 : cF 8 = (8 : Mu Fld) := cF_num _
  have hb := (lead_id fx.b.st 0).2.2
  have h0 := VS_sub (VS_add (VS_add (fx.lead.bdy 4) (fx.lead.bdy 4)) (fx.lead.bdy 0)) hb
  rw [← map_add, ← map_add, ← map_sub, h2, ← two_mul, sub_sub_cancel] at h0
  have h1 := VS_K0 (algebraMap ℝ Fld 3 * ((algebraMap ℝ Fld fx.b.h1 + algebraMap ℝ Fld fx.b.h3 * ze ^ 2) + (algebraMap ℝ Fld fx.b.h1 + algebraMap ℝ Fld fx.b.h3 * et ^ 2))
      + algebraMap ℝ Fld 4 * V fx.b.v + algebraMap ℝ Fld 8 * fx.b.v + algebraMap ℝ Fld (-13 / 3 - Spin.j ^ 2 / 2) - algebraMap ℝ Fld (9 / 4 * Spin.j ^ 2) * ze ^ 2
      + algebraMap ℝ Fld (3 / 4 * Spin.j ^ 2) * et ^ 2)
    (by rw [base_hs, base_bS, show fx.b.st.vs = K0 fx.b.v from rfl, mcK, St.Fh, base_z, base_n, mul_zero, mul_zero, sub_zero, sub_zero]
        simp only [K0, cF, map_sub, map_add, map_mul]) h0 k
  have h := VS_add (lead_id w k).2.2 h1
  rw [← map_add] at h
  convert h using 2
  rw [base_hs, base_bS, St.dvs, St.dFh, mcL_sub, show fx.b.st.vs = K0 fx.b.v from rfl, h2, h3, h4, h8]; ring
theorem s7 (w : St) : 2 * w.drr fx = w.ba.lead 0 + w.dFh fx + (1 + K0 (ze ^ 2)) * w.hs := by
  have e : fx.b.st.rr = cF (1 - Spin.j ^ 2 / 4) + cF (Spin.j ^ 2 / 8) * (K0 (et ^ 2) + K0 (ze ^ 2)) + cF (fx.b.h1) + cF (fx.b.h3 / 2) * (K0 (et ^ 2) + K0 (ze ^ 2)) := rfl
  rw [lead0, St.drr, St.dFh, St.Fh, St.Fh, base_z, base_n, e]
  show _ = 2 * w.rr - (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w.hz + w.hs) - (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + w.hn + K0 (ze ^ 2) * w.hs)
    + algebraMap ℝ (Mu Fld) (Spin.j ^ 2 - 1) * (algebraMap ℝ (Mu Fld) (1 / 4) * (2 - K0 (et ^ 2) - K0 (ze ^ 2))) + _ + _
  simp only [cF_eq]
  generalize w.hs = hs, w.hz = hz, w.hn = hn, w.rr = rr, K0 (et ^ 2) = T, K0 (ze ^ 2) = Ti
  rw [show fx.b.h3 / 2 = 1 / 2 * fx.b.h3 by ring, map_mul]
  algebra
/-- `y` on `S`. -/
def yT : Fld := algebraMap ℝ Fld (1 / 4) * (2 - et ^ 2 - ze ^ 2)
theorem lead6 (w : St) : w.ba.lead 6 = cF (5 / 4) * (cM w.th - (cF (1 / 2) * (K0 rhF * w.Fh) + w.vs)) - K0 yT * w.Xs ^ 2 := by
  have e : K0 yT = algebraMap ℝ (Mu Fld) (1 / 4) * (2 - K0 (et ^ 2) - K0 (ze ^ 2)) := by
    rw [yT]; simp only [K0, map_sub, map_mul, C_alg, map_ofNat]
  rw [e, cF_eq]; rfl
theorem s8 (w : St) (k : ℕ) : VS (PowerSeries.coeff k (w.ba.lead 6 - (cF (5 / 4) * (w.dth fx - (cF (1 / 2) * w.dFh fx + w.dvs fx))
      - K0 yT * (w.Xs ^ 2 - cF fx.b.X0 ^ 2)))) := by
  have hth : cM fx.b.st.th = K0 (algebraMap ℝ Fld fx.b.th) := by
    show mc _ (K0 _) = _
    ext k : 1
    rw [coeff_mc, K0, K0, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split
    · rfl
    · exact map_zero _
  have hF : fx.b.st.Fh = K0 ((algebraMap ℝ Fld fx.b.h1 + algebraMap ℝ Fld fx.b.h3 * ze ^ 2) + (algebraMap ℝ Fld fx.b.h1 + algebraMap ℝ Fld fx.b.h3 * et ^ 2)) := by
    rw [St.Fh, base_z, base_n]; simp only [K0, cF, map_add, map_mul]
  have h1 := VS_K0 (F := fx.b.st.ba.lead 6) (algebraMap ℝ Fld (5 / 4) * (algebraMap ℝ Fld fx.b.th - (algebraMap ℝ Fld (1 / 2) * (rhF *
      ((algebraMap ℝ Fld fx.b.h1 + algebraMap ℝ Fld fx.b.h3 * ze ^ 2) + (algebraMap ℝ Fld fx.b.h1 + algebraMap ℝ Fld fx.b.h3 * et ^ 2))) + fx.b.v))
      - yT * algebraMap ℝ Fld fx.b.X0 ^ 2)
    (by rw [lead6, hth, hF, show fx.b.st.vs = K0 fx.b.v from rfl, show fx.b.st.Xs = cF fx.b.X0 from rfl]
        simp only [K0, cF, map_sub, map_add, map_mul, map_pow]) (fx.lead.bdy 6) k
  have h2 := VS_rh (E := (K0 rhF - 1) * (-(cF (5 / 4) * cF (1 / 2) * w.dFh fx))) _ rfl k
  have h := VS_add h1 h2
  rw [← map_add] at h
  convert h using 2
  rw [lead6, lead6, St.dth, St.dFh, St.dvs, hth, show fx.b.st.vs = K0 fx.b.v from rfl, show fx.b.st.Xs = cF fx.b.X0 from rfl,
    show cF fx.b.th = K0 (algebraMap ℝ Fld fx.b.th) from rfl]
  ring

/-! ## Symmetry -/

open ModeAlg in
theorem symN_mul {N : ℕ} {F G : Mu Fld} (hF : SymN N F) (hG : SymN N G) : SymN N (F * G) := fun k hk => by
  rw [PowerSeries.coeff_mul]
  refine mem_symA.1 (sum_mem fun q hq => mul_mem (mem_symA.2 (hF _ ?_)) (mem_symA.2 (hG _ ?_)))
  all_goals have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq; omega
open ModeAlg in
theorem symN_add {N : ℕ} {F G : Mu Fld} (hF : SymN N F) (hG : SymN N G) : SymN N (F + G) := fun k hk => by
  rw [map_add]; exact mem_symA.1 (add_mem (mem_symA.2 (hF k hk)) (mem_symA.2 (hG k hk)))
open ModeAlg in
theorem symN_sub {N : ℕ} {F G : Mu Fld} (hF : SymN N F) (hG : SymN N G) : SymN N (F - G) := fun k hk => by
  rw [map_sub]; exact mem_symA.1 (sub_mem (mem_symA.2 (hF k hk)) (mem_symA.2 (hG k hk)))
open ModeAlg in
theorem symN_K0 {N : ℕ} {a : Fld} (h : Sym a) : SymN N (K0 a) := fun k _ => by
  rw [ExA.K0, PowerSeries.coeff_C]
  split
  · exact h
  · exact mem_symA.1 (zero_mem _)
open ModeAlg in
theorem sym_alg (c : ℝ) : Sym (algebraMap ℝ Fld c) := mem_symA.1 (algebraMap_mem _ c)
theorem symN_cF {N : ℕ} (c : ℝ) : SymN N (cF c) := symN_K0 (sym_alg c)
theorem symN_cM {N : ℕ} (x : Mu ℝ) : SymN N (cM x) := fun k _ => by rw [ExA.cM, coeff_mc]; exact sym_alg _

theorem sym_Fh (w : St) (N : ℕ) : SymN N w.Fh := fun k _ => by
  have e : PowerSeries.coeff k w.Fh = aeval (ze ^ 2) (PowerSeries.coeff k w.hh) + aeval (et ^ 2) (PowerSeries.coeff k w.hh) := by
    rw [St.Fh, map_add, St.hz, St.hn, coeff_mc, coeff_mc]
  rw [e]
  refine ⟨fun a b => ?_, fun a b o => ?_⟩
  · show cf (_ + _) a b = cf (_ + _) b a
    rw [cf_add, cf_add, cf_z, cf_n, cf_z, cf_n, add_comm]
  · show cf (_ + _) a b = 0
    rw [cf_add, cf_z, cf_n, ite_eq_right, ite_eq_right, add_zero]
    · rintro ⟨rfl, h⟩; rw [Nat.even_iff] at h; rw [Nat.odd_iff] at o; omega
    · rintro ⟨rfl, h⟩; rw [Nat.even_iff] at h; rw [Nat.odd_iff] at o; omega
theorem sym_dFh (w : St) (N : ℕ) : SymN N (w.dFh fx) := symN_sub (sym_Fh w N) (sym_Fh _ N)
theorem sym_yT : Sym yT := by
  have h : ∀ a b, cf yT.1 a b = cf (algebraMap ℝ FR (1 / 4) * (algebraMap ℝ FR 2 - etR ^ 2 - zeR ^ 2)) a b := fun a b => by
    rw [map_ofNat]; rfl
  have e : yT = algebraMap ℝ Fld (1 / 4) * (algebraMap ℝ Fld 2 - (aeval (ze ^ 2) (X : ℝ[X]) + aeval (et ^ 2) (X : ℝ[X]))) := by
    rw [yT, aeval_X, aeval_X, map_ofNat]; ring
  have hs := sym_Fh { ch := 0, al := 0, bs := 0, ks := 0, vs := 0, Xs := 0, rr := 0, hh := K0 X, E := 0, be := 0, th := 0 } 1 0 one_pos
  rw [St.Fh, St.hz, St.hn, map_add, coeff_mc, coeff_mc] at hs
  simp only [K0, PowerSeries.coeff_zero_C] at hs
  rw [e]
  exact ModeAlg.mem_symA.1 (mul_mem (algebraMap_mem _ _) (sub_mem (algebraMap_mem _ _) (ModeAlg.mem_symA.2 hs)))
theorem sym_lead6 {N : ℕ} {w : St} (hv : SymN N w.vs) (hX : SymN N w.Xs) : SymN N (w.ba.lead 6) := by
  rw [lead6, sq]
  refine symN_sub (symN_mul (symN_cF _) (symN_sub (symN_cM _) (symN_add (symN_mul (symN_cF _)
    (symN_mul (symN_K0 ⟨fun a b => ?_, fun a b o => ?_⟩) (sym_Fh w N))) hv))) (symN_mul (symN_K0 sym_yT) (symN_mul hX hX))
  · conv_lhs => rw [← sw_rh]
    exact cf_sw _ _ _
  · show cf (zeR * etR) a b = 0
    cases a with
    | zero => exact cf_ze_zero _ _
    | succ a =>
      rw [cf_ze_succ, etR, cf_mkF, ite_eq_right]
      rintro ⟨rfl, rfl⟩; rw [Nat.odd_iff] at o; omega

/-! ## The value at `ζ = η = 1` -/

def e1 : Fld →ₐ[ℝ] ℝ := evF (1:ℝ) 1
theorem rS_fib (F : Fld) (d : ℤ) : ∑' q : (fun q : ℕ × ℕ => (q.2:ℤ) - q.1) ⁻¹' {d}, cf F.1 q.1.1 q.1.2 • ((1:ℝ) ^ q.1.1 * 1 ^ q.1.2) = rS F.1 d := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · let e : ℕ ≃ (fun q : ℕ × ℕ => (q.2:ℤ) - q.1) ⁻¹' {(n:ℤ)} :=
      { toFun := fun a => ⟨(a, a + n), by simp⟩
        invFun := fun q => q.1.1
        left_inv := fun a => rfl
        right_inv := fun q => by
          have : ((q.1.2:ℤ) - q.1.1) = n := q.2
          exact Subtype.ext (Prod.ext rfl (by show q.1.1 + n = q.1.2; omega)) }
    rw [← e.tsum_eq, Core.rS_nat]
    refine tsum_congr fun a => ?_
    show cf F.1 a (a + n) • ((1:ℝ) ^ a * 1 ^ (a + n)) = _
    simp
  · let e : ℕ ≃ (fun q : ℕ × ℕ => (q.2:ℤ) - q.1) ⁻¹' {-(n:ℤ)} :=
      { toFun := fun a => ⟨(a + n, a), by simp⟩
        invFun := fun q => q.1.2
        left_inv := fun a => rfl
        right_inv := fun q => by
          have : ((q.1.2:ℤ) - q.1.1) = -n := q.2
          exact Subtype.ext (Prod.ext (by show q.1.2 + n = q.1.1; omega) rfl) }
    rw [← e.tsum_eq, Core.rS_neg]
    refine tsum_congr fun a => ?_
    show cf F.1 (a + n) a • ((1:ℝ) ^ (a + n) * 1 ^ a) = _
    simp
theorem e1_sum (F : Fld) : HasSum (fun d : ℤ => rS F.1 d) (e1 F) := by
  have h1 : Summable fun q : ℕ × ℕ => cf F.1 q.1 q.2 • ((1:ℝ) ^ q.1 * 1 ^ q.2) := ((evR_laws (1:ℝ) 1).2.2.2 F.1 F.2).of_norm
  have h2 := h1.hasSum.tsum_fiberwise fun q : ℕ × ℕ => (q.2:ℤ) - q.1
  simp only [rS_fib] at h2
  exact h2
theorem e1_VS {F : Fld} (h : VS F) : e1 F = 0 := by
  have := e1_sum F
  simp only [h _] at this
  exact this.unique hasSum_zero
theorem e1_le (F : Fld) : ‖e1 F‖ₑ ≤ ∑' d : ℤ, ENNReal.ofReal |rS F.1 d| := by
  rw [← (e1_sum F).tsum_eq]
  refine (enorm_tsum_le_tsum_enorm).trans (le_of_eq (tsum_congr fun d => ?_))
  rw [← ofReal_norm, Real.norm_eq_abs]
theorem e1_mon (F : ℕ × ℕ → ℝ) (i : ℕ × ℕ) (hF : ∀ q, q ≠ i → F q = 0) : ∑' q, F q • ((1:ℝ) ^ q.1 * 1 ^ q.2) = F i := by
  rw [tsum_eq_single i fun q hq => by rw [hF q hq, zero_smul]]; simp
theorem e1_ze : e1 ze = 1 := by
  refine (e1_mon (fun q => cf zeR q.1 q.2) (1, 0) fun q hq => ?_).trans ?_
  · rw [zeR, cf_mkF, ite_eq_right fun h => hq (Prod.ext h.1 h.2)]
  · rw [zeR, cf_mkF, ite_eq_left ⟨rfl, rfl⟩]
theorem e1_et : e1 et = 1 := by
  refine (e1_mon (fun q => cf etR q.1 q.2) (0, 1) fun q hq => ?_).trans ?_
  · rw [etR, cf_mkF, ite_eq_right fun h => hq (Prod.ext h.1 h.2)]
  · rw [etR, cf_mkF, ite_eq_left ⟨rfl, rfl⟩]
theorem dth_eq (w : St) : w.dth fx = cM (w.th - K0 fx.b.th) := by
  rw [St.dth, cF, cM, cM]
  ext k : 1
  rw [map_sub, coeff_mc, coeff_mc, map_sub, map_sub, K0, K0, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split
  · rfl
  · rw [map_zero]
/-- Row 6 at `T = 1`, where `y = 0`. -/
theorem th_val (w : St) (k : ℕ) : PowerSeries.coeff k (w.th - K0 fx.b.th) = 4 / 5 * e1 (PowerSeries.coeff k (w.ba.lead 6))
    + 1 / 2 * e1 (PowerSeries.coeff k (w.dFh fx)) + e1 (PowerSeries.coeff k (w.dvs fx)) := by
  have h := e1_VS (s8 (fx := fx) w k)
  rw [dth_eq] at h
  obtain ⟨x, hx⟩ : ∃ x, x = w.th - K0 fx.b.th := ⟨_, rfl⟩
  rw [← hx] at h ⊢
  have ex : PowerSeries.coeff k (cM x) = algebraMap ℝ Fld (PowerSeries.coeff k x) := by rw [cM, coeff_mc]
  simp only [map_sub (PowerSeries.coeff k), map_add (PowerSeries.coeff k), coeff_cF, coeff_K0, ex] at h
  simp only [map_sub e1, map_mul e1, map_add e1] at h
  have hy : e1 yT = 0 := by
    rw [yT, map_mul, map_sub, map_sub, map_pow, map_pow, e1_ze, e1_et, map_ofNat]; norm_num
  simp only [AlgHom.commutes, hy, Algebra.algebraMap_self, RingHom.id_apply] at h
  linear_combination -(4 / 5) * h

end Chain2

end

end ExA

end KerrPerfectFluid
