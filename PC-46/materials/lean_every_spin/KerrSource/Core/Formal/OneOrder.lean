import KerrSource.Core.Formal.Linearisation
import KerrSource.Analysis.Radial
import KerrSource.Analysis.Transport
import KerrSource.Core.Formal.Dirichlet
import KerrSource.Core.Formal.TwoLaws
import KerrSource.Core.Formal.SurfaceModes

/-! # The linear problem of one order -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

/-- The Dirichlet problem for finitely many harmonics. -/
theorem dirichlet (n : ℕ) (h2 : 2 ≤ n) (h5 : n ≤ 5) (S φ : Fld) (hS : Sym S) (hφ : SyS φ) : ∃ F : Fld, Sym F ∧ La n F = S ∧ VS (F - φ) := by
  obtain ⟨M1, h3⟩ := ModeAlg.bd_md S
  obtain ⟨M2, h4⟩ := ModeAlg.rL_bd φ
  obtain ⟨F, h6, h7, h8, _⟩ := ModeAlg.dirichletM n h2 S (fun d => ModeAlg.rL d φ) hS hφ (max M1 M2)
    (fun m hm => h3 m (lt_of_le_of_lt (le_max_left _ _) hm))
    (fun m hm => h4 _ (by
      have := lt_of_le_of_lt (le_max_right M1 M2) hm
      rw [abs_of_nonneg (by positivity)]; omega))
  exact ⟨F, h6, h7, fun d => show ModeAlg.rL d (F - φ) = 0 by rw [map_sub, h8, sub_self]⟩

/-- **The two laws are determined by the overdetermined data** (Lemma 6.2 of the written proof): downward induction over the modes. -/
theorem laws_solve {t : ℝ} (ht : Analytic.IsT1 t) (b : Base t) (S1 S2 ψ φ2 ψ2 : Fld) (h1 : Sym S1) (h2 : Sym S2) (hψ : SyS ψ)
    (hp : Pair φ2 ψ2) : ∃ (dc da : Fld) (E be : ℝ[X]), Sym dc ∧ Sym da ∧ VS dc ∧ VS (V dc - ψ) ∧ VS (da - φ2) ∧ VS (V da - ψ2) ∧
      La 5 dc + (Analytic.lam t ^ 2) • dc + (Analytic.lam t) • (b.ch * aeval (yF * b.ch) (scl (fun n => n + 2) E)) - aeval (yF * b.ch) be = S1 ∧
      La 5 da - (12 * Analytic.lam t) • dc - (12:ℝ) • (b.ch * aeval (yF * b.ch) E) = S2 := by
  obtain ⟨dc, da, E, be, s1, s2, r1, r2, r3, r4, e1, e2⟩ := ModeAlg.laws_solve ht b.ch b.ch_rad b.ch_val S1 S2 ψ φ2 ψ2 h1 h2 hψ hp.1 hp.2.1 hp.2.2
  exact ⟨dc, da, E, be, s1, s2, r1, fun d => show ModeAlg.rL d (V dc - ψ) = 0 by rw [map_sub, r2, sub_self],
    fun d => show ModeAlg.rL d (da - φ2) = 0 by rw [map_sub, r3, sub_self],
    fun d => show ModeAlg.rL d (V da - ψ2) = 0 by rw [map_sub, r4, sub_self], e1, e2⟩

namespace Formal2

open ModeAlg

theorem z0_add (F G : Mu Fld) : z0 (F + G) = z0 F + z0 G := map_add _ _ _
theorem z0_sub (F G : Mu Fld) : z0 (F - G) = z0 F - z0 G := map_sub _ _ _
theorem z0_mul (F G : Mu Fld) : z0 (F * G) = z0 F * z0 G := by
  unfold z0; rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
theorem z0_K0 (F : Fld) : z0 (K0 F) = F := PowerSeries.coeff_zero_C _
theorem z0_cF (c : ℝ) : z0 (cF c) = algebraMap ℝ Fld c := PowerSeries.coeff_zero_C _
theorem z0_one : z0 1 = 1 := by unfold z0; simp
theorem z0_mc {α : Type} [Semiring α] (φ : α → Fld) (x : Mu α) : z0 (mc φ x) = φ (PowerSeries.coeff 0 x) := coeff_mc _ _ _

/-- The harmonic part on `S`. -/
def fh (p : ℝ[X]) : Fld := aeval (ze ^ 2) p + aeval (et ^ 2) p

variable {t : ℝ}

theorem st_Fh (d : Dt) : z0 d.st.Fh = fh d.hh := by
  unfold St.Fh St.hz St.hn fh
  rw [z0_add, z0_mc, z0_mc, show PowerSeries.coeff 0 d.st.hh = d.hh from PowerSeries.coeff_zero_C _]
theorem st_bS (d : Dt) : z0 d.st.bS = V d.bs := by
  unfold St.bS; rw [z0_mc, show PowerSeries.coeff 0 d.st.bs = d.bs from PowerSeries.coeff_zero_C _]
theorem st_hs (d : Dt) : z0 d.st.hs = hsL (V d.bs) := by
  unfold St.hs; rw [z0_mc]; show hsL (z0 d.st.bS) = _; rw [st_bS]
theorem st_uu (d : Dt) : z0 d.st.uu = algebraMap ℝ Fld (1 / 2) * (rhF * fh d.hh) + d.vs := by
  unfold St.uu St.uh
  rw [z0_add, z0_mul, z0_mul, z0_cF, z0_K0, st_Fh, show z0 d.st.vs = d.vs from z0_K0 _]
theorem zero_bs : V Dt.zero.bs = 0 := map_zero _
theorem zero_hs : hsL (V Dt.zero.bs) = 0 := by rw [zero_bs, map_zero]
theorem zero_fh : fh Dt.zero.hh = 0 := by unfold fh Dt.zero; simp

theorem st_row0 (d : Dt) : z0 (d.st.ba.lead 0) = d.rr + d.rr - (fh d.hh + (1 + ze ^ 2) * hsL (V d.bs))
    - (algebraMap ℝ Fld (3 / 4) + algebraMap ℝ Fld (1 / 4) * et ^ 2 + algebraMap ℝ Fld (3 / 4) + algebraMap ℝ Fld (1 / 4) * ze ^ 2)
    + algebraMap ℝ Fld (Spin.j ^ 2 - 1) * (algebraMap ℝ Fld (1 / 4) * (algebraMap ℝ Fld 2 - et ^ 2 - ze ^ 2)) := by
  have e : d.st.ba.lead 0 = d.st.rr + d.st.rr - (d.st.Fh + (1 + K0 (ze ^ 2)) * d.st.hs)
      - (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2))
      + cF (Spin.j ^ 2 - 1) * (cF (1 / 4) * (cF 2 - K0 (et ^ 2) - K0 (ze ^ 2))) := by
    show 2 * d.st.rr - (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + d.st.hz + d.st.hs)
      - (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + d.st.hn + K0 (ze ^ 2) * d.st.hs)
      + algebraMap ℝ (Mu Fld) (Spin.j ^ 2 - 1) * (algebraMap ℝ (Mu Fld) (1 / 4) * (2 - K0 (et ^ 2) - K0 (ze ^ 2))) = _
    have c3 : cF 2 = (2 : Mu Fld) := by rw [Ids.cF_eq]; exact map_ofNat _ 2
    rw [← Ids.cF_eq, ← Ids.cF_eq, c3]
    unfold St.Fh; ring
  rw [e]
  simp only [z0_add, z0_sub, z0_mul, z0_cF, z0_K0, z0_one, st_Fh, st_hs]
  have : z0 d.st.rr = d.rr := z0_K0 _
  rw [this]

theorem row0 (b : Base t) (d : Dt) : linB b d 0 = d.rr + d.rr - (fh d.hh + (1 + ze ^ 2) * hsL (V d.bs)) := by
  show z0 (d.st.ba.lead 0) - z0 (Dt.zero.st.ba.lead 0) = _
  rw [st_row0, st_row0, zero_fh, zero_hs]
  show _ - ((0:Fld) + 0 - _ - _ + _) = _
  ring
theorem row1 (b : Base t) (d : Dt) : linB b d 1 = d.al := by
  show z0 (d.st.al + 2 * algebraMap ℝ (Mu Fld) Spin.j) - z0 (Dt.zero.st.al + 2 * algebraMap ℝ (Mu Fld) Spin.j) = _
  rw [z0_add, z0_add]
  have h1 : z0 d.st.al = d.al := z0_K0 _
  have h2 : z0 Dt.zero.st.al = 0 := z0_K0 _
  rw [h1, h2]; ring
theorem row2 (b : Base t) (d : Dt) : linB b d 2 = V d.al + (d.al + d.al) := by
  show z0 (mc V d.st.al + 2 * d.st.al + algebraMap ℝ (Mu Fld) Spin.j) - z0 (mc V Dt.zero.st.al + 2 * Dt.zero.st.al + algebraMap ℝ (Mu Fld) Spin.j) = _
  have h1 : z0 d.st.al = d.al := z0_K0 _
  have h2 : z0 Dt.zero.st.al = 0 := z0_K0 _
  have h3 : z0 (mc V d.st.al) = V d.al := by rw [z0_mc]; exact congrArg V h1
  have h4 : z0 (mc V Dt.zero.st.al) = 0 := by rw [z0_mc]; exact (congrArg V h2).trans (map_zero V)
  rw [two_mul, two_mul]
  simp only [z0_add, h1, h2, h3, h4]; ring
theorem row6 (b : Base t) (d : Dt) : linB b d 6 = algebraMap ℝ Fld (5 / 4) * (algebraMap ℝ Fld d.th -
    (algebraMap ℝ Fld (1 / 2) * (rhF * fh d.hh) + d.vs)) - (2 * b.X0) • (yS * d.Xs) := by
  show z0 (cF (5 / 4) * (cM (K0 d.th) - d.st.uu)) - _ = _
  rw [z0_mul, z0_cF, z0_sub, st_uu]
  have : z0 (cM (K0 d.th)) = algebraMap ℝ Fld d.th := by unfold cM; rw [z0_mc, PowerSeries.coeff_zero_C]
  rw [this]

theorem st_ks (d : Dt) : z0 d.st.ks = d.ks := z0_K0 _
theorem st_vs (d : Dt) : z0 d.st.vs = d.vs := z0_K0 _
theorem st_Vvs (d : Dt) : z0 (mc V d.st.vs) = V d.vs := by rw [z0_mc]; exact congrArg V (z0_K0 _)

/-- The rows 3 to 5 in terms of `rL`. -/
theorem row5 (b : Base t) (d : Dt) (n : ℤ) : rL n (linB b d 5) = rL n (algebraMap ℝ Fld 2 * d.ks - (algebraMap ℝ Fld 2 - et ^ 2 - ze ^ 2) * V d.bs) := by
  have h1 : rL n (z0 (d.st.ba.lead 5 - _)) = 0 := (lead_id d.st 0).1 n
  have h2 : rL n (z0 (Dt.zero.st.ba.lead 5 - _)) = 0 := (lead_id Dt.zero.st 0).1 n
  show rL n (z0 (d.st.ba.lead 5) - z0 (Dt.zero.st.ba.lead 5)) = _
  simp only [z0_sub, z0_mul, z0_cF, z0_K0, st_bS, st_ks, zero_bs] at h1 h2
  rw [map_sub, sub_eq_zero] at h1 h2
  rw [map_sub, h1, h2]
  show _ - rL n (algebraMap ℝ Fld 2 * (0:Fld) - _ * 0) = _
  rw [mul_zero, mul_zero, sub_zero, map_zero, sub_zero]
theorem row3 (b : Base t) (d : Dt) (n : ℤ) : rL n (linB b d 3 + linB b d 0) = rL n (algebraMap ℝ Fld 2 * d.vs - (1 + ze ^ 2) * hsL (V d.bs)) := by
  have h1 : rL n (z0 (d.st.ba.lead 3 + d.st.ba.lead 0 - _)) = 0 := (lead_id d.st 0).2.1 n
  have h2 : rL n (z0 (Dt.zero.st.ba.lead 3 + Dt.zero.st.ba.lead 0 - _)) = 0 := (lead_id Dt.zero.st 0).2.1 n
  show rL n ((z0 (d.st.ba.lead 3) - z0 (Dt.zero.st.ba.lead 3)) + (z0 (d.st.ba.lead 0) - z0 (Dt.zero.st.ba.lead 0))) = _
  simp only [z0_add, z0_sub, z0_mul, z0_cF, z0_K0, z0_one, st_hs, st_vs, zero_hs] at h1 h2
  have e : Dt.zero.vs = 0 := rfl
  rw [e] at h2
  simp only [map_sub, map_add, mul_zero, map_zero] at h1 h2 ⊢
  linarith
theorem row4 (b : Base t) (d : Dt) (n : ℤ) : rL n (algebraMap ℝ Fld 2 * linB b d 4 + linB b d 0) = rL n (algebraMap ℝ Fld 3 * fh d.hh
    + algebraMap ℝ Fld 4 * V d.vs + algebraMap ℝ Fld 8 * d.vs - (1 + algebraMap ℝ Fld 3 * ze ^ 2) * hsL (V d.bs)
    - algebraMap ℝ Fld 2 * (1 - et ^ 2) * V d.bs) := by
  have h1 : rL n (z0 (cF 2 * d.st.ba.lead 4 + d.st.ba.lead 0 - _)) = 0 := (lead_id d.st 0).2.2 n
  have h2 : rL n (z0 (cF 2 * Dt.zero.st.ba.lead 4 + Dt.zero.st.ba.lead 0 - _)) = 0 := (lead_id Dt.zero.st 0).2.2 n
  show rL n (algebraMap ℝ Fld 2 * (z0 (d.st.ba.lead 4) - z0 (Dt.zero.st.ba.lead 4)) + (z0 (d.st.ba.lead 0) - z0 (Dt.zero.st.ba.lead 0))) = _
  rw [mul_sub (algebraMap ℝ Fld 2) (z0 (d.st.ba.lead 4)) (z0 (Dt.zero.st.ba.lead 4))]
  simp only [z0_add, z0_sub, z0_mul, z0_cF, z0_K0, z0_one, st_hs, st_vs, st_Fh, st_Vvs, st_bS, zero_bs, zero_fh] at h1 h2
  have e : Dt.zero.vs = 0 := rfl
  rw [e] at h2
  simp only [map_sub, map_add, mul_zero, map_zero] at h1 h2 ⊢
  linarith

theorem evF_a {F : Fld} (h : Ev fun d => rL d F) (d : ℤ) : rL d F = rL (-d) F := h.1 d
theorem evF_o {F : Fld} (h : Ev fun d => rL d F) {d : ℤ} (hd : Odd d) : rL d F = 0 := h.2 d hd
theorem evF_neg {F : Fld} (h : Ev fun d => rL d F) : Ev fun d => rL d (-F) :=
  ⟨fun d => by simp only [map_neg]; rw [evF_a h d], fun d hd => by simp only [map_neg]; rw [evF_o h hd, neg_zero]⟩
theorem evF_add {F G : Fld} (h : Ev fun d => rL d F) (h' : Ev fun d => rL d G) : Ev fun d => rL d (F + G) :=
  ⟨fun d => by simp only [map_add]; rw [evF_a h d, evF_a h' d], fun d hd => by simp only [map_add]; rw [evF_o h hd, evF_o h' hd, add_zero]⟩
theorem evF_sub {F G : Fld} (h : Ev fun d => rL d F) (h' : Ev fun d => rL d G) : Ev fun d => rL d (F - G) := by
  rw [sub_eq_add_neg]; exact evF_add h (evF_neg h')
theorem evF_c {F : Fld} (c : ℝ) (h : Ev fun d => rL d F) : Ev fun d => rL d (algebraMap ℝ Fld c * F) :=
  ⟨fun d => by simp only [rL_c]; rw [evF_a h d], fun d hd => by simp only [rL_c]; rw [evF_o h hd, mul_zero]⟩
theorem aeval_sym {s : Fld} (h : Sym s) (p : ℝ[X]) : Sym (aeval s p) :=
  Algebra.adjoin_le (S := symA) (Set.singleton_subset_iff.2 h) (Polynomial.aeval_mem_adjoin_singleton ℝ s)
theorem bd2 (F : Fld) : ∃ M : ℕ, ∀ m : ℕ, M < m → rL (2 * m) F = 0 := by
  obtain ⟨M, h⟩ := rL_bd F
  exact ⟨M, fun m hm => h _ (by rw [abs_of_nonneg (by positivity)]; omega)⟩

/-- `h_*` on `S` for a symmetric field that vanishes on `S`. -/
theorem hs_facts {B : Fld} (sB : Sym B) (vB : ∀ d, rL d B = 0) : Ev (fun d => rL d (V B)) ∧
    (∀ d : ℤ, (1 - (d:ℝ)) * rL d (hsL (V B)) = rL d (V B) - rL (d - 2) (V B)) ∧
    (∀ d : ℤ, rL (-d) (hsL (V B)) = rL (d + 2) (hsL (V B))) ∧ ∀ d : ℤ, Odd d → rL d (hsL (V B)) = 0 := by
  have e1 : Ev (fun d => rL d (V B)) := ⟨fun d => by have := V_pair sB d; rw [vB, mul_zero, sub_eq_zero] at this; exact this,
    fun d hd => (rL_odd sB hd).2⟩
  have e4 : ∀ d : ℤ, Odd d → rL d (hsL (V B)) = 0 := fun d hd => by
    rw [rL_hs, ite_eq_right (by rwa [Int.not_even_iff_odd])]
  have ne : ∀ d : ℤ, Even d → (1 - (d:ℝ)) ≠ 0 := fun d hd h => by
    have h1 : (d:ℝ) = 1 := by linarith
    have h2 : d = 1 := by exact_mod_cast h1
    rw [h2] at hd; simp at hd
  have e2 : ∀ d : ℤ, (1 - (d:ℝ)) * rL d (hsL (V B)) = rL d (V B) - rL (d - 2) (V B) := fun d => by
    rcases Int.even_or_odd d with hd | hd
    · rw [rL_hs, ite_eq_left hd, mul_div_cancel₀ _ (ne d hd)]
    · have h3 := e1.2 (d - 2) (by rw [Int.odd_iff] at hd ⊢; omega)
      have h4 := e1.2 d hd
      simp only at h3 h4
      rw [e4 d hd, h3, h4]; ring
  refine ⟨e1, e2, fun d => ?_, e4⟩
  rcases Int.even_or_odd d with hd | hd
  · have h1 := e2 (-d)
    have h2 := e2 (d + 2)
    have h3 := e1.1 d
    have h4 := e1.1 (d + 2)
    simp only at h3 h4
    rw [show -d - 2 = -(d + 2) by ring, ← h3, ← h4] at h1
    rw [show d + 2 - 2 = d by ring] at h2
    refine mul_left_cancel₀ (ne (-d) hd.neg) ?_
    push_cast at h1 h2 ⊢
    linear_combination h1 + h2
  · rw [e4 _ hd.neg, e4 _ (by rw [Int.odd_iff] at hd ⊢; omega)]

end Formal2

open ModeAlg Formal2 in

/-- **The linear problem of one order has a solution.** -/
theorem lin_solve {t : ℝ} (ht : Analytic.IsT1 t) (b : Base t) (DI : Fin 5 → Fld) (DB : Fin 7 → Fld) (DV : Fld) (h1 : ∀ i, Sym (DI i))
    (h0 : SyS (DB 0)) (h5 : SyS (DB 5)) (h6 : SyS (DB 6)) (hV : SyS DV) (hα : Pair (DB 1) (DB 2))
    (hF : Pair (DB 3 + DB 0) (DB 4 + (1 / 2 : ℝ) • DB 0)) :
    ∃ d : Dt, d.Adm ∧ (∀ i, linI b d i + DI i = 0) ∧ (∀ i, VS (linB b d i + DB i)) ∧ VS (V d.ch + DV) := by
  have c2 : ∀ (d : ℤ) (F G : Fld), rL d (F - G) = rL d F - rL d G := fun d F G => map_sub _ _ _
  -- the laws
  have p1 : Pair (-DB 1) (DB 1 + DB 1 - DB 2) := by
    refine ⟨evF_neg hα.1, fun d => ?_, fun d hd => ?_⟩
    · show rL d (DB 1 + DB 1 - DB 2) - rL (-d) (DB 1 + DB 1 - DB 2) = -d * rL d (-DB 1)
      have h7 : rL d (DB 2) - rL (-d) (DB 2) = -d * rL d (DB 1) := hα.2.1 d
      have h8 : rL d (DB 1) = rL (-d) (DB 1) := hα.1.1 d
      simp only [map_sub, map_add, map_neg]
      linear_combination -h7 + 2 * h8
    · show rL d (DB 1 + DB 1 - DB 2) = 0
      have h7 : rL d (DB 2) = 0 := hα.2.2 d hd
      have h8 : rL d (DB 1) = 0 := hα.1.2 d hd
      simp only [map_sub, map_add, h7, h8]; ring
  obtain ⟨dc, da, E, be, sdc, sda, o1, o2, o3, o4, o5, o6⟩ := laws_solve ht b (-DI 0) (-DI 1) (-DV) (-DB 1) (DB 1 + DB 1 - DB 2)
    (symA.neg_mem (h1 0)) (symA.neg_mem (h1 1)) (evF_neg hV) p1
  -- `b_*`
  obtain ⟨bs, sbs, ebs, vbs⟩ := dirichlet 4 (by norm_num) (by norm_num) (-DI 2) 0 (symA.neg_mem (h1 2)) (ev_sym symA.zero_mem)
  have vbs' : ∀ d, rL d bs = 0 := fun d => by have h7 : rL d (bs - 0) = 0 := vbs d; rwa [sub_zero] at h7
  obtain ⟨βe, hβ, hhs, hho⟩ := hs_facts sbs vbs'
  set β := V bs with hβd
  set h := hsL β with hhd
  -- `k`
  have k1 : Ev fun d => rL d (algebraMap ℝ Fld (1 / 2) * ((algebraMap ℝ Fld 2 - et ^ 2 - ze ^ 2) * β - DB 5)) := by
    refine evF_c _ (evF_sub ⟨fun d => ?_, fun d hd => ?_⟩ h5)
    · simp only [sub_mul, map_sub, rL_c, rL_et2, rL_ze2]
      have h7 := βe.1 d; have h8 := βe.1 (d - 2); have h9 := βe.1 (d + 2)
      simp only at h7 h8 h9
      rw [h7, h8, h9, show -(d - 2) = -d + 2 by ring, show -(d + 2) = -d - 2 by ring]; ring
    · simp only [sub_mul, map_sub, rL_c, rL_et2, rL_ze2]
      have h7 := βe.2 d hd; have h8 := βe.2 (d - 2) (by rw [Int.odd_iff] at hd ⊢; omega); have h9 := βe.2 (d + 2) (by rw [Int.odd_iff] at hd ⊢; omega)
      simp only at h7 h8 h9
      rw [h7, h8, h9]; ring
  obtain ⟨ks, sks, eks, vks⟩ := dirichlet 2 le_rfl (by norm_num) ((-(1 / 2) : ℝ) • DI 3) _ (symA.smul_mem (h1 3) _) k1
  -- `v`
  have sS : Sym ((6:ℝ) • ks - ra bs + (12:ℝ) • aeval (yF * b.ch) (X * scl (fun n => 1 / (n + 1)) be)
      + (12 * Analytic.lam t ^ 2 * Analytic.Amp t) • (yF * dc) - DI 4) :=
    symA.sub_mem (symA.add_mem (symA.add_mem (symA.sub_mem (symA.smul_mem sks _) (ra_sym sbs))
      (symA.smul_mem (aeval_sym (symA.mul_mem yF_sym b.sym.1) _) _)) (symA.smul_mem (symA.mul_mem yF_sym sdc) _)) (h1 4)
  have v1 : Ev fun d => rL d (algebraMap ℝ Fld (1 / 2) * ((1 + ze ^ 2) * h - (DB 3 + DB 0))) := by
    refine evF_c _ (evF_sub ⟨fun d => ?_, fun d hd => ?_⟩ hF.1)
    · simp only [add_mul, one_mul, map_add, rL_ze2]
      have h7 := hhs (-(d + 2))
      rw [neg_neg, show -(d + 2) + 2 = -d by ring] at h7
      have h8 := hhs (-d)
      rw [neg_neg] at h8
      rw [h7, h8]; ring
    · simp only [add_mul, one_mul, map_add, rL_ze2]
      rw [hho d hd, hho (d + 2) (by rw [Int.odd_iff] at hd ⊢; omega), add_zero]
  obtain ⟨vs, svs, evs, vvs⟩ := dirichlet 3 (by norm_num) (by norm_num) _ _ sS v1
  have f3 : ∀ d, rL d vs = 1 / 2 * (rL d h + rL (d + 2) h - (rL d (DB 3) + rL d (DB 0))) := fun d => by
    have h7 : rL d (vs - _) = 0 := vvs d
    rw [map_sub, sub_eq_zero, rL_c, map_sub, add_mul, one_mul, map_add, rL_ze2, map_add] at h7
    exact h7
  -- the harmonic part
  obtain ⟨R, hR⟩ : ∃ R : Fld, R = algebraMap ℝ Fld (-(1 / 3)) * (algebraMap ℝ Fld 4 * V vs + algebraMap ℝ Fld 8 * vs
      - (1 + algebraMap ℝ Fld 3 * ze ^ 2) * h - algebraMap ℝ Fld 2 * (1 - et ^ 2) * β + algebraMap ℝ Fld 2 * DB 4 + DB 0) := ⟨_, rfl⟩
  have Rv : ∀ d, rL d R = -(1 / 3) * (4 * rL d (V vs) + 8 * rL d vs - (rL d h + 3 * rL (d + 2) h) - 2 * (rL d β - rL (d - 2) β)
      + 2 * rL d (DB 4) + rL d (DB 0)) := fun d => by
    rw [hR]
    simp only [rL_c, map_add, map_sub, mul_assoc, add_mul, sub_mul, one_mul, rL_ze2, rL_et2]
  have R1 : Ev fun d => rL d R := by
    refine ⟨fun d => ?_, fun d hd => ?_⟩
    · simp only [Rv]
      have g1 := V_pair svs d
      have g2 := (ev_sym svs).1 d
      have g3 := f3 d
      have g4 := hhs d
      have g5 := hhs (d - 2)
      rw [show -(d - 2) = -d + 2 by ring, show d - 2 + 2 = d by ring] at g5
      have g6 := βe.1 d
      have g7 := βe.1 (d + 2)
      rw [show -(d + 2) = -d - 2 by ring] at g7
      have g8 := hβ d
      have g9 := hβ (d + 2)
      rw [show d + 2 - 2 = d by ring] at g9
      have g10 : rL d (DB 0) = rL (-d) (DB 0) := h0.1 d
      have g11 : rL d (DB 4 + (1 / 2 : ℝ) • DB 0) - rL (-d) (DB 4 + (1 / 2 : ℝ) • DB 0) = -d * rL d (DB 3 + DB 0) := hF.2.1 d
      simp only [map_add, map_smul, smul_eq_mul] at g2 g6 g7 g11
      rw [← g10] at g11 ⊢
      rw [← g2, g4, g5, ← g6, ← g7]
      push_cast at g9
      linear_combination (-(1 / 3)) * (4 * g1 + 2 * g11 - 4 * d * g3 + 2 * g8 + 2 * g9)
    · simp only [Rv]
      have hd2 : Odd (d + 2) := by rw [Int.odd_iff] at hd ⊢; omega
      have hd3 : Odd (d - 2) := by rw [Int.odd_iff] at hd ⊢; omega
      have g1 : rL d (DB 0) = 0 := h0.2 d hd
      have g2 : rL d (DB 4 + (1 / 2 : ℝ) • DB 0) = 0 := hF.2.2 d hd
      have g3 := βe.2 d hd
      have g4 := βe.2 _ hd3
      simp only at g3 g4
      rw [map_add, map_smul, g1, smul_zero, add_zero] at g2
      rw [(rL_odd svs hd).1, (rL_odd svs hd).2, hho d hd, hho _ hd2, g1, g2, g3, g4]; ring
  obtain ⟨M1, hM1⟩ := bd2 R
  obtain ⟨hh, ehh⟩ := exists_hh (fun d => rL d R) R1 M1 hM1
  have ehh' : ∀ d, rL d (fh hh) = rL d R := ehh
  -- `rr`
  obtain ⟨N, hN⟩ : ∃ N : Fld, N = algebraMap ℝ Fld (1 / 2) * (fh hh + (1 + ze ^ 2) * h - DB 0) := ⟨_, rfl⟩
  have N1 : Ev fun d => rL d N := by
    rw [hN]
    refine evF_c _ (evF_sub (evF_add ⟨fun d => ?_, fun d hd => ?_⟩ ⟨fun d => ?_, fun d hd => ?_⟩) h0)
    · simp only [ehh']; exact R1.1 d
    · simp only [ehh']; exact R1.2 d hd
    · simp only [add_mul, one_mul, map_add, rL_ze2]
      have h7 := hhs (-(d + 2))
      rw [neg_neg, show -(d + 2) + 2 = -d by ring] at h7
      have h8 := hhs (-d)
      rw [neg_neg] at h8
      rw [h7, h8]; ring
    · simp only [add_mul, one_mul, map_add, rL_ze2]
      rw [hho d hd, hho (d + 2) (by rw [Int.odd_iff] at hd ⊢; omega), add_zero]
  obtain ⟨M2, hM2⟩ := bd2 N
  obtain ⟨rr, srr, err⟩ := exists_vals (fun d => rL d N) N1 M2 hM2
  -- `ϑ` and `X`
  obtain ⟨W, hW⟩ : ∃ W : Fld, W = DB 6 - algebraMap ℝ Fld (5 / 4) * (algebraMap ℝ Fld (1 / 2) * (rhF * fh hh) + vs) := ⟨_, rfl⟩
  have W1 : Ev fun d => rL d W := by
    rw [hW]
    refine evF_sub h6 (evF_c _ (evF_add (evF_c _ ⟨fun d => ?_, fun d hd => ?_⟩) (ev_sym svs)))
    · simp only [rL_rh, ehh']; exact R1.1 d
    · simp only [rL_rh, ehh']; exact R1.2 d hd
  obtain ⟨M3, hM3⟩ := bd2 W
  obtain ⟨c, Xs, sXs, eXs⟩ := exists_X (fun d => rL d W) W1 M3 hM3
  let d : Dt := ⟨dc, da, bs, ks, vs, (2 / b.X0) • Xs, rr, hh, E, be, 4 / 5 * c⟩
  -- the rows
  have i0 : linI b d 0 + DI 0 = 0 := by
    show (La 5 dc + (Analytic.lam t ^ 2) • dc + (Analytic.lam t) • (b.ch * aeval (yF * b.ch) (scl (fun n => n + 2) E)) - aeval (yF * b.ch) be) + DI 0 = 0
    rw [o5]; ring
  have i1 : linI b d 1 + DI 1 = 0 := by
    show (La 5 da - (12 * Analytic.lam t) • dc - (12:ℝ) • (b.ch * aeval (yF * b.ch) E)) + DI 1 = 0
    rw [o6]; ring
  have i2 : linI b d 2 + DI 2 = 0 := by
    show La 4 bs + DI 2 = 0
    rw [ebs]; ring
  have i3 : linI b d 3 + DI 3 = 0 := by
    show (2:ℝ) • La 2 ks + DI 3 = 0
    rw [eks, smul_smul, show (2:ℝ) * -(1 / 2) = -1 by norm_num, neg_one_smul]; ring
  have i4 : linI b d 4 + DI 4 = 0 := by
    show (La 3 vs - (6:ℝ) • ks + ra bs - (12:ℝ) • aeval (yF * b.ch) (X * scl (fun n => 1 / (n + 1)) be)
      - (12 * Analytic.lam t ^ 2 * Analytic.Amp t) • (yF * dc)) + DI 4 = 0
    rw [evs]; ring
  have b0 : ∀ n, rL n (linB b d 0) = -rL n (DB 0) := fun n => by
    rw [row0]
    show rL n (rr + rr - (fh hh + (1 + ze ^ 2) * h)) = _
    have h7 := err n
    rw [hN, rL_c] at h7
    simp only [map_sub, map_add] at h7 ⊢
    linear_combination 2 * h7
  have b1 : ∀ n, rL n (linB b d 1 + DB 1) = 0 := fun n => by
    rw [row1]
    have h7 : rL n (da - -DB 1) = 0 := o3 n
    rwa [sub_neg_eq_add] at h7
  have b2 : ∀ n, rL n (linB b d 2 + DB 2) = 0 := fun n => by
    rw [row2]
    show rL n (V da + (da + da) + DB 2) = 0
    have h7 : rL n (da - -DB 1) = 0 := o3 n
    have h8 : rL n (V da - (DB 1 + DB 1 - DB 2)) = 0 := o4 n
    simp only [map_sub, map_add, map_neg] at h7 h8 ⊢
    linear_combination 2 * h7 + h8
  have b3 : ∀ n, rL n (linB b d 3) = -rL n (DB 3) := fun n => by
    have h7 := row3 b d n
    have h8 : rL n (algebraMap ℝ Fld 2 * d.vs - (1 + ze ^ 2) * hsL (V d.bs)) = 2 * rL n vs - (rL n h + rL (n + 2) h) := by
      show rL n (algebraMap ℝ Fld 2 * vs - (1 + ze ^ 2) * h) = _
      rw [map_sub, rL_c, add_mul, one_mul, map_add, rL_ze2]
    rw [h8, map_add, b0, f3] at h7
    linear_combination h7
  have b4 : ∀ n, rL n (linB b d 4) = -rL n (DB 4) := fun n => by
    have h7 := row4 b d n
    have h8 : rL n (algebraMap ℝ Fld 3 * fh d.hh + algebraMap ℝ Fld 4 * V d.vs + algebraMap ℝ Fld 8 * d.vs
        - (1 + algebraMap ℝ Fld 3 * ze ^ 2) * hsL (V d.bs) - algebraMap ℝ Fld 2 * (1 - et ^ 2) * V d.bs) =
        3 * rL n R + 4 * rL n (V vs) + 8 * rL n vs - (rL n h + 3 * rL (n + 2) h) - 2 * (rL n β - rL (n - 2) β) := by
      show rL n (algebraMap ℝ Fld 3 * fh hh + algebraMap ℝ Fld 4 * V vs + algebraMap ℝ Fld 8 * vs
        - (1 + algebraMap ℝ Fld 3 * ze ^ 2) * h - algebraMap ℝ Fld 2 * (1 - et ^ 2) * β) = _
      simp only [rL_c, map_add, map_sub, mul_assoc, add_mul, sub_mul, one_mul, rL_ze2, rL_et2, ehh']
    rw [h8, map_add, rL_c, b0, Rv] at h7
    linear_combination (1 / 2) * h7
  have b5 : ∀ n, rL n (linB b d 5) = -rL n (DB 5) := fun n => by
    rw [row5]
    show rL n (algebraMap ℝ Fld 2 * ks - (algebraMap ℝ Fld 2 - et ^ 2 - ze ^ 2) * β) = _
    have h7 : rL n (ks - _) = 0 := vks n
    rw [map_sub, rL_c, map_sub] at h7
    rw [map_sub, rL_c]
    linear_combination 2 * h7
  have b6 : ∀ n, rL n (linB b d 6 + DB 6) = 0 := fun n => by
    rw [row6]
    show rL n (algebraMap ℝ Fld (5 / 4) * (algebraMap ℝ Fld (4 / 5 * c) - (algebraMap ℝ Fld (1 / 2) * (rhF * fh hh) + vs))
      - (2 * b.X0) • (yS * ((2 / b.X0) • Xs)) + DB 6) = 0
    have h7 := eXs n
    rw [hW] at h7
    have h8 : rL n (yS * ((2 / b.X0) • Xs)) = 2 / b.X0 * (1 / 4 * (2 * rL n Xs - rL (n - 2) Xs - rL (n + 2) Xs)) := by
      have e : yS * ((2 / b.X0) • Xs) = (2 / b.X0) • ((1 / 4 : ℝ) • (algebraMap ℝ Fld 2 * Xs - et ^ 2 * Xs - ze ^ 2 * Xs)) := by
        unfold yS
        rw [mul_smul_comm, smul_mul_assoc, sub_mul, sub_mul, map_ofNat]
      rw [e, map_smul, map_smul, map_sub, map_sub, rL_c, rL_et2, rL_ze2]; rfl
    have h9 := b.X0_pos.ne'
    simp only [map_sub, map_add, rL_c, rL_alg, map_smul, smul_eq_mul] at h7 ⊢
    rw [h8]
    have h10 : 2 * b.X0 * (2 / b.X0 * (1 / 4 * (2 * rL n Xs - rL (n - 2) Xs - rL (n + 2) Xs))) = 2 * rL n Xs - rL (n - 2) Xs - rL (n + 2) Xs := by
      field_simp; ring
    rw [h10, ← h7]
    split <;> ring
  refine ⟨d, ⟨⟨sdc, sda, sbs, sks, svs, symA.smul_mem sXs _, srr⟩, o1, vbs'⟩, fun i => ?_, fun i => ?_, fun n => ?_⟩
  · exact match i with
      | 0 => i0 | 1 => i1 | 2 => i2 | 3 => i3 | 4 => i4
  · have nz : ∀ {F G : Fld}, (∀ n, rL n F = -rL n G) → VS (F + G) := fun {F G} h7 n => by
      show rL n (F + G) = 0
      rw [map_add, h7, neg_add_cancel]
    exact match i with
      | 0 => nz b0 | 1 => b1 | 2 => b2 | 3 => nz b3 | 4 => nz b4 | 5 => nz b5 | 6 => b6
  · have h7 : rL n (V dc - -DV) = 0 := o2 n
    rwa [sub_neg_eq_add] at h7

end

end ExA

end KerrPerfectFluid
