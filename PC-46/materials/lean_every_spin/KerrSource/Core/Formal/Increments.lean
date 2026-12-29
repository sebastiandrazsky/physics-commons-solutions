import KerrSource.Core.Formal.StatesBelowOrder

/-! # The formal solution: a change of order `k` and the interior rows -/

open Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace Formal1

/-! ### The increments of the entries -/

theorem Inc.mcL {k : ℕ} {a b : Mu Fld} {δ : Fld} (φ : Fld →ₗ[ℝ] Fld) (h : Inc k a b δ) : Inc k (ExA.mc φ a) (ExA.mc φ b) (φ δ) :=
  h.mc φ (map_add φ)
theorem c0_mul (a b : Mu Fld) : PowerSeries.coeff 0 (a * b) = PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := z0_mul a b
theorem c0_num (n : ℕ) [n.AtLeastTwo] : PowerSeries.coeff 0 (OfNat.ofNat n : Mu Fld) = OfNat.ofNat n := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_ofNat]
theorem c0_cF (c : ℝ) : PowerSeries.coeff 0 (cF c) = algebraMap ℝ Fld c := z0_cF c
theorem c0_alg (c : ℝ) : PowerSeries.coeff 0 (algebraMap ℝ (Mu Fld) c) = algebraMap ℝ Fld c := z0_alg c

macro "incs" : tactic => `(tactic| repeat (first
  | with_reducible assumption | with_reducible exact Inc.refl _ _
  | with_reducible apply Inc.add | with_reducible apply Inc.sub | (with_reducible_and_instances apply Inc.mul; on_goal 1 => assumption)
  | with_reducible_and_instances apply Inc.mcL))

macro "zs" : tactic => `(tactic| simp only [z0_add, z0_sub, z0_mul, z0_mc', z0_K0, z0_cF, z0_alg, coeff_K0, c0_cF, c0_alg, c0_num, c0_mul, z0_two, z0_one,
  zero_mul, mul_zero, add_zero, zero_add, sub_zero, map_zero])

section inc

variable {t : ℝ} {b : Base t} {w : St} {k : ℕ} (hk : 1 ≤ k) (d : Dt)

theorem i_hz : Inc k w.hz (w.pert k d).hz (z0 d.st.hz) :=
  ((Inc.pert k w.hh d.hh).mc (aeval (ze ^ 2) : ℝ[X] → Fld) (map_add _)).congr (by
    rw [St.hz, z0_mc, show PowerSeries.coeff 0 d.st.hh = d.hh from coeff_K0 _])
theorem i_hn : Inc k w.hn (w.pert k d).hn (z0 d.st.hn) :=
  ((Inc.pert k w.hh d.hh).mc (aeval (et ^ 2) : ℝ[X] → Fld) (map_add _)).congr (by
    rw [St.hn, z0_mc, show PowerSeries.coeff 0 d.st.hh = d.hh from coeff_K0 _])

include hk

theorem i_bhh : Inc k w.bhh (w.pert k d).bhh (z0 d.st.bhh) := by
  have h1 := i_hz (w := w) (k := k) d; have h2 := i_hn (w := w) (k := k) d
  unfold St.bhh; refine Inc.congr (by incs) ?_; zs
theorem i_kah : Inc k w.kah (w.pert k d).kah (z0 d.st.kah) := by
  have h1 := i_hz (w := w) (k := k) d; have h2 := i_hn (w := w) (k := k) d
  unfold St.kah; refine Inc.congr (by incs) ?_; zs
theorem i_uh : Inc k w.uh (w.pert k d).uh (z0 d.st.uh) := by
  have h1 := i_hz (w := w) (k := k) d; have h2 := i_hn (w := w) (k := k) d
  unfold St.uh St.Fh; refine Inc.congr (by incs) ?_; zs
theorem i_uu : Inc k w.uu (w.pert k d).uu (z0 d.st.uh + d.vs) := (i_uh hk d).add (Inc.pert k _ _)
theorem i_bb : Inc k w.bb (w.pert k d).bb (z0 d.st.bhh + d.bs) :=
  (((Inc.refl k _).add (i_bhh hk d)).add (Inc.pert k w.bs d.bs)).congr (by rw [zero_add])
theorem i_kk : Inc k w.kk (w.pert k d).kk (z0 d.st.kah + d.ks) :=
  (((Inc.refl k _).add (i_kah hk d)).add (Inc.pert k w.ks d.ks)).congr (by rw [zero_add])
omit hk in
theorem i_bS : Inc k w.bS (w.pert k d).bS (z0 d.st.bS) :=
  ((Inc.pert k w.bs d.bs).mcL V).congr (by rw [St.bS, z0_mc']; exact congrArg V (z0_K0 _).symm)
omit hk in
theorem i_hs : Inc k w.hs (w.pert k d).hs (z0 d.st.hs) := ((i_bS d).mcL hsL).congr (by rw [St.hs, z0_mc'])
theorem i_s (h0 : PowerSeries.coeff 0 w.ch = b.ch) : Inc k w.s (w.pert k d).s (yF * d.ch) := by
  refine (Inc.mul hk (Inc.refl k (K0 yF)) (Inc.pert k w.ch d.ch)).congr ?_
  zs

omit hk in
theorem s0_eq (h0 : PowerSeries.coeff 0 w.ch = b.ch) : PowerSeries.coeff 0 w.s = yF * b.ch := by
  rw [St.s, c0_mul, h0, coeff_K0]

theorem i_law {E E' : Mu ℝ[X]} {ε : ℝ[X]} (h0 : PowerSeries.coeff 0 w.ch = b.ch) (φ : ℝ[X] → ℝ[X]) (hφ : ∀ p q, φ (p + q) = φ p + φ q)
    (hE : Inc k E E' ε) (c1 c2 : ℝ) (h : φ (PowerSeries.coeff 0 E) = C c1 + C c2 * X) :
    Inc k (cpl (mc φ E) w.s) (cpl (mc φ E') (w.pert k d).s) (algebraMap ℝ Fld c2 * (yF * d.ch) + aeval (yF * b.ch) (φ ε)) ∧
    PowerSeries.coeff 0 (cpl (mc φ E) w.s) = algebraMap ℝ Fld c1 + algebraMap ℝ Fld c2 * (yF * b.ch) := by
  constructor
  · refine (Inc.cpl hk (hE.mc φ hφ) (i_s hk d h0)).congr ?_
    rw [coeff_mc, h, s0_eq h0]
    simp
  · rw [coeff0_cpl, coeff_mc, h, s0_eq h0]
    simp
omit hk in
theorem mc_id {A : Type} [Semiring A] (a : Mu A) : mc id a = a := by ext n; simp

omit hk in
theorem D_alg (D : Fld →ₗ[ℝ] Fld) (c : ℝ) (F : Fld) : D (algebraMap ℝ Fld c * F) = algebraMap ℝ Fld c * D F := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_mul_assoc, one_mul]
omit hk in
theorem c0_DnU0 : PowerSeries.coeff 0 (mc Dn U0F) = algebraMap ℝ Fld (1 / 2) * ze := by
  show z0 (mc Dn U0F) = _
  rw [z0_mc', U0F, z0_sub, z0_mul, z0_cF, z0_K0, z0_cF, map_sub, Dn_alg, D_alg, Dn_rh, sub_zero]
omit hk in
theorem c0_DzU0 : PowerSeries.coeff 0 (mc Dz U0F) = algebraMap ℝ Fld (1 / 2) * et := by
  show z0 (mc Dz U0F) = _
  rw [z0_mc', U0F, z0_sub, z0_mul, z0_cF, z0_K0, z0_cF, map_sub, Dz_alg, D_alg, Dz_rh, sub_zero]
theorem i_gb : Inc k (gM w.bb U0F) (gM (w.pert k d).bb U0F) (ra (z0 d.st.bhh + d.bs)) := by
  have h := i_bb (w := w) hk d
  set β := z0 d.st.bhh + d.bs
  unfold gM; refine Inc.congr (by incs) ?_
  rw [c0_DnU0, c0_DzU0]
  zs
  have : ra β = Dz β * ze + Dn β * et := by rw [V_ze, Vb_et]; rfl
  rw [this]; algebra

/-- Linearisation of the interior rows. -/
theorem lead_inc (ho : w.Over b) (i : Fin 5) :
    Inc k ((w.ia t).lead (K0 rhF) i) (((w.pert k d).ia t).lead (K0 rhF) i) (linI b d i) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := ho
  have hch : Inc k w.ch (w.pert k d).ch d.ch := Inc.pert k _ _
  have hal : Inc k w.al (w.pert k d).al d.al := Inc.pert k _ _
  have hL : Inc k (w.L1 t) ((w.pert k d).L1 t) d.E := ((Inc.refl k _).add (Inc.pert k w.E d.E)).congr (by rw [zero_add])
  have hQ : Inc k (w.Qp t) ((w.pert k d).Qp t) d.be := ((Inc.refl k _).add (Inc.pert k w.be d.be)).congr (by rw [zero_add])
  have eL : PowerSeries.coeff 0 (w.L1 t) = C (Analytic.lam t) := by rw [St.L1, map_add, o9, add_zero, coeff_K0]
  have eQ : PowerSeries.coeff 0 (w.Qp t) = C (Analytic.lam t ^ 2 * Analytic.Amp t) := by rw [St.Qp, map_add, o10, add_zero, coeff_K0]
  obtain ⟨a1, a2⟩ := i_law hk d o1 id (fun _ _ => rfl) hL (Analytic.lam t) 0 (by rw [eL]; simp)
  obtain ⟨a3, a4⟩ := i_law hk d o1 (scl fun n => n + 1) (scl_add _) hL (Analytic.lam t) 0 (by rw [eL, scl_C]; simp)
  obtain ⟨a5, -⟩ := i_law hk d o1 id (fun _ _ => rfl) hQ (Analytic.lam t ^ 2 * Analytic.Amp t) 0 (by rw [eQ]; simp)
  obtain ⟨a6, -⟩ := i_law hk d o1 (fun p => X * scl (fun n => 1 / (n + 1)) p) (fun p q => by simp only [scl_add, mul_add]) hQ 0
    (Analytic.lam t ^ 2 * Analytic.Amp t) (by simp only [eQ, scl_C]; simp [mul_comm])
  rw [mc_id, mc_id, id] at a1
  rw [mc_id] at a2
  rw [mc_id, mc_id, id] at a5
  have H := harm_id d.st
  have H1 : La 4 (z0 d.st.bhh) = 0 := by have := congrArg z0 H.2.2.1; rwa [z0_mc'] at this
  have H2 : La 2 (z0 d.st.kah) = 0 := by have := congrArg z0 H.2.2.2.1; rwa [z0_mc'] at this
  have H3 : La 3 (z0 d.st.uh) = algebraMap ℝ Fld 6 * z0 d.st.kah - ra (z0 d.st.bhh) := by
    have := congrArg z0 H.2.2.2.2.1; rwa [z0_mc', z0_sub, z0_mul, z0_mc', z0_cF] at this
  match i with
  | 0 =>
    show Inc k (mc (La 5) w.ch + w.ch * cpl (w.L1 t) w.s * cpl (mc (scl fun n => n + 1) (w.L1 t)) w.s - cpl (w.Qp t) w.s)
      (mc (La 5) (w.pert k d).ch + (w.pert k d).ch * cpl ((w.pert k d).L1 t) (w.pert k d).s *
        cpl (mc (scl fun n => n + 1) ((w.pert k d).L1 t)) (w.pert k d).s - cpl ((w.pert k d).Qp t) (w.pert k d).s)
      (La 5 d.ch + (Analytic.lam t ^ 2) • d.ch + Analytic.lam t • (b.ch * aeval (yF * b.ch) (scl (fun n => n + 2) d.E))
        - aeval (yF * b.ch) d.be)
    refine Inc.congr (by incs) ?_
    rw [c0_mul, a2, a4, o1, scl_two, map_add]
    simp only [map_zero, zero_mul, add_zero, zero_add]
    algebra
  | 1 =>
    show Inc k (mc (La 5) w.al - 12 * w.ch * cpl (w.L1 t) w.s) (mc (La 5) (w.pert k d).al - 12 * (w.pert k d).ch *
        cpl ((w.pert k d).L1 t) (w.pert k d).s)
      (La 5 d.al - (12 * Analytic.lam t) • d.ch - (12:ℝ) • (b.ch * aeval (yF * b.ch) d.E))
    refine Inc.congr (by incs) ?_
    rw [c0_mul, a2, o1, c0_num]
    simp only [map_zero, zero_mul, add_zero, zero_add]
    algebra
  | 2 =>
    have h := i_bb (w := w) hk d
    show Inc k (mc (La 4) w.bb + 6 * K0 rhF - 6) (mc (La 4) (w.pert k d).bb + 6 * K0 rhF - 6) (La 4 d.bs)
    refine Inc.congr (by incs) ?_
    rw [map_add, H1]; ring
  | 3 =>
    have h := i_kk (w := w) hk d
    show Inc k (2 * mc (La 2) w.kk + 8 * K0 rhF - 6) (2 * mc (La 2) (w.pert k d).kk + 8 * K0 rhF - 6) ((2:ℝ) • La 2 d.ks)
    refine Inc.congr (by incs) ?_
    rw [map_add, H2, c0_num]; algebra
  | 4 =>
    have h := i_kk (w := w) hk d
    have h' := i_uu (w := w) hk d
    have h'' := i_gb (w := w) hk d
    show Inc k (mc (La 3) w.uu - 12 * cpl (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) w.s + gM w.bb U0F - 6 * w.kk
        + algebraMap ℝ (Mu Fld) (27 / 5) + algebraMap ℝ (Mu Fld) (132 / 5) * K0 rhF - algebraMap ℝ (Mu Fld) (93 / 5) * K0 rhF ^ 2)
      (mc (La 3) (w.pert k d).uu - 12 * cpl (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) ((w.pert k d).Qp t)) (w.pert k d).s
        + gM (w.pert k d).bb U0F - 6 * (w.pert k d).kk + algebraMap ℝ (Mu Fld) (27 / 5) + algebraMap ℝ (Mu Fld) (132 / 5) * K0 rhF
        - algebraMap ℝ (Mu Fld) (93 / 5) * K0 rhF ^ 2)
      (La 3 d.vs - (6:ℝ) • d.ks + ra d.bs - (12:ℝ) • aeval (yF * b.ch) (X * scl (fun n => 1 / (n + 1)) d.be)
        - (12 * Analytic.lam t ^ 2 * Analytic.Amp t) • (yF * d.ch))
    refine Inc.congr (by incs) ?_
    rw [map_add (La 3), map_add ra, H3, c0_num, c0_num]
    simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
    algebra

/-! ### The entries on `S` -/

omit hk in
theorem zero_hz : z0 Dt.zero.st.hz = 0 := by
  rw [St.hz, z0_mc, show PowerSeries.coeff 0 Dt.zero.st.hh = 0 from coeff_K0 _, map_zero]
omit hk in
theorem zero_hn : z0 Dt.zero.st.hn = 0 := by
  rw [St.hn, z0_mc, show PowerSeries.coeff 0 Dt.zero.st.hh = 0 from coeff_K0 _, map_zero]
omit hk in
theorem zero_bS : z0 Dt.zero.st.bS = 0 := by
  rw [St.bS, z0_mc', show z0 Dt.zero.st.bs = 0 from z0_K0 _, map_zero]
omit hk in
theorem zero_hs : z0 Dt.zero.st.hs = 0 := by rw [St.hs, z0_mc', zero_bS, map_zero]
omit hk in
theorem zero_uu : z0 Dt.zero.st.uu = 0 := by
  rw [St.uu, St.uh, St.Fh]; zs; rw [zero_hz, zero_hn, show z0 Dt.zero.st.vs = 0 from z0_K0 _]; ring
omit hk in
theorem zero_kah : z0 Dt.zero.st.kah = 0 := by
  rw [St.kah]; zs; rw [zero_hz, zero_hn]; simp

theorem blead_inc (ho : w.Over b) (i : Fin 7) : Inc k (w.ba.lead i) ((w.pert k d).ba.lead i) (linB b d i) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := ho
  have h1 := i_hz (w := w) (k := k) d; have h2 := i_hn (w := w) (k := k) d; have h3 := i_hs (w := w) (k := k) d
  have h4 := i_bS (w := w) (k := k) d
  have h5 : Inc k w.uu (w.pert k d).uu (z0 d.st.uu) := (i_uu hk d).congr (by
    rw [St.uu, z0_add]; exact congrArg (_ + ·) (z0_K0 _).symm)
  have rr : Inc k w.ba.rr (w.pert k d).ba.rr (z0 d.st.ba.rr - z0 Dt.zero.st.ba.rr) := (Inc.pert k w.rr d.rr).congr (by
    show d.rr = z0 (K0 d.rr) - z0 (K0 0); rw [z0_K0, z0_K0, sub_zero])
  have al : Inc k w.ba.al (w.pert k d).ba.al (z0 d.st.ba.al - z0 Dt.zero.st.ba.al) := (Inc.pert k w.al d.al).congr (by
    show d.al = z0 (K0 d.al) - z0 (K0 0); rw [z0_K0, z0_K0, sub_zero])
  have Va : Inc k w.ba.Va (w.pert k d).ba.Va (z0 d.st.ba.Va - z0 Dt.zero.st.ba.Va) := ((Inc.pert k w.al d.al).mcL V).congr (by
    show V d.al = z0 (mc V (K0 d.al)) - z0 (mc V (K0 0))
    rw [z0_mc', z0_mc', z0_K0, z0_K0, map_zero, sub_zero])
  have u : Inc k w.ba.u (w.pert k d).ba.u (z0 d.st.ba.u - z0 Dt.zero.st.ba.u) := h5.congr (by
    show _ = _ - z0 Dt.zero.st.uu; rw [zero_uu, sub_zero]; rfl)
  have Vu : Inc k w.ba.Vu (w.pert k d).ba.Vu (z0 d.st.ba.Vu - z0 Dt.zero.st.ba.Vu) := (h5.mcL V).congr (by
    show _ = z0 (mc V d.st.uu) - z0 (mc V Dt.zero.st.uu); zs; rw [zero_uu, map_zero, sub_zero])
  have ka : Inc k w.ba.ka (w.pert k d).ba.ka (z0 d.st.ba.ka - z0 Dt.zero.st.ba.ka) :=
    ((i_kah hk d).add (Inc.pert k w.ks d.ks)).congr (by
      show _ = z0 (d.st.kah + K0 d.ks) - z0 (Dt.zero.st.kah + K0 0); zs; rw [zero_kah, sub_zero])
  have p1 : Inc k w.ba.p1' (w.pert k d).ba.p1' (z0 d.st.ba.p1' - z0 Dt.zero.st.ba.p1') := by
    show Inc k (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + w.hz + w.hs)
      (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + (w.pert k d).hz + (w.pert k d).hs)
      (z0 (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + d.st.hz + d.st.hs) -
        z0 (cF (3 / 4) + cF (1 / 4) * K0 (et ^ 2) + Dt.zero.st.hz + Dt.zero.st.hs))
    refine Inc.congr (by incs) ?_; zs; rw [zero_hz, zero_hs]; ring
  have p2 : Inc k w.ba.p2' (w.pert k d).ba.p2' (z0 d.st.ba.p2' - z0 Dt.zero.st.ba.p2') := by
    show Inc k (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + w.hn + K0 (ze ^ 2) * w.hs)
      (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + (w.pert k d).hn + K0 (ze ^ 2) * (w.pert k d).hs)
      (z0 (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + d.st.hn + K0 (ze ^ 2) * d.st.hs) -
        z0 (cF (3 / 4) + cF (1 / 4) * K0 (ze ^ 2) + Dt.zero.st.hn + K0 (ze ^ 2) * Dt.zero.st.hs))
    refine Inc.congr (by incs) ?_; zs; rw [zero_hn, zero_hs]; ring
  have q1 : Inc k w.ba.q1' (w.pert k d).ba.q1' (z0 d.st.ba.q1' - z0 Dt.zero.st.ba.q1') := by
    show Inc k (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * w.hz) + (1 - K0 (et ^ 2)) * w.bS)
      (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * (w.pert k d).hz) + (1 - K0 (et ^ 2)) * (w.pert k d).bS)
      (z0 (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * d.st.hz) + (1 - K0 (et ^ 2)) * d.st.bS) -
        z0 (cF (3 / 4) - cF (1 / 4) * K0 (et ^ 2) + mc Dz (K0 ze * Dt.zero.st.hz) + (1 - K0 (et ^ 2)) * Dt.zero.st.bS))
    refine Inc.congr (by incs) ?_; zs
    rw [zero_hz, zero_bS, mul_zero, map_zero, show PowerSeries.coeff 0 (1 - K0 (et ^ 2) : Mu Fld) = 1 - et ^ 2 by
      show z0 _ = _; zs]; ring
  have q2 : Inc k w.ba.q2' (w.pert k d).ba.q2' (z0 d.st.ba.q2' - z0 Dt.zero.st.ba.q2') := by
    show Inc k (cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * w.hn) + (1 - K0 (ze ^ 2)) * w.bS)
      (cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * (w.pert k d).hn) + (1 - K0 (ze ^ 2)) * (w.pert k d).bS)
      (z0 (cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * d.st.hn) + (1 - K0 (ze ^ 2)) * d.st.bS) -
        z0 (cF (3 / 4) - cF (1 / 4) * K0 (ze ^ 2) + mc Dn (K0 et * Dt.zero.st.hn) + (1 - K0 (ze ^ 2)) * Dt.zero.st.bS))
    refine Inc.congr (by incs) ?_; zs
    rw [zero_hn, zero_bS, mul_zero, map_zero, show PowerSeries.coeff 0 (1 - K0 (ze ^ 2) : Mu Fld) = 1 - ze ^ 2 by
      show z0 _ = _; zs]; ring
  have T1 : z0 d.st.ba.T = z0 Dt.zero.st.ba.T := rfl
  have T2 : z0 d.st.ba.Ti = z0 Dt.zero.st.ba.Ti := rfl
  have T3 : PowerSeries.coeff 0 w.ba.T = z0 Dt.zero.st.ba.T := rfl
  have c2 : PowerSeries.coeff 0 (2 : Mu Fld) = 2 := c0_num 2
  have c4' : PowerSeries.coeff 0 (4 : Mu Fld) = 4 := c0_num 4
  match i with
  | 0 =>
    have key : ∀ x : BA (Mu Fld), x.lead 0 = 2 * x.rr - x.p1' - x.p2'
        + algebraMap ℝ _ (Spin.j ^ 2 - 1) * (algebraMap ℝ _ (1 / 4) * (2 - x.T - x.Ti)) := fun x => rfl
    show Inc k (w.ba.lead 0) ((w.pert k d).ba.lead 0) (z0 (d.st.ba.lead 0) - z0 (Dt.zero.st.ba.lead 0))
    rw [key, key, key, key]
    refine Inc.congr ((((Inc.mul hk (Inc.refl k 2) rr).sub p1).sub p2).add (Inc.refl k _)) ?_
    zs; simp only [c2, T1, T2]; ring
  | 1 =>
    show Inc k (w.ba.al + 2 * algebraMap ℝ (Mu Fld) Spin.j) ((w.pert k d).ba.al + 2 * algebraMap ℝ (Mu Fld) Spin.j)
      (z0 (d.st.ba.al + 2 * algebraMap ℝ (Mu Fld) Spin.j) - z0 (Dt.zero.st.ba.al + 2 * algebraMap ℝ (Mu Fld) Spin.j))
    refine Inc.congr (al.add (Inc.refl k _)) ?_; zs; ring
  | 2 =>
    show Inc k (w.ba.Va + 2 * w.ba.al + algebraMap ℝ (Mu Fld) Spin.j) ((w.pert k d).ba.Va + 2 * (w.pert k d).ba.al + algebraMap ℝ (Mu Fld) Spin.j)
      (z0 (d.st.ba.Va + 2 * d.st.ba.al + algebraMap ℝ (Mu Fld) Spin.j) - z0 (Dt.zero.st.ba.Va + 2 * Dt.zero.st.ba.al + algebraMap ℝ (Mu Fld) Spin.j))
    refine Inc.congr ((Va.add (Inc.mul hk (Inc.refl k 2) al)).add (Inc.refl k _)) ?_; zs; simp only [c2]; ring
  | 3 =>
    have key : ∀ x : BA (Mu Fld), x.lead 3 = 2 * x.u - 2 * x.rr - (algebraMap ℝ _ (1 / 3) + algebraMap ℝ _ (1 / 2) * (x.T + x.Ti)
        + algebraMap ℝ _ (Spin.j ^ 2 - 1) * (algebraMap ℝ _ (1 / 2) * (x.T + x.Ti + 2))) := fun x => by
      show 2 * x.u - 2 * x.rr - algebraMap ℝ _ (1 / 3) - algebraMap ℝ _ (1 / 2) * (x.T + x.Ti)
        - algebraMap ℝ _ (Spin.j ^ 2 - 1) * (algebraMap ℝ _ (1 / 2) * (x.T + x.Ti + 2)) = _; ring
    show Inc k (w.ba.lead 3) ((w.pert k d).ba.lead 3) (z0 (d.st.ba.lead 3) - z0 (Dt.zero.st.ba.lead 3))
    rw [key, key, key, key]
    refine Inc.congr (((Inc.mul hk (Inc.refl k 2) u).sub (Inc.mul hk (Inc.refl k 2) rr)).sub (Inc.refl k _)) ?_
    zs; simp only [c2, T1, T2]; ring
  | 4 =>
    have key : ∀ x : BA (Mu Fld), x.lead 4 = 2 * x.Vu + 4 * x.u - x.rr - x.p2' - x.q1' - (algebraMap ℝ _ (1 / 6) - algebraMap ℝ _ (1 / 4) * x.T
        + algebraMap ℝ _ (3 / 4) * x.Ti - algebraMap ℝ _ (Spin.j ^ 2 - 1) * (algebraMap ℝ _ (1 / 2) * (x.T - 2 * x.Ti - 1))) := fun x => by
      show 2 * x.Vu + 4 * x.u - x.rr - x.p2' - x.q1' - algebraMap ℝ _ (1 / 6) + algebraMap ℝ _ (1 / 4) * x.T - algebraMap ℝ _ (3 / 4) * x.Ti
        + algebraMap ℝ _ (Spin.j ^ 2 - 1) * (algebraMap ℝ _ (1 / 2) * (x.T - 2 * x.Ti - 1)) = _
      ring
    show Inc k (w.ba.lead 4) ((w.pert k d).ba.lead 4) (z0 (d.st.ba.lead 4) - z0 (Dt.zero.st.ba.lead 4))
    rw [key, key, key, key]
    refine Inc.congr (((((Inc.mul hk (Inc.refl k 2) Vu).add (Inc.mul hk (Inc.refl k 4) u)).sub rr).sub p2).sub q1 |>.sub (Inc.refl k _)) ?_
    have : z0 (4 : Mu Fld) = 4 := c0_num 4
    zs; simp only [c2, c4', T1, T2, this]; ring
  | 5 =>
    have key : ∀ x : BA (Mu Fld), x.lead 5 = 2 * x.ka - x.q1' - x.q2' - (-algebraMap ℝ _ (3 / 2) + algebraMap ℝ _ (1 / 4) * (x.T + x.Ti)) := fun x => by
      show 2 * x.ka - x.q1' - x.q2' + algebraMap ℝ _ (3 / 2) - algebraMap ℝ _ (1 / 4) * (x.T + x.Ti) = _; ring
    show Inc k (w.ba.lead 5) ((w.pert k d).ba.lead 5) (z0 (d.st.ba.lead 5) - z0 (Dt.zero.st.ba.lead 5))
    rw [key, key, key, key]
    refine Inc.congr (((Inc.mul hk (Inc.refl k 2) ka).sub q1).sub q2 |>.sub (Inc.refl k _)) ?_
    zs; simp only [c2, T1, T2]; ring
  | 6 =>
    have th : Inc k (cM w.th) (cM (w.pert k d).th) (algebraMap ℝ Fld d.th) := (Inc.pert k w.th d.th).mc _ (map_add _)
    have Xx : Inc k w.Xs (w.pert k d).Xs d.Xs := Inc.pert k _ _
    show Inc k (algebraMap ℝ (Mu Fld) (5 / 4) * (cM w.th - w.uu) - algebraMap ℝ (Mu Fld) (1 / 4) * (2 - K0 (et ^ 2) - K0 (ze ^ 2)) * w.Xs ^ 2)
      (algebraMap ℝ (Mu Fld) (5 / 4) * (cM (w.pert k d).th - (w.pert k d).uu)
        - algebraMap ℝ (Mu Fld) (1 / 4) * (2 - K0 (et ^ 2) - K0 (ze ^ 2)) * (w.pert k d).Xs ^ 2)
      (z0 (cF (5 / 4) * (cM (K0 d.th) - d.st.uu)) - (2 * b.X0) • ((1 / 4 : ℝ) • (2 - et ^ 2 - ze ^ 2) * d.Xs))
    rw [pow_two w.Xs, pow_two (w.pert k d).Xs]
    refine Inc.congr (by incs) ?_
    have e1 : PowerSeries.coeff 0 (2 - K0 (et ^ 2) - K0 (ze ^ 2) : Mu Fld) = 2 - et ^ 2 - ze ^ 2 := by show z0 _ = _; zs
    have e2 : z0 (cM (K0 d.th)) = algebraMap ℝ Fld d.th := by rw [cM, z0_mc, coeff_K0]
    zs
    rw [e1, e2, o6]
    algebra

end inc

theorem lin_step {t : ℝ} (b : Base t) (w : St) (ho : w.Over b) (k : ℕ) (hk : 1 ≤ k) (d : Dt) (K : ℕ) (hK : k + 1 ≤ K) :
    (∀ j < k, ∀ i, PowerSeries.coeff j (((w.pert k d).ia t).rows K i) = PowerSeries.coeff j ((w.ia t).rows K i)) ∧
    (∀ i, PowerSeries.coeff k (((w.pert k d).ia t).rows K i) = PowerSeries.coeff k ((w.ia t).rows K i) + linI b d i) ∧
    (∀ j < k, ∀ i, PowerSeries.coeff j ((w.pert k d).ba.rows K epr i) = PowerSeries.coeff j (w.ba.rows K epr i)) ∧
    ∀ i, PowerSeries.coeff k ((w.pert k d).ba.rows K epr i) = PowerSeries.coeff k (w.ba.rows K epr i) + linB b d i := by
  obtain ⟨Y, y1, y2⟩ := ia_pair (pert_cg w k d) t
  obtain ⟨Z, z1, z2⟩ := ba_pair (pert_cg w k d)
  obtain ⟨a1, a2⟩ := ia_key (K := K) (by omega) Y y1 y2 (K0 rhF) (ia_std t _) (ia_std t _) rfl rfl rfl rfl
  obtain ⟨a3, a4⟩ := ba_key (K := K) (by omega) Z z1 z2 rfl rfl
  refine ⟨fun j hj i => (a1 i j hj).symm, fun i => ?_, fun j hj i => (a3 i j hj).symm, fun i => ?_⟩
  · rw [a2 i, (lead_inc hk d ho i).2]; ring
  · rw [a4 i, (blead_inc hk d ho i).2]; ring

end Formal1

end

end ExA

end KerrPerfectFluid
