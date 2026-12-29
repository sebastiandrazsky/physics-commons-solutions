import KerrSource.Core.Real.Derivatives
import KerrSource.Core.Real.Laws

/-! # Finiteness, symmetry and values of the entries of the rows -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

/-! ## Radii -/

theorem ra5 {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1) : Ra 5 5 ν := ⟨by norm_num, by norm_num, by norm_num, h0, h1⟩
theorem ra4 {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1) : Ra 4 4 ν := ⟨by norm_num, by norm_num, by norm_num, h0, h1⟩

/-- Everything first order, and `La`. -/
def Q4 {ν : ℝ} (h : Ra 4 4 ν) (F : Mu Fld) : Prop := (F ∈ SA h ∧ mc Dz F ∈ SA h ∧ mc Dn F ∈ SA h ∧ mc dY F ∈ SA h) ∧
  mc V F ∈ SA h ∧ mc Vb F ∈ SA h ∧ ∀ n : ℕ, n ≤ 5 → mc (La n) F ∈ SA h

section

variable {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1) {F : Mu Fld}

theorem q4_of (hF : F ∈ SA (ra5 h0 h1)) : Q4 (ra4 h0 h1) F := by
  have o := fun D hD => mem_op (ra5 h0 h1) (ra4 h0 h1) (by norm_num) (by norm_num) hF D hD
  refine ⟨⟨mem_mono (ra5 h0 h1) (ra4 h0 h1) (by norm_num) (by norm_num) le_rfl hF, o Dz ?_, o Dn ?_, o dY ?_⟩, o V ?_, o Vb ?_, fun n hn => o _ ?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, hn, rfl⟩))))))

end

theorem ht_pt {q Z ν : ℝ} (h : Ra q Z ν) (hZ : 1 ≤ Z) {μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {p : Pt} (hy : 0 ≤ p.1) (h1 : p.1 + p.2 ^ 2 ≤ 1) :
    Ht h (ce μ (zt p) (zc p)) := by
  have a := zt_norm hy h1
  have b : ‖zc p‖ ≤ 1 := by rwa [RCLike.norm_conj]
  refine ht_ce h h0 hμ (a.trans hZ) (b.trans hZ) ?_
  rw [norm_mul]
  exact (mul_le_one₀ a (norm_nonneg _) b).trans h.q1

/-! ## The state -/

theorem sw_of {F : Mu Fld} (h : ∀ k, Sym (PowerSeries.coeff k F)) : Sw F F := fun k => (h k).1
theorem sw_hz (w : St) : Sw w.hz w.hn := fun k => by
  rw [St.hz, St.hn, coeff_mc, coeff_mc]
  exact (SwF.ze.pow 2).aeval _
theorem sw_Fh (w : St) : Sw w.Fh w.Fh := by
  have h := (sw_hz w).add (sw_hz w).symm
  rwa [add_comm w.hn w.hz] at h
theorem sw_be1 : Sw be1 be1 := ((Sw.const _).mul Sw.rh).sub ((Sw.const _).mul (Sw.rh.pow 2))
theorem sw_uu {w : St} (h : Sw w.vs w.vs) : Sw w.uu w.uu := ((Sw.const _).mul (Sw.rh.mul (sw_Fh w))).add h
theorem sw_bb {w : St} (h : Sw w.bs w.bs) : Sw w.bb w.bb := (sw_be1.add (Sw.dv_ _)).add h
theorem sw_U0 : Sw U0F U0F := ((Sw.const _).mul Sw.rh).sub (Sw.const _)
theorem sw_U1 : Sw U1F U1F := (((Sw.const _).mul Sw.rh).sub ((Sw.const _).mul (Sw.rh.pow 2))).sub (Sw.const _)
theorem ev_sub {F G : Mu Fld} (h : EvF F) (h' : EvF G) : EvF (F - G) := by
  have h1 : F - G = F + cF (-1) * G := by rw [cF_eq, map_neg, map_one]; ring
  rw [h1]; exact h.add ((EvF.const _).mul h')
theorem ev_rh2 : EvF (K0 rhF ^ 2) := by rw [sq]; exact EvF.rh.mul EvF.rh
theorem ev_U0 : EvF U0F := ev_sub ((EvF.const _).mul EvF.rh) (EvF.const _)
theorem ev_U1 : EvF U1F := ev_sub (ev_sub ((EvF.const _).mul EvF.rh) ((EvF.const _).mul ev_rh2)) (EvF.const _)

section rad

variable {q Z ν : ℝ} (h : Ra q Z ν)

theorem mem_be1 : be1 ∈ SA h := sub_mem (mul_mem (mem_cF h _) (mem_K0 h _)) (mul_mem (mem_cF h _) (pow_mem (mem_K0 h _) 2))
theorem mem_U0 : U0F ∈ SA h := sub_mem (mul_mem (mem_cF h _) (mem_K0 h _)) (mem_cF h _)
theorem mem_U1 : U1F ∈ SA h :=
  sub_mem (sub_mem (mul_mem (mem_cF h _) (mem_K0 h _)) (mul_mem (mem_cF h _) (pow_mem (mem_K0 h _) 2))) (mem_cF h _)

end rad

section bds

variable {w : St} {Z ν r : ℝ} {B0 : ℝ≥0} (hB : Bds w Z ν r B0)
include hB

theorem ra6 : Ra 6 Z ν := ⟨by norm_num, by nlinarith [hB.hZ], by linarith [hB.hZ], hB.ν0, hB.ν1⟩
/-- From `Bds` to radius 5. -/
theorem to5 {F : Mu Fld} (hF : F ∈ SA (ra6 hB)) : F ∈ SA (ra5 hB.ν0 hB.ν1) :=
  mem_mono (ra6 hB) _ (by norm_num) (by linarith [hB.hZ]) le_rfl hF
theorem op5 {F : Mu Fld} (hF : F ∈ SA (ra6 hB)) (D : Fld →ₗ[ℝ] Fld)
    (hD : D = V ∨ D = Vb ∨ D = Dz ∨ D = Dn ∨ D = dv ∨ D = dY ∨ D = ra ∨ (∃ n : ℕ, n ≤ 5 ∧ D = La n)) : mc D F ∈ SA (ra5 hB.ν0 hB.ν1) :=
  mem_op (ra6 hB) _ (by norm_num) (by linarith [hB.hZ]) hF D hD
theorem fin6 {F : Mu Fld} (hF : Nq 6 Z ν F ≤ B0) : F ∈ SA (ra6 hB) := hF.trans_lt ENNReal.coe_lt_top
theorem hz6 : w.hz ∈ SA (ra6 hB) := fin6 hB hB.h.1
theorem hn6 : w.hn ∈ SA (ra6 hB) := fin6 hB hB.h.2

theorem uu6 : w.uu ∈ SA (ra6 hB) :=
  add_mem (mul_mem (mem_cF _ _) (mul_mem (mem_K0 _ _) (add_mem (hz6 hB) (hn6 hB)))) (fin6 hB hB.i.2.2.2.2)
theorem bhh5 : w.bhh ∈ SA (ra5 hB.ν0 hB.ν1) :=
  op5 hB (sub_mem (mul_mem (mem_K0 _ _) (hn6 hB)) (mul_mem (mem_K0 _ _) (hz6 hB))) dv (by simp)
theorem Dzz5 : mc Dz (K0 ze * w.hz) ∈ SA (ra5 hB.ν0 hB.ν1) := op5 hB (mul_mem (mem_K0 _ _) (hz6 hB)) Dz (by simp)
theorem Dnn5 : mc Dn (K0 et * w.hn) ∈ SA (ra5 hB.ν0 hB.ν1) := op5 hB (mul_mem (mem_K0 _ _) (hn6 hB)) Dn (by simp)
theorem kah5 : w.kah ∈ SA (ra5 hB.ν0 hB.ν1) := mul_mem (mem_cF _ _) (add_mem (Dzz5 hB) (Dnn5 hB))
theorem bb5 : w.bb ∈ SA (ra5 hB.ν0 hB.ν1) := add_mem (add_mem (mem_be1 _) (bhh5 hB)) (to5 hB (fin6 hB hB.i.2.2.1))
theorem kk5 : w.kk ∈ SA (ra5 hB.ν0 hB.ν1) := add_mem (add_mem (mem_be1 _) (kah5 hB)) (to5 hB (fin6 hB hB.i.2.2.2.1))
theorem ch4 : Q4 (ra4 hB.ν0 hB.ν1) w.ch := q4_of hB.ν0 hB.ν1 (to5 hB (fin6 hB hB.i.1))
theorem al4 : Q4 (ra4 hB.ν0 hB.ν1) w.al := q4_of hB.ν0 hB.ν1 (to5 hB (fin6 hB hB.i.2.1))
theorem uu4 : Q4 (ra4 hB.ν0 hB.ν1) w.uu := q4_of hB.ν0 hB.ν1 (to5 hB (uu6 hB))
theorem bb4 : Q4 (ra4 hB.ν0 hB.ν1) w.bb := q4_of hB.ν0 hB.ν1 (bb5 hB)
theorem kk4 : Q4 (ra4 hB.ν0 hB.ν1) w.kk := q4_of hB.ν0 hB.ν1 (kk5 hB)
theorem bs4 : Q4 (ra4 hB.ν0 hB.ν1) w.bs := q4_of hB.ν0 hB.ν1 (to5 hB (fin6 hB hB.i.2.2.1))
theorem bhh4 : Q4 (ra4 hB.ν0 hB.ν1) w.bhh := q4_of hB.ν0 hB.ν1 (bhh5 hB)
theorem U04 : Q4 (ra4 hB.ν0 hB.ν1) U0F := q4_of hB.ν0 hB.ν1 (mem_U0 _)
theorem U14 : Q4 (ra4 hB.ν0 hB.ν1) U1F := q4_of hB.ν0 hB.ν1 (mem_U1 _)

/-! ## The laws -/

theorem Nl_add (E F : Mu ℝ[X]) : Nl r ν (E + F) ≤ Nl r ν E + Nl r ν F := by
  have hν := hB.ν0.le
  have hr := hB.r0.le
  rw [Nl, Nl, Nl, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, map_add, Polynomial.coeff_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
omit hB in
theorem Nl_C (c : ℝ) : Nl r ν (K0 (C c)) < ⊤ := by
  rw [Nl, tsum_eq_single (0, 0)]
  · exact ENNReal.ofReal_lt_top
  · rintro ⟨k, n⟩ hk
    dsimp only
    rw [K0, PowerSeries.coeff_C]
    split_ifs with h
    · rw [Polynomial.coeff_C, if_neg (fun h' => hk (by rw [h, h'])), abs_zero, mul_zero, ENNReal.ofReal_zero]
    · rw [Polynomial.coeff_zero, abs_zero, mul_zero, ENNReal.ofReal_zero]
theorem L1_fin (t : ℝ) : Nl r ν (w.L1 t) < ⊤ :=
  (Nl_add hB _ _).trans_lt (ENNReal.add_lt_top.2 ⟨Nl_C _, hB.l.1.trans_lt ENNReal.coe_lt_top⟩)
theorem Qp_fin (t : ℝ) : Nl r ν (w.Qp t) < ⊤ :=
  (Nl_add hB _ _).trans_lt (ENNReal.add_lt_top.2 ⟨Nl_C _, hB.l.2.trans_lt ENNReal.coe_lt_top⟩)
/-- The laws, composed with `s`: finite, and the value. -/
theorem cpl_ce {E : Mu ℝ[X]} (hE : Nl (r / 2) ν E < ⊤) : cpl E w.s ∈ SA (ra4 hB.ν0 hB.ν1) ∧ ∀ {μ : ℝ}, 0 ≤ μ → μ ≤ ν → ∀ {p : Pt}, 0 ≤ p.1 →
    p.1 + p.2 ^ 2 ≤ 1 → ∀ x : ℝ, (x : ℂ) = ce μ (zt p) (zc p) w.s → ce μ (zt p) (zc p) (cpl E w.s) = le_ μ E x := by
  obtain ⟨h1, h2⟩ := ce_cpl (ra6 hB) (half_pos hB.r0) E hE w.s hB.s
  refine ⟨mem_mono (ra6 hB) _ (by norm_num) (by linarith [hB.hZ]) le_rfl (h1.trans_lt hE), fun h0 hμ p hy hp x hx => ?_⟩
  have a := zt_norm hy hp
  have b : ‖zc p‖ ≤ 1 := by rwa [RCLike.norm_conj]
  have hZ := hB.hZ
  refine h2 h0 hμ (a.trans (by linarith)) (b.trans (by linarith)) ?_ x hx
  rw [norm_mul]
  exact (mul_le_one₀ a (norm_nonneg _) b).trans (by norm_num)

end bds

/-! ## The argument of the geometric series -/

theorem Nq_eps {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1) : Nq 4 4 ν eps ≤ ENNReal.ofReal ν := by
  have hr := ra4 h0 h1
  have e : (eps : Mu Fld) = mu * (mu * (cF (5 / 8) + cF (-5 / 16) * (mu * mu))) := by
    rw [show (eps : Mu Fld) = mu ^ 2 * (cF (5 / 8) - cF (5 / 16) * mu ^ 2) from rfl, show (-5 / 16 : ℝ) = -(5 / 16) by norm_num,
      cF_eq (-(5 / 16)), map_neg, ← cF_eq]
    ring
  obtain ⟨m, a, c, u⟩ := Nq_alg hr
  have o : ENNReal.ofReal ν ≤ 1 := ENNReal.ofReal_le_one.2 h1
  rw [e]
  calc _ ≤ Nq 4 4 ν mu * (Nq 4 4 ν mu * (Nq 4 4 ν (cF (5 / 8)) + Nq 4 4 ν (cF (-5 / 16)) * (Nq 4 4 ν mu * Nq 4 4 ν mu))) :=
        (m _ _).trans (mul_le_mul' le_rfl ((m _ _).trans (mul_le_mul' le_rfl ((a _ _).trans (add_le_add le_rfl ((m _ _).trans
          (mul_le_mul' le_rfl (m _ _))))))))
    _ ≤ ENNReal.ofReal ν * (1 * (ENNReal.ofReal (5 / 8) + ENNReal.ofReal (5 / 16) * (1 * 1))) := by
        rw [u, cF_eq, cF_eq, c, c, show |(5 / 8 : ℝ)| = 5 / 8 by norm_num, show |(-5 / 16 : ℝ)| = 5 / 16 by norm_num]
        exact mul_le_mul' le_rfl (mul_le_mul' o (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' o o))))
    _ ≤ ENNReal.ofReal ν * 1 := by
        refine mul_le_mul' le_rfl ?_
        rw [one_mul, one_mul, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_one.2 (by norm_num)
    _ = _ := mul_one _
theorem eps_small {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1) {F : Mu Fld} (hF : F ∈ SA (ra4 h0 h1)) : ∃ ν', 0 < ν' ∧ ν' ≤ ν ∧ ν' ≤ 1 / 2 ∧
    Nq 4 4 ν' (eps ^ 2 * F) ≤ 1 / 2 := by
  set M := (Nq 4 4 ν F).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨min ν (1 / (2 * (M + 1))), lt_min h0 (by positivity), min_le_left _ _, (min_le_right _ _).trans ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · set ν' := min ν (1 / (2 * (M + 1)))
    have h0' : 0 < ν' := lt_min h0 (by positivity)
    have hle : ν' ≤ ν := min_le_left _ _
    have hr := ra4 h0' (hle.trans h1)
    have o : ENNReal.ofReal ν' ≤ 1 := ENNReal.ofReal_le_one.2 (hle.trans h1)
    have e : Nq 4 4 ν F = ENNReal.ofReal M := (ENNReal.ofReal_toReal (ne_of_lt hF)).symm
    calc Nq 4 4 ν' (eps ^ 2 * F) ≤ Nq 4 4 ν' eps * Nq 4 4 ν' eps * Nq 4 4 ν' F := by
          rw [sq]; exact ((Nq_alg hr).1 _ _).trans (mul_le_mul' ((Nq_alg hr).1 _ _) le_rfl)
      _ ≤ ENNReal.ofReal ν' * 1 * Nq 4 4 ν F := mul_le_mul' (mul_le_mul' (Nq_eps h0' (hle.trans h1)) ((Nq_eps h0' (hle.trans h1)).trans o))
          (Nq_mono (by norm_num) le_rfl (by norm_num) le_rfl h0'.le hle F)
      _ = ENNReal.ofReal (ν' * M) := by rw [mul_one, e, ENNReal.ofReal_mul h0'.le]
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : ν' * (2 * (M + 1)) ≤ 1 := by
            have := min_le_right ν (1 / (2 * (M + 1)))
            rwa [le_div_iff₀ (by positivity)] at this
          nlinarith
      _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

/-! ## Values of the explicit fields -/

section val

variable {q Z ν : ℝ} {h : Ra q Z ν} {μ : ℝ} {p : Pt} (H : Ht h (ce μ (zt p) (zc p))) (hy : 0 ≤ p.1)
include H hy

theorem val_rh : ce μ (zt p) (zc p) (K0 rhF) = ((p.1 + p.2 ^ 2 : ℝ) : ℂ) := by rw [ce_rh H, zt_mul hy]
theorem val_y : ce μ (zt p) (zc p) (K0 yF) = p.1 := by
  rw [ce_y H, show (zt p - zc p) ^ 2 = (zc p - zt p) ^ 2 by ring, zt_sub_sq hy]; ring
theorem val_U0 : ce μ (zt p) (zc p) U0F = U0r p := by
  rw [U0F, H.sub (mul_mem (mem_cF h _) (mem_K0 h _)) (mem_cF h _), H.mul (mem_cF h _) (mem_K0 h _), H.cF, H.cF, val_rh H hy, U0r]
  push_cast; ring
theorem val_U1 : ce μ (zt p) (zc p) U1F = U1r p := by
  have m1 := mem_K0 h rhF
  have m2 := mul_mem (mem_cF h (9 / 20)) (pow_mem m1 2)
  have m3 := mul_mem (mem_cF h (9 / 10)) m1
  rw [U1F, H.sub (sub_mem m3 m2) (mem_cF h _), H.sub m3 m2, H.mul (mem_cF h _) m1, H.mul (mem_cF h _) (pow_mem m1 2), H.pow m1,
    H.cF, H.cF, val_rh H hy, U1r]
  push_cast; ring

end val

/-- An explicit symmetric field, with derivatives, at an interior point. -/
theorem at_expl {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1) {F : Mu Fld} (hs : Sw F F) (he : EvF F) (hF : Q4 (ra4 h0 h1) F) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ ν)
    {f : Pt → ℝ} (hf : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 → ce μ (zt p) (zc p) F = f p) {p : Pt} (hy : 0 < p.1) (hp : p.1 + p.2 ^ 2 < 1) :
    At (ra4 h0 h1) (ce μ (zt p) (zc p)) p f F := by
  obtain ⟨a, w1, -, w2⟩ := arr_of (q := 4) (Z := 4) (by norm_num) (by norm_num) F (sym_of hs he) hF.1.1 hμ0 hμ
  refine (At.of_ev ⟨w1, w2⟩ hs (ht_pt _ (by norm_num) hμ0 hμ hy.le hp.le) hy.le hp.le hF.1).congr ?_
  have o : IsOpen {x : Pt | 0 < x.1 ∧ x.1 + x.2 ^ 2 < 1} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (f := fun x : Pt => x.1 + x.2 ^ 2) (by fun_prop) continuous_const)
  filter_upwards [o.mem_nhds ⟨hy, hp⟩] with x hx
  have := (w2 x hx.1.le hx.2.le).1
  rw [hf x hx.1.le hx.2.le] at this
  exact_mod_cast this

end

end RV

end ExA

end KerrPerfectFluid
