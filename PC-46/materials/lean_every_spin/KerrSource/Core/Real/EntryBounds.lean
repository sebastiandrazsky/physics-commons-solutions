import KerrSource.Core.Real.EntryFiniteness

/-! # Uniform bounds of the entries of the rows -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

/-- For all large `B`. -/
def UB (P : ℝ≥0 → Prop) : Prop := ∃ B0, ∀ B, B0 ≤ B → P B
theorem UB.and {P Q : ℝ≥0 → Prop} : UB P → UB Q → UB fun B => P B ∧ Q B := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
  ⟨max a b, fun B h => ⟨ha B ((le_max_left _ _).trans h), hb B ((le_max_right _ _).trans h)⟩⟩
theorem UB.of {q Z ν : ℝ} {h : Ra q Z ν} {F : Mu Fld} (hF : F ∈ SA h) : UB fun B => Nq q Z ν F ≤ B :=
  ⟨(Nq q Z ν F).toNNReal, fun B hB => by
    rw [← ENNReal.coe_toNNReal (ne_of_lt hF)]; exact_mod_cast hB⟩

theorem iaf_mono {p q : Mu Fld → Prop} (h : ∀ F, p F → q F) {x : IA (Mu Fld)} (hx : RealEv.IAf p x) : RealEv.IAf q x := by
  obtain ⟨c1, c2, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25,
    a26, a27, a28, a29, a30, a31, a32, a33, a34, a35⟩, b1, b2, b3, b4, b5, b6, b7⟩ := hx
  exact ⟨h _ c1, h _ c2, ⟨⟨h _ a1, h _ a2, h _ a3, h _ a4, h _ a5, h _ a6, h _ a7, h _ a8, h _ a9, h _ a10, h _ a11, h _ a12, h _ a13, h _ a14,
    h _ a15⟩, h _ a16, h _ a17, h _ a18, h _ a19, h _ a20, h _ a21, h _ a22, h _ a23, h _ a24, h _ a25, h _ a26, h _ a27, h _ a28, h _ a29,
    h _ a30, h _ a31, h _ a32, h _ a33, h _ a34, h _ a35⟩, h _ b1, h _ b2, h _ b3, h _ b4, h _ b5, h _ b6, h _ b7⟩
theorem ia_ub {q Z ν : ℝ} {h : Ra q Z ν} {x : IA (Mu Fld)} (hx : RealEv.IAf (· ∈ SA h) x) : ∃ B0 : ℝ≥0,
    x.All (fun F => Nq q Z ν F ≤ B0) ∧ Nq q Z ν x.LU0 ≤ B0 ∧ Nq q Z ν x.LU1 ≤ B0 ∧ Nq q Z ν x.Lu ≤ B0 ∧ Nq q Z ν x.Lb ≤ B0 ∧
      Nq q Z ν x.Lk ≤ B0 ∧ Nq q Z ν x.La ≤ B0 ∧ Nq q Z ν x.Lc ≤ B0 := by
  suffices H : UB fun B0 => x.All (fun F => Nq q Z ν F ≤ B0) ∧ Nq q Z ν x.LU0 ≤ B0 ∧ Nq q Z ν x.LU1 ≤ B0 ∧ Nq q Z ν x.Lu ≤ B0 ∧
      Nq q Z ν x.Lb ≤ B0 ∧ Nq q Z ν x.Lk ≤ B0 ∧ Nq q Z ν x.La ≤ B0 ∧ Nq q Z ν x.Lc ≤ B0 from by
    obtain ⟨B, h⟩ := H; exact ⟨B, h B le_rfl⟩
  obtain ⟨c1, c2, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25,
    a26, a27, a28, a29, a30, a31, a32, a33, a34, a35⟩, b1, b2, b3, b4, b5, b6, b7⟩ := hx
  exact UB.and (.and (.and (.of a1) (.and (.of a2) (.and (.of a3) (.and (.of a4) (.and (.of a5) (.and (.of a6) (.and (.of a7) (.and (.of a8)
    (.and (.of a9) (.and (.of a10) (.and (.of a11) (.and (.of a12) (.and (.of a13) (.and (.of a14) (.of a15))))))))))))))) (.and (.of a16)
    (.and (.of a17) (.and (.of a18) (.and (.of a19) (.and (.of a20) (.and (.of a21) (.and (.of a22) (.and (.of a23) (.and (.of a24)
    (.and (.of a25) (.and (.of a26) (.and (.of a27) (.and (.of a28) (.and (.of a29) (.and (.of a30) (.and (.of a31) (.and (.of a32)
    (.and (.of a33) (.and (.of a34) (.of a35))))))))))))))))))))) (.and (.of b1) (.and (.of b2) (.and (.of b3) (.and (.of b4) (.and (.of b5)
    (.and (.of b6) (.of b7)))))))
theorem ba_mono {p q : Mu Fld → Prop} (h : ∀ F, p F → q F) {x : BA (Mu Fld)} (hx : x.All p) : x.All q := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hx
  exact ⟨h _ a1, h _ a2, h _ a3, h _ a4, h _ a5, h _ a6, h _ a7, h _ a8, h _ a9, h _ a10, h _ a11, h _ a12, h _ a13, h _ a14, h _ a15, h _ a16⟩
theorem ba_ub {q Z ν : ℝ} {h : Ra q Z ν} {x : BA (Mu Fld)} (hx : x.All (· ∈ SA h)) : ∃ B0 : ℝ≥0, x.All fun F => Nq q Z ν F ≤ B0 := by
  suffices H : UB fun B0 => x.All fun F => Nq q Z ν F ≤ B0 from by obtain ⟨B, h⟩ := H; exact ⟨B, h B le_rfl⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hx
  exact UB.and (.of a1) (.and (.of a2) (.and (.of a3) (.and (.of a4) (.and (.of a5) (.and (.of a6) (.and (.of a7) (.and (.of a8)
    (.and (.of a9) (.and (.of a10) (.and (.of a11) (.and (.of a12) (.and (.of a13) (.and (.of a14) (.and (.of a15) (.of a16)))))))))))))))

/-! ## The factors in the derived laws -/

theorem c1 (n : ℕ) : |((n:ℝ) + 1)| ≤ n + 1 := (abs_of_nonneg (by positivity)).le
theorem c2 (n : ℕ) : |1 / ((n:ℝ) + 1)| ≤ n + 1 := by
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
theorem c3 (n : ℕ) : |1 / (((n:ℝ) + 1) * (n + 2))| ≤ n + 1 := by
  have := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg this this, mul_nonneg this (mul_nonneg this this)]
theorem c4 (n : ℕ) : |1 / ((n:ℝ) + 2)| ≤ n + 1 := by
  have := (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith
theorem Nl_mono {r r' ν : ℝ} (h0 : 0 ≤ r') (h : r' ≤ r) (hν : 0 ≤ ν) (E : Mu ℝ[X]) : Nl r' ν E ≤ Nl r ν E :=
  ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (by gcongr)

theorem gQ {ν : ℝ} {h : Ra 4 4 ν} {F G : Mu Fld} (a : Q4 h F) (b : Q4 h G) : gM F G ∈ SA h :=
  mul_mem (mem_cF h _) (add_mem (mul_mem a.1.2.1 b.1.2.2.1) (mul_mem a.1.2.2.1 b.1.2.1))
theorem GyQ {ν : ℝ} {h : Ra 4 4 ν} {F : Mu Fld} (a : Q4 h F) : GyM F ∈ SA h :=
  add_mem (add_mem (mul_mem (mem_K0 h _) (gQ a a)) (mul_mem (mem_cF h _) (mul_mem (mul_mem (mem_K0 h _) a.1.1) a.1.2.2.2)))
    (mul_mem (mem_cF h _) (pow_mem a.1.1 2))

section

variable {w : St} {Z ν r : ℝ} {B0 : ℝ≥0} (hB : Bds w Z ν r B0)
include hB

/-- All derived laws have finite norm at `3r/4`. -/
theorem laws_fin (t : ℝ) {s : ℝ} (hs : 0 < s) (hr : s < r) : Nl s ν (w.L1 t) < ⊤ ∧ Nl s ν (mc (scl fun n => n + 1) (w.L1 t)) < ⊤ ∧
    Nl s ν (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) < ⊤ ∧ Nl s ν (w.Qp t) < ⊤ ∧
    Nl s ν (mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p) (w.Qp t)) < ⊤ ∧
    Nl s ν (mc (scl fun n => 1 / (n + 2)) (w.L1 t)) < ⊤ := by
  have a := L1_fin hB t
  have b := Qp_fin hB t
  have hν := hB.ν0.le
  exact ⟨(Nl_mono hs.le hr.le hν _).trans_lt a, Nl_scl hs hr hν c1 a, Nl_X hs hν (Nl_scl hs hr hν c2 b), (Nl_mono hs.le hr.le hν _).trans_lt b,
    Nl_X hs hν (Nl_scl hs hr hν c3 b), Nl_scl hs hr hν c4 a⟩
theorem ia_mem (t : ℝ) : RealEv.IAf (· ∈ SA (ra4 hB.ν0 hB.ν1)) (w.ia t) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := laws_fin hB t (half_pos hB.r0) (half_lt_self hB.r0)
  have a := al4 hB
  have b := bb4 hB
  have c := ch4 hB
  have u := uu4 hB
  have k := kk4 hB
  have U0 := U04 hB
  have U1 := U14 hB
  exact ⟨mem_eps _, mem_csM _, ⟨⟨mem_K0 _ _, U0.1.1, U1.1.1, u.1.1, b.1.1, k.1.1, a.1.1, c.1.1, (cpl_ce hB l1).1, (cpl_ce hB l2).1,
    (cpl_ce hB l3).1, (cpl_ce hB l4).1, (cpl_ce hB l5).1, (cpl_ce hB l6).1, mem_cM _ (hB.th.trans_lt ENNReal.coe_lt_top)⟩,
    gQ a U0, gQ a U1, gQ a u, gQ a b, gQ b U0, gQ b U1, gQ b u, gQ c b, gQ U0 U0, gQ U0 U1, gQ U0 u, gQ U1 U1, gQ U1 u, gQ u u, GyQ a, GyQ c,
    U0.1.2.2.2, U1.1.2.2.2, u.1.2.2.2, b.1.2.2.2⟩, U0.2.2.2 3 (by norm_num), U1.2.2.2 3 (by norm_num), u.2.2.2 3 (by norm_num),
    b.2.2.2 4 (by norm_num), k.2.2.2 2 (by norm_num), a.2.2.2 5 (by norm_num), c.2.2.2 5 (by norm_num)⟩

end

theorem sw_kk {w : St} (h : Sw w.ks w.ks) : Sw w.kk w.kk := by
  have h1 := ((Sw.K SwF.ze).mul (sw_hz w)).DzDn
  have h2 := h1.add h1.symm
  rw [add_comm (mc Dn _)] at h2
  exact (sw_be1.add ((Sw.const _).mul h2)).add h

end

end RV

end ExA

end KerrPerfectFluid
