import KerrSource.Core.Real.EntryBounds

/-! # The entries of the rows in the interior as real numbers -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace RV

noncomputable section

theorem le3 : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  simp
theorem eμ_bd {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1 / 20) : 0 < eμ μ ∧ eμ μ ≤ μ ∧ eμ μ ≤ 1 / 100 ∧ eμ μ ^ 2 ≤ μ ∧ eμ μ ^ 3 ≤ μ := by
  have a : 0 < eμ μ := by
    unfold eμ
    have : 0 < 5 / 8 - 5 / 16 * μ ^ 2 := by nlinarith
    positivity
  have b : eμ μ ≤ μ ^ 2 := by unfold eμ; nlinarith [sq_nonneg μ, sq_nonneg (μ ^ 2)]
  have c : eμ μ ≤ μ := b.trans (by nlinarith)
  refine ⟨a, c, b.trans (by nlinarith), ?_, ?_⟩
  · nlinarith
  · have : eμ μ ^ 2 ≤ 1 := by nlinarith
    nlinarith
theorem box_of {p : Pt} (hy : 0 ≤ p.1) (hp : p.1 + p.2 ^ 2 ≤ 1) : p ∈ ExB.box (3 / 2) := by
  have h2 : |p.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  exact ⟨by rw [abs_of_nonneg hy]; nlinarith [sq_nonneg p.2], h2.trans_lt (by norm_num)⟩
theorem box_nhds {p : Pt} (hy : 0 ≤ p.1) (hp : p.1 + p.2 ^ 2 ≤ 1) : ExB.box (3 / 2) ∈ 𝓝 p := (ExB.Ev_isOpen_box _).mem_nhds (box_of hy hp)
theorem ev_sm {a : ExB.Arr} (ha : ExB.WS (3 / 2) a) {p : Pt} (hy : 0 ≤ p.1) (hp : p.1 + p.2 ^ 2 ≤ 1) : ContDiffAt ℝ 3 (ExB.ev a) p :=
  ((ExB.contDiffOn_ev ha).contDiffAt (box_nhds hy hp)).of_le le3

section

variable {w : St} {Z ν r : ℝ} {B0 : ℝ≥0} (hB : Bds w Z ν r B0)
include hB

theorem th_bd {μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) : |∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th| ≤ B0 := by
  have hν := hB.ν0.le
  have h1 : Summable fun k : ℕ => ν ^ k * |PowerSeries.coeff k w.th| :=
    (ENNReal.summable_toReal (hB.th.trans_lt ENNReal.coe_lt_top).ne).congr fun k => by rw [ENNReal.toReal_ofReal (by positivity)]
  have h2 := hB.th
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h1, ← ENNReal.ofReal_coe_nnreal] at h2
  refine le_trans ?_ ((ENNReal.ofReal_le_ofReal_iff B0.2).1 h2)
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded h1.hasSum fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  gcongr
/-- The value of `s = y χ`. -/
theorem s_val {μ : ℝ} {p : Pt} {a : ExB.Arr} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) (hy : 0 ≤ p.1) (hp : p.1 + p.2 ^ 2 ≤ 1) (i : IsEv μ a w.ch) :
    ((p.1 * ExB.ev a p : ℝ) : ℂ) = ce μ (zt p) (zc p) w.s := by
  have H := ht_pt (ra4 hB.ν0 hB.ν1) (by norm_num) h0 hμ hy hp
  rw [St.s, H.mul (mem_K0 _ _) (ch4 hB).1.1, val_y H hy, ← (i.2 p hy hp).1]
  push_cast; rfl
omit hB in
/-- `q² = q₀² + 2 e² B`. -/
theorem q2_val {t μ : ℝ} {W : ExB.Raw} {au : ExB.Arr} (rv : RVal t w μ r W au) {s : ℝ} (hs : |s| ≤ r) :
    W.toScaled.q2 (eμ μ) s = (Real.exp (-eμ μ) * (1 + eμ μ ^ 3 * ∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th) +
      eμ μ ^ 2 * le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) s) ^ 2 := by
  have h1 : W.toScaled.B s = ExB.ev1 W.B s := rfl
  have h2 : W.toScaled.τ = W.τ := rfl
  rw [Scaled.q2, h1, h2, rv.B s hs, rv.τ, show -2 * eμ μ = -eμ μ + -eμ μ by ring, Real.exp_add]
  ring

end

/-- The entries as real numbers. -/
def xI (t : ℝ) (w : St) (μ : ℝ) (S : Scaled) (uf : Pt → ℝ) (p : Pt) : IA ℝ where
  e := eμ μ
  cs := 1 - μ ^ 2
  y := p.1
  U0 := U0r p
  U1 := U1r p
  u := uf p
  bh := S.bh p
  kh := S.kh p
  al := S.α p
  ch := S.χ p
  L1 := le_ μ (w.L1 t) (p.1 * S.χ p)
  Lp := le_ μ (mc (scl fun n => n + 1) (w.L1 t)) (p.1 * S.χ p)
  Q := le_ μ (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) (p.1 * S.χ p)
  Qp := le_ μ (w.Qp t) (p.1 * S.χ p)
  J := le_ μ (mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p) (w.Qp t)) (p.1 * S.χ p)
  I2 := le_ μ (mc (scl fun n => 1 / (n + 2)) (w.L1 t)) (p.1 * S.χ p)
  th := ∑' k : ℕ, μ ^ k * PowerSeries.coeff k w.th
  gaU0 := gdot S.α U0r p
  gaU1 := gdot S.α U1r p
  gau := gdot S.α uf p
  gab := gdot S.α S.bh p
  gbU0 := gdot S.bh U0r p
  gbU1 := gdot S.bh U1r p
  gbu := gdot S.bh uf p
  gcb := gdot S.χ S.bh p
  g00 := gdot U0r U0r p
  g01 := gdot U0r U1r p
  g0u := gdot U0r uf p
  g11 := gdot U1r U1r p
  g1u := gdot U1r uf p
  guu := gdot uf uf p
  Gya := Gyr S.α p
  Gyc := Gyr S.χ p
  yU0 := dy U0r p
  yU1 := dy U1r p
  yu := dy uf p
  yb := dy S.bh p
  LU0 := Lap (3:ℕ) U0r p
  LU1 := Lap (3:ℕ) U1r p
  Lu := Lap (3:ℕ) uf p
  Lb := Lap (4:ℕ) S.bh p
  Lk := Lap (2:ℕ) S.kh p
  La := Lap (5:ℕ) S.α p
  Lc := Lap (5:ℕ) S.χ p

/-- They are the values of the formal entries. -/
theorem xI_map {t μ : ℝ} {w : St} {Z ν r : ℝ} {B0 : ℝ≥0} (hB : Bds w Z ν r B0) {W : ExB.Raw} {au : ExB.Arr}
    (rv : RVal t w μ r W au) (h0 : 0 < μ) (hμ : μ ≤ ν) {p : Pt} (hy : 0 < p.1) (hp : p.1 + p.2 ^ 2 < 1) :
    (xI t w μ W.toScaled (ExB.ev au) p).map Complex.ofRealAm = (w.ia t).map (ce μ (zt p) (zc p)) := by
  have H := ht_pt (ra4 hB.ν0 hB.ν1) (by norm_num) h0.le hμ hy.le hp.le
  have a : At _ _ p W.toScaled.α w.al := At.of_ev rv.a (sw_of fun k => (hB.sym k).2.1) H hy.le hp.le (al4 hB).1
  have b : At _ _ p W.toScaled.bh w.bb := At.of_ev rv.b (sw_bb (sw_of fun k => (hB.sym k).2.2.1)) H hy.le hp.le (bb4 hB).1
  have k : At _ _ p W.toScaled.kh w.kk := At.of_ev rv.k (sw_kk (sw_of fun k => (hB.sym k).2.2.2.1)) H hy.le hp.le (kk4 hB).1
  have c : At _ _ p W.toScaled.χ w.ch := At.of_ev rv.ch (sw_of fun k => (hB.sym k).1) H hy.le hp.le (ch4 hB).1
  have u : At _ _ p (ExB.ev au) w.uu := At.of_ev rv.u.2 (sw_uu (sw_of fun k => (hB.sym k).2.2.2.2)) H hy.le hp.le (uu4 hB).1
  have U0 : At _ _ p U0r U0F := at_expl hB.ν0 hB.ν1 sw_U0 ev_U0 (U04 hB) h0.le hμ
    (fun p hy hp => val_U0 (ht_pt (ra4 hB.ν0 hB.ν1) (by norm_num) h0.le hμ hy hp) hy) hy hp
  have U1 : At _ _ p U1r U1F := at_expl hB.ν0 hB.ν1 sw_U1 ev_U1 (U14 hB) h0.le hμ
    (fun p hy hp => val_U1 (ht_pt (ra4 hB.ν0 hB.ν1) (by norm_num) h0.le hμ hy hp) hy) hy hp
  have hs := s_val hB h0.le hμ hy.le hp.le rv.ch
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := laws_fin hB t (half_pos hB.r0) (half_lt_self hB.r0)
  have L : ∀ {E : Mu ℝ[X]}, Nl (r / 2) ν E < ⊤ → ((le_ μ E (p.1 * W.toScaled.χ p) : ℝ) : ℂ) = ce μ (zt p) (zc p) (cpl E w.s) := fun hE =>
    ((cpl_ce hB hE).2 h0.le hμ hy.le hp.le _ hs).symm
  have y := val_y H hy.le
  simp only [IA.map, xI, St.ia, IA.mk.injEq]
  exact ⟨(ce_eps H).symm, (ce_cs H).symm, y.symm, U0.v, U1.v, u.v, b.v, k.v, a.v, c.v, L l1, L l2, L l3, L l4, L l5, L l6, (ce_cM _ _ _ _).symm,
    a.gdot U0 H hy.le, a.gdot U1 H hy.le, a.gdot u H hy.le, a.gdot b H hy.le, b.gdot U0 H hy.le, b.gdot U1 H hy.le, b.gdot u H hy.le,
    c.gdot b H hy.le, U0.gdot U0 H hy.le, U0.gdot U1 H hy.le, U0.gdot u H hy.le, U1.gdot U1 H hy.le, U1.gdot u H hy.le, u.gdot u H hy.le,
    a.Gy H hy.le y, c.Gy H hy.le y, U0.y, U1.y, u.y, b.y, U0.l 3, U1.l 3, u.l 3, b.l 4, k.l 2, a.l 5, c.l 5⟩

end

end RV

end ExA

end KerrPerfectFluid
