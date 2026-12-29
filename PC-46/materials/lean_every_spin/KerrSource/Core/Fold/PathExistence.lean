import KerrSource.Core.Laws.Composition
import KerrSource.Core.Fold.Orders

/-! # The adapted path exists as a formal series -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

/-- All radii `1`, orders `< N`. -/
def Rd.one (R : Rd fx) (N : ℕ) (h : 0 < N) : Par fx := ⟨R, 1, 1, N, one_pos, le_rfl, zero_le_one, le_rfl, h⟩
/-- Replace the coefficients of order `n` (and let `gi` follow). -/
def SameLow {R : Rd fx} (u u' : Pth R) (n : ℕ) : Prop := ∀ k < n, u'.l k = u.l k ∧ u'.g k = u.g k ∧ u'.gi k = u.gi k

/-- `Adp` depends neither on `ϖ` nor on `ν`, and only on the orders `< N` of the path. -/
theorem adp_scale (R : Rd fx) (u u' : Pth R) (w : St) (n : ℕ) (hn : 0 < n) (hu : SameLow u u' n) (h : (R.one n hn).Adp u w)
    (p : Par fx) (hp : p.toRd = R) (hN : p.N ≤ n) : p.Adp (hp ▸ u') w := by
  subst hp
  have h1 := (FoldT.adp_iff _ _ 3 (by norm_num) w).1 h
  refine (FoldT.adp_iff _ _ 3 (by norm_num) w).2 ?_
  have E := FoldT.EK_pr p.ϖpos p.ϖle p.νnn p.νle p.Npos one_pos le_rfl zero_le_one le_rfl hn u u' hN (fun k hk => hu k (hk.trans_le hN)) (mul_one p.ν).symm
    (by rw [abs_of_nonneg p.νnn]; exact p.νle) 3 3 (by norm_num) (by norm_num) (AlgHom.id ℝ _) 1 zero_le_one (fun f => by rw [one_mul]; rfl) (fun f j => rfl) fx.ρs
  refine ⟨(E _).symm.trans ((congrArg _ h1.1).trans ?_), (E _).symm.trans ((congrArg _ h1.2).trans (map_zero _))⟩
  refine (map_smul (FoldT.pr (AlgHom.id ℝ _) p.ν hN) _ _).trans ?_
  refine (congrArg _ (map_mul (FoldT.pr (AlgHom.id ℝ _) p.ν hN) _ _)).trans ?_
  have hs : FoldT.pr (AlgHom.id ℝ _) p.ν hN (FoldT.sg (p.toRd.one n hn) 3) = FoldT.sg p 3 := by
    refine Tr.ext' fun q hq => ?_
    show (if FoldT.K00 p.N q then p.ν ^ q.2.2 • (if q = (0, 0, 0) ∧ live n q then LA.sgl 1 1 else 0) else 0) = if q = (0, 0, 0) ∧ live p.N q then LA.sgl 1 1 else 0
    by_cases h : q = (0, 0, 0)
    · subst h
      rw [if_pos ⟨rfl, rfl, p.Npos⟩, if_pos ⟨rfl, FoldT.K00.live ⟨rfl, rfl, hn⟩⟩, if_pos ⟨rfl, hq⟩]; exact (congrArg (· • _) (pow_zero _)).trans (one_smul ℝ _)
    · rw [if_neg (show ¬ (q = (0, 0, 0) ∧ live n q) from fun h' => h h'.1), if_neg (show ¬ (q = (0, 0, 0) ∧ live p.N q) from fun h' => h h'.1)]; simp
  exact congrArg (fun z => (-fx.Λ) • z) (congrArg₂ (· * ·) hs hs)

/-- The path of the explicit solution, by contraction in the Banach algebra `LP`. -/
theorem base_path (fx : Fx) : ∃ C : ℝ≥0, ∀ R : Rd fx, C ≤ R.Ro → ∃ u : Pth R,
    ‖u.l 0‖ₑ + ‖u.g 0‖ₑ + ‖u.gi 0‖ₑ ≤ C * ENNReal.ofReal R.Ro⁻¹ ∧ ∀ w : St, w.Over fx.b → (R.one 1 one_pos).Adp u w := by
  obtain ⟨K, hK, PL⟩ := FoldT.P_lip fx
  obtain ⟨Ke, de, hKe, hde, hde1, ES⟩ := FoldT.fold_est fx
  obtain ⟨m, d, m0, d0, m1, m2, m3, d1, d2⟩ := FoldT.small_m K de hK hde
  have hθ := fx.θpos
  have hx : 0 < fx.ρs * (1 - fx.ρs) := mul_pos fx.hs.1 (by linarith [fx.hs.2])
  set y := (fx.ρs * (1 - fx.ρs))⁻¹ with hy
  have y0 : 0 < y := inv_pos.2 hx
  set E0 := 48 / fx.θ with hE0
  have E00 : 0 < E0 := by positivity
  refine ⟨(max (E0 / d) ((y + 3) * (2 * K * E0))).toNNReal, fun R hR => ?_⟩
  have hR0 := R.Ro_pos
  have hC0 : 0 ≤ max (E0 / d) ((y + 3) * (2 * K * E0)) := le_max_of_le_left (by positivity)
  rw [Real.coe_toNNReal _ hC0] at hR
  have hR1 : E0 * R.Ro⁻¹ ≤ d := by
    have := (le_max_left _ _).trans hR
    rw [div_le_iff₀ d0] at this
    rw [← div_eq_mul_inv, div_le_iff₀ hR0]; linarith
  let p : Par fx := R.one 1 one_pos
  set e : p.PT 5 := FoldT.si p 5 * FoldT.si p 5 with he
  have ne : ‖e‖ ≤ E0 * R.Ro⁻¹ := FoldT.e_norm p 5 le_rfl
  have ne' : ‖e‖ ≤ m := (ne.trans hR1).trans (by linarith)
  have z0 : ‖(0 : p.PT 5)‖ ≤ m := by rw [norm_zero]; exact m0.le
  have H := PL (p.PT 5) m m0.le (by linarith)
  have es : ‖e‖ + ‖(0 : p.PT 5)‖ + ‖(0 : p.PT 5)‖ = ‖e‖ := by rw [norm_zero, add_zero, add_zero]
  have b1 : 2 * K * ‖e‖ ≤ m := (mul_le_mul_of_nonneg_left ((ne.trans hR1).trans (by linarith : d ≤ 3 * d)) (by positivity)).trans d2
  obtain ⟨w, v, nw, nv, ew, ev⟩ := FoldT.fixp_ex fx hK m0.le (by linarith) m3 H e 0 0 ne' z0 z0 (by rw [es]; exact b1)
  rw [es] at nw nv
  have hq := FoldT.P_map fx (FoldT.pq (N := p.N) (W := Wpt p.Ro p.ri p.ri_pos p.ri_le 5)) 1 FoldT.pq_norm e 0 0 w v
  rw [← ew, ← ev, FoldT.e_pq, map_zero] at hq
  have nq : ∀ f : p.PT 5, ‖f‖ ≤ m → ‖FoldT.pq f‖ ≤ m := fun f hf => (FoldT.pq_norm f).trans (by rw [one_mul]; exact hf)
  obtain ⟨pw, pv⟩ := FoldT.fixp_un fx hK m3 H ne' z0 z0 (nq w (nw.trans b1)) (nq v (nv.trans b1)) (nw.trans b1) (nv.trans b1) hq.1 hq.2 ew ev
  obtain ⟨u, uw, uv, un⟩ := FoldT.solve p one_pos w v pw pv ((nv.trans b1).trans m1)
  refine ⟨u, ?_, fun s hs => ?_⟩
  · have h1 : ‖u.l 0‖ + ‖u.g 0‖ + ‖u.gi 0‖ ≤ max (E0 / d) ((y + 3) * (2 * K * E0)) * R.Ro⁻¹ := by
      refine un.trans ?_
      calc _ ≤ y * (2 * K * ‖e‖) + 3 * (2 * K * ‖e‖) := add_le_add (mul_le_mul_of_nonneg_left nw y0.le) (by linarith)
        _ = (y + 3) * (2 * K) * ‖e‖ := by ring
        _ ≤ (y + 3) * (2 * K) * (E0 * R.Ro⁻¹) := mul_le_mul_of_nonneg_left ne (by positivity)
        _ = (y + 3) * (2 * K * E0) * R.Ro⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_pos.2 hR0).le
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_add (by positivity) (norm_nonneg _), ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ofReal_norm_eq_enorm, ofReal_norm_eq_enorm, ofReal_norm_eq_enorm] at h2
    exact h2
  · have f0 : PowerSeries.coeff 0 (s.dch fx) = 0 := by
      unfold St.dch; rw [map_sub, hs.1, PowerSeries.coeff_C, if_pos rfl, sub_self]
    have f1 : PowerSeries.coeff 0 (mc Vb (s.dch fx)) = 0 := by rw [coeff_mc, f0, map_zero]
    obtain ⟨_, ⟨ri, hri, _⟩, _⟩ := ES (p.PT 5) m m0.le m2 e w v 0 0 0 0 0 ne' (nw.trans b1) (nv.trans b1) z0 z0 z0
    refine FoldT.adp_of p u 5 le_rfl s ri ?_ ?_ ?_
    · exact (congrArg (fun z => (algebraMap ℝ (p.PT 5) fx.ρs + z) * ri) uw).trans hri
    · rw [FoldT.EK_zero p u rfl _ _ f0, FoldT.EK_zero p u rfl _ _ f1, uw, uv]; exact ew
    · rw [FoldT.EK_zero p u rfl _ _ f0, uw, uv]; exact ev

/-- One more order: a linear system of two equations with an invertible matrix. -/
theorem path_step (fx : Fx) (C0 : ℝ≥0) : ∃ C : ℝ≥0, ∀ R : Rd fx, C ≤ R.Ro → ∀ w : St, w.Over fx.b → (∀ n, w.Adm n) → ∀ u : Pth R,
    ‖u.l 0‖ₑ + ‖u.g 0‖ₑ + ‖u.gi 0‖ₑ ≤ C0 * ENNReal.ofReal R.Ro⁻¹ → ∀ (n : ℕ) (hn : 0 < n), (R.one n hn).Adp u w →
    ∃ u' : Pth R, SameLow u u' n ∧ (R.one (n + 1) n.succ_pos).Adp u' w := by
  obtain ⟨K, hK, PL⟩ := FoldT.P_lip fx
  obtain ⟨Ke, de, hKe, hde, hde1, ES⟩ := FoldT.fold_est fx
  obtain ⟨m, d, m0, d0, m1, m2, m3, d1, d2⟩ := FoldT.small_m K de hK hde
  have hθ := fx.θpos
  set E0 := 48 / fx.θ with hE0
  have E00 : 0 < E0 := by positivity
  refine ⟨(max (E0 / d) (C0 / d)).toNNReal, fun R hR w hw hs u hu n hn hA => ?_⟩
  have hR0 := R.Ro_pos
  have hC0 : 0 ≤ max (E0 / d) (C0 / d) := le_max_of_le_left (by positivity)
  rw [Real.coe_toNNReal _ hC0] at hR
  have hR1 : E0 * R.Ro⁻¹ ≤ d := by
    have := (le_max_left _ _).trans hR
    rw [div_le_iff₀ d0] at this
    rw [← div_eq_mul_inv, div_le_iff₀ hR0]; linarith
  have hR2 : C0 * R.Ro⁻¹ ≤ d := by
    have := (le_max_right _ _).trans hR
    rw [div_le_iff₀ d0] at this
    rw [← div_eq_mul_inv, div_le_iff₀ hR0]; linarith
  -- order zero of the path
  have hu0 : ‖u.l 0‖ + ‖u.g 0‖ + ‖u.gi 0‖ ≤ d := by
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C0.coe_nonneg] at hu
    exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg C0.coe_nonneg (inv_pos.2 hR0).le)).1 hu).trans hR2
  have ul := norm_nonneg (u.l 0); have ug := norm_nonneg (u.g 0); have ui := norm_nonneg (u.gi 0)
  -- the rest of `χ`
  set f := w.dch fx with hf
  have f0 : PowerSeries.coeff 0 f = 0 := by
    rw [hf]; unfold St.dch; rw [map_sub, hw.1, PowerSeries.coeff_C, if_pos rfl, sub_self]
  have f1 : PowerSeries.coeff 0 (mc Vb f) = 0 := by rw [coeff_mc, f0, map_zero]
  have fe : ∀ k, PowerSeries.coeff k f ∈ Formal1.evA := fun k => by
    rw [hf]; unfold St.dch; rw [map_sub]
    refine Formal1.evA.sub_mem (((hs (k + 1)).sym k (Nat.lt_succ_self k)).1.2) ?_
    rw [PowerSeries.coeff_C]; split_ifs
    · exact fx.b.sym.1.2
    · exact Formal1.evA.zero_mem
  -- a small `ν`
  let p1 : Par fx := R.one (n + 1) n.succ_pos
  set A : ℝ := ‖FoldT.EK p1 u 5 le_rfl fx.ρs (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) f)‖ + ‖FoldT.EK p1 u 5 le_rfl fx.ρs (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (mc Vb f))‖
    + ∑ k ∈ Finset.range n, ‖u.l (k + 1)‖ + ∑ k ∈ Finset.range n, ‖u.gi (k + 1)‖ with hAd
  have s1 : 0 ≤ ∑ k ∈ Finset.range n, ‖u.l (k + 1)‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  have s2 : 0 ≤ ∑ k ∈ Finset.range n, ‖u.gi (k + 1)‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  have s3 := norm_nonneg (FoldT.EK p1 u 5 le_rfl fx.ρs (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) f))
  have s4 := norm_nonneg (FoldT.EK p1 u 5 le_rfl fx.ρs (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (mc Vb f)))
  have A0 : 0 ≤ A := by positivity
  set ν : ℝ := min 1 (d / (1 + A)) with hν
  have ν0 : 0 < ν := lt_min one_pos (by positivity)
  have ν1 : ν ≤ 1 := min_le_left _ _
  have νA : ν * A ≤ d := by
    have h := min_le_right 1 (d / (1 + A))
    rw [← hν, le_div_iff₀ (by positivity)] at h; linarith
  have νB : ∀ {x : ℝ}, x ≤ A → ν * x ≤ d := fun h => (mul_le_mul_of_nonneg_left h ν0.le).trans νA
  let p : Par fx := ⟨R, 1, ν, n + 1, one_pos, le_rfl, ν0.le, ν1, n.succ_pos⟩
  let q : Par fx := ⟨R, 1, ν, n, one_pos, le_rfl, ν0.le, ν1, hn⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  have a1 : ‖FoldT.EK p1 u 5 le_rfl fx.ρs (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) f)‖ ≤ A := by rw [hAd]; linarith
  have a2 : ‖FoldT.EK p1 u 5 le_rfl fx.ρs (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) (mc Vb f))‖ ≤ A := by rw [hAd]; linarith
  -- the solution at order `n + 1`
  set e : p.PT 5 := FoldT.si p 5 * FoldT.si p 5 with he
  set F0 : p.PT 5 := FoldT.EK p u 5 le_rfl fx.ρs f with hF0
  set F1 : p.PT 5 := FoldT.EK p u 5 le_rfl fx.ρs (mc Vb f) with hF1
  have ne : ‖e‖ ≤ d := (FoldT.e_norm p 5 le_rfl).trans hR1
  have n0 : ‖F0‖ ≤ d := (FoldT.EK_small ν0 ν1 n.succ_pos u f f0 fx.ρs).trans (νB a1)
  have n1 : ‖F1‖ ≤ d := (FoldT.EK_small ν0 ν1 n.succ_pos u (mc Vb f) f1 fx.ρs).trans (νB a2)
  have dm : d ≤ m := by linarith
  have H := PL (p.PT 5) m m0.le (by linarith)
  have b1 : 2 * K * (‖e‖ + ‖F0‖ + ‖F1‖) ≤ m := (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans d2
  obtain ⟨W, v, nw, nv, ew, ev⟩ := FoldT.fixp_ex fx hK m0.le (by linarith) m3 H e F0 F1 (ne.trans dm) (n0.trans dm) (n1.trans dm) b1
  have hq := FoldT.P_map fx (FoldT.pq (N := p.N) (W := Wpt p.Ro p.ri p.ri_pos p.ri_le 5)) 1 FoldT.pq_norm e F0 F1 W v
  rw [← ew, ← ev, FoldT.e_pq, (FoldT.EK_even p u f fe).1, (FoldT.EK_even p u f fe).2] at hq
  have nq : ∀ f : p.PT 5, ‖f‖ ≤ m → ‖FoldT.pq f‖ ≤ m := fun f hf => (FoldT.pq_norm f).trans (by rw [one_mul]; exact hf)
  obtain ⟨pw, pv⟩ := FoldT.fixp_un fx hK m3 H (ne.trans dm) (n0.trans dm) (n1.trans dm) (nq W (nw.trans b1)) (nq v (nv.trans b1)) (nw.trans b1) (nv.trans b1) hq.1 hq.2 ew ev
  obtain ⟨u', uw, uv, _⟩ := FoldT.solve p ν0 W v pw pv ((nv.trans b1).trans m1)
  -- comparison at order `n`
  have hAq : q.Adp u w := adp_scale R u u w n hn (fun k _ => ⟨rfl, rfl, rfl⟩) hA q rfl le_rfl
  have Hq := PL (q.PT 5) m m0.le (by linarith)
  have z0 : ‖(0 : q.PT 5)‖ ≤ m := by rw [norm_zero]; exact m0.le
  have neq : ‖FoldT.si q 5 * FoldT.si q 5‖ ≤ m := ((FoldT.e_norm q 5 le_rfl).trans hR1).trans dm
  have nWq : ‖FoldT.Wk q u 5 le_rfl‖ ≤ m := ((FoldT.Wk_le q u).trans (FoldT.ser_small q u.l)).trans (by
    have : ν * ∑ k ∈ Finset.range n, ‖u.l (k + 1)‖ ≤ d := νB (by rw [hAd]; linarith)
    show ‖u.l 0‖ + ν * ∑ k ∈ Finset.range n, ‖u.l (k + 1)‖ ≤ m
    linarith)
  have nIq : ‖FoldT.Ik q u 5 le_rfl‖ ≤ m := (FoldT.ser_small q u.gi).trans (by
    have : ν * ∑ k ∈ Finset.range n, ‖u.gi (k + 1)‖ ≤ d := νB (by rw [hAd]; linarith)
    show ‖u.gi 0‖ + ν * ∑ k ∈ Finset.range n, ‖u.gi (k + 1)‖ ≤ m
    linarith)
  obtain ⟨⟨j, hj⟩, _⟩ := ES (q.PT 5) m m0.le m2 _ _ _ 0 0 0 0 0 neq nWq nIq z0 z0 z0
  obtain ⟨g1, g2⟩ := FoldT.adp_to q u 5 le_rfl w j hj hAq
  let P : p.PT 5 →ₐ[ℝ] q.PT 5 := FoldT.pc (R := R) 1 n.le_succ
  have Pn : ∀ x, ‖P x‖ ≤ 1 * ‖x‖ := FoldT.pc_norm (R := R) 1 (by simp) n.le_succ
  have PE : ∀ F, P (FoldT.EK p u 5 le_rfl fx.ρs F) = FoldT.EK q u 5 le_rfl fx.ρs F := fun F =>
    FoldT.pc_EK (c := 1) (ϖ := 1) (ϖ' := 1) one_pos le_rfl ν0.le ν1 hn one_pos le_rfl ν0.le ν1 n.succ_pos u u n.le_succ (fun k _ => ⟨rfl, rfl, rfl⟩) (one_mul ν).symm (by simp) fx.ρs F
  have Pe : P e = FoldT.si q 5 * FoldT.si q 5 := by
    rw [he, FoldT.si_sq, FoldT.si_sq]; exact FoldT.pc_cst n.le_succ hn _
  have PI : P (FoldT.Ik p u' 5 le_rfl) = FoldT.Ik q u' 5 le_rfl :=
    FoldT.pc_ser (c := 1) (ϖ := 1) (ϖ' := 1) one_pos le_rfl ν0.le ν1 hn one_pos le_rfl ν0.le ν1 n.succ_pos n.le_succ (one_mul ν).symm u'.gi
  have PW : P (FoldT.Wk p u' 5 le_rfl) = FoldT.Wk q u' 5 le_rfl :=
    (map_smul P _ _).trans (congrArg _ (FoldT.pc_ser (c := 1) (ϖ := 1) (ϖ' := 1) one_pos le_rfl ν0.le ν1 hn one_pos le_rfl ν0.le ν1 n.succ_pos n.le_succ (one_mul ν).symm u'.l))
  have hP := FoldT.P_map fx P 1 Pn e F0 F1 W v
  rw [← ew, ← ev, Pe, PE, PE, ← uw, ← uv, PW, PI] at hP
  have nP : ∀ x : p.PT 5, ‖x‖ ≤ m → ‖P x‖ ≤ m := fun x hx => (Pn x).trans (by rw [one_mul]; exact hx)
  have nPE : ∀ F, ‖FoldT.EK p u 5 le_rfl fx.ρs F‖ ≤ d → ‖FoldT.EK q u 5 le_rfl fx.ρs F‖ ≤ m := fun F h => by rw [← PE]; exact nP _ (h.trans dm)
  obtain ⟨r1, r2⟩ := FoldT.fixp_un fx hK m3 Hq neq (nPE f n0) (nPE (mc Vb f) n1) (by rw [← PW, uw]; exact nP _ (nw.trans b1)) (by rw [← PI, uv]; exact nP _ (nv.trans b1)) nWq nIq hP.1 hP.2 g1 g2
  have low : SameLow u u' n := FoldT.low_eq ν0 ν1 hn u u' r1 r2
  -- the new path is adapted at order `n + 1`
  refine ⟨u', low, FoldT.adp_unscale (ϖ := 1) one_pos le_rfl ν0.le ν1 n.succ_pos u' ν0 w ?_⟩
  have z1 : ‖(0 : p.PT 5)‖ ≤ m := by rw [norm_zero]; exact m0.le
  obtain ⟨_, ⟨ri, hri, _⟩, _⟩ := ES (p.PT 5) m m0.le m2 e W v 0 0 0 0 0 (ne.trans dm) (nw.trans b1) (nv.trans b1) z1 z1 z1
  have k0 : FoldT.EK p u' 5 le_rfl fx.ρs f = F0 := FoldT.EK_low ν0 ν1 hn u u' low fx.ρs f f0
  have k1 : FoldT.EK p u' 5 le_rfl fx.ρs (mc Vb f) = F1 := FoldT.EK_low ν0 ν1 hn u u' low fx.ρs (mc Vb f) f1
  refine FoldT.adp_of p u' 5 le_rfl w ri ?_ ?_ ?_
  · exact (congrArg (fun z => (algebraMap ℝ (p.PT 5) fx.ρs + z) * ri) uw).trans hri
  · rw [k0, k1, uw, uv]; exact ew
  · rw [k0, uw, uv]; exact ev

/-- The adapted path exists as a formal series. -/
theorem path_exists' (fx : Fx) : ∃ C : ℝ≥0, ∀ R : Rd fx, C ≤ R.Ro → ∀ w : St, w.Over fx.b → (∀ n, w.Adm n) → ∃ u : Pth R,
    ‖u.l 0‖ₑ + ‖u.g 0‖ₑ + ‖u.gi 0‖ₑ ≤ C * ENNReal.ofReal R.Ro⁻¹ ∧
    ∀ (ϖ ν : ℝ) (N : ℕ) (h1 : 0 < ϖ) (h2 : ϖ ≤ 1) (h3 : 0 ≤ ν) (h4 : ν ≤ 1) (h5 : 0 < N),
      Par.Adp ⟨R, ϖ, ν, N, h1, h2, h3, h4, h5⟩ u w := by
  obtain ⟨C1, H1⟩ := base_path fx
  obtain ⟨C2, H2⟩ := path_step fx C1
  refine ⟨max C1 C2, fun R hR w hw hs => ?_⟩
  have hR1 : (C1 : ℝ) ≤ R.Ro := le_trans (by exact_mod_cast le_max_left C1 C2) hR
  have hR2 : (C2 : ℝ) ≤ R.Ro := le_trans (by exact_mod_cast le_max_right C1 C2) hR
  obtain ⟨u0, b0, a0⟩ := H1 R hR1
  -- the sequence of paths; `P n u`: adapted up to order `n + 1`, order 0 is that of `u0`
  let P : ℕ → Pth R → Prop := fun n u => (R.one (n + 1) n.succ_pos).Adp u w ∧ SameLow u0 u 1
  have low : ∀ u, SameLow u0 u 1 → ‖u.l 0‖ₑ + ‖u.g 0‖ₑ + ‖u.gi 0‖ₑ ≤ C1 * ENNReal.ofReal R.Ro⁻¹ := fun u h => by
    obtain ⟨h1, h2, h3⟩ := h 0 one_pos
    rw [h1, h2, h3]; exact b0
  have st : ∀ n (x : {u // P n u}), ∃ y : {u // P (n + 1) u}, SameLow x.1 y.1 (n + 1) := fun n x => by
    obtain ⟨u', h1, h2⟩ := H2 R hR2 w hw hs x.1 (low _ x.2.2) (n + 1) n.succ_pos x.2.1
    exact ⟨⟨u', h2, fun k hk => by
      have e1 := h1 k (by omega); have e2 := x.2.2 k hk
      exact ⟨e1.1.trans e2.1, e1.2.1.trans e2.2.1, e1.2.2.trans e2.2.2⟩⟩, h1⟩
  choose f hf using st
  let s : (n : ℕ) → {u // P n u} := fun n => Nat.rec ⟨u0, a0 w hw, fun _ _ => ⟨rfl, rfl, rfl⟩⟩ (fun n x => f n x) n
  have hs' : ∀ n, SameLow (s n).1 (s (n + 1)).1 (n + 1) := fun n => hf n (s n)
  have hst : ∀ n m k, k ≤ n → SameLow (s n).1 (s (n + m)).1 (k + 1) := fun n m k hk => by
    induction m with
    | zero => exact fun _ _ => ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      intro j hj
      have e1 := hs' (n + m) j (by omega)
      have e2 := ih j hj
      exact ⟨e1.1.trans e2.1, e1.2.1.trans e2.2.1, e1.2.2.trans e2.2.2⟩
  have hk : ∀ n k, k ≤ n → (s n).1.l k = (s k).1.l k ∧ (s n).1.g k = (s k).1.g k ∧ (s n).1.gi k = (s k).1.gi k := fun n k h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hst k m k le_rfl k (Nat.lt_succ_self k)
  let U : Pth R := ⟨fun k => (s k).1.l k, fun k => (s k).1.g k, fun k => (s k).1.gi k, fun n => by
    have h := (s n).1.inv n
    rw [← h]
    refine congrArg _ (Finset.sum_congr rfl fun q hq => ?_)
    have h1 : q.1 ≤ n := Finset.HasAntidiagonal.antidiagonal.fst_le hq
    have h2 : q.2 ≤ n := Finset.HasAntidiagonal.antidiagonal.snd_le hq
    rw [← (hk n q.1 h1).2.1, ← (hk n q.2 h2).2.2], fun k j hj => (s k).1.ev k j hj⟩
  refine ⟨U, (low U fun k h => ?_).trans ?_, fun ϖ ν N h1 h2 h3 h4 h5 => ?_⟩
  · obtain rfl : k = 0 := by omega
    exact ⟨rfl, rfl, rfl⟩
  · gcongr; exact le_max_left _ _
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact adp_scale R (s n).1 U w (n + 1) n.succ_pos (fun k hkn => by
      obtain ⟨e1, e2, e3⟩ := hk n k (by omega); exact ⟨e1.symm, e2.symm, e3.symm⟩) (s n).2.1 ⟨R, ϖ, ν, n + 1, h1, h2, h3, h4, h5⟩ rfl le_rfl

end

end ExA

end KerrPerfectFluid
