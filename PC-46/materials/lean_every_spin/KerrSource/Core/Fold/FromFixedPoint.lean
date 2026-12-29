import KerrSource.Core.Fold.Solve
import KerrSource.Core.Laws.PathFromState

/-! # From fixed points to adapted paths -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

variable {fx : Fx}

section adp

variable (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5)

/-- `ρ_*(1-ρ_*) ℓ`. -/
def Wk : p.PT a := (fx.ρs * (1 - fx.ρs)) • Lk p u a ha

/-- A solution of the fixed-point equation is adapted. -/
theorem adp_of (w : St) (ri : p.PT a) (hr : rk p u a ha fx.ρs * ri = 1)
    (h1 : Wk p u a ha = Pa fx (si p a * si p a) (EK p u a ha fx.ρs (w.dch fx)) (EK p u a ha fx.ρs (mc Vb (w.dch fx))) (Wk p u a ha) (Ik p u a ha))
    (h2 : Ik p u a ha = Pb fx (si p a * si p a) (EK p u a ha fx.ρs (w.dch fx)) (Wk p u a ha) (Ik p u a ha)) : p.Adp u w := by
  have B2 := (fold_eq fx _ _ _ (EK p u a ha fx.ρs (w.dch fx)) (EK p u a ha fx.ρs (mc Vb (w.dch fx)))).1.2 h1
  have B1 := (fold_eq fx _ _ _ (EK p u a ha fx.ρs (w.dch fx)) (EK p u a ha fx.ρs (mc Vb (w.dch fx)))).2.2 h2
  obtain ⟨x0, x1, _, _, _⟩ := EK_ch p u a ha fx.ρs w
  obtain ⟨s0, _, s2, _, _⟩ := EK_s p u a ha fx.ρs w
  have g3 := GI p u a ha
  have ss := sg_si p a
  have sm : ∀ (c : ℝ) (y : p.PT a), c • y = algebraMap ℝ (p.PT a) c * y := fun c y => Algebra.smul_def c y
  have eN : Nk p u a ha fx.ρs = rk p u a ha fx.ρs * sg p a * (1 + Gk p u a ha) := rfl
  have eZ : Zk p u a ha = si p a * (1 + Ik p u a ha) := rfl
  have er : rk p u a ha fx.ρs = algebraMap ℝ (p.PT a) fx.ρs + Wk p u a ha := rfl
  rw [← er, ← x0, ← x1] at B2
  rw [← er, ← x0] at B1
  generalize EK p u a ha fx.ρs w.ch = X at *
  generalize EK p u a ha fx.ρs (mc Vb w.ch) = Xb at *
  have q4 : algebraMap ℝ (p.PT a) (1 / 4) * 4 = 1 := by rw [← map_ofNat (algebraMap ℝ (p.PT a)) 4, ← map_mul]; norm_num
  have hZ : Zk p u a ha - Nk p u a ha fx.ρs = -(sg p a * (1 + Gk p u a ha) * (rk p u a ha fx.ρs - si p a * si p a * (1 + Ik p u a ha) ^ 2)) := by
    rw [eN, eZ]; linear_combination (-(si p a * (1 + Ik p u a ha))) * ss - (sg p a * si p a * si p a * (1 + Ik p u a ha)) * g3
  have e2 : EK p u a ha fx.ρs (mc Vb w.s) = 0 := by
    have h : 4 * EK p u a ha fx.ρs (mc Vb w.s) = 0 := by
      rw [s2, hZ, eN]; linear_combination (-(sg p a ^ 2 * (1 + Gk p u a ha) ^ 2 * (rk p u a ha fx.ρs - si p a * si p a * (1 + Ik p u a ha) ^ 2))) * B2
    linear_combination (algebraMap ℝ (p.PT a) (1 / 4)) * h - EK p u a ha fx.ρs (mc Vb w.s) * q4
  refine (adp_iff p u a ha w).2 ⟨?_, ?_⟩
  · have h : 4 * EK p u a ha fx.ρs w.s = -(algebraMap ℝ (p.PT a) 4 * algebraMap ℝ (p.PT a) fx.Λ) * (sg p a * sg p a) := by
      rw [s0, hZ, ← map_mul]
      linear_combination (-(sg p a ^ 2 * (1 + Gk p u a ha) ^ 2)) * B1 - (algebraMap ℝ (p.PT a) (4 * fx.Λ) * sg p a ^ 2 * ((1 + Gk p u a ha) * (1 + Ik p u a ha) + 1)) * g3
    rw [map_ofNat] at h
    rw [sm, map_neg]
    linear_combination (algebraMap ℝ (p.PT a) (1 / 4)) * h - (EK p u a ha fx.ρs w.s + algebraMap ℝ (p.PT a) fx.Λ * (sg p a * sg p a)) * q4
  · rw [mcVb_eq, map_mul, (EK_ze p u a ha fx.ρs).2, eN] at e2
    linear_combination (ri * si p a * (1 + Ik p u a ha)) * e2 - (EK p u a ha fx.ρs (mc Dn w.s)) * hr
      - (rk p u a ha fx.ρs * ri * EK p u a ha fx.ρs (mc Dn w.s)) * ss - (rk p u a ha fx.ρs * ri * sg p a * si p a * EK p u a ha fx.ρs (mc Dn w.s)) * g3

/-- An adapted path solves the fixed-point equation. -/
theorem adp_to (w : St) (j : p.PT a) (hj : (algebraMap ℝ (p.PT a) fx.ρs + Wk p u a ha - si p a * si p a * (1 + Ik p u a ha) ^ 2) * j = 1) (hA : p.Adp u w) :
    Wk p u a ha = Pa fx (si p a * si p a) (EK p u a ha fx.ρs (w.dch fx)) (EK p u a ha fx.ρs (mc Vb (w.dch fx))) (Wk p u a ha) (Ik p u a ha) ∧
    Ik p u a ha = Pb fx (si p a * si p a) (EK p u a ha fx.ρs (w.dch fx)) (Wk p u a ha) (Ik p u a ha) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := EK_ch p u a ha fx.ρs w
  obtain ⟨s0, _, s2, _, _⟩ := EK_s p u a ha fx.ρs w
  obtain ⟨a1, a2⟩ := (adp_iff p u a ha w).1 hA
  have a3 : EK p u a ha fx.ρs (mc Vb w.s) = 0 := by rw [mcVb_eq, map_mul, a2, mul_zero]
  have sm : ∀ (c : ℝ) (y : p.PT a), c • y = algebraMap ℝ (p.PT a) c * y := fun c y => Algebra.smul_def c y
  have A1 : (Zk p u a ha - Nk p u a ha fx.ρs) ^ 2 * EK p u a ha fx.ρs w.ch = algebraMap ℝ (p.PT a) (4 * fx.Λ) * (sg p a * sg p a) := by
    rw [a1, sm, map_neg] at s0
    rw [map_mul, map_ofNat]; linear_combination s0
  have A2 : 2 * (Zk p u a ha - Nk p u a ha fx.ρs) * Nk p u a ha fx.ρs * EK p u a ha fx.ρs w.ch
      - (Zk p u a ha - Nk p u a ha fx.ρs) ^ 2 * EK p u a ha fx.ρs (mc Vb w.ch) = 0 := by rw [← s2, a3, mul_zero]
  obtain ⟨B1, B2, _, _, _⟩ := fold_alg (r := algebraMap ℝ (p.PT a) fx.ρs + Wk p u a ha) (τ := si p a * si p a * (1 + Ik p u a ha) ^ 2)
    (sg_si p a) (GI p u a ha) rfl rfl rfl hj x3 x4 A1 A2
  have x0' : EK p u a ha fx.ρs w.ch = sr (c0 fx) (algebraMap ℝ (p.PT a) fx.ρs + Wk p u a ha) + EK p u a ha fx.ρs (w.dch fx) := x0
  have x1' : EK p u a ha fx.ρs (mc Vb w.ch) = sr (c1 fx) (algebraMap ℝ (p.PT a) fx.ρs + Wk p u a ha) + EK p u a ha fx.ρs (mc Vb (w.dch fx)) := x1
  rw [x0', x1'] at B2
  rw [x0'] at B1
  exact ⟨(fold_eq fx _ _ _ (EK p u a ha fx.ρs (w.dch fx)) (EK p u a ha fx.ρs (mc Vb (w.dch fx)))).1.1 B2,
    (fold_eq fx _ _ _ (EK p u a ha fx.ρs (w.dch fx)) (EK p u a ha fx.ρs (mc Vb (w.dch fx)))).2.1 B1⟩

/-- Fields without term of order zero carry a factor `μ`. -/
theorem EK_X (x : ℝ) (F : Mu Fld) (h : PowerSeries.coeff 0 F = 0) :
    EK p u a ha x F = Tr.km p.N p.ν * EK p u a ha x (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) F) := by
  have h1 : F = PowerSeries.X * PowerSeries.mk fun k => PowerSeries.coeff (k + 1) F := by
    ext k : 1
    rcases k with _ | k
    · rw [h, PowerSeries.coeff_zero_X_mul]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have h2 : EK p u a ha x PowerSeries.X = Tr.km p.N p.ν := by
    show evN _ _ _ _ _ = _
    rw [evN_apply]
    by_cases hN : 1 < p.N
    · rw [Finset.sum_eq_single 1]
      · rw [PowerSeries.coeff_one_X, map_one, pow_one, mul_one]
      · intro k _ hk; rw [PowerSeries.coeff_X, if_neg hk, map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 hN) h
    · have hN' : p.N = 1 := by have := p.Npos; omega
      have hz : (Tr.km p.N p.ν : p.PT a) = 0 := by have := Tr.km_pow (D := LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a)) p.N p.ν; rwa [hN', pow_one, ← hN'] at this
      rw [hz]
      refine Finset.sum_eq_zero fun k hk => ?_
      have : k = 0 := by have := Finset.mem_range.1 hk; omega
      subst this
      rw [PowerSeries.coeff_zero_X, map_zero, mul_zero]
  conv_lhs => rw [h1, map_mul, h2]

/-- Values of even fields. -/
theorem EK_pq (F : Mu Fld) (hF : ∀ k < p.N, ∀ j, Odd j → p.h u F (0, 0, k) j = 0) : pq (EK p u a ha fx.ρs F) = EK p u a ha fx.ρs F := by
  refine (pq_iff _).2 ⟨fun q hq => EK_co' p u a ha fx.ρs F q hq, fun q hq j hj => ?_⟩
  obtain ⟨i1, i2, k⟩ := q
  obtain ⟨h1, h2, h3⟩ := hq
  simp only at h1 h2 h3
  subst h1; subst h2
  rw [EK_co p u a ha ⟨fx.ρs, fx.hs.1.le, fx.hs.2.le⟩ F k h3 j, hF k h3 j hj]; rfl
theorem e_pq : pq (si p a * si p a) = si p a * si p a := by
  rw [si_sq]
  refine (pq_iff _).2 ⟨fun q hq => ?_, fun q hq j hj => ?_⟩
  · show (if q = (0, 0, 0) ∧ live p.N q then LA.sgl (-2) 1 else 0) = 0
    rw [if_neg]; rintro ⟨rfl, h⟩; exact hq ⟨rfl, rfl, p.Npos⟩
  · show ((if q = (0, 0, 0) ∧ live p.N q then LA.sgl (-2) 1 else 0 : LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a))).co j = 0
    split_ifs
    · rw [sgl_co, if_neg]; rintro rfl; exact absurd hj (by decide)
    · rfl

end adp

/-- **A path with given `ℓ` and `gi`.** -/
theorem mkPth (R : Rd fx) (l gi : ℕ → R.LP) (hl : ∀ k j, Odd j → (l k).co j = 0) (hgi : ∀ k j, Odd j → (gi k).co j = 0) (h : ‖gi 0‖ ≤ 1 / 2) :
    ∃ u : Pth R, u.l = l ∧ u.gi = gi ∧ ‖u.g 0‖ ≤ 2 * ‖gi 0‖ := by
  obtain ⟨b, hb, _⟩ := inv_near (B := R.LP) (a := 1 + gi 0) (c := 1) one_ne_zero (by rw [map_one, add_sub_cancel_left, abs_one]; exact h)
  let U : (R.LP)ˣ := ⟨1 + gi 0, b, hb, by rw [mul_comm]; exact hb⟩
  let I : PowerSeries R.LP := 1 + PowerSeries.mk gi
  have hI : PowerSeries.constantCoeff I = U := by
    show PowerSeries.constantCoeff (1 + PowerSeries.mk gi) = 1 + gi 0
    rw [map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  let J := PowerSeries.invOfUnit I U
  have hJ : I * J = 1 := PowerSeries.mul_invOfUnit I U hI
  let g : ℕ → R.LP := fun k => PowerSeries.coeff k (J - 1)
  have hg : (1 + PowerSeries.mk g) * I = 1 := by
    have : 1 + PowerSeries.mk g = J := by ext k : 1; rw [map_add, PowerSeries.coeff_mk]; show _ + PowerSeries.coeff k (J - 1) = _; rw [map_sub]; ring
    rw [this, mul_comm]; exact hJ
  -- parity
  let P := parL (Wpt R.Ro R.ri R.ri_pos R.ri_le 5)
  have hPI : PowerSeries.map P.toRingHom I = I := by
    ext k : 1
    rw [PowerSeries.coeff_map, map_add, PowerSeries.coeff_mk, map_add]
    congr 1
    · rw [PowerSeries.coeff_one]; split_ifs
      · exact map_one P
      · exact map_zero P
    · exact (parL_iff _).2 (hgi k)
  have hPJ : PowerSeries.map P.toRingHom J = J := by
    have h1 : I * PowerSeries.map P.toRingHom J = 1 := by
      conv_lhs => rw [← hPI, ← map_mul, hJ, map_one]
    calc _ = (I * J) * PowerSeries.map P.toRingHom J := by rw [hJ, one_mul]
      _ = J * (I * PowerSeries.map P.toRingHom J) := by ring
      _ = J := by rw [h1, mul_one]
  have hge : ∀ k j, Odd j → (g k).co j = 0 := fun k => (parL_iff _).1 (by
    have h1 : PowerSeries.map P.toRingHom (J - 1) = J - 1 := by rw [map_sub, hPJ, map_one]
    have h2 := congrArg (PowerSeries.coeff k) h1
    rw [PowerSeries.coeff_map] at h2; exact h2)
  have inv : ∀ n, g n + gi n + ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, g q.1 * gi q.2 = 0 := fun n => by
    have h1 : PowerSeries.mk g + PowerSeries.mk gi + PowerSeries.mk g * PowerSeries.mk gi = 0 := by
      have h2 : (1 + PowerSeries.mk g) * (1 + PowerSeries.mk gi) = 1 := hg
      linear_combination h2
    have h2 := congrArg (PowerSeries.coeff n) h1
    simpa only [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mk, map_zero] using h2
  refine ⟨⟨l, g, gi, inv, fun n j hj => ⟨hl n j hj, hge n j hj, hgi n j hj⟩⟩, rfl, rfl, ?_⟩
  show ‖g 0‖ ≤ 2 * ‖gi 0‖
  have h0 := inv 0
  rw [show Finset.HasAntidiagonal.antidiagonal 0 = {((0, 0) : ℕ × ℕ)} from rfl, Finset.sum_singleton] at h0
  have h1 : g 0 = -(gi 0 + g 0 * gi 0) := by linear_combination h0
  have h2 : ‖g 0‖ ≤ ‖gi 0‖ + ‖g 0‖ * ‖gi 0‖ := by
    calc ‖g 0‖ = ‖-(gi 0 + g 0 * gi 0)‖ := congrArg _ h1
      _ ≤ _ := by rw [norm_neg]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
  have h3 := mul_le_mul_of_nonneg_left h (norm_nonneg (g 0))
  linarith

/-- The coefficients of the series of the path. -/
theorem ser_coe (p : Par fx) (c : ℕ → p.LP) {k : ℕ} (hk : k < p.N) :
    (Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (c k) : p.PT 5).co (0, 0, k) = p.ν ^ k • c k := by
  show (if (0:ℕ) = 0 ∧ (0:ℕ) = 0 ∧ k < p.N then p.ν ^ k • p.toPT 5 le_rfl (c k) else 0) = _
  rw [if_pos ⟨rfl, rfl, hk⟩]
  exact congrArg _ (LA.ext' fun j => toPT_co p 5 le_rfl _ j)
/-- A series with `κ = 0` as series of a path. -/
theorem ser_of (p : Par fx) (hν : 0 < p.ν) (f : p.PT 5) (hf : ∀ q, ¬ K00 p.N q → f.co q = 0) :
    (Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl ((p.ν ^ k)⁻¹ • f.co (0, 0, k)) : p.PT 5) = f := by
  refine Tr.ext' fun q hq => ?_
  by_cases h : K00 p.N q
  · obtain ⟨i, j, k⟩ := q
    obtain ⟨h1, h2, h3⟩ := h
    simp only at h1 h2 h3
    subst h1; subst h2
    rw [ser_coe p _ h3, smul_smul, mul_inv_cancel₀ (pow_pos hν k).ne', one_smul]
  · rw [hf q h]; exact if_neg h
/-- **The path of a solution.** -/
theorem solve (p : Par fx) (hν : 0 < p.ν) (w v : p.PT 5) (hw : pq w = w) (hv : pq v = v) (h : ‖v‖ ≤ 1 / 2) :
    ∃ u : Pth p.toRd, Wk p u 5 le_rfl = w ∧ Ik p u 5 le_rfl = v ∧
      ‖u.l 0‖ + ‖u.g 0‖ + ‖u.gi 0‖ ≤ (fx.ρs * (1 - fx.ρs))⁻¹ * ‖w‖ + 3 * ‖v‖ := by
  have hx : 0 < fx.ρs * (1 - fx.ρs) := mul_pos fx.hs.1 (by linarith [fx.hs.2])
  obtain ⟨w1, w2⟩ := (pq_iff w).1 hw
  obtain ⟨v1, v2⟩ := (pq_iff v).1 hv
  have od : ∀ f : p.PT 5, (∀ q, ¬ K00 p.N q → f.co q = 0) → (∀ q, K00 p.N q → ∀ j, Odd j → (f.co q).co j = 0) → ∀ (k : ℕ) (j : ℤ), Odd j → (f.co (0, 0, k)).co j = 0 := fun f h1 h2 k j hj => by
    by_cases hk : K00 p.N (0, 0, k)
    · exact h2 _ hk j hj
    · rw [h1 _ hk]; rfl
  have nc : ∀ f : p.PT 5, ‖f.co (0, 0, 0)‖ ≤ ‖f‖ := fun f => by
    show _ ≤ ∑ q ∈ liveS p.N, ‖f.co q‖
    exact Finset.single_le_sum (f := fun q => ‖f.co q‖) (fun q _ => norm_nonneg _) (mem_liveS.2 ⟨by norm_num, p.Npos⟩)
  set y := (fx.ρs * (1 - fx.ρs))⁻¹ with hy
  have y0 : 0 < y := inv_pos.2 hx
  have z0 : ∀ f : p.LP, (p.ν ^ 0)⁻¹ • f = f := fun f => by rw [pow_zero, inv_one, one_smul]
  obtain ⟨u, u1, u2, u3⟩ := mkPth p.toRd (fun k => (p.ν ^ k)⁻¹ • (y • w).co (0, 0, k)) (fun k => (p.ν ^ k)⁻¹ • v.co (0, 0, k))
    (fun k j hj => by
      show (p.ν ^ k)⁻¹ * (y * (w.co (0, 0, k)).co j) = 0
      rw [od w w1 w2 k j hj, mul_zero, mul_zero])
    (fun k j hj => by
      show (p.ν ^ k)⁻¹ * (v.co (0, 0, k)).co j = 0
      rw [od v v1 v2 k j hj, mul_zero])
    (by rw [z0]; exact (nc v).trans h)
  have eL : Lk p u 5 le_rfl = y • w := by
    show (Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (u.l k)) = _
    rw [u1]
    exact ser_of p hν (y • w) fun q hq => by rw [Tr.co_smul, w1 q hq, smul_zero]
  have eI : Ik p u 5 le_rfl = v := by
    show (Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (u.gi k)) = _
    rw [u2]
    exact ser_of p hν v v1
  refine ⟨u, ?_, eI, ?_⟩
  · unfold Wk; rw [eL, smul_smul, hy, mul_inv_cancel₀ hx.ne', one_smul]
  · have e1 : ‖u.l 0‖ ≤ y * ‖w‖ := by
      rw [u1]; show ‖(p.ν ^ 0)⁻¹ • (y • w).co (0, 0, 0)‖ ≤ _
      rw [z0, Tr.co_smul, norm_smul, Real.norm_eq_abs, abs_of_pos y0]
      exact mul_le_mul_of_nonneg_left (nc w) y0.le
    have e2 : ‖(p.ν ^ 0)⁻¹ • v.co (0, 0, 0)‖ ≤ ‖v‖ := by rw [z0]; exact nc v
    have e3 : ‖u.gi 0‖ ≤ ‖v‖ := by rw [u2]; exact e2
    have e4 : ‖u.g 0‖ ≤ 2 * ‖v‖ := u3.trans (by linarith)
    linarith

end FoldT

end

end ExA

end KerrPerfectFluid
