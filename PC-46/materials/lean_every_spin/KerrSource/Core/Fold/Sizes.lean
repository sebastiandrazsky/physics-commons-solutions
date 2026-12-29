import KerrSource.Core.Fold.StreamValues

/-! # The fold on an adapted path: sizes of all quantities at `x = ρ_*` -/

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

instance laOne (R ri : ℝ) (h0 : 0 < ri) (h : ri ≤ R) (a : ℕ) : NormOneClass (LA (Wpt R ri h0 h a)) := ⟨by
  rw [show (1 : LA (Wpt R ri h0 h a)) = LA.sgl 0 1 from rfl, LA.norm_sgl]
  show om R ri 0 * pw a 0 * |1| = 1
  rw [(om_laws h0 h).2.2, (pw_laws a).2.2.2]; simp⟩
instance parNe (p : Par fx) : NeZero p.N := ⟨p.Npos.ne'⟩

/-- `ς⁻²` is small. -/
theorem sgl_small (R : Rd fx) (a : ℕ) (ha : a ≤ 5) : ‖(LA.sgl (-2) 1 : LA (Wpt R.Ro R.ri R.ri_pos R.ri_le a))‖ ≤ 48 / fx.θ * R.Ro⁻¹ := by
  rw [LA.norm_sgl]
  show om R.Ro R.ri (-2) * pw a (-2) * |1| ≤ _
  have h1 : pw a (-2) ≤ 32 := by
    unfold pw
    have h : Real.sqrt (1 + |((-2 : ℤ) : ℝ)|) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h' : 1 ≤ Real.sqrt (1 + |((-2 : ℤ) : ℝ)|) := by rw [Real.one_le_sqrt]; norm_num
    calc _ ≤ Real.sqrt (1 + |((-2 : ℤ) : ℝ)|) ^ 5 := pow_le_pow_right₀ h' ha
      _ ≤ 2 ^ 5 := by gcongr
      _ = 32 := by norm_num
  have hZ := R.Zge
  have h2 : om R.Ro R.ri (-2) = 9 / R.Z ^ 2 := by
    unfold om Rd.ri; rw [if_neg (by norm_num)]
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, div_pow, inv_div]; norm_num
  have h3 : 9 / R.Z ^ 2 ≤ 3 / 2 / R.Z := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hθ := fx.θpos
  have hR := R.Ro_pos
  rw [h2, abs_one, mul_one]
  calc _ ≤ 3 / 2 / R.Z * 32 := by gcongr; exact zero_le_one.trans ((pw_laws a).1 _)
    _ = _ := by unfold Rd.Z; field_simp; norm_num

section path

variable (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5)

theorem si_sq : si p a * si p a = Tr.cst p.N (LA.sgl (-2) 1) := by rw [si, cst_mul, LA.sgl_mul, mul_one]; rfl
include ha in
theorem e_norm : ‖si p a * si p a‖ ≤ 48 / fx.θ * p.Ro⁻¹ := by rw [si_sq]; exact (sgl_norm _ _).trans (sgl_small p.toRd a ha)

theorem ser_enorm (c : ℕ → p.LP) : ‖(Tr.ser p.N fun k => p.ν ^ k • p.toPT a ha (c k) : p.PT a)‖ₑ = ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ‖p.toPT a ha (c k)‖ₑ := by
  rw [← ofReal_norm_eq_enorm, ser_norm, ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg p.νnn k), ENNReal.ofReal_mul (pow_nonneg p.νnn k), ofReal_norm_eq_enorm]
theorem toPT_enorm (f : p.LP) : ‖p.toPT a ha f‖ₑ ≤ ‖f‖ₑ := by
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (toPT_norm p a ha f)
theorem pts_le {δ : ℝ≥0} (h : p.pN u ≤ δ) : ‖Lk p u a ha‖ ≤ δ ∧ ‖Gk p u a ha‖ ≤ δ ∧ ‖Ik p u a ha‖ ≤ δ := by
  have key : ∀ c : ℕ → p.LP, (∀ k, ‖c k‖ₑ ≤ ‖u.l k‖ₑ + ‖u.g k‖ₑ + ‖u.gi k‖ₑ) → ‖(Tr.ser p.N fun k => p.ν ^ k • p.toPT a ha (c k) : p.PT a)‖ ≤ δ := fun c hc => by
    have h1 : ‖(Tr.ser p.N fun k => p.ν ^ k • p.toPT a ha (c k) : p.PT a)‖ₑ ≤ δ := by
      rw [ser_enorm]
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) h
      exact mul_le_mul_right ((toPT_enorm p a ha _).trans (hc k)) _
    exact_mod_cast enorm_le_coe.1 h1
  exact ⟨key u.l fun k => le_self_add.trans le_self_add, key u.g fun k => le_add_self.trans le_self_add, key u.gi fun k => le_add_self⟩

theorem EK_K0 (x : ℝ) (F : Fld) : EK p u a ha x (K0 F) = evF (Zk p u a ha) (Nk p u a ha x) F := evN_K0 _ p.Npos _ _ _
theorem EK_rad (x : ℝ) {F : Fld} (h : Rad F) : EK p u a ha x (K0 F) = sr (dg F) (rk p u a ha x) := by rw [EK_K0, ev_rad h, ZN]

/-- `χ` and its derivatives: explicit part and the rest `f = χ - χ₀`. -/
theorem EK_ch (x : ℝ) (w : St) : let E := EK p u a ha x; let f := w.dch fx
    E w.ch = sr (c0 fx) (rk p u a ha x) + E f ∧ E (mc Vb w.ch) = sr (c1 fx) (rk p u a ha x) + E (mc Vb f) ∧
    E (mc Vb (mc Vb w.ch)) = sr (c2 fx) (rk p u a ha x) + E (mc Vb (mc Vb f)) ∧
    E (mc V w.ch) = E (mc Vb w.ch) + (E (mc V f) - E (mc Vb f)) ∧
    E (mc V (mc Vb w.ch)) = E (mc Vb (mc Vb w.ch)) + (E (mc V (mc Vb f)) - E (mc Vb (mc Vb f))) := by
  intro E f
  have hc : w.ch = K0 fx.b.ch + f := by simp only [f, St.dch]; ring
  have r0 := ch_rad fx
  have r1 := r0.Vb
  have h1 : dg (Vb fx.b.ch) = c1 fx := dg_Vb _
  have h2 : dg (Vb (Vb fx.b.ch)) = c2 fx := by rw [dg_Vb, h1]; rfl
  have k0 : E (K0 fx.b.ch) = sr (c0 fx) (rk p u a ha x) := EK_rad p u a ha x r0
  have k1 : E (K0 (Vb fx.b.ch)) = sr (c1 fx) (rk p u a ha x) := by rw [← h1]; exact EK_rad p u a ha x r1
  have k2 : E (K0 (Vb (Vb fx.b.ch))) = sr (c2 fx) (rk p u a ha x) := by rw [← h2]; exact EK_rad p u a ha x r1.Vb
  rw [hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [mcL_add, mc_K0, map_add, k0, k1, k2, r0.V, r1.V] <;> ring

/-- The values of `s = y χ`. -/
theorem EK_s (x : ℝ) (w : St) : let φ := EK p u a ha x; let Z := Zk p u a ha; let H := Nk p u a ha x
    4 * φ w.s = -((Z - H) ^ 2 * φ w.ch) ∧ 4 * φ (mc V w.s) = -(2 * (Z - H) * Z * φ w.ch + (Z - H) ^ 2 * φ (mc V w.ch)) ∧
    4 * φ (mc Vb w.s) = 2 * (Z - H) * H * φ w.ch - (Z - H) ^ 2 * φ (mc Vb w.ch) ∧
    4 * φ (mc Vb (mc Vb w.s)) = 2 * (-(H * H) + (Z - H) * H) * φ w.ch + 4 * (Z - H) * H * φ (mc Vb w.ch) - (Z - H) ^ 2 * φ (mc Vb (mc Vb w.ch)) ∧
    4 * φ (mc V (mc Vb w.s)) = 2 * Z * H * φ w.ch + 2 * (Z - H) * H * φ (mc V w.ch) - 2 * (Z - H) * Z * φ (mc Vb w.ch)
      - (Z - H) ^ 2 * φ (mc V (mc Vb w.ch)) := by
  intro φ Z H
  have ez : φ (K0 ze) = Z := (EK_K0 p u a ha x ze).trans (ev_gen _ _).1
  have en : φ (K0 et) = H := (EK_K0 p u a ha x et).trans (ev_gen _ _).2
  have h := sval φ (mc V) (mc Vb) mcV_mul mcVb_mul (mcL_add V) (mcL_add Vb) (mcL_smul V) (mcL_smul Vb)
    (K0 ze) (K0 et) w.ch w.s (by rw [mc_K0, V_ze.1]) (by rw [mc_K0, V_ze.2.1]; exact map_zero _) (by rw [mc_K0, V_ze.2.2.1]; exact map_zero _)
    (by rw [mc_K0, V_ze.2.2.2]) (s_eq w)
  rw [ez, en] at h
  exact h
theorem EK_ze (x : ℝ) : EK p u a ha x (K0 ze) = Zk p u a ha ∧ EK p u a ha x (K0 et) = Nk p u a ha x := by
  rw [EK_K0, EK_K0]; exact ev_gen _ _

theorem at_le_sN (x : I01) (F : Mu Fld) : ‖p.at_ u a ha x F‖ₑ ≤ p.sN a (p.h u F) := by
  rw [p.at_norm u a ha F x]
  exact ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (p.h u F q j) _) (p.w_nonneg a j))

end path

/-- The size of the jets of `f` at the fold. -/
theorem jets (fx : Fx) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Par fx) (u : Pth p.toRd) (f : Mu Fld) (ri : p.PT 3) (K1 : ℝ), rk p u 3 (by norm_num) fx.ρs * ri = 1 →
    ‖rk p u 3 (by norm_num) fx.ρs‖ ≤ K1 → let E := EK p u 3 (by norm_num) fx.ρs
    let T := p.ϖ⁻¹ ^ 2 * ‖p.at_ u 3 (by norm_num) fx.ρs f‖
    ‖E f‖ ≤ T ∧ ‖E (mc Vb f)‖ ≤ K * K1 * T ∧ ‖E (mc V f) - E (mc Vb f)‖ ≤ T ∧
    ‖E (mc V (mc Vb f)) - E (mc Vb (mc Vb f))‖ ≤ K * K1 * T ∧ ‖E (mc Vb (mc Vb f))‖ ≤ (K * K1 + K * K1 ^ 2) * T := by
  have hx : 0 < fx.ρs * (1 - fx.ρs) := mul_pos fx.hs.1 (by linarith [fx.hs.2])
  set y := (fx.ρs * (1 - fx.ρs))⁻¹ with hy
  have y0 : 0 < y := inv_pos.2 hx
  refine ⟨y + 2 * y ^ 2, by positivity, fun p u f ri K1 hr hK1 => ?_⟩
  intro E T
  set r := rk p u 3 (by norm_num) fx.ρs with hr'
  have K10 : 0 ≤ K1 := (norm_nonneg _).trans hK1
  have hi : pz ri = ri := by
    have h := congrArg pz hr
    rw [map_mul, map_one, (pz_pts p u 3 (by norm_num) fx.ρs).2.2.1] at h
    linear_combination (-pz ri) * hr + ri * h
  obtain ⟨h1, h2, h3, h4, h5⟩ := at_poly p u 3 (by norm_num) fx.ρs ri hr hi f
  set S := ‖p.at_ u 3 (by norm_num) fx.ρs f‖ with hS
  have S0 : 0 ≤ S := norm_nonneg _
  have o0 := p.ϖpos
  have o1 : 1 ≤ p.ϖ⁻¹ := (one_le_inv₀ o0).2 p.ϖle
  have oS : p.ϖ⁻¹ * S ≤ T := by
    show _ ≤ p.ϖ⁻¹ ^ 2 * S
    have := mul_nonneg (zero_le_one.trans o1) S0
    nlinarith
  have sT : S ≤ T := by nlinarith
  have T0 : 0 ≤ T := S0.trans sT
  -- the four combinations
  have sm : ∀ (c : ℝ) (y : p.PT 3), c • y = algebraMap ℝ (p.PT 3) c * y := fun c y => Algebra.smul_def c y
  have g1 : ∀ X o : ℝ, X ≠ 0 → o ≠ 0 → X⁻¹ * o⁻¹ * o * X = 1 := fun X o h1 h2 => by field_simp
  have g2 : ∀ X o : ℝ, X ≠ 0 → o ≠ 0 → X⁻¹ * o⁻¹ ^ 2 * o ^ 2 * X = 1 := fun X o h1 h2 => by field_simp
  have g3 : ∀ X o : ℝ, X ≠ 0 → o ≠ 0 → 2 * X⁻¹ ^ 2 * o⁻¹ ^ 2 * (o ^ 2 / 2) * X ^ 2 = 1 := fun X o h1 h2 => by field_simp
  have q1 : algebraMap ℝ (p.PT 3) (y * p.ϖ⁻¹) * algebraMap ℝ (p.PT 3) p.ϖ * algebraMap ℝ (p.PT 3) (fx.ρs * (1 - fx.ρs)) = 1 := by
    rw [← map_mul, ← map_mul, show y * p.ϖ⁻¹ * p.ϖ * (fx.ρs * (1 - fx.ρs)) = 1 from g1 _ _ hx.ne' o0.ne', map_one]
  have q2 : algebraMap ℝ (p.PT 3) (y * p.ϖ⁻¹ ^ 2) * algebraMap ℝ (p.PT 3) (p.ϖ ^ 2) * algebraMap ℝ (p.PT 3) (fx.ρs * (1 - fx.ρs)) = 1 := by
    rw [← map_mul, ← map_mul, show y * p.ϖ⁻¹ ^ 2 * p.ϖ ^ 2 * (fx.ρs * (1 - fx.ρs)) = 1 from g2 _ _ hx.ne' o0.ne', map_one]
  have q3 : algebraMap ℝ (p.PT 3) (2 * y ^ 2 * p.ϖ⁻¹ ^ 2) * algebraMap ℝ (p.PT 3) (p.ϖ ^ 2 / 2) * algebraMap ℝ (p.PT 3) (fx.ρs * (1 - fx.ρs)) ^ 2 = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, show 2 * y ^ 2 * p.ϖ⁻¹ ^ 2 * (p.ϖ ^ 2 / 2) * (fx.ρs * (1 - fx.ρs)) ^ 2 = 1 from g3 _ _ hx.ne' o0.ne', map_one]
  have q4 : algebraMap ℝ (p.PT 3) p.ϖ⁻¹ * algebraMap ℝ (p.PT 3) p.ϖ = 1 := by rw [← map_mul, inv_mul_cancel₀ o0.ne', map_one]
  have e1 : E (mc Vb f) = (y * p.ϖ⁻¹) • (r * kc 1 0 (p.at_ u 3 (by norm_num) fx.ρs f)) := by
    rw [h2, sm, sm, sm]
    show E (mc Vb f) = _ * (r * (_ * (_ * ri * E (mc Vb f))))
    linear_combination (-(E (mc Vb f) * r * ri)) * q1 - E (mc Vb f) * hr
  have e2 : E (mc V f) - E (mc Vb f) = -(p.ϖ⁻¹ • kc 0 1 (p.at_ u 3 (by norm_num) fx.ρs f)) := by
    rw [h3, sm, sm]
    show E (mc V f) - E (mc Vb f) = -(_ * (_ * (E (mc Vb f) - E (mc V f))))
    linear_combination (E (mc Vb f) - E (mc V f)) * q4
  have e3 : E (mc V (mc Vb f)) - E (mc Vb (mc Vb f)) = -((y * p.ϖ⁻¹ ^ 2) • (r * kc 1 1 (p.at_ u 3 (by norm_num) fx.ρs f))) := by
    rw [h5, sm, sm, sm]
    show E (mc V (mc Vb f)) - E (mc Vb (mc Vb f)) = -(_ * (r * (_ * (_ * ri * (E (mc Vb (mc Vb f)) - E (mc V (mc Vb f)))))))
    linear_combination ((E (mc Vb (mc Vb f)) - E (mc V (mc Vb f))) * r * ri) * q2 + (E (mc Vb (mc Vb f)) - E (mc V (mc Vb f))) * hr
  have e4 : E (mc Vb (mc Vb f)) = E (mc Vb f) + (2 * y ^ 2 * p.ϖ⁻¹ ^ 2) • (r ^ 2 * kc 2 0 (p.at_ u 3 (by norm_num) fx.ρs f)) := by
    rw [h4, sm, sm, sm]
    show E (mc Vb (mc Vb f)) = E (mc Vb f) + _ * (r ^ 2 * (_ * ((_ * ri) ^ 2 * (E (mc Vb (mc Vb f)) - E (mc Vb f)))))
    linear_combination (-((E (mc Vb (mc Vb f)) - E (mc Vb f)) * r ^ 2 * ri ^ 2)) * q3 - (E (mc Vb (mc Vb f)) - E (mc Vb f)) * (r * ri + 1) * hr
  have n : ∀ {i j : ℕ}, i + j < 3 → ‖kc i j (p.at_ u 3 (by norm_num) fx.ρs f)‖ ≤ S := fun h => kc_norm h _
  have y2 : 0 ≤ 2 * y ^ 2 := by positivity
  have b1 : ‖E (mc Vb f)‖ ≤ (y + 2 * y ^ 2) * K1 * T := by
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos y0 (inv_pos.2 o0))]
    calc _ ≤ y * p.ϖ⁻¹ * (K1 * S) := by gcongr; exact (norm_mul_le _ _).trans (mul_le_mul hK1 (n (by norm_num)) (norm_nonneg _) K10)
      _ = y * K1 * (p.ϖ⁻¹ * S) := by ring
      _ ≤ (y + 2 * y ^ 2) * K1 * T := by gcongr; linarith
  refine ⟨?_, b1, ?_, ?_, ?_⟩
  · rw [show E f = kc 0 0 (p.at_ u 3 (by norm_num) fx.ρs f) from h1.symm]; exact (n (by norm_num)).trans sT
  · rw [e2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 o0)]
    exact (mul_le_mul_of_nonneg_left (n (by norm_num)) (inv_pos.2 o0).le).trans oS
  · rw [e3, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ y * p.ϖ⁻¹ ^ 2 * (K1 * S) := by gcongr; exact (norm_mul_le _ _).trans (mul_le_mul hK1 (n (by norm_num)) (norm_nonneg _) K10)
      _ = y * K1 * T := by show _ = y * K1 * (p.ϖ⁻¹ ^ 2 * S); ring
      _ ≤ _ := by gcongr; linarith
  · rw [e4]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add b1 ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hr2 : ‖r ^ 2‖ ≤ K1 ^ 2 := (norm_pow_le _ _).trans (by gcongr)
    calc _ ≤ 2 * y ^ 2 * p.ϖ⁻¹ ^ 2 * (K1 ^ 2 * S) := by gcongr; exact (norm_mul_le _ _).trans (mul_le_mul hr2 (n (by norm_num)) (norm_nonneg _) (by positivity))
      _ = 2 * y ^ 2 * K1 ^ 2 * T := by show _ = 2 * y ^ 2 * K1 ^ 2 * (p.ϖ⁻¹ ^ 2 * S); ring
      _ ≤ _ := by gcongr; linarith

end FoldT

end

end ExA

end KerrPerfectFluid
