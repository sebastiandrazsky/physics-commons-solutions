import KerrSource.Core.Equation.ErrorCoefficients

/-! # The bound of `PP F` along the path -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

variable {fx : Fx}

/-! ## The cut-off `x / max(x, θ/4)` -/

def chi (fx : Fx) : CI := ⟨fun x => (max (x:ℝ) (fx.θ / 4))⁻¹, by
  refine Continuous.inv₀ (by fun_prop) fun x => ?_
  have := fx.θpos
  exact (lt_max_of_lt_right (by linarith)).ne'⟩
theorem chi_apply (x : I01) : chi fx x = (max (x:ℝ) (fx.θ / 4))⁻¹ := rfl
theorem chi_le (fx : Fx) : ‖chi fx‖ ≤ 4 / fx.θ := by
  have h := fx.θpos
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  have h1 : 0 < max (x:ℝ) (fx.θ / 4) := lt_max_of_lt_right (by linarith)
  rw [chi_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h1), show 4 / fx.θ = (fx.θ / 4)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (by linarith) (le_max_right _ _)
theorem chi_split (f : CI) : intA f ≤ intA (chi fx * Par.xf * f) + (cut (mlow fx)).s f := by
  have hθ := fx.θpos
  have h1 : ‖f - chi fx * Par.xf * f‖ ≤ (cut (mlow fx)).s f := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_
    show |f x - (max (x:ℝ) (fx.θ / 4))⁻¹ * x * f x| ≤ _
    rcases le_total (x:ℝ) (fx.θ / 4) with h | h
    · have h2 := (f.comp (mlow fx)).norm_coe_le_norm x
      rw [ContinuousMap.comp_apply, mlow_of h, Real.norm_eq_abs] at h2
      refine le_trans ?_ h2
      rw [max_eq_right h, show f x - (fx.θ / 4)⁻¹ * x * f x = (1 - (fx.θ / 4)⁻¹ * x) * f x by ring, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      have h3 : (fx.θ / 4)⁻¹ * x ≤ 1 := by rw [inv_mul_le_iff₀ (by linarith)]; linarith
      have h4 : 0 ≤ (fx.θ / 4)⁻¹ * (x:ℝ) := mul_nonneg (by positivity) x.2.1
      rw [abs_le]; constructor <;> linarith
    · rw [max_eq_left h, inv_mul_cancel₀ (by linarith), one_mul, sub_self, abs_zero]; exact norm_nonneg _
  calc intA f = intA (chi fx * Par.xf * f + (f - chi fx * Par.xf * f)) := by rw [add_sub_cancel]
    _ ≤ _ := (intA_laws.2.1 _ _).trans (add_le_add le_rfl ((intA_laws.1 _).2.trans h1))
theorem split_gN (p : Par fx) (a : ℕ) (f : p.PA 3 le_rfl) : gN (wo p a) intS f ≤
    gN (wo p a) intS (p.fn 3 le_rfl (chi fx * Par.xf) * f) + gN (wo p a) (cut (mlow fx)) f := by
  unfold gN
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun q => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have h0 : 0 ≤ wo p a j := p.w_nonneg a j
  unfold nn Par.fn
  rw [cst_mul_co, ← ENNReal.ofReal_add (mul_nonneg h0 (intS.nonneg _)) (mul_nonneg h0 (Sn.nonneg _ _)), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (chi_split _) h0)

/-! ## The equations for `Q` and `PP F` along the path -/

section eqs

variable (p : Par fx) (u : Pth p.toRd)

def Qm (F : Mu Fld) : Mu Fld := K0 rhF * mc dY F - mc V F
theorem coeff_Qm (F : Mu Fld) (k : ℕ) : PowerSeries.coeff k (Qm F) = QF (PowerSeries.coeff k F) := by
  rw [Qm, map_sub, PowerSeries.coeff_C_mul, coeff_mc, coeff_mc]; rfl
theorem ph_et : p.ph u 3 le_rfl (K0 et) = Pn (p.toPA 3 le_rfl) u Par.xf := by rw [ph_eq, evN_K0 _ _ p.Npos, evF_et]
theorem ph_ze : p.ph u 3 le_rfl (K0 ze) = Pz (p.toPA 3 le_rfl) u := by rw [ph_eq, evN_K0 _ _ p.Npos, evF_ze]
theorem ph_rh : p.ph u 3 le_rfl (K0 rhF) = Pr (p.toPA 3 le_rfl) u Par.xf := by
  rw [ph_eq, evN_K0 _ _ p.Npos, rhF, map_mul, evF_ze, evF_et, Pz_mul_Pn]
theorem ph_congr (F G : Mu Fld) (h : ∀ k < p.N, PowerSeries.coeff k F = PowerSeries.coeff k G) :
    p.ph u 3 le_rfl F = p.ph u 3 le_rfl G := evN_congr _ _ _ _ _ _ h
theorem Q_eq (F : Mu Fld) (hF : SymN p.N F) : Pn (p.toPA 3 le_rfl) u Par.xf * p.ph u 3 le_rfl (Qm F) =
    Pz (p.toPA 3 le_rfl) u * (p.ph u 3 le_rfl (Qm F) + p.ph u 3 le_rfl (mc V F) - p.ph u 3 le_rfl (mc Vb F)) := by
  rw [← ph_et, ← ph_ze, ← map_add, ← map_sub, ← map_mul, ← map_mul]
  refine ph_congr p u _ _ fun k hk => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_sub, map_add, coeff_Qm, coeff_mc, coeff_mc]
  exact QF_spec _ (hF k hk)
theorem rh_PPm (F : Mu Fld) : K0 rhF * mc PP F = mc po (Qm F) := by
  ext k : 1
  rw [PowerSeries.coeff_C_mul, coeff_mc, coeff_mc, coeff_Qm, rh_PP]
theorem po_po (F : Mu Fld) : mc po (mc po F) = mc po F := by
  ext k : 1
  refine fld_ext fun a b => ?_
  rw [cf_po, cf_po]; split <;> rfl
theorem po_PP (F : Mu Fld) : mc po (mc PP F) = mc PP F := by
  ext k : 1
  refine fld_ext fun a b => ?_
  rw [cf_po, coeff_mc, cf_PP]; split <;> rfl

end eqs

/-- The bound of `𝖯F` for one context, with explicit constants. -/
theorem PP_main (p : Par fx) (u : Pth p.toRd) {δ C3 B c1 c5 : ℝ≥0} (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 100)
    (hB : B = Real.toNNReal (972 / fx.θ ^ 2)) (hBd : B * δ ≤ 1 / 2) (hc1 : c1 = Real.toNNReal (9 / (2 * fx.θ)))
    (hc5 : c5 = Real.toNNReal (4 / fx.θ) * 2)
    (a : ℕ) (ha : a ≤ 3) (F : Mu Fld) (hF : SymN p.N F) (h3 : ‖p.co (mc PP F)‖ₑ ≤ C3 * ENNReal.ofReal p.Ro⁻¹ * p.K F) :
    gN (wo p a) intS (p.ph u 3 le_rfl (mc PP F)) ≤ ((c5 * (2 * (B + (6 * C3 + c1 * (12 * (C3 + 1) + 1))) + c1 * (12 * (C3 + 1) + 1)) + C3 : ℝ≥0) : ℝ≥0∞) *
      ENNReal.ofReal p.Ro⁻¹ * (gN (wo p a) intS (p.ph u 3 le_rfl (mc V F)) + gN (wo p a) intS (p.ph u 3 le_rfl (mc Vb F)) + p.K F) := by
  have hθ := fx.θpos
  have hZ := p.Zge
  have hR := p.Ro_pos
  have hg := gnrm p a (by omega)
  have hi1 : intS.s 1 ≤ 1 := (intS.le _).trans nrm_one
  have him : ∀ a b : CI, intS.s (a * b) ≤ nrm.s a * intS.s b := fun a b => (intA_laws.2.2.2 a b).1
  set ρ := ENNReal.ofReal p.Ro⁻¹ with hρ
  set Q := p.ph u 3 le_rfl (Qm F) with hQ
  set Vh := p.ph u 3 le_rfl (mc V F)
  set Vbh := p.ph u 3 le_rfl (mc Vb F)
  set Nh := p.ph u 3 le_rfl (Qm F - mc po (Qm F)) with hNh
  set z := Pz (p.toPA 3 le_rfl) u with hz
  set n := Pn (p.toPA 3 le_rfl) u Par.xf
  set R := p.fn 3 le_rfl (chi fx) * p.di u 3 le_rfl with hRdef
  set K := p.K F
  obtain ⟨hu, hdi⟩ := di_le p u hs (by linarith)
  have hinv : p.di u 3 le_rfl * (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl) = 1 := Ring.inverse_mul_cancel _ hu
  have hRr : R * Pr (p.toPA 3 le_rfl) u Par.xf = p.fn 3 le_rfl (chi fx * Par.xf) := by
    rw [hRdef, Pr_eq, ← fn_mul]
    linear_combination (p.fn 3 le_rfl (chi fx) * p.fn 3 le_rfl Par.xf) * hinv
  have e3 : p.fn 3 le_rfl (chi fx * Par.xf) * Q = R * z ^ 2 * (Q + Vh - Vbh) := by
    rw [← hRr, ← Pz_mul_Pn]
    linear_combination (R * z) * Q_eq p u F hF
  have e4 : p.fn 3 le_rfl (chi fx * Par.xf) * p.ph u 3 le_rfl (mc PP F) = R * (Q - Nh) := by
    have h1 : Q - Nh = p.ph u 3 le_rfl (mc po (Qm F)) := by rw [hNh, map_sub, ← hQ]; ring
    rw [h1, ← hRr, ← rh_PPm, map_mul, ph_rh]; ring
  -- sizes
  have gR : gN (wo p a) nrm R ≤ c5 := by
    refine (gN_mono hg.w0 (fun j => mul_le_mul_of_nonneg_left (Par.pw_mono ha j) (p.om_pos j).le) (fun _ => le_rfl) R).trans ?_
    have h := gnrm p 3 (by norm_num)
    rw [hc5, ENNReal.coe_mul]
    exact (gN_mul h.w0 h.wm h.sm _ _).trans (mul_le_mul' ((fn_le p _).trans (ENNReal.ofReal_le_ofReal (chi_le fx))) hdi)
  have gz : gN (wo p a) nrm z ≤ ENNReal.ofReal (27 / p.Z) := (Pz_le hg (cst_toPA p 3 le_rfl) hs (by linarith)).trans (ENNReal.ofReal_le_ofReal (by
    have h0 := δ.coe_nonneg
    have h3 : (1 + 2 * (δ:ℝ)) * (1 + δ) ≤ 3 := by nlinarith
    calc wo p a (-1) * ((1 + 2 * (δ:ℝ)) * (1 + δ)) ≤ 9 / p.Z * 3 := mul_le_mul (wo_neg1 p a ha) h3 (by positivity) (by positivity)
      _ = _ := by ring))
  have g2 : gN (wo p a) nrm (R * z ^ 2) ≤ B * ρ := by
    refine (gN_mul hg.w0 hg.wm hg.sm _ _).trans ((mul_le_mul' gR ((gN_pow hg.w0 hg.wm hg.one hg.sm _ _).trans (pow_le_pow_left' gz _))).trans ?_)
    rw [hc5, hB, ENNReal.coe_mul, ← ENNReal.ofReal_pow (by positivity), show ((2:ℝ≥0):ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    show ENNReal.ofReal (4 / fx.θ) * ENNReal.ofReal 2 * _ ≤ ENNReal.ofReal (972 / fx.θ ^ 2) * _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hρ, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h6 : p.Z ^ 2 = p.Z * (fx.θ * p.Ro) := by rw [pow_two]; rfl
    have h7 : 0 < fx.θ * p.Ro := by positivity
    have h8 : (27 / p.Z) ^ 2 ≤ 243 / 2 / fx.θ * p.Ro⁻¹ := by
      rw [div_pow, h6, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hZ h7.le]
    calc 4 / fx.θ * 2 * (27 / p.Z) ^ 2 ≤ 4 / fx.θ * 2 * (243 / 2 / fx.θ * p.Ro⁻¹) := by gcongr
      _ = _ := by field_simp; ring
  have hρ1 : ρ ≤ 1 := Ro_inv_le p
  have cQ : ‖p.co (Qm F)‖ₑ ≤ (12 * (C3 + 1) + 1) * K := by
    have h5 : ‖p.co (mc dY F)‖ₑ ≤ 2 * (C3 * K + K) := (co_dY p F).trans (mul_le_mul_right (add_le_add (h3.trans (by
      calc C3 * ρ * K ≤ C3 * 1 * K := by gcongr
        _ = _ := by rw [mul_one])) (p.co_le_K F).2.1) 2)
    unfold Qm
    rw [map_sub]
    calc _ ≤ 6 * (2 * (C3 * K + K)) + K := (enorm_sub_le).trans (add_le_add ((co_rh p _).trans (mul_le_mul_right h5 6)) (p.co_le_K F).2.1)
      _ = _ := by ring
  have gN1 : ∀ s : Sn CI, s.s 1 ≤ 1 → (∀ a b, s.s (a * b) ≤ s.s a * s.s b) → gN (wo p a) s Nh ≤ c1 * ρ * ((12 * (C3 + 1) + 1) * K) := fun s h1 h2 => by
    rw [hc1]
    exact (rneg p u a ha hs (by linarith) s h1 h2 (Qm F)).trans (mul_le_mul' le_rfl cQ)
  have gpo : gN (wo p a) (cut (mlow fx)) (p.ph u 3 le_rfl (mc po (Qm F))) ≤ 6 * (C3 * ρ * K) := by
    have h5 := rlow p u a ha hs hd (mc po (Qm F))
    rw [po_po, ← rh_PPm] at h5
    rw [← rh_PPm]
    exact h5.trans ((co_rh p _).trans (mul_le_mul_right h3 6))
  have glow : gN (wo p a) (cut (mlow fx)) Q ≤ 6 * (C3 * ρ * K) + c1 * ρ * ((12 * (C3 + 1) + 1) * K) := by
    have h5 : Q = p.ph u 3 le_rfl (mc po (Qm F)) + Nh := by rw [hNh, map_sub, ← hQ]; ring
    rw [h5]
    exact (gN_add hg.w0 _ _).trans (add_le_add gpo (gN1 _ (cut_one _) (cut_mul _)))
  set iV := gN (wo p a) intS Vh
  set iVb := gN (wo p a) intS Vbh
  set X := gN (wo p a) intS Q with hX
  have hfin : X < ⊤ := (gN_mono hg.w0 (fun j => mul_le_mul_of_nonneg_left (Par.pw_mono ha j) (p.om_pos j).le) (fun f => intS.le f) Q).trans_lt
    (ph_fin p u (Qm F))
  have hX1 : X ≤ (B * ρ * (iV + iVb) + (6 * (C3 * ρ * K) + c1 * ρ * ((12 * (C3 + 1) + 1) * K))) + B * ρ * X := by
    refine (split_gN p a Q).trans ?_
    rw [e3]
    calc _ ≤ B * ρ * (X + iV + iVb) + (6 * (C3 * ρ * K) + c1 * ρ * ((12 * (C3 + 1) + 1) * K)) :=
          add_le_add ((gN_mul hg.w0 hg.wm him _ _).trans (mul_le_mul' g2 ((gN_sub hg.w0 _ _).trans (add_le_add (gN_add hg.w0 _ _) le_rfl)))) glow
      _ = _ := by ring
  have hBρ : (B:ℝ≥0∞) * ρ ≤ 1 / 2 := by
    have h5 : ρ ≤ δ := by rw [hρ, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hs.R
    calc (B:ℝ≥0∞) * ρ ≤ B * δ := by gcongr
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hBd
      _ = _ := by simp
  have hX2 := absorb hfin hBρ hX1
  have glPP : gN (wo p a) (cut (mlow fx)) (p.ph u 3 le_rfl (mc PP F)) ≤ C3 * ρ * K := by
    have h5 := rlow p u a ha hs hd (mc PP F)
    rw [po_PP] at h5
    exact h5.trans h3
  refine (split_gN p a _).trans ?_
  rw [e4]
  calc _ ≤ c5 * (2 * (B * ρ * (iV + iVb) + (6 * (C3 * ρ * K) + c1 * ρ * ((12 * (C3 + 1) + 1) * K))) + c1 * ρ * ((12 * (C3 + 1) + 1) * K)) + C3 * ρ * K :=
        add_le_add ((gN_mul hg.w0 hg.wm him _ _).trans (mul_le_mul' gR ((gN_sub hg.w0 _ _).trans (add_le_add hX2
          ((gN_mono hg.w0 (fun _ => le_rfl) (fun f => intS.le f) _).trans (gN1 nrm nrm_one fun a b => norm_mul_le a b)))))) glPP
    _ ≤ _ := by
        push_cast
        have : ∀ x y z : ℝ≥0∞, z = x + y → x ≤ z := fun x y z h => h ▸ le_self_add
        refine this _ (c5 * 2 * B * ρ * K + (c5 * (2 * (6 * C3 + c1 * (12 * (C3 + 1) + 1)) + c1 * (12 * (C3 + 1) + 1)) + C3) * ρ * (iV + iVb)) _ ?_
        ring

end RestrAux

end

end ExA

end KerrPerfectFluid
