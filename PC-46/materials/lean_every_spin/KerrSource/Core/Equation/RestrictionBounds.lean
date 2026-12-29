import KerrSource.Core.Equation.Weights

/-! # The restriction of a field to the path in the seminorms `gN`, for every weight `a ≤ 3` -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

variable {fx : Fx}

theorem cst_toPA (p : Par fx) (a : ℕ) (ha : a ≤ 3) : Cst p (p.toPA a ha) := fun f j =>
  (LA.map_laws (Algebra.ofId ℝ CI) 3 (p.toPA_le a ha)).choose_spec.1 f j
theorem cst_toPT (p : Par fx) (a : ℕ) (ha : a ≤ 5) : Cst p (p.toPT a ha) := fun f j =>
  (LA.map_laws (AlgHom.id ℝ ℝ) 1 (p.toPT_le a ha)).choose_spec.1 f j
theorem ph_eq (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 3) (F : Mu Fld) : p.ph u a ha F =
    evN (evF (Pz (p.toPA a ha) u) (Pn (p.toPA a ha) u Par.xf)) p.N (Tr.km p.N p.ν) (Tr.km_pow _ _) F := rfl
theorem sN_eq (p : Par fx) (a : ℕ) (f : p.PA 3 le_rfl) : p.sN a (p.raw f) = gN (wo p a) nrm f := rfl

/-- `x ↦ min(x, θ/4)`. -/
def mlow (fx : Fx) : C(I01, I01) := ⟨fun x => ⟨min x (fx.θ / 4), le_min x.2.1 (by linarith [fx.θpos]), (min_le_left _ _).trans x.2.2⟩, by fun_prop⟩
theorem mlow_of {x : I01} (h : (x:ℝ) ≤ fx.θ / 4) : mlow fx x = x := Subtype.ext (min_eq_left h)
theorem nrm_x : nrm.s Par.xf ≤ 1 ∧ nrm.s (Par.xf * (1 - Par.xf)) ≤ 1 := by
  constructor <;> refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
  · exact abs_le.2 ⟨by linarith [x.2.1, show Par.xf x = (x:ℝ) from rfl], x.2.2⟩
  · show |(x:ℝ) * (1 - x)| ≤ 1
    rw [abs_le]; constructor <;> nlinarith [x.2.1, x.2.2]
theorem cut_x (fx : Fx) : (cut (mlow fx)).s Par.xf ≤ fx.θ / 4 ∧ (cut (mlow fx)).s (Par.xf * (1 - Par.xf)) ≤ fx.θ / 4 := by
  have h0 : 0 ≤ fx.θ / 4 := by linarith [fx.θpos]
  constructor <;> refine (ContinuousMap.norm_le _ h0).2 fun x => ?_
  · show |min (x:ℝ) (fx.θ / 4)| ≤ _
    rw [abs_of_nonneg (le_min x.2.1 h0)]; exact min_le_right _ _
  · show |min (x:ℝ) (fx.θ / 4) * (1 - min (x:ℝ) (fx.θ / 4))| ≤ _
    have h1 := le_min x.2.1 h0
    have h2 := min_le_right (x:ℝ) (fx.θ / 4)
    have h3 := (min_le_left (x:ℝ) (fx.θ / 4)).trans x.2.2
    rw [abs_of_nonneg (mul_nonneg h1 (by linarith))]; nlinarith

section

variable (p : Par fx) (u : Pth p.toRd) {δ : ℝ≥0} (a : ℕ)

theorem wo_neg1 (ha : a ≤ 3) : wo p a (-1) ≤ 9 / p.Z := by
  have hZ := p.Zge
  have h1 : om p.Ro p.ri (-1) = 3 / p.Z := by unfold om Rd.ri; norm_num
  have h2 := (Par.pw_mono ha (-1)).trans pw31.2
  unfold wo
  rw [h1, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)
theorem wo_1 (ha : a ≤ 3) : wo p a 1 ≤ p.Ro * 2.829 := by
  have h1 : om p.Ro p.ri 1 = p.Ro := by unfold om; norm_num
  unfold wo
  rw [h1]; exact mul_le_mul_of_nonneg_left ((Par.pw_mono ha 1).trans pw31.1) p.Ro_pos.le

theorem rneg (ha : a ≤ 3) (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 2) (s : Sn CI) (h1 : s.s 1 ≤ 1) (hm : ∀ a b, s.s (a * b) ≤ s.s a * s.s b) (F : Mu Fld) :
    gN (wo p a) s (p.ph u 3 le_rfl (F - mc po F)) ≤ ENNReal.ofReal (9 / (2 * fx.θ)) * ENNReal.ofReal p.Ro⁻¹ * ‖p.co F‖ₑ := by
  rw [ph_eq]
  exact neg_le (gd_wo p a (by omega) h1 hm) (cst_toPA p 3 le_rfl) hs hd _ ((s.le _).trans nrm_x.1) ((s.le _).trans nrm_x.2) (wo_neg1 p a ha) F
theorem rlow (ha : a ≤ 3) (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 100) (F : Mu Fld) :
    gN (wo p a) (cut (mlow fx)) (p.ph u 3 le_rfl (mc po F)) ≤ ‖p.co F‖ₑ := by
  have hg : Gd p (wo p a) (cut (mlow fx)) := gd_wo p a (by omega) (cut_one _) (cut_mul _)
  have hθ := fx.θpos
  have hR := p.Ro_pos
  have hδ := δ.coe_nonneg
  obtain ⟨h1, h2⟩ := cut_x fx
  have h3 := (cut (mlow fx)).nonneg Par.xf
  have h4 := (cut (mlow fx)).nonneg (Par.xf * (1 - Par.xf))
  have h5 : (cut (mlow fx)).s Par.xf + (cut (mlow fx)).s (Par.xf * (1 - Par.xf)) * (2 * δ) ≤ fx.θ / 4 * 1.02 := by nlinarith
  rw [ph_eq]
  refine pos_le hg _ ((Pr_le hg (cst_toPA p 3 le_rfl) hs _).trans (ENNReal.ofReal_le_ofReal ?_))
    ((Pn_le hg (cst_toPA p 3 le_rfl) hs _).trans (ENNReal.ofReal_le_ofReal ?_)) F
  · linarith [fx.θle]
  · calc _ ≤ fx.θ / 4 * 1.02 * (p.Ro * 2.829) * (1 + 1 / 100) * (1 + 1 / 100) := by
          have := hg.w0 1
          have := wo_1 p a ha
          gcongr
      _ ≤ p.Z := by unfold Rd.Z; nlinarith [mul_pos hθ hR]
theorem rwi (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 100) (F : Mu Fld) :
    gN (wi p) nrm (p.ph u 3 le_rfl (mc po F)) ≤ ‖p.co F‖ₑ := by
  have hg : Gd p (wi p) nrm := gd_wi p nrm_one (fun a b => norm_mul_le a b)
  have hR := p.ri_pos
  have hδ := δ.coe_nonneg
  obtain ⟨h1, h2⟩ := nrm_x
  have h3 := nrm.nonneg Par.xf
  have h4 := nrm.nonneg (Par.xf * (1 - Par.xf))
  have h5 : nrm.s Par.xf + nrm.s (Par.xf * (1 - Par.xf)) * (2 * δ) ≤ 1.02 := by nlinarith
  rw [ph_eq]
  refine pos_le hg _ ((Pr_le hg (cst_toPA p 3 le_rfl) hs _).trans (ENNReal.ofReal_le_ofReal ?_))
    ((Pn_le hg (cst_toPA p 3 le_rfl) hs _).trans (ENNReal.ofReal_le_ofReal ?_)) F
  · linarith
  · have h6 : wi p 1 ≤ p.ri * 2.829 := by
      unfold wi; rw [zpow_one]; exact mul_le_mul_of_nonneg_left pw31.1 hR.le
    have h7 : p.ri = p.Z / 3 := rfl
    calc _ ≤ 1.02 * (p.ri * 2.829) * (1 + 1 / 100) * (1 + 1 / 100) := by
          have := hg.w0 1
          gcongr
      _ ≤ p.Z := by rw [h7]; linarith [p.Zge]

end

end RestrAux

end

end ExA

end KerrPerfectFluid
