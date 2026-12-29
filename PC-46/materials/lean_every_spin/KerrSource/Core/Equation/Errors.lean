import KerrSource.Core.Equation.Restriction
import KerrSource.Core.Equation.PathODE
import KerrSource.Core.Equation.UpperPart

/-! # The errors of the equations along the path are small -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

/-- Multiplication: an element with coefficients that are small constants or fixed functions of `x`. -/
theorem sN_mul (p : Par fx) (a : ℕ) (ha : a ≤ 3) (f g : p.PA 3 le_rfl) : p.sN a (p.raw (f * g)) ≤ p.sN a (p.raw f) * p.sN a (p.raw g) ∧
    p.iN a (p.raw (f * g)) ≤ p.sN a (p.raw f) * p.iN a (p.raw g) ∧ p.iN a (p.raw f) ≤ p.sN a (p.raw f) := by
  have h := RestrAux.gnrm p a (by omega)
  exact ⟨RestrAux.gN_mul h.w0 h.wm h.sm f g,
    RestrAux.gN_mul (s1 := RestrAux.nrm) (s2 := RestrAux.intS) (s3 := RestrAux.intS) h.w0 h.wm (fun a b => (intA_laws.2.2.2 a b).1) f g,
    p.iN_le_sN a _⟩
/-- The coefficients in the errors are small, and `1 + (1-x)(ℓ + ϖκ₁)` is invertible. -/
theorem err_coeff (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd), p.Sm δ u →
    IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl) ∧
    p.sN 3 (p.raw (p.lt u 3 le_rfl)) ≤ C * (p.pN u + ENNReal.ofReal p.ϖ) ∧ p.sN 3 (p.raw (p.dlt u 3 le_rfl)) ≤ C * p.pN u ∧
    p.sN 3 (p.raw (p.og u 3 le_rfl)) ≤ C * p.pN u ∧ p.sN 3 (p.raw (p.di u 3 le_rfl)) ≤ C ∧ p.sN 3 (p.raw (p.rd u 3 le_rfl)) ≤ C ∧
    ∀ f : CI, p.sN 3 (p.raw (p.fn 3 le_rfl f)) ≤ ENNReal.ofReal ‖f‖ := by
  refine ⟨2, 1 / 12, by norm_num, fun p u hs => ?_⟩
  have hd : (((1 / 12 : ℝ≥0)) : ℝ) ≤ 1 / 12 := by norm_num
  obtain ⟨hu, hdi⟩ := RestrAux.di_le p u hs hd
  have h1 : (1:ℝ≥0∞) ≤ ((2:ℝ≥0) : ℝ≥0∞) := by norm_num
  have h2 : 1 + p.pN u ≤ ((2:ℝ≥0) : ℝ≥0∞) := by
    have h3 : p.pN u ≤ 1 := hs.path.trans (by rw [← ENNReal.coe_one]; exact ENNReal.coe_le_coe.2 (by rw [div_le_one (by norm_num)]; norm_num))
    calc 1 + p.pN u ≤ 1 + 1 := add_le_add le_rfl h3
      _ = _ := by norm_num
  refine ⟨hu, (RestrAux.lt_le p u).trans ?_, (RestrAux.dlt_le p u).trans ?_, (RestrAux.og_le p u).trans ?_, hdi, RestrAux.rd_le p u hs hd,
    fun f => RestrAux.fn_le p f⟩
  · exact (one_mul _).symm.trans_le (mul_le_mul' h1 le_rfl)
  · exact (one_mul _).symm.trans_le (mul_le_mul' h1 le_rfl)
  · rw [mul_comm]; exact mul_le_mul' h2 le_rfl
/-- All sizes are finite, so small multiples may be absorbed. -/
theorem finite (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (E : Mu ℝ[X]) (a : ℕ) : p.sN 3 (p.h u F) < ⊤ ∧ p.iN 3 (p.h u F) < ⊤ ∧ p.K F < ⊤ ∧
    p.lN a E < ⊤ := by
  have h1 : p.sN 3 (p.h u F) < ⊤ := RestrAux.ph_fin p u F
  refine ⟨h1, (p.iN_le_sN 3 _).trans_lt h1, ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨enorm_lt_top, enorm_lt_top⟩, enorm_lt_top⟩, ?_⟩
  unfold Par.lN
  set M := ∑ k ∈ Finset.range p.N, (PowerSeries.coeff k E).natDegree
  rw [tsum_eq_sum (s := Finset.range (M + 1))]
  · exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [Finset.sum_eq_zero, mul_zero, ENNReal.ofReal_zero]
    intro k hk
    have h2 : (PowerSeries.coeff k E).natDegree ≤ M := Finset.single_le_sum (f := fun k => (PowerSeries.coeff k E).natDegree) (fun _ _ => zero_le) hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero, mul_zero]

namespace ErrB

open RestrAux

theorem Vpo (F : Mu Fld) : mc V (mc po F) = mc po (mc V F) ∧ mc Vb (mc po F) = mc po (mc Vb F) := by
  constructor <;> ext k : 1 <;> refine fld_ext fun a b => ?_
  · rw [coeff_mc, cf_V, cf_po, cf_po, coeff_mc, cf_V]; split <;> simp
  · rw [coeff_mc, cf_Vb, cf_po, cf_po, coeff_mc, cf_Vb]; split <;> simp

section

variable (p : Par fx) (u : Pth p.toRd) {δ : ℝ≥0} (a : ℕ)

def c1 (fx : Fx) : ℝ≥0 := Real.toNNReal (9 / (2 * fx.θ))
/-- The part with `b ≥ a` against the whole field. -/
theorem po_le (ha : a ≤ 3) (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 2) (s : Sn CI) (G : Mu Fld) : gN (wo p a) s (p.ph u 3 le_rfl (mc po G)) ≤ gN (wo p a) s (p.ph u 3 le_rfl G) + c1 fx * ‖p.co G‖ₑ := by
  have h : p.ph u 3 le_rfl (mc po G) = p.ph u 3 le_rfl G - p.ph u 3 le_rfl (G - mc po G) := by rw [map_sub]; ring
  rw [h]
  refine (gN_sub (p.w_nonneg a) _ _).trans (add_le_add le_rfl ((gN_mono (p.w_nonneg a) (fun _ => le_rfl) (fun f => s.le f) _).trans
    ((rneg p u a ha hs hd nrm nrm_one (fun a b => norm_mul_le a b) G).trans ?_)))
  exact mul_le_mul' (mul_le_of_le_one_right zero_le (Ro_inv_le p)) le_rfl
theorem wo_le3 (ha : a ≤ 3) (f : p.PA 3 le_rfl) : gN (wo p a) nrm f ≤ gN (wo p 3) nrm f :=
  gN_mono (p.w_nonneg a) (fun j => mul_le_mul_of_nonneg_left (Par.pw_mono ha j) (p.om_pos j).le) (fun _ => le_rfl) f
theorem ofReal_two : ENNReal.ofReal (2 * (δ:ℝ)) = 2 * δ := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal]; simp
theorem og2 (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 12) : gN (wo p 3) nrm (p.og u 3 le_rfl) ≤ 2 * δ := by
  have h3 : p.pN u ≤ 1 := hs.path.trans (by
    rw [← ENNReal.coe_one]; exact ENNReal.coe_le_coe.2 (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; linarith))
  calc _ ≤ p.pN u * (1 + p.pN u) := og_le p u
    _ ≤ δ * (1 + 1) := mul_le_mul' hs.path (add_le_add le_rfl h3)
    _ = _ := by ring
theorem err2_le (ha : a ≤ 3) (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 12) (s : Sn CI)
    (h3 : ∀ a b, s.s (a * b) ≤ nrm.s a * s.s b) (F : Mu Fld) : gN (wo p a) s (p.err2 u 3 le_rfl (mc po F)) ≤
      2 * δ * (gN (wo p a) s (p.ph u 3 le_rfl (mc V F)) + c1 fx * p.K F) + 8 * δ * (gN (wo p a) s (p.ph u 3 le_rfl (mc Vb F)) + c1 fx * p.K F) := by
  have h := gnrm p 3 (by norm_num)
  have ha' := gnrm p a (by omega)
  have g1 := og2 p u hs hd
  have g2 : gN (wo p 3) nrm (p.fn 3 le_rfl Par.xf * p.lt u 3 le_rfl) ≤ 2 * δ :=
    (fnlt_le p u _ nrm_x.1).trans ((sm2 p u hs).trans_eq ofReal_two)
  have g3 : gN (wo p 3) nrm (p.fn 3 le_rfl (1 - Par.xf) * p.dlt u 3 le_rfl) ≤ δ :=
    (gN_mul h.w0 h.wm h.sm _ _).trans ((mul_le_mul' ((fn_le p _).trans (ENNReal.ofReal_le_one.2 norm1x)) ((dlt_le p u).trans hs.path)).trans_eq (one_mul _))
  have g4 : gN (wo p 3) nrm ((p.fn 3 le_rfl Par.xf * p.lt u 3 le_rfl + p.fn 3 le_rfl (1 - Par.xf) * p.dlt u 3 le_rfl) * p.di u 3 le_rfl
      + p.og u 3 le_rfl) ≤ 8 * δ := by
    calc _ ≤ (2 * δ + δ) * 2 + 2 * (δ:ℝ≥0∞) := (gN_add h.w0 _ _).trans (add_le_add ((gN_mul h.w0 h.wm h.sm _ _).trans
          (mul_le_mul' ((gN_add h.w0 _ _).trans (add_le_add g2 g3)) (di_le p u hs hd).2)) g1)
      _ = _ := by ring
  have g5 : gN (wo p a) s (p.ph u 3 le_rfl (mc V (mc po F))) ≤ gN (wo p a) s (p.ph u 3 le_rfl (mc V F)) + c1 fx * p.K F := by
    rw [(Vpo F).1]
    exact (po_le p u a ha hs (by linarith) s _).trans (add_le_add le_rfl (mul_le_mul' le_rfl (p.co_le_K F).2.1))
  have g6 : gN (wo p a) s (p.ph u 3 le_rfl (mc Vb (mc po F))) ≤ gN (wo p a) s (p.ph u 3 le_rfl (mc Vb F)) + c1 fx * p.K F := by
    rw [(Vpo F).2]
    exact (po_le p u a ha hs (by linarith) s _).trans (add_le_add le_rfl (mul_le_mul' le_rfl (p.co_le_K F).2.2))
  unfold Par.err2
  exact (gN_sub ha'.w0 _ _).trans (add_le_add
    ((gN_mul ha'.w0 ha'.wm h3 _ _).trans (mul_le_mul' ((wo_le3 p a ha _).trans g1) g5))
    ((gN_mul ha'.w0 ha'.wm h3 _ _).trans (mul_le_mul' ((wo_le3 p a ha _).trans g4) g6)))
theorem err1_le (ha : a ≤ 3) (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 12) (n : ℕ) (hn : n ≤ 5) (F : Mu Fld) :
    gN (wo p a) intS (p.err1 u 3 le_rfl n F) ≤ δ * (gN (wo p a) intS (p.ph u 3 le_rfl (mc (La n) F)) + c1 fx * ‖p.co (mc (La n) F)‖ₑ) +
      8 * δ * (gN (wo p a) intS (p.ph u 3 le_rfl (mc V F)) + c1 fx * p.K F) + 4 * gN (wo p a) intS (p.ph u 3 le_rfl (mc PP F)) := by
  have h := gnrm p 3 (by norm_num)
  have ha' := gnrm p a (by omega)
  have h3 : ∀ a b : CI, intS.s (a * b) ≤ nrm.s a * intS.s b := fun a b => (intA_laws.2.2.2 a b).1
  have hL : gN (wo p 3) nrm (p.lt u 3 le_rfl) ≤ 2 * δ := (lt_le p u).trans ((sm2 p u hs).trans_eq ofReal_two)
  have g2 : gN (wo p 3) nrm (p.fn 3 le_rfl (1 - (2:ℝ) • Par.xf) * p.lt u 3 le_rfl) ≤ 2 * δ :=
    (fnlt_le p u _ norm2x).trans ((sm2 p u hs).trans_eq ofReal_two)
  have g3 : gN (wo p 3) nrm (p.lt u 3 le_rfl * p.di u 3 le_rfl) ≤ 2 * δ * 2 :=
    (gN_mul h.w0 h.wm h.sm _ _).trans (mul_le_mul' hL (di_le p u hs hd).2)
  have po2 := po_le p u a ha hs (by linarith) intS
  have g5 : gN (wo p a) intS (p.ph u 3 le_rfl (mc V (mc po F))) ≤ gN (wo p a) intS (p.ph u 3 le_rfl (mc V F)) + c1 fx * p.K F := by
    rw [(Vpo F).1]; exact (po2 _).trans (add_le_add le_rfl (mul_le_mul' le_rfl (p.co_le_K F).2.1))
  have hν : ENNReal.ofReal |((n:ℝ) - 2) / 2| ≤ 2 := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : (n:ℝ) ≤ 5 := by exact_mod_cast hn
    have h6 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_le]; constructor <;> linarith
  have h4 : ENNReal.ofReal |(1 / 4 : ℝ)| * 2 ≤ 1 := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_one.2 (by rw [abs_of_pos (by norm_num)]; norm_num)
  unfold Par.err1
  refine (gN_sub ha'.w0 _ _).trans (add_le_add ((gN_add ha'.w0 _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [gN_smul]
    set X := gN (wo p a) intS (p.ph u 3 le_rfl (mc (La n) F)) + c1 fx * ‖p.co (mc (La n) F)‖ₑ
    calc _ ≤ ENNReal.ofReal |(1 / 4 : ℝ)| * (2 * δ * X) := mul_le_mul' le_rfl ((gN_mul ha'.w0 ha'.wm h3 _ _).trans
          (mul_le_mul' ((wo_le3 p a ha _).trans g2) (po2 _)))
      _ = ENNReal.ofReal |(1 / 4 : ℝ)| * 2 * (δ * X) := by ring
      _ ≤ _ := (mul_le_mul' h4 le_rfl).trans_eq (one_mul _)
  · rw [gN_smul]
    set X := gN (wo p a) intS (p.ph u 3 le_rfl (mc V F)) + c1 fx * p.K F
    calc _ ≤ 2 * (2 * δ * 2 * X) := mul_le_mul' hν ((gN_mul ha'.w0 ha'.wm h3 _ _).trans (mul_le_mul' ((wo_le3 p a ha _).trans g3) g5))
      _ = 8 * δ * X := by ring
  · rw [gN_smul]
    set X := gN (wo p a) intS (p.ph u 3 le_rfl (mc PP F))
    calc _ ≤ 2 * (2 * X) := mul_le_mul' hν ((gN_mul ha'.w0 ha'.wm h3 _ _).trans (mul_le_mul' ((wo_le3 p a ha _).trans (rd_le p u hs hd)) le_rfl))
      _ = 4 * X := by ring

end

end ErrB

/-- The errors. `Sm δ'` is used again with the actual size `δ'`. -/
theorem err_bounds (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (δ' : ℝ≥0), δ' ≤ δ → p.Sm δ' u → ∀ a ≤ 3, ∀ F,
    SymN p.N F → ∀ n : ℕ, n ≤ 5 →
    p.iN a (p.raw (p.err1 u 3 le_rfl n F)) ≤ C * δ' * (p.iN a (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ +
      p.iN a (p.h u (mc V F)) + p.iN a (p.h u (mc Vb F)) + p.K F) ∧
    p.iN a (p.raw (p.err2 u 3 le_rfl (mc po F))) ≤ C * δ' * (p.iN a (p.h u (mc V F)) + p.iN a (p.h u (mc Vb F)) + p.K F) ∧
    p.sN a (p.raw (p.err2 u 3 le_rfl (mc po F))) ≤ C * δ' * (p.sN a (p.h u (mc V F)) + p.sN a (p.h u (mc Vb F)) + p.K F) := by
  obtain ⟨C4, δ4, hδ4, h4⟩ := PP_path fx
  refine ⟨10 + 10 * ErrB.c1 fx + 4 * C4, min δ4 (1 / 12), lt_min hδ4 (by norm_num), fun p u δ' hd hs a ha F hF n hn => ?_⟩
  have hd1 : (δ':ℝ) ≤ 1 / 12 := by
    have h : δ' ≤ 1 / 12 := hd.trans (min_le_right _ _)
    exact_mod_cast h
  have hρ : ENNReal.ofReal p.Ro⁻¹ ≤ δ' := by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hs.R
  have hP : p.iN a (p.h u (mc PP F)) ≤ C4 * δ' * (p.iN a (p.h u (mc V F)) + p.iN a (p.h u (mc Vb F)) + p.K F) :=
    (h4 p u (hs.mono (hd.trans (min_le_left _ _))) a ha F hF).trans (mul_le_mul' (mul_le_mul' le_rfl hρ) le_rfl)
  have key : ∀ x y z : ℝ≥0∞, z = x + y → x ≤ z := fun x y z h => h ▸ le_self_add
  have hi3 : ∀ a b : CI, RestrAux.intS.s (a * b) ≤ RestrAux.nrm.s a * RestrAux.intS.s b := fun a b => (intA_laws.2.2.2 a b).1
  refine ⟨(ErrB.err1_le p u a ha hs hd1 n hn F).trans ?_, (ErrB.err2_le p u a ha hs hd1 RestrAux.intS hi3 F).trans ?_,
    (ErrB.err2_le p u a ha hs hd1 RestrAux.nrm (fun a b => norm_mul_le a b) F).trans ?_⟩
  · refine (add_le_add le_rfl (mul_le_mul_right hP 4)).trans ?_
    push_cast
    generalize (C4 : ℝ≥0∞) = C4', ((ErrB.c1 fx : ℝ≥0) : ℝ≥0∞) = c1, (δ' : ℝ≥0∞) = d, p.K F = K, ‖p.co (mc (La n) F)‖ₑ = S'
    show d * (p.iN a (p.h u (mc (La n) F)) + c1 * S') + 8 * d * (p.iN a (p.h u (mc V F)) + c1 * K) + _ ≤ _
    generalize p.iN a (p.h u (mc (La n) F)) = S, p.iN a (p.h u (mc V F)) = Vh, p.iN a (p.h u (mc Vb F)) = Vbh
    refine key _ (d * ((9 + 10 * c1 + 4 * C4') * S + (10 + 9 * c1 + 4 * C4') * S' + (2 + 10 * c1) * Vh + (10 + 10 * c1) * Vbh + (10 + 2 * c1) * K)) _ ?_
    ring
  · push_cast
    generalize (C4 : ℝ≥0∞) = C4', ((ErrB.c1 fx : ℝ≥0) : ℝ≥0∞) = c1, (δ' : ℝ≥0∞) = d, p.K F = K
    show 2 * d * (p.iN a (p.h u (mc V F)) + c1 * K) + 8 * d * (p.iN a (p.h u (mc Vb F)) + c1 * K) ≤ _
    generalize p.iN a (p.h u (mc V F)) = Vh, p.iN a (p.h u (mc Vb F)) = Vbh
    refine key _ (d * ((8 + 10 * c1 + 4 * C4') * Vh + (2 + 10 * c1 + 4 * C4') * Vbh + (10 + 4 * C4') * K)) _ ?_
    ring
  · push_cast
    generalize (C4 : ℝ≥0∞) = C4', ((ErrB.c1 fx : ℝ≥0) : ℝ≥0∞) = c1, (δ' : ℝ≥0∞) = d, p.K F = K
    show 2 * d * (p.sN a (p.h u (mc V F)) + c1 * K) + 8 * d * (p.sN a (p.h u (mc Vb F)) + c1 * K) ≤ _
    generalize p.sN a (p.h u (mc V F)) = Vh, p.sN a (p.h u (mc Vb F)) = Vbh
    refine key _ (d * ((8 + 10 * c1 + 4 * C4') * Vh + (2 + 10 * c1 + 4 * C4') * Vbh + (10 + 4 * C4') * K)) _ ?_
    ring

end

end ExA

end KerrPerfectFluid
