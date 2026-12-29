import KerrSource.Core.Laws.OnPath
import KerrSource.Core.Equation.OneEquation
import KerrSource.Analysis.Transport

/-! # The coupled block: `χ`, `α` and the two laws together -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

/-- The sources of the two equations: `(Lap₅ + λ²) f = β(s) - λ χ₀ (2E + xE')(s) + G₁`, `Lap₅ a = 12 λ f + 12 χ₀ E(s) + G₂`. -/
def St.G1 (fx : Fx) (w : St) (f : Mu Fld) : Mu Fld := mc (La 5) f + cF (fx.lam ^ 2) * f - cpl w.be w.s
  + cF fx.lam * K0 fx.b.ch * cpl (mc (scl fun n => n + 2) w.E) w.s
def St.G2 (fx : Fx) (w : St) (f a : Mu Fld) : Mu Fld := mc (La 5) a - cF (12 * fx.lam) * f - cF 12 * K0 fx.b.ch * cpl w.E w.s

namespace Par

variable (p : Par fx) (u : Pth p.toRd)

/-- Norm of the values at `x = 1`. -/
def eN (a : ℕ) (c : Cf) : ℝ≥0∞ := ∑' (q : Ix) (j : ℤ), ENNReal.ofReal (om p.Ro p.ri j * pw a j * |c q j ⟨1, by norm_num⟩|)
/-- `G(x)`, the profile. It is continuous. -/
theorem G_cont (fx : Fx) : Continuous fun x : I01 => Analytic.G fx.t x :=
  (Analytic.profile_facts' fx.ht).1.continuous.comp continuous_subtype_val
def Gf (fx : Fx) : CI := ⟨fun x : I01 => Analytic.G fx.t x, G_cont fx⟩
/-- The sources along the path, after the leading parts of the laws have been subtracted. -/
def g1 (w : St) (f : Mu Fld) : Cf := fun q j => p.h u (mc po (mc (La 5) f)) q j + (fx.lam ^ 2) • p.h u (mc po f) q j
  - p.mainL w.be q j + (fx.lam * fx.A) • (Gf fx * p.mainL (mc (scl fun n => n + 2) w.E) q j) + (4:ℝ) • p.raw (p.err1 u 3 le_rfl 5 f) q j
def g2 (w : St) (f a : Mu Fld) : Cf := fun q j => p.h u (mc po (mc (La 5) a)) q j - (12 * fx.lam) • p.h u (mc po f) q j
  - (12 * fx.A) • (Gf fx * p.mainL w.E q j) + (4:ℝ) • p.raw (p.err1 u 3 le_rfl 5 a) q j

end Par

/-! ## Tools -/

namespace Block

/-- `f ≤ C g` with one constant for the whole family. -/
def Dom {ι : Type*} (f g : ι → ℝ≥0∞) : Prop := ∃ C : ℝ≥0, ∀ i, f i ≤ C * g i

section dom

variable {ι : Type*} {f g h k : ι → ℝ≥0∞}

theorem Dom.of_le (H : ∀ i, f i ≤ g i) : Dom f g := ⟨1, fun i => by simpa using H i⟩
theorem Dom.trans (H : Dom f g) (K : Dom g h) : Dom f h := by
  obtain ⟨C, hC⟩ := H; obtain ⟨D, hD⟩ := K
  exact ⟨C * D, fun i => (hC i).trans ((mul_le_mul_right (hD i) _).trans_eq (by push_cast; ring))⟩
theorem Dom.add (H : Dom f h) (K : Dom g h) : Dom (fun i => f i + g i) h := by
  obtain ⟨C, hC⟩ := H; obtain ⟨D, hD⟩ := K
  exact ⟨C + D, fun i => (add_le_add (hC i) (hD i)).trans_eq (by push_cast; ring)⟩
theorem Dom.le (H : ∀ i, k i ≤ f i) (K : Dom f g) : Dom k g := (Dom.of_le H).trans K
theorem Dom.le2 (H : ∀ i, k i ≤ f i + g i) (K : Dom f h) (K' : Dom g h) : Dom k h := (Dom.of_le H).trans (K.add K')
theorem Dom.cmul (c : ℝ≥0) (H : Dom f g) : Dom (fun i => c * f i) g := by
  obtain ⟨C, hC⟩ := H
  exact ⟨c * C, fun i => (mul_le_mul_right (hC i) _).trans_eq (by push_cast; ring)⟩
theorem Dom.mulc (H : Dom f g) (t : ι → ℝ≥0∞) : Dom (fun i => t i * f i) (fun i => t i * g i) := by
  obtain ⟨C, hC⟩ := H
  exact ⟨C, fun i => (mul_le_mul_right (hC i) _).trans_eq (by ring)⟩
theorem Dom.comp {κ : Type*} (H : Dom f g) (φ : κ → ι) : Dom (fun i => f (φ i)) (fun i => g (φ i)) := by
  obtain ⟨C, hC⟩ := H; exact ⟨C, fun i => hC _⟩

end dom

section fr

theorem fr_cont (c : CI) : Continuous (Par.fr c) := c.continuous.comp continuous_projIcc
theorem fr_le (c : CI) (x : ℝ) : |Par.fr c x| ≤ ‖c‖ := c.norm_coe_le_norm _
theorem fr_one (c : CI) : Par.fr c 1 = c ⟨1, by norm_num⟩ := by unfold Par.fr; rw [projIcc_right]
theorem fr_val (c : CI) (x : I01) : Par.fr c x = c x := by unfold Par.fr; rw [projIcc_val]
theorem norm_le_fr {c : CI} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x ∈ Icc (0:ℝ) 1, |Par.fr c x| ≤ M) : ‖c‖ ≤ M :=
  (ContinuousMap.norm_le _ hM).2 fun x => by have := h x x.2; rwa [fr_val] at this

end fr

theorem pw_three (j : ℤ) : pw 3 j = pw 1 j * (1 + |(j:ℝ)|) := by
  have h : Real.sqrt (1 + |(j:ℝ)|) ^ 2 = 1 + |(j:ℝ)| := Real.sq_sqrt (by positivity)
  unfold pw
  linear_combination Real.sqrt (1 + |(j:ℝ)|) * h

/-- One mode of the pair `(f, V_f)`. -/
theorem pair_real (Λ x0 : ℝ) (hΛ : 0 ≤ Λ) (h0 : 0 < x0) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f v e S : ℝ → ℝ) (Be : ℝ),
    Continuous f → Continuous v → Continuous e → Continuous S →
    (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((v x + e x + 2 * n * f x) / x) x) →
    (∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt v ((S x - Λ * f x - 6 / x * v x) / 4) x) → (∀ x ∈ Icc (0:ℝ) 1, |e x| ≤ Be) →
    (∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ C * (|v 1| + (∫ s in (0:ℝ)..1, |S s|) + Be + |f 1|)) ∧
    ∀ x ∈ Icc (0:ℝ) 1, x0 ≤ x → (1 + 2 * n) * |f x| ≤ C * (|v 1| + (∫ s in (0:ℝ)..1, |S s|) + Be + (1 + 2 * n) * |f 1|) := by
  obtain ⟨C, hC, H⟩ := ExB.pair_sup Λ hΛ
  refine ⟨C * (1 + Λ) + (1 + 1 / x0) * (C * (1 + Λ) + 1) + (1 + 1 / x0), by positivity, ?_⟩
  intro n f v e S Be hf hv he hS h1 h2 hB
  have hBe : 0 ≤ Be := (abs_nonneg _).trans (hB 1 (by simp))
  have hI : 0 ≤ ∫ s in (0:ℝ)..1, |S s| := intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have key := H n (fun x => f x - x ^ (2 * n) * f 1) v e (fun x => S x - Λ * (x ^ (2 * n) * f 1)) Be (by fun_prop) hv.continuousOn
    he.continuousOn (by fun_prop) (by simp) (fun x hx => by
      have hx0 : x ≠ 0 := hx.1.ne'
      have h3 := (h1 x hx).sub ((hasDerivAt_pow (2 * n) x).mul_const (f 1))
      convert h3 using 1
      rcases n with _ | n
      · simp
      · have : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
        rw [this]; push_cast; field_simp; ring) (fun x hx => by
      convert h2 x hx using 1; ring) hB
  have hI2 : ∫ s in (0:ℝ)..1, |S s - Λ * (s ^ (2 * n) * f 1)| ≤ (∫ s in (0:ℝ)..1, |S s|) + Λ * |f 1| := by
    calc _ ≤ ∫ s in (0:ℝ)..1, (|S s| + Λ * |f 1|) := by
          refine intervalIntegral.integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
            (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hΛ, abs_of_nonneg (pow_nonneg hs.1 _)]
          have := mul_le_of_le_one_left (abs_nonneg (f 1)) (pow_le_one₀ (n := 2 * n) hs.1 hs.2)
          gcongr
      _ = _ := by rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by simp)]; simp
  have hv1 : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ C * (1 + Λ) * (|v 1| + (∫ s in (0:ℝ)..1, |S s|) + Be + |f 1|) := fun x hx => by
    refine (key x hx).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    nlinarith [mul_nonneg hΛ (abs_nonneg (v 1)), mul_nonneg hΛ hI, mul_nonneg hΛ hBe, mul_nonneg hΛ (abs_nonneg (f 1)), abs_nonneg (f 1)]
  have hR : 0 ≤ |v 1| + (∫ s in (0:ℝ)..1, |S s|) + Be + |f 1| := by positivity
  have hx1 : 0 < 1 / x0 := by positivity
  refine ⟨fun x hx => (hv1 x hx).trans (mul_le_mul_of_nonneg_right ?_ hR), fun x hx hx0 => ?_⟩
  · have : 0 ≤ (1 + 1 / x0) * (C * (1 + Λ) + 1) + (1 + 1 / x0) := by positivity
    linarith
  set R := |v 1| + (∫ s in (0:ℝ)..1, |S s|) + Be + |f 1| with hRd
  set B := C * (1 + Λ) * R + R with hBd
  have hB0 : 0 ≤ B := by positivity
  have hve : ∀ x ∈ Icc (0:ℝ) 1, |v x + e x| ≤ B := fun x hx =>
    (abs_add_le _ _).trans (add_le_add (hv1 x hx) ((hB x hx).trans (by rw [hRd]; linarith [abs_nonneg (v 1), abs_nonneg (f 1)])))
  have ht := ExB.transport_sup (j := n) (f := f) (v := fun x => v x + e x) hf.continuousOn (by fun_prop) h1 hve x ⟨h0.trans_le hx0, hx.2⟩
  have hlog : Real.log (1 / x) ≤ 1 / x0 := by
    have hxp := h0.trans_le hx0
    calc Real.log (1 / x) ≤ 1 / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ 1 / x := by linarith
      _ ≤ 1 / x0 := one_div_le_one_div_of_le h0 hx0
  have h5 : Real.log (1 / x) * B ≤ 1 / x0 * B := mul_le_mul_of_nonneg_right hlog hB0
  have h6 : (1 + 2 * (n:ℝ)) * |f x| ≤ (1 + 2 * n) * |f 1| + (1 + 1 / x0) * B := by linarith [ht.1, ht.2]
  have hn : |f 1| ≤ (1 + 2 * (n:ℝ)) * |f 1| := by nlinarith [abs_nonneg (f 1), Nat.cast_nonneg (α := ℝ) n]
  set R' := |v 1| + (∫ s in (0:ℝ)..1, |S s|) + Be + (1 + 2 * (n:ℝ)) * |f 1| with hR'
  have hRR : R ≤ R' := by rw [hRd, hR']; linarith
  have hfR : (1 + 2 * (n:ℝ)) * |f 1| ≤ R' := by rw [hR']; linarith [abs_nonneg (v 1)]
  have hBR : B ≤ (C * (1 + Λ) + 1) * R' := by rw [hBd]; nlinarith [mul_le_mul_of_nonneg_left hRR (by positivity : 0 ≤ C * (1 + Λ) + 1)]
  have h7 := mul_le_mul_of_nonneg_left hBR (by positivity : 0 ≤ 1 + 1 / x0)
  have hR0 : 0 ≤ R' := hR.trans hRR
  nlinarith [mul_nonneg (by positivity : 0 ≤ C * (1 + Λ)) hR0, mul_nonneg hx1.le hR0]

section dom2

variable {ι : Type*} {f g h k : ι → ℝ≥0∞}

theorem Dom.refl : Dom f f := Dom.of_le fun _ => le_rfl
theorem Dom.inl (H : Dom f g) : Dom f (fun i => g i + h i) := H.trans (Dom.of_le fun _ => le_self_add)
theorem Dom.inr (H : Dom f h) : Dom f (fun i => g i + h i) := H.trans (Dom.of_le fun _ => le_add_self)

end dom2

section

variable (p : Par fx) (u : Pth p.toRd)

theorem eN_eq (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) : p.eN a (p.h u F) = ‖p.bd u a ha F‖ₑ := (p.at_norm u a ha F ⟨1, by norm_num⟩).symm
theorem inv_Ro_le {p : Par fx} {u : Pth p.toRd} {δ : ℝ≥0} (h : p.Sm δ u) : ENNReal.ofReal p.Ro⁻¹ ≤ δ := by
  rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal h.R
theorem Ro_ge {p : Par fx} {u : Pth p.toRd} {δ C : ℝ≥0} (h : p.Sm δ u) (hd : δ * C ≤ 1) : C ≤ p.Ro := by
  have h1 := h.R; have h2 := p.Ro_pos
  rw [inv_le_iff_one_le_mul₀ h2] at h1
  have h3 : (δ:ℝ) * C ≤ 1 := by exact_mod_cast hd
  by_contra h4
  push Not at h4
  have h5 : 0 < (δ:ℝ) := by
    by_contra h6
    have : (δ:ℝ) = 0 := le_antisymm (not_lt.1 h6) δ.2
    rw [this] at h1; linarith
  nlinarith [mul_lt_mul_of_pos_left h4 h5]

end

theorem eN_le_sN (p : Par fx) (a : ℕ) (c : Par.Cf) : p.eN a c ≤ p.sN a c :=
  ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ((c q j).norm_coe_le_norm _) (p.w_nonneg a j))
theorem eN_sub (p : Par fx) (a : ℕ) (c d : Par.Cf) : p.eN a (c - d) ≤ p.eN a c + p.eN a d := by
  unfold Par.eN
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun q => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (p.w_nonneg a j) (abs_nonneg _)) (mul_nonneg (p.w_nonneg a j) (abs_nonneg _)), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_sub _ _) (p.w_nonneg a j))

/-- The part with `b ≥ a` against the whole field. -/
theorem po_bounds (fx : Fx) : Unif fx fun C p u => ∀ a ≤ 3, ∀ F,
    p.eN a (p.h u (mc po F)) ≤ p.eN a (p.h u F) + C * ENNReal.ofReal p.Ro⁻¹ * ‖p.co F‖ₑ ∧
    p.iN a (p.h u (mc po F)) ≤ p.iN a (p.h u F) + C * ENNReal.ofReal p.Ro⁻¹ * ‖p.co F‖ₑ ∧
    p.sN a (p.h u (mc po F)) ≤ p.sN a (p.h u F) + C * ENNReal.ofReal p.Ro⁻¹ * ‖p.co F‖ₑ ∧
    p.sN a (p.h u F) ≤ p.sN a (p.h u (mc po F)) + C * ENNReal.ofReal p.Ro⁻¹ * ‖p.co F‖ₑ ∧
    p.iN a (p.h u F - p.h u (mc po F)) ≤ C * ENNReal.ofReal p.Ro⁻¹ * ‖p.co F‖ₑ := by
  obtain ⟨C, δ, hδ, H⟩ := restr_neg fx
  refine ⟨C, δ, hδ, fun p u sm a ha F => ?_⟩
  have h := (p.sN_mono ha _).trans (H p u sm F)
  rw [p.h_sub] at h
  have e : p.h u (mc po F) = p.h u F - (p.h u F - p.h u (mc po F)) := (sub_sub_cancel _ _).symm
  have e' : p.h u F = p.h u (mc po F) + (p.h u F - p.h u (mc po F)) := (add_sub_cancel _ _).symm
  refine ⟨?_, ?_, ?_, ?_, (p.iN_le_sN _ _).trans h⟩
  · conv_lhs => rw [e]
    exact (eN_sub p a _ _).trans (add_le_add le_rfl ((eN_le_sN p a _).trans h))
  · conv_lhs => rw [e]
    exact (p.iN_sub a _ _).trans (add_le_add le_rfl ((p.iN_le_sN _ _).trans h))
  · conv_lhs => rw [e]
    exact (p.sN_sub a _ _).trans (add_le_add le_rfl h)
  · conv_lhs => rw [e']
    exact (p.sN_add a _ _).trans (add_le_add le_rfl h)

/-! ### Coefficients as continuous functionals -/

section coeff

variable {W : Wgt ℤ CI}

theorem co_le (f : LA W) (j : ℤ) : W.c j * ‖f.co j‖ ≤ ‖f‖ :=
  (W.lo j _).trans (f.sm.le_tsum j fun _ _ => W.nonneg _ _)
theorem Tr_co_le {N : ℕ} {E : Type} [NormedCommRing E] (f : Tr N E) (q : Ix) : ‖f.co q‖ ≤ ‖f‖ := by
  by_cases h : live N q
  · refine Finset.single_le_sum (f := fun q => ‖f.co q‖) (fun _ _ => norm_nonneg _) ?_
    obtain ⟨h1, h2⟩ := h
    simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, h2⟩, h1, h2⟩
  · rw [f.van q h, norm_zero]; exact norm_nonneg f
/-- The coefficient of `κ^. μ^k ς^j`. -/
def cfL (N : ℕ) (W : Wgt ℤ CI) (q : Ix) (j : ℤ) : Tr N (LA W) →L[ℝ] CI :=
  LinearMap.mkContinuous { toFun := fun f => (f.co q).co j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } (W.c j)⁻¹ fun f => by
    have h := (co_le (f.co q) j).trans (Tr_co_le f q)
    show ‖(f.co q).co j‖ ≤ _
    rw [inv_mul_eq_div, le_div_iff₀ (W.c_pos j), mul_comm]; exact h
theorem cfL_apply (N : ℕ) (W : Wgt ℤ CI) (q : Ix) (j : ℤ) (f : Tr N (LA W)) : cfL N W q j f = (f.co q).co j := rfl
theorem LA_co_sum {ι : Type*} (s : Finset ι) (f : ι → LA W) (j : ℤ) : (∑ i ∈ s, f i).co j = ∑ i ∈ s, (f i).co j := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, LA.co_add, ih]

/-! ### Parity -/

/-- Only modes `j ≡ e mod 2`. -/
def QQ (e : ℕ) (g : LA W) : Prop := ∀ j : ℤ, Odd (j + e) → g.co j = 0
def PP2 {N : ℕ} (e : ℕ) (f : Tr N (LA W)) : Prop := ∀ q, QQ e (f.co q)
theorem QQ.mul {e e' : ℕ} {f g : LA W} (hf : QQ e f) (hg : QQ e' g) : QQ (e + e') (f * g) := fun j hj => by
  rw [LA.co_mul]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  rcases Int.even_or_odd (i + e) with h | h
  · rw [hg (j - i) (by
      have : j - i + (e':ℤ) = (j + ((e + e' : ℕ):ℤ)) - (i + e) := by push_cast; ring
      rw [this]; exact hj.sub_even h), mul_zero]
  · rw [hf i h, zero_mul]
theorem PP2.mul {N e e' : ℕ} {f g : Tr N (LA W)} (hf : PP2 e f) (hg : PP2 e' g) : PP2 (e + e') (f * g) := fun q j hj => by
  by_cases h : live N q
  · rw [Tr.co_mul _ _ _ h, LA_co_sum]
    exact Finset.sum_eq_zero fun x _ => (hf x.1).mul (hg x.2) j hj
  · rw [(f * g).van q h]; rfl
theorem PP2.add {N e : ℕ} {f g : Tr N (LA W)} (hf : PP2 e f) (hg : PP2 e g) : PP2 e (f + g) := fun q j hj => by
  rw [Tr.co_add, LA.co_add, hf q j hj, hg q j hj, add_zero]
theorem PP2.sub {N e : ℕ} {f g : Tr N (LA W)} (hf : PP2 e f) (hg : PP2 e g) : PP2 e (f - g) := fun q j hj => by
  rw [sub_eq_add_neg, Tr.co_add, LA.co_add, Tr.co_neg, LA.co_neg, hf q j hj, hg q j hj, neg_zero, add_zero]
theorem QQ_sgl {i : ℤ} {e : ℕ} (h : Even (i + e)) (c : CI) : QQ e (LA.sgl i c : LA W) := fun j hj => by
  unfold LA.sgl
  refine if_neg ?_
  rintro rfl; exact (Int.not_even_iff_odd.2 hj) h
theorem PP2_sgl {N e : ℕ} (i : Ix) {c : LA W} (h : QQ e c) : PP2 e (Tr.sgl i c : Tr N (LA W)) := fun q j hj => by
  show (if q = i ∧ live N q then c else 0 : LA W).co j = 0
  split
  · exact h j hj
  · rfl
theorem PP2_one {N : ℕ} : PP2 0 (1 : Tr N (LA W)) := PP2_sgl _ (QQ_sgl (by norm_num) _)
theorem PP2.pow {N e : ℕ} {f : Tr N (LA W)} (hf : PP2 e f) (n : ℕ) : PP2 (n * e) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, zero_mul]; exact PP2_one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem PP2_ser {N : ℕ} {c : ℕ → LA W} (h : ∀ k, QQ 0 (c k)) : PP2 0 (Tr.ser N c) := fun q j hj => by
  show (if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N then c q.2.2 else 0 : LA W).co j = 0
  split
  · exact h _ j hj
  · rfl
theorem QQ_alg (r : ℝ) : QQ 0 (algebraMap ℝ (LA W) r) := fun j hj => by
  rw [Algebra.algebraMap_eq_smul_one, LA.co_smul, show (1 : LA W) = LA.sgl 0 1 from rfl, QQ_sgl (by norm_num) _ j hj, smul_zero]

end coeff

theorem toPA_co (p : Par fx) (a : ℕ) (ha : a ≤ 3) (f : p.LP) (j : ℤ) : (p.toPA a ha f).co j = Algebra.ofId ℝ CI (f.co j) :=
  (LA.map_laws (Algebra.ofId ℝ CI) 3 (p.toPA_le a ha)).choose_spec.1 f j
theorem QQ_toPA (p : Par fx) (a : ℕ) (ha : a ≤ 3) (r : ℝ) (f : p.LP) (h : ∀ j, Odd j → f.co j = 0) : QQ 0 (r • p.toPA a ha f) := fun j hj => by
  rw [LA.co_smul, toPA_co, h j (by simpa using hj), map_zero, smul_zero]
theorem coeff_zN {N : ℕ} {W : Wgt ℤ CI} {z n : Tr N (LA W)} (hz : PP2 1 z) (hn : PP2 1 n) (F : Fld)
    (hF : ∀ a b, Odd (a + b) → cf F.1 a b = 0) : PP2 0 (evF z n F) := fun q j hj => by
  have hs := Summable.of_norm ((evR_laws z n).2.2.2 F F.2)
  show (((∑' x : ℕ × ℕ, cf F.1 x.1 x.2 • (z ^ x.1 * n ^ x.2)) : Tr N (LA W)).co q).co j = 0
  rw [← cfL_apply, (cfL N W q j).map_tsum hs]
  refine (tsum_congr fun x => ?_).trans tsum_zero
  rw [map_smul, cfL_apply]
  rcases Nat.even_or_odd (x.1 + x.2) with h | h
  · rw [((hz.pow x.1).mul (hn.pow x.2)) q j (by
      rw [mul_one, mul_one]
      have h1 : Even ((x.1 + x.2 : ℕ) : ℤ) := by exact_mod_cast h
      have h2 : Odd j := by simpa using hj
      exact h2.add_even h1), smul_zero]
  · rw [hF _ _ h, zero_smul]

/-- Even fields have only even modes along the path. -/
theorem h_odd (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (hF : ∀ k < p.N, ∀ a b, Odd (a + b) → cf (PowerSeries.coeff k F).1 a b = 0)
    (q : Ix) (j : ℤ) (hj : Odd j) : p.h u F q j = 0 := by
  have hm : PP2 1 (Tr.cst p.N (LA.sgl (-1) 1) : p.PA 3 le_rfl) := PP2_sgl _ (QQ_sgl (by decide) _)
  have hp : PP2 1 (Tr.cst p.N (LA.sgl 1 1) : p.PA 3 le_rfl) := PP2_sgl _ (QQ_sgl (by decide) _)
  have hz : PP2 1 (Tr.zP p.N p.ϖ (LA.sgl (-1) 1) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.gi k)) :=
    (hm.mul ((PP2_one.sub (PP2_sgl _ (QQ_alg _))).add ((PP2_sgl _ (QQ_alg _)).pow 2))).mul
      (PP2_one.add (PP2_ser fun k => QQ_toPA p 3 le_rfl _ _ fun j hj => (u.ev k j hj).2.2))
  have hx : QQ 0 (LA.sgl 0 Par.xf : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) := QQ_sgl (by norm_num) _
  have hx1 : QQ 0 (LA.sgl 0 Par.xf * (1 - LA.sgl 0 Par.xf) : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) :=
    hx.mul (g := 1 - LA.sgl 0 Par.xf) fun j hj => by
      rw [sub_eq_add_neg, LA.co_add, LA.co_neg, hx j hj, show (1 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) = LA.sgl 0 1 from rfl,
        QQ_sgl (by norm_num) _ j hj, neg_zero, add_zero]
  have hr : PP2 0 (Tr.rP p.N p.ϖ (LA.sgl 0 Par.xf) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.l k)) :=
    (PP2_sgl _ hx).add ((PP2_sgl _ hx1).mul ((PP2_ser fun k => QQ_toPA p 3 le_rfl _ _ fun j hj => (u.ev k j hj).1).add (PP2_sgl _ (QQ_alg _))))
  have hn : PP2 1 (Tr.nP p.N p.ϖ (LA.sgl 0 Par.xf) (LA.sgl 1 1) (fun k => p.ν ^ k • p.toPA 3 le_rfl (u.l k)) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)) :=
    ((hr.mul hp).mul (PP2_one.add (PP2_sgl _ (QQ_alg _)))).mul
      (PP2_one.add (PP2_ser fun k => QQ_toPA p 3 le_rfl _ _ fun j hj => (u.ev k j hj).2.1))
  show ((p.ph u 3 le_rfl F).co q).co j = 0
  rw [Par.ph, evN_apply, ← cfL_apply, map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [cfL_apply]
  have h1 : PP2 0 (Tr.km p.N p.ν : p.PA 3 le_rfl) := PP2_sgl _ (QQ_alg _)
  exact ((h1.pow k).mul (coeff_zN hz hn _ (hF k (Finset.mem_range.1 hk)))) q j (by simpa using hj)

/-! ### `χ₀` along the path -/

theorem ser_mul {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (c d : ℕ → E) :
    (Tr.ser N c * Tr.ser N d : Tr N E) = Tr.ser N fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, c x.1 * d x.2 := by
  refine Tr.ext' fun q hq => ?_
  rw [Tr.co_mul _ _ _ hq]
  obtain ⟨a, b, m⟩ := q
  show ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (a, b, m), (if x.1.1 = 0 ∧ x.1.2.1 = 0 ∧ x.1.2.2 < N then c x.1.2.2 else 0) *
    (if x.2.1 = 0 ∧ x.2.2.1 = 0 ∧ x.2.2.2 < N then d x.2.2.2 else 0) = if a = 0 ∧ b = 0 ∧ m < N then _ else 0
  have hm : m < N := hq.2
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl, hm⟩]
    symm
    refine Finset.sum_nbij' (fun x => ((0, 0, x.1), (0, 0, x.2))) (fun x => (x.1.2.2, x.2.2.2)) ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢; simp [hx]
    · intro x hx; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢; exact congrArg (fun q : Ix => q.2.2) hx
    · intro x _; rfl
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h1 : x.1.1 + x.2.1 = 0 := congrArg (fun q : Ix => q.1) hx
      have h2 : x.1.2.1 + x.2.2.1 = 0 := congrArg (fun q : Ix => q.2.1) hx
      obtain ⟨⟨x1, x2, x3⟩, y1, y2, y3⟩ := x
      simp only at h1 h2 ⊢
      obtain ⟨rfl, rfl⟩ : x1 = 0 ∧ y1 = 0 := by omega
      obtain ⟨rfl, rfl⟩ : x2 = 0 ∧ y2 = 0 := by omega
      rfl
    · intro x hx
      have hx' : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [if_pos ⟨rfl, rfl, by show x.1 < N; omega⟩, if_pos ⟨rfl, rfl, by show x.2 < N; omega⟩]
  · rw [if_neg fun h' => h ⟨h'.1, h'.2.1⟩]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h1 : x.1.1 + x.2.1 = a := congrArg (fun q : Ix => q.1) hx
    have h2 : x.1.2.1 + x.2.2.1 = b := congrArg (fun q : Ix => q.2.1) hx
    by_cases h3 : x.1.1 = 0 ∧ x.1.2.1 = 0 ∧ x.1.2.2 < N
    · rw [if_neg (c := x.2.1 = 0 ∧ _), mul_zero]
      rintro ⟨h4, h5, _⟩; exact h (by omega)
    · rw [if_neg h3, zero_mul]
theorem k2_cube {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (ϖ : ℝ) : (Tr.k2 N ϖ : Tr N E) ^ 3 = 0 := by
  rw [pow_succ, pow_two, Tr.k2, Tr.sgl_mul, Tr.sgl_mul]
  refine Tr.ext' fun q hq => if_neg ?_
  rintro ⟨rfl, h⟩; exact absurd h.1 (by decide)

variable (p : Par fx) (u : Pth p.toRd)

/-- `ζ̂`, `η̂`. -/
def zh : p.PA 3 le_rfl := Tr.zP p.N p.ϖ (LA.sgl (-1) 1) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.gi k)
def nh : p.PA 3 le_rfl := Tr.nP p.N p.ϖ (LA.sgl 0 Par.xf) (LA.sgl 1 1) (fun k => p.ν ^ k • p.toPA 3 le_rfl (u.l k)) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)
theorem fn_mul (f g : CI) : p.fn 3 le_rfl f * p.fn 3 le_rfl g = p.fn 3 le_rfl (f * g) := by
  unfold Par.fn Tr.cst; rw [Tr.sgl_mul, LA.sgl_mul]; rfl
theorem fn_one : p.fn 3 le_rfl 1 = 1 := rfl
theorem fn_pow (f : CI) (n : ℕ) : p.fn 3 le_rfl f ^ n = p.fn 3 le_rfl (f ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, fn_one]
  | succ n ih => rw [pow_succ, ih, fn_mul, pow_succ]
theorem zn_eq : zh p u * nh p u = p.fn 3 le_rfl Par.xf + p.fn 3 le_rfl (Par.xf * (1 - Par.xf)) * p.lt u 3 le_rfl := by
  have e1 : (Tr.cst p.N (LA.sgl (-1) 1) : p.PA 3 le_rfl) * Tr.cst p.N (LA.sgl 1 1) = 1 := by
    unfold Tr.cst; rw [Tr.sgl_mul, LA.sgl_mul]
    simp only [neg_add_cancel, mul_one]; rfl
  have e2 : (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.gi k)) * (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)) = 1 := by
    have h : (Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.gi k)) + (Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)) +
        (Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)) * (Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.gi k)) = 0 := by
      rw [ser_mul]
      refine Tr.ext' fun q _ => ?_
      rw [Tr.co_add, Tr.co_add]
      show (if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < p.N then _ else 0) + (if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < p.N then _ else 0) +
        (if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < p.N then _ else 0) = 0
      split
      · have h1 := congrArg (fun f => p.ν ^ q.2.2 • p.toPA 3 le_rfl f) (u.inv q.2.2)
        simp only [map_add, map_sum, map_mul, map_zero, smul_zero, smul_add, Finset.smul_sum] at h1
        rw [add_comm (p.ν ^ q.2.2 • p.toPA 3 le_rfl (u.gi q.2.2))]
        rw [← h1]
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [smul_mul_smul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      · simp
    linear_combination h
  have e3 : (1 - Tr.k2 p.N p.ϖ + Tr.k2 p.N p.ϖ ^ 2 : p.PA 3 le_rfl) * (1 + Tr.k2 p.N p.ϖ) = 1 := by
    linear_combination k2_cube (N := p.N) (E := LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) p.ϖ
  have e4 : Tr.rP p.N p.ϖ (LA.sgl 0 Par.xf) (fun k => p.ν ^ k • p.toPA 3 le_rfl (u.l k)) =
      p.fn 3 le_rfl Par.xf + p.fn 3 le_rfl (Par.xf * (1 - Par.xf)) * p.lt u 3 le_rfl := by
    unfold Tr.rP Par.lt Par.fn
    have : (LA.sgl 0 Par.xf * (1 - LA.sgl 0 Par.xf) : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) = LA.sgl 0 (Par.xf * (1 - Par.xf)) := by
      rw [mul_sub, mul_one, LA.sgl_mul]
      refine LA.ext' fun j => ?_
      rw [sub_eq_add_neg, LA.co_add, LA.co_neg]
      unfold LA.sgl
      by_cases hj : j = 0
      · simp only [hj, add_zero, if_true]; ring
      · simp only [hj, add_zero, if_false]; ring
    rw [this]
  rw [← e4]
  unfold zh nh Tr.zP Tr.nP
  linear_combination (Tr.rP p.N p.ϖ (LA.sgl 0 Par.xf) (fun k => p.ν ^ k • p.toPA 3 le_rfl (u.l k))) * (e1 *
    ((1 - Tr.k2 p.N p.ϖ + Tr.k2 p.N p.ϖ ^ 2) * (1 + Tr.k2 p.N p.ϖ)) * ((1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.gi k)) * (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)))
    + e3 * ((1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.gi k)) * (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k))) + e2)

theorem raw_apply (f : p.PA 3 le_rfl) (q : Ix) (j : ℤ) : p.raw f q j = cfL p.N _ q j f := rfl
theorem sN_enorm (a : ℕ) (c : Par.Cf) : p.sN a c = ∑' (q : Ix) (j : ℤ), ENNReal.ofReal (om p.Ro p.ri j * pw a j) * ‖c q j‖ₑ :=
  tsum_congr fun q => tsum_congr fun j => by rw [ENNReal.ofReal_mul (p.w_nonneg a j), ofReal_norm_eq_enorm]
/-- `sN` is countably subadditive. -/
theorem tsum_sN (a : ℕ) (f : ℕ → p.PA 3 le_rfl) (hf : Summable f) : p.sN a (p.raw (∑' i, f i)) ≤ ∑' i, p.sN a (p.raw (f i)) := by
  simp only [sN_enorm]
  refine le_trans ?_ (ENNReal.tsum_comm (f := fun (q : Ix) (i : ℕ) => ∑' j : ℤ, ENNReal.ofReal (om p.Ro p.ri j * pw a j) * ‖p.raw (f i) q j‖ₑ)).le
  refine ENNReal.tsum_le_tsum fun q => ?_
  refine le_trans ?_ (ENNReal.tsum_comm (f := fun (j : ℤ) (i : ℕ) => ENNReal.ofReal (om p.Ro p.ri j * pw a j) * ‖p.raw (f i) q j‖ₑ)).le
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ?_ _
  rw [raw_apply, (cfL p.N _ q j).map_tsum hf]
  exact enorm_tsum_le_tsum_enorm (f := fun i => cfL p.N _ q j (f i))
theorem sN_fn {p : Par fx} (h : ∀ f : CI, p.sN 3 (p.raw (p.fn 3 le_rfl f)) ≤ ENNReal.ofReal ‖f‖) (n : ℕ) :
    p.sN 3 (p.raw (p.fn 3 le_rfl Par.xf ^ n)) ≤ 1 := by
  rw [fn_pow]
  refine (h _).trans ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_)
  rw [ContinuousMap.pow_apply, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [x.2.1, show Par.xf x = x from rfl], x.2.2⟩)
theorem pow_diff (r y : p.PA 3 le_rfl) (B ε : ℝ≥0∞) (hB : 1 ≤ B) (hr : p.sN 3 (p.raw r) ≤ B) (hy : ∀ n, p.sN 3 (p.raw (y ^ n)) ≤ 1)
    (h : p.sN 3 (p.raw (r - y)) ≤ ε) (n : ℕ) : p.sN 3 (p.raw (r ^ n - y ^ n)) ≤ n * B ^ n * ε := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self]; simp [Par.sN, Par.raw]
  | succ n ih =>
    have e : r ^ (n + 1) - y ^ (n + 1) = r * (r ^ n - y ^ n) + (r - y) * y ^ n := by ring
    rw [e, p.raw_add]
    calc _ ≤ _ := p.sN_add 3 _ _
      _ ≤ B * (n * B ^ n * ε) + ε * 1 := add_le_add ((sN_mul p 3 le_rfl _ _).1.trans (mul_le_mul' hr ih))
          ((sN_mul p 3 le_rfl _ _).1.trans (mul_le_mul' h (hy n)))
      _ ≤ B * (n * B ^ n * ε) + ε * B ^ (n + 1) := by gcongr; exact one_le_pow₀ hB
      _ = _ := by push_cast; ring

theorem diag_sum {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (z n : B) (c : ℕ → ℕ → ℝ)
    (hs : Summable fun x : ℕ × ℕ => c x.1 x.2 • (z ^ x.1 * n ^ x.2)) (hc : ∀ a b, a ≠ b → c a b = 0) :
    (Summable fun a : ℕ => c a a • (z * n) ^ a) ∧ ∑' x : ℕ × ℕ, c x.1 x.2 • (z ^ x.1 * n ^ x.2) = ∑' a : ℕ, c a a • (z * n) ^ a := by
  have hi : Function.Injective fun a : ℕ => (a, a) := fun a b h => congrArg Prod.fst h
  have e : (fun a : ℕ => c a a • (z * n) ^ a) = (fun x : ℕ × ℕ => c x.1 x.2 • (z ^ x.1 * n ^ x.2)) ∘ fun a => (a, a) := by
    funext a; simp only [mul_pow, Function.comp]
  rw [e]
  refine ⟨hs.comp_injective hi, (hi.tsum_eq fun x hx => ?_).symm⟩
  by_contra h
  refine hx ?_
  have h2 : c x.1 x.2 = 0 := hc _ _ fun h' => h ⟨x.1, Prod.ext rfl h'⟩
  show c x.1 x.2 • _ = _
  rw [h2, zero_smul]
theorem evR_diag {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (z n : B) (F : Fld)
    (hF : ∀ a b, a ≠ b → cf F.1 a b = 0) :
    (Summable fun a : ℕ => cf F.1 a a • (z * n) ^ a) ∧ evR z n F.1 = ∑' a : ℕ, cf F.1 a a • (z * n) ^ a :=
  diag_sum z n (cf F.1) (Summable.of_norm ((evR_laws z n).2.2.2 F.1 F.2)) hF
/-- A field that depends on `ρ` only, along the path. -/
theorem ph_diag (F : Fld) (hF : ∀ a b, a ≠ b → cf F.1 a b = 0) :
    (Summable fun a : ℕ => cf F.1 a a • (zh p u * nh p u) ^ a) ∧ p.ph u 3 le_rfl (K0 F) = ∑' a : ℕ, cf F.1 a a • (zh p u * nh p u) ^ a := by
  refine ⟨(evR_diag _ _ F hF).1, Eq.trans ?_ (evR_diag (zh p u) (nh p u) F hF).2⟩
  rw [Par.ph, evN_apply, Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, PowerSeries.coeff_zero_C]; rfl
  · intro k _ hk; rw [PowerSeries.coeff_C, if_neg hk, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 p.Npos) h

theorem fn_series (F : Fld) (g : CI) (hg : ∀ x : I01, ∑' a, cf F.1 a a * (x:ℝ) ^ a = g x) :
    (Summable fun a : ℕ => cf F.1 a a • p.fn 3 le_rfl Par.xf ^ a) ∧ ∑' a : ℕ, cf F.1 a a • p.fn 3 le_rfl Par.xf ^ a = p.fn 3 le_rfl g := by
  have hi : Function.Injective fun a : ℕ => (a, a) := fun a b h => congrArg Prod.fst h
  have hs : Summable fun a : ℕ => cf F.1 a a • p.fn 3 le_rfl Par.xf ^ a := by
    have := (Summable.of_norm ((evR_laws (p.fn 3 le_rfl Par.xf) 1).2.2.2 F F.2)).comp_injective hi
    simpa [Function.comp_def] using this
  have hc : Summable fun a : ℕ => cf F.1 a a • Par.xf ^ a := by
    have := (Summable.of_norm ((evR_laws Par.xf 1).2.2.2 F F.2)).comp_injective hi
    simpa [Function.comp_def] using this
  have hgs : ∑' a : ℕ, cf F.1 a a • Par.xf ^ a = g := by
    ext x
    have h1 := (ContinuousMap.evalCLM ℝ x).map_tsum hc
    refine h1.trans ((tsum_congr fun a => ?_).trans (hg x))
    rfl
  refine ⟨hs, Tr.ext' fun q hq => LA.ext' fun j => ?_⟩
  rw [← cfL_apply, (cfL p.N _ q j).map_tsum hs, ← cfL_apply]
  have hco : ∀ f : CI, cfL p.N _ q j (p.fn 3 le_rfl f) = if q = (0, 0, 0) ∧ j = 0 then f else 0 := fun f => by
    show ((if q = (0, 0, 0) ∧ live p.N q then LA.sgl 0 f else 0 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl))).co j = _
    by_cases h1 : q = (0, 0, 0)
    · rw [if_pos ⟨h1, hq⟩]
      unfold LA.sgl
      by_cases h2 : j = 0 <;> simp [h1, h2]
    · rw [if_neg fun h => h1 h.1, if_neg fun h => h1 h.1]; rfl
  rw [hco]
  simp only [fn_pow, map_smul, hco]
  by_cases h : q = (0, 0, 0) ∧ j = 0
  · simp only [h, and_self, if_true]; exact hgs
  · simp only [h, if_false, smul_zero, tsum_zero]

theorem ch0_even (fx : Fx) (x : I01) : ∑' a, cf fx.b.ch.1 a a * (x:ℝ) ^ a = (fx.A • Par.Gf fx) x := fx.b.ch_val x

/-- `χ₀` in the core and along the path. -/
theorem chi0 (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd), p.Sm δ u →
    ‖p.co (K0 fx.b.ch)‖ₑ ≤ C ∧ p.sN 3 (p.h u (K0 fx.b.ch)) ≤ C ∧
    p.sN 3 (p.raw (p.ph u 3 le_rfl (K0 fx.b.ch) - p.fn 3 le_rfl (fx.A • Par.Gf fx))) ≤ C * (p.pN u + ENNReal.ofReal p.ϖ) := by
  obtain ⟨C, δ, hδ, H⟩ := err_coeff fx
  have hsum := fx.b.ch.2.2 6
  set S : ℝ := ∑' q : ℕ × ℕ, |cf fx.b.ch.1 q.1 q.2| * 6 ^ (q.1 + q.2) with hS
  have hSt : ∑' q : ℕ × ℕ, ENNReal.ofReal (|cf fx.b.ch.1 q.1 q.2| * 6 ^ (q.1 + q.2)) = ENNReal.ofReal S :=
    (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum).symm
  have key : ∀ (p : Par fx) (u : Pth p.toRd), p.Sm (min δ (1 / (2 * C + 1))) u →
      p.sN 3 (p.raw (p.ph u 3 le_rfl (K0 fx.b.ch) - p.fn 3 le_rfl (fx.A • Par.Gf fx))) ≤ ↑(S.toNNReal * C) * (p.pN u + ENNReal.ofReal p.ϖ) ∧
      p.pN u + ENNReal.ofReal p.ϖ ≤ 2 := by
    intro p u sm
    obtain ⟨-, h1, -, -, -, -, h7⟩ := H p u (sm.mono (min_le_left _ _))
    have hy := sN_fn h7
    have h2 : p.sN 3 (p.raw (p.fn 3 le_rfl (Par.xf * (1 - Par.xf)) * p.lt u 3 le_rfl)) ≤ C * (p.pN u + ENNReal.ofReal p.ϖ) := by
      refine (sN_mul p 3 le_rfl _ _).1.trans ((mul_le_of_le_one_left' ((h7 _).trans ?_)).trans h1)
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_)
      show ‖(x:ℝ) * (1 - x)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [x.2.1, x.2.2]
    have hϖ : ENNReal.ofReal p.ϖ ≤ ↑(min δ (1 / (2 * C + 1))) := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal sm.ϖ
    have h3 : p.pN u + ENNReal.ofReal p.ϖ ≤ ↑(2 * (1 / (2 * C + 1))) := by
      refine (add_le_add sm.path hϖ).trans ?_
      rw [← two_mul]; push_cast
      exact mul_le_mul_right (by exact_mod_cast min_le_right δ (1 / (2 * C + 1))) _
    have h4 : (C : ℝ≥0∞) * (p.pN u + ENNReal.ofReal p.ϖ) ≤ 1 := by
      refine (mul_le_mul_right h3 _).trans ?_
      rw [← ENNReal.coe_mul]
      have : C * (2 * (1 / (2 * C + 1))) ≤ 1 := by
        rw [show C * (2 * (1 / (2 * C + 1))) = (2 * C) / (2 * C + 1) by ring, div_le_one (by positivity)]
        exact le_self_add
      exact_mod_cast this
    refine ⟨?_, h3.trans ?_⟩
    swap
    · have : 2 * (1 / (2 * C + 1)) ≤ 2 := mul_le_of_le_one_right' (by rw [div_le_one (by positivity)]; exact le_add_self)
      exact_mod_cast this
    obtain ⟨s1, e1⟩ := ph_diag p u fx.b.ch fx.b.ch_rad
    obtain ⟨s2, e2⟩ := fn_series p fx.b.ch _ (ch0_even fx)
    rw [e1, ← e2, ← s1.tsum_sub s2]
    refine (tsum_sN p 3 _ (s1.sub s2)).trans ?_
    set r := zh p u * nh p u with hr
    have hd : r - p.fn 3 le_rfl Par.xf = p.fn 3 le_rfl (Par.xf * (1 - Par.xf)) * p.lt u 3 le_rfl := by rw [hr, zn_eq]; ring
    have hr2 : p.sN 3 (p.raw r) ≤ 2 := by
      rw [hr, zn_eq, p.raw_add]
      have := hy 1
      rw [pow_one] at this
      exact (p.sN_add 3 _ _).trans ((add_le_add this (h2.trans h4)).trans_eq one_add_one_eq_two)
    have hterm : ∀ a : ℕ, p.sN 3 (p.raw (cf fx.b.ch.1 a a • r ^ a - cf fx.b.ch.1 a a • p.fn 3 le_rfl Par.xf ^ a)) ≤
        ENNReal.ofReal (|cf fx.b.ch.1 a a| * 6 ^ (a + a)) * (C * (p.pN u + ENNReal.ofReal p.ϖ)) := fun a => by
      rw [show cf fx.b.ch.1 a a • r ^ a - cf fx.b.ch.1 a a • p.fn 3 le_rfl Par.xf ^ a = cf fx.b.ch.1 a a • (r ^ a - p.fn 3 le_rfl Par.xf ^ a)
        from (smul_sub _ _ _).symm, p.raw_smul, p.sN_smul, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
      refine mul_le_mul_right ((pow_diff p r _ 2 _ one_le_two hr2 hy (by rw [hd]; exact h2) a).trans (mul_le_mul_left ?_ _)) _
      rw [ENNReal.ofReal_pow (by norm_num), show ENNReal.ofReal 6 = ((6:ℕ):ℝ≥0∞) by rw [← ENNReal.ofReal_natCast]; norm_num]
      have : a * 2 ^ a ≤ 6 ^ (a + a) := by
        calc a * 2 ^ a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul_right _ a.lt_two_pow_self.le
          _ = 2 ^ (a + a) := (pow_add _ _ _).symm
          _ ≤ 6 ^ (a + a) := Nat.pow_le_pow_left (by norm_num) _
      exact_mod_cast this
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_right, ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal, ← hSt]
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun a : ℕ => (a, a)) (fun a b h => congrArg Prod.fst h)
      (fun q : ℕ × ℕ => ENNReal.ofReal (|cf fx.b.ch.1 q.1 q.2| * 6 ^ (q.1 + q.2)))
  refine ⟨S.toNNReal + S.toNNReal * C * 2 + ‖fx.A • Par.Gf fx‖₊ + S.toNNReal * C, min δ (1 / (2 * C + 1)), by positivity, fun p u sm => ⟨?_, ?_, ?_⟩⟩
  · refine le_trans ?_ (show ENNReal.ofReal S ≤ _ from ?_)
    · rw [co_norm, ← hSt, Finset.sum_eq_single 0]
      · rw [pow_zero, ENNReal.ofReal_one, one_mul]
        refine ENNReal.tsum_le_tsum fun q => ENNReal.ofReal_le_ofReal ?_
        rw [PowerSeries.coeff_zero_C]
        by_cases h : q.1 = q.2
        · rw [h, min_self, Nat.sub_self, add_zero, pow_zero, mul_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)
        · rw [fx.b.ch_rad _ _ h]; simp
      · intro k _ hk
        refine mul_eq_zero_of_right _ ?_
        rw [PowerSeries.coeff_C, if_neg hk]
        simp [cf]
      · intro h; exact absurd (Finset.mem_range.2 p.Npos) h
    · show ((S.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ _
      exact_mod_cast le_self_add.trans (le_self_add.trans le_self_add)
  · obtain ⟨h1, h2⟩ := key p u sm
    have h7 := (H p u (sm.mono (min_le_left _ _))).2.2.2.2.2.2 (fx.A • Par.Gf fx)
    have e : p.h u (K0 fx.b.ch) = p.raw (p.ph u 3 le_rfl (K0 fx.b.ch) - p.fn 3 le_rfl (fx.A • Par.Gf fx)) + p.raw (p.fn 3 le_rfl (fx.A • Par.Gf fx)) := by
      rw [← p.raw_add, sub_add_cancel]; rfl
    rw [e]
    refine (p.sN_add 3 _ _).trans ((add_le_add (h1.trans (mul_le_mul_right h2 _)) h7).trans ?_)
    rw [ofReal_norm_eq_enorm, enorm_eq_nnnorm]
    have : S.toNNReal * C * 2 + ‖fx.A • Par.Gf fx‖₊ ≤ S.toNNReal + S.toNNReal * C * 2 + ‖fx.A • Par.Gf fx‖₊ + S.toNNReal * C := by
      rw [add_assoc S.toNNReal]; exact le_add_self.trans le_self_add
    exact_mod_cast this
  · exact (key p u sm).1.trans (mul_le_mul_left (by exact_mod_cast le_add_self) _)

end Block

namespace Block

/-- `V̄_F` from `F` and `V_F`. -/
theorem Vb_bound (fx : Fx) : Unif fx fun C p u => ∀ F, p.sN 1 (p.h u (mc Vb F)) ≤ C * (p.sN 3 (p.h u F) + p.sN 1 (p.h u (mc V F))) := by
  obtain ⟨C, δ, hδ, H⟩ := err_coeff fx
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ≥0, c0 = C + ‖(1 - Par.xf : CI)‖₊ * C * C := ⟨_, rfl⟩
  refine ⟨2 * (1 + C), min (min δ 1) (1 / (2 * c0 + 1)), by positivity, fun p u sm F => ?_⟩
  obtain ⟨hu, h1, h2, h3, h4, h5, h6⟩ := H p u (sm.mono ((min_le_left _ _).trans (min_le_left _ _)))
  have hp1 : p.pN u ≤ 1 := sm.path.trans (by exact_mod_cast (min_le_left _ _).trans (min_le_right _ _))
  have hp2 : p.pN u ≤ ↑(1 / (2 * c0 + 1)) := sm.path.trans (by exact_mod_cast min_le_right _ _)
  set A := p.ph u 3 le_rfl (mc V F) with hA
  set B := p.ph u 3 le_rfl (mc Vb F) with hB
  set og := p.og u 3 le_rfl with hog
  set X := p.fn 3 le_rfl (1 - Par.xf) * p.dlt u 3 le_rfl * p.di u 3 le_rfl with hX
  let jF : Par.Cf := fun q j => (j:ℝ) • p.h u F q j
  have e : p.raw B = jF + p.raw A + p.raw (og * A) - p.raw ((og + X) * B) := by
    have e1 : B = (-((1 + og) * A) + (1 + og + X) * B) + A + og * A - (og + X) * B := by ring
    have e2 : jF = p.raw (-((1 + og) * A) + (1 + og + X) * B) := by funext q j; exact p.h_dsig u F hu q j
    rw [e2, ← p.raw_add, ← p.raw_add, ← p.raw_sub, ← e1]
  have hj : p.sN 1 jF ≤ p.sN 3 (p.h u F) := ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (by
    show _ * ‖(j:ℝ) • p.h u F q j‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, pw_three]
    have h0 := (p.om_pos j).le; have h00 := (Par.pw_pos 1 j).le; have hn := norm_nonneg (p.h u F q j)
    nlinarith [mul_nonneg (mul_nonneg h0 h00) hn])
  have hog1 : p.sN 1 (p.raw og) ≤ C * p.pN u := (p.sN_mono (by norm_num) _).trans h3
  have ho : p.sN 1 (p.raw (og * A)) ≤ C * p.sN 1 (p.raw A) := by
    refine (sN_mul p 1 (by norm_num) _ _).1.trans (mul_le_mul_left (hog1.trans ?_) _)
    exact mul_le_of_le_one_right' hp1
  have hXb : p.sN 3 (p.raw X) ≤ ‖(1 - Par.xf : CI)‖₊ * (C * p.pN u) * C := by
    refine (sN_mul p 3 le_rfl _ _).1.trans (mul_le_mul' ((sN_mul p 3 le_rfl _ _).1.trans (mul_le_mul' ((h6 _).trans ?_) h2)) h4)
    rw [ofReal_norm_eq_enorm]; exact le_rfl
  have hM : p.sN 1 (p.raw ((og + X) * B)) ≤ ↑(c0 * (1 / (2 * c0 + 1))) * p.sN 1 (p.raw B) := by
    refine (sN_mul p 1 (by norm_num) _ _).1.trans (mul_le_mul_left ?_ _)
    refine (p.sN_mono (by norm_num : 1 ≤ 3) _).trans ?_
    rw [p.raw_add]
    refine (p.sN_add 3 _ _).trans ((add_le_add h3 hXb).trans ?_)
    calc _ = (↑(C + ‖(1 - Par.xf : CI)‖₊ * C * C) : ℝ≥0∞) * p.pN u := by push_cast; ring
      _ ≤ _ := by rw [← hc0, ENNReal.coe_mul]; exact mul_le_mul_right hp2 _
  have hfin : p.sN 1 (p.raw B) < ⊤ := (p.sN_mono (by norm_num) _).trans_lt (finite p u (mc Vb F) 0 0).1
  have hle : p.sN 1 (p.raw B) ≤ (p.sN 1 jF + p.sN 1 (p.raw A) + p.sN 1 (p.raw (og * A))) + ↑(c0 * (1 / (2 * c0 + 1))) * p.sN 1 (p.raw B) := by
    conv_lhs => rw [e]
    exact (p.sN_sub 1 _ _).trans (add_le_add ((p.sN_add 1 _ _).trans (add_le_add (p.sN_add 1 _ _) le_rfl)) hM)
  have hhalf : ((c0 * (1 / (2 * c0 + 1)) : ℝ≥0) : ℝ≥0∞) ≤ 1 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    have : c0 * (1 / (2 * c0 + 1)) * 2 ≤ 1 := by
      rw [show c0 * (1 / (2 * c0 + 1)) * 2 = 2 * c0 / (2 * c0 + 1) by ring, div_le_one (by positivity)]; exact le_self_add
    exact_mod_cast this
  refine (absorb hfin hhalf hle).trans ?_
  show 2 * (p.sN 1 jF + p.sN 1 (p.raw A) + p.sN 1 (p.raw (og * A))) ≤ ↑(2 * (1 + C)) * (p.sN 3 (p.h u F) + p.sN 1 (p.raw A))
  calc _ ≤ 2 * (p.sN 3 (p.h u F) + p.sN 1 (p.raw A) + C * p.sN 1 (p.raw A)) := by gcongr
    _ ≤ 2 * (p.sN 3 (p.h u F) + p.sN 1 (p.raw A) + C * p.sN 1 (p.raw A)) + 2 * (C * p.sN 3 (p.h u F)) := le_self_add
    _ = _ := by push_cast; ring

theorem V_po (F : Mu Fld) : mc V (mc po F) = mc po (mc V F) := by
  ext k : 1; rw [coeff_mc, coeff_mc, coeff_mc, coeff_mc]; exact (Par.po_ops 2 _).2.2.1

/-- One mode `j ≥ 0`. -/
theorem mode_term (fx : Fx) : Unif fx fun C p u => ∀ f, SymN p.N f → ∀ (q : Ix) (j : ℤ), 0 ≤ j →
    let v := p.h u (mc V (mc po f)) q j
    let F := p.h u (mc po f) q j
    let R := |v ⟨1, by norm_num⟩| + intA (p.h u (mc po (mc (La 5) f + cF (fx.lam ^ 2) * f)) q j) + 4 * intA (p.raw (p.err1 u 3 le_rfl 5 f) q j)
      + ‖p.raw (p.err2 u 3 le_rfl (mc po f)) q j‖
    ‖v‖ ≤ C * (R + |F ⟨1, by norm_num⟩|) ∧ ∀ x : I01, fx.θ / 4 ≤ x → (1 + |(j:ℝ)|) * |F x| ≤ C * (R + (1 + |(j:ℝ)|) * |F ⟨1, by norm_num⟩|) := by
  obtain ⟨C0, δ, hδ, H⟩ := err_coeff fx
  obtain ⟨C, hC, HC⟩ := pair_real (fx.lam ^ 2) (fx.θ / 4) (sq_nonneg _) (by have := fx.θpos; positivity)
  refine ⟨C.toNNReal, δ, hδ, fun p u sm f sf q j hj => ?_⟩
  rw [Real.coe_toNNReal _ hC.le]
  intro v F R
  have hR : 0 ≤ R := by
    have h1 := (intA_laws.1 (p.h u (mc po (mc (La 5) f + cF (fx.lam ^ 2) * f)) q j)).1
    have h2 := (intA_laws.1 (p.raw (p.err1 u 3 le_rfl 5 f) q j)).1
    positivity
  rcases Int.even_or_odd j with he | ho
  swap
  · have hF : F = 0 := h_odd p u _ (fun k hk a b hab => by
      rw [coeff_mc]; show cf (poR _) a b = 0
      rw [poR, cf_mkF]; split
      · exact (sf k hk).2 a b hab
      · rfl) q j ho
    have hv : v = 0 := h_odd p u _ (fun k hk a b hab => by
      rw [coeff_mc, coeff_mc]; show cf (VR (poR _)) a b = 0
      rw [VR, cf_mkF]
      refine mul_eq_zero_of_right _ ?_
      rw [poR, cf_mkF]; split
      · exact (sf k hk).2 a b hab
      · rfl) q j ho
    refine ⟨?_, fun x _ => ?_⟩
    · rw [hv, norm_zero]; positivity
    · rw [hF]; simp only [ContinuousMap.zero_apply, abs_zero, mul_zero, add_zero]; positivity
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = 2 * n := by
    obtain ⟨m, hm⟩ := he
    exact ⟨m.toNat, by omega⟩
  have hu := (H p u sm).1
  have hjn : ((2 * (n:ℤ) : ℤ) : ℝ) = 2 * n := by push_cast; ring
  have hjn' : |((2 * (n:ℤ) : ℤ) : ℝ)| = 2 * n := by rw [hjn]; exact abs_of_nonneg (by positivity)
  set s0 := p.h u (mc po (mc (La 5) f + cF (fx.lam ^ 2) * f)) q (2 * (n:ℤ)) with hs0
  set e1 := p.raw (p.err1 u 3 le_rfl 5 f) q (2 * (n:ℤ)) with he1
  set e2 := p.raw (p.err2 u 3 le_rfl (mc po f)) q (2 * (n:ℤ)) with he2
  have hs : s0 = p.h u (mc po (mc (La 5) f)) q (2 * (n:ℤ)) + (fx.lam ^ 2) • F := by
    rw [hs0, mcL_add, mcL_cF, cF_mul, p.h_add, p.h_smul]; rfl
  have key := HC n (Par.fr F) (Par.fr v) (Par.fr e2) (Par.fr (s0 + (4:ℝ) • e1)) ‖e2‖ (fr_cont _) (fr_cont _) (fr_cont _) (fr_cont _)
    (fun x hx => by
      have h := p.ode_F u (mc po f) hu q (2 * (n:ℤ)) x hx
      rw [hjn] at h; exact h)
    (fun x hx => by
      have h := (p.ode_V u 5 f hu q (2 * (n:ℤ)) x hx).1
      convert h using 1
      rw [hs]
      show ((Par.fr (p.h u (mc po (mc (La 5) f)) q (2 * (n:ℤ))) x + fx.lam ^ 2 * Par.fr F x + 4 * Par.fr e1 x) - fx.lam ^ 2 * Par.fr F x - 6 / x * Par.fr v x) / 4 = _
      push_cast; ring) (fun x _ => fr_le _ _)
  have hI : ∫ s in (0:ℝ)..1, |Par.fr (s0 + (4:ℝ) • e1) s| ≤ intA s0 + 4 * intA e1 := by
    refine (intA_laws.2.1 s0 ((4:ℝ) • e1)).trans (by rw [intA_laws.2.2.1]; norm_num)
  have h1v : Par.fr v 1 = v ⟨1, by norm_num⟩ := fr_one v
  have h1F : Par.fr F 1 = F ⟨1, by norm_num⟩ := fr_one F
  rw [h1v, h1F] at key
  rw [hjn']
  constructor
  · refine norm_le_fr (by positivity) fun x hx => (key.1 x hx).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    show _ ≤ |v ⟨1, by norm_num⟩| + intA s0 + 4 * intA e1 + ‖e2‖ + |F ⟨1, by norm_num⟩|
    linarith
  · intro x hx
    have h := key.2 x x.2 hx
    rw [fr_val] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    show _ ≤ |v ⟨1, by norm_num⟩| + intA s0 + 4 * intA e1 + ‖e2‖ + _
    linarith

/-- The pair `(f, V_f)`, summed over the modes. -/
theorem mode_sum (fx : Fx) : Unif fx fun C p u => ∀ f, SymN p.N f →
    let X := p.eN 1 (p.h u (mc V (mc po f))) + p.eN 3 (p.h u (mc po f)) + p.iN 1 (p.h u (mc po (mc (La 5) f + cF (fx.lam ^ 2) * f)))
      + p.iN 1 (p.raw (p.err1 u 3 le_rfl 5 f)) + p.sN 1 (p.raw (p.err2 u 3 le_rfl (mc po f))) + p.K f
    p.sN 1 (p.h u (mc V f)) ≤ C * X ∧ p.sN 3 (p.h u f) ≤ C * X := by
  obtain ⟨C, d1, hd1, H1⟩ := mode_term fx
  obtain ⟨C2, d2, hd2, H2⟩ := po_bounds fx
  obtain ⟨C3, d3, hd3, H3⟩ := restr_low fx
  obtain ⟨C4, d4, hd4, H4⟩ := restr_neg_modes fx
  refine ⟨4 * C + C2 + C3 + C4, min (min (min d1 d2) (min d3 d4)) 1, by positivity, fun p u sm f sf => ?_⟩
  have l1 : min (min (min d1 d2) (min d3 d4)) 1 ≤ min (min d1 d2) (min d3 d4) := min_le_left _ _
  replace H1 := H1 p u (sm.mono (l1.trans ((min_le_left _ _).trans (min_le_left _ _)))) f sf
  replace H2 := H2 p u (sm.mono (l1.trans ((min_le_left _ _).trans (min_le_right _ _))))
  replace H3 := H3 p u (sm.mono (l1.trans ((min_le_right _ _).trans (min_le_left _ _)))) f
  replace H4 := H4 p u (sm.mono (l1.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hRo : ENNReal.ofReal p.Ro⁻¹ ≤ 1 := (inv_Ro_le sm).trans (by exact_mod_cast min_le_right _ _)
  have hE : ∀ x : ℝ≥0∞, C2 * ENNReal.ofReal p.Ro⁻¹ * x ≤ C2 * x := fun x => by
    rw [mul_assoc]; exact mul_le_mul_right (mul_le_of_le_one_left' hRo) _
  have hθ := fx.θpos
  set v := p.h u (mc V (mc po f)) with hv
  set F := p.h u (mc po f) with hF
  set s0 := p.h u (mc po (mc (La 5) f + cF (fx.lam ^ 2) * f)) with hs0
  set e1 := p.raw (p.err1 u 3 le_rfl 5 f) with he1
  set e2 := p.raw (p.err2 u 3 le_rfl (mc po f)) with he2
  -- the sum of the right sides
  let G : Ix → ℤ → ℝ≥0∞ := fun q j => ENNReal.ofReal (om p.Ro p.ri j * pw 1 j * |v q j ⟨1, by norm_num⟩|) + ENNReal.ofReal (om p.Ro p.ri j * pw 1 j * intA (s0 q j))
    + 4 * ENNReal.ofReal (om p.Ro p.ri j * pw 1 j * intA (e1 q j)) + ENNReal.ofReal (om p.Ro p.ri j * pw 1 j * ‖e2 q j‖)
    + ENNReal.ofReal (om p.Ro p.ri j * pw 3 j * |F q j ⟨1, by norm_num⟩|)
  have hG : ∑' (q : Ix) (j : ℤ), G q j = p.eN 1 v + p.iN 1 s0 + 4 * p.iN 1 e1 + p.sN 1 e2 + p.eN 3 F := by
    simp only [G, ENNReal.tsum_add, ENNReal.tsum_mul_left]; rfl
  have hGr : ∀ q j (y : ℝ), y ≤ C * (om p.Ro p.ri j * pw 1 j * (|v q j ⟨1, by norm_num⟩| + intA (s0 q j) + 4 * intA (e1 q j) + ‖e2 q j‖)
      + om p.Ro p.ri j * pw 3 j * |F q j ⟨1, by norm_num⟩|) → ENNReal.ofReal y ≤ C * G q j := fun q j y hy => by
    have w1 := p.w_nonneg 1 j; have w3 := p.w_nonneg 3 j
    have i1 := (intA_laws.1 (s0 q j)).1; have i2 := (intA_laws.1 (e1 q j)).1
    have t1 := mul_nonneg w1 (abs_nonneg (v q j ⟨1, by norm_num⟩)); have t2 := mul_nonneg w1 i1; have t3 := mul_nonneg w1 i2
    have t4 := mul_nonneg w1 (norm_nonneg (e2 q j)); have t5 := mul_nonneg w3 (abs_nonneg (F q j ⟨1, by norm_num⟩))
    have e : G q j = ENNReal.ofReal (om p.Ro p.ri j * pw 1 j * |v q j ⟨1, by norm_num⟩| + om p.Ro p.ri j * pw 1 j * intA (s0 q j)
        + 4 * (om p.Ro p.ri j * pw 1 j * intA (e1 q j)) + om p.Ro p.ri j * pw 1 j * ‖e2 q j‖ + om p.Ro p.ri j * pw 3 j * |F q j ⟨1, by norm_num⟩|) := by
      rw [ENNReal.ofReal_add (by positivity) t5, ENNReal.ofReal_add (by positivity) t4, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add t1 t2, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num [G]
    rw [e, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hy.trans_eq (by ring))
  have sV : p.sN 1 v ≤ p.sNeg 3 v + C * ∑' (q : Ix) (j : ℤ), G q j := by
    unfold Par.sN Par.sNeg
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun q => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases hj : j < 0
    · rw [if_pos hj]
      refine le_add_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Par.pw_mono (by norm_num) j) (p.om_pos j).le) (norm_nonneg _)))
    · rw [if_neg hj, zero_add]
      refine hGr q j _ ?_
      have h := mul_le_mul_of_nonneg_left (H1 q j (not_lt.1 hj)).1 (p.w_nonneg 1 j)
      refine h.trans ?_
      have h3 : om p.Ro p.ri j * pw 1 j * |F q j ⟨1, by norm_num⟩| ≤ om p.Ro p.ri j * pw 3 j * |F q j ⟨1, by norm_num⟩| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Par.pw_mono (by norm_num) j) (p.om_pos j).le) (abs_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left h3 C.coe_nonneg
      refine le_trans (le_of_eq ?_) (add_le_add_right h4 (C * (om p.Ro p.ri j * pw 1 j * (|v q j ⟨1, by norm_num⟩| + intA (s0 q j) + 4 * intA (e1 q j) + ‖e2 q j‖)))) |>.trans (le_of_eq ?_)
      · ring
      · ring
  have sF : p.sN 3 F ≤ p.sNeg 3 F + p.sLow 3 F + C * ∑' (q : Ix) (j : ℤ), G q j := by
    unfold Par.sN Par.sNeg Par.sLow
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun q => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases hj : j < 0
    · rw [if_pos hj, add_assoc]; exact le_self_add
    rw [if_neg hj, zero_add]
    set low : ℝ := ⨆ x : I01, if (x:ℝ) ≤ fx.θ / 4 then |F q j x| else 0 with hlow
    have hbdd : BddAbove (range fun x : I01 => if (x:ℝ) ≤ fx.θ / 4 then |F q j x| else 0) := ⟨‖F q j‖, by
      rintro _ ⟨x, rfl⟩; dsimp only; split
      · exact (F q j).norm_coe_le_norm x
      · exact norm_nonneg _⟩
    have hl : ∀ x : I01, (x:ℝ) ≤ fx.θ / 4 → |F q j x| ≤ low := fun x hx => by
      have := le_ciSup hbdd x; simp only [hx, if_true] at this; exact this
    have hl0 : 0 ≤ low := (abs_nonneg _).trans (hl ⟨0, by norm_num⟩ (by show (0:ℝ) ≤ _; positivity))
    have h1 := (H1 q j (not_lt.1 hj)).2
    have w1 := p.w_nonneg 1 j; have w3 : 0 < om p.Ro p.ri j * pw 3 j := mul_pos (p.om_pos j) (Par.pw_pos 3 j)
    have i1 := (intA_laws.1 (s0 q j)).1; have i2 := (intA_laws.1 (e1 q j)).1
    set Y : ℝ := C * (om p.Ro p.ri j * pw 1 j * (|v q j ⟨1, by norm_num⟩| + intA (s0 q j) + 4 * intA (e1 q j) + ‖e2 q j‖)
      + om p.Ro p.ri j * pw 3 j * |F q j ⟨1, by norm_num⟩|) with hY
    have hY0 : 0 ≤ Y := by have := C.coe_nonneg; positivity
    have hb : om p.Ro p.ri j * pw 3 j * ‖F q j‖ ≤ om p.Ro p.ri j * pw 3 j * low + Y := by
      rw [mul_comm, ← le_div_iff₀ w3]
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
      rw [le_div_iff₀ w3, mul_comm]
      by_cases hx : (x:ℝ) ≤ fx.θ / 4
      · exact (mul_le_mul_of_nonneg_left (hl x hx) w3.le).trans (le_add_of_nonneg_right hY0)
      · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        have h2 := mul_le_mul_of_nonneg_left (h1 x (not_le.1 hx).le) w1
        rw [pw_three]
        refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
        · rw [Real.norm_eq_abs]; ring
        · rw [hY, pw_three]; ring
    refine (ENNReal.ofReal_le_ofReal hb).trans ?_
    rw [ENNReal.ofReal_add (by positivity) hY0]
    exact add_le_add le_rfl (hGr q j _ le_rfl)
  intro T0
  have hGX : ∑' (q : Ix) (j : ℤ), G q j ≤ 4 * T0 := by
    rw [hG]
    calc _ ≤ p.eN 1 v + p.iN 1 s0 + 4 * p.iN 1 e1 + p.sN 1 e2 + p.eN 3 F + (3 * (p.eN 1 v + p.iN 1 s0 + p.sN 1 e2 + p.eN 3 F) + 4 * p.K f) := le_self_add
      _ = 4 * T0 := by simp only [T0]; ring
  have hKX : p.K f ≤ T0 := le_add_self
  have c1 := (p.co_le_K f).1.trans hKX
  have c2 := (p.co_le_K f).2.1.trans hKX
  have hfin : ∀ y : ℝ≥0∞, y ≤ C4 * T0 + C * (4 * T0) + C2 * T0 → y ≤ ↑(4 * C + C2 + C3 + C4) * T0 := fun y hy => hy.trans (by
    calc _ ≤ C4 * T0 + C * (4 * T0) + C2 * T0 + C3 * T0 := le_self_add
      _ = _ := by push_cast; ring)
  constructor
  · refine hfin _ (((H2 1 (by norm_num) (mc V f)).2.2.2.1).trans (add_le_add ?_ ((hE _).trans (mul_le_mul_right c2 _))))
    rw [← V_po]
    refine sV.trans (add_le_add ?_ (mul_le_mul_right hGX _))
    rw [hv, V_po]
    exact (H4 (mc V f)).trans (mul_le_mul_right c2 _)
  · refine (((H2 3 le_rfl f).2.2.2.1).trans (add_le_add (sF.trans (add_le_add (add_le_add ((H4 f).trans (mul_le_mul_right c1 _))
      (H3.trans (mul_le_mul_right c1 _))) (mul_le_mul_right hGX _))) ((hE _).trans (mul_le_mul_right c1 _)))).trans (le_of_eq ?_)
    push_cast; ring

/-- The laws in the two equations. -/
def Q1 (fx : Fx) (w : St) : Mu Fld := cpl w.be w.s - cF fx.lam * K0 fx.b.ch * cpl (mc (scl fun n => n + 2) w.E) w.s
def Q2 (fx : Fx) (w : St) : Mu Fld := cF 12 * K0 fx.b.ch * cpl w.E w.s
theorem G1_eq (w : St) (f : Mu Fld) : mc (La 5) f + cF (fx.lam ^ 2) * f = w.G1 fx f + Q1 fx w := by unfold St.G1 Q1; ring
theorem G2_eq (w : St) (f a : Mu Fld) : mc (La 5) a = w.G2 fx f a + cF (12 * fx.lam) * f + Q2 fx w := by unfold St.G2 Q2; ring
/-- The situations in which the coupled estimate is used; `δ` is the actual size of the path, `δ0` the general bound. -/
structure Cx (fx : Fx) (δ0 : ℝ≥0) where
  p : Par fx
  u : Pth p.toRd
  w : St
  δ : ℝ≥0
  f : Mu Fld
  a : Mu Fld
  hδ : δ ≤ δ0
  sm : p.Sm δ u
  adp : p.Adp u w
  eta : p.eta u w ≤ δ0
  co : ‖p.co (w.dch fx)‖ₑ ≤ 1
  sf : SymN p.N f
  sa : SymN p.N a
  vs : ∀ k < p.N, VS (PowerSeries.coeff k f)

namespace Cx

variable {δ0 : ℝ≥0} (c : Cx fx δ0)

def L : ℝ≥0∞ := c.p.lN 2 c.w.E + c.p.lN 0 c.w.be
def sf0 : ℝ≥0∞ := c.p.szc c.u c.f
def sa0 : ℝ≥0∞ := c.p.sz3 c.u c.a
def g1 : ℝ≥0∞ := c.p.iN 1 (c.p.h c.u (c.w.G1 fx c.f)) + ‖c.p.co (c.w.G1 fx c.f)‖ₑ
def g2 : ℝ≥0∞ := c.p.iN 3 (c.p.h c.u (c.w.G2 fx c.f c.a)) + ‖c.p.co (c.w.G2 fx c.f c.a)‖ₑ
def bV : ℝ≥0∞ := ‖c.p.bd c.u 1 (by norm_num) (mc V c.f)‖ₑ

end Cx

/-! ### The laws in the two equations: bounds -/

theorem scl_coeff (c : ℕ → ℝ) (P : ℝ[X]) (n : ℕ) : (scl c P).coeff n = c n * P.coeff n := by
  unfold scl
  rw [Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split
  · rfl
  · next h => rw [Polynomial.notMem_support_iff.1 h, mul_zero]
theorem Λnn (fx : Fx) : 0 ≤ fx.Λ := by
  have h := fx.θlaw
  have h1 : 0 ≤ fx.θ ^ 2 * (1 + ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a) :=
    mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (tsum_nonneg fun a => by positivity))
  unfold Fx.Λ Fx.A; linarith
theorem lN_two (p : Par fx) (E : Mu ℝ[X]) : p.lN 0 (mc (scl fun n => n + 2) E) ≤ 2 * p.lN 2 E ∧ p.lN 0 E ≤ p.lN 2 E := by
  have h0 : ∀ n : ℕ, 0 ≤ (fx.Λ * p.Ro ^ 2) ^ n := fun n => pow_nonneg (mul_nonneg (Λnn fx) (sq_nonneg _)) _
  have hw : ∀ n : ℕ, pw 2 (n:ℤ) = 1 + n := fun n => by
    unfold pw; rw [Real.sq_sqrt (by positivity)]; simp
  have hw0 : ∀ n : ℕ, pw 0 (n:ℤ) = 1 := fun n => pow_zero _
  have hS : ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.range p.N, p.ν ^ k * |(PowerSeries.coeff k E).coeff n| := fun n =>
    Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg p.νnn _) (abs_nonneg _)
  unfold Par.lN
  constructor
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∑ k ∈ Finset.range p.N, p.ν ^ k * |(PowerSeries.coeff k (mc (scl fun n => (n:ℝ) + 2) E)).coeff n| =
        ((n:ℝ) + 2) * ∑ k ∈ Finset.range p.N, p.ν ^ k * |(PowerSeries.coeff k E).coeff n| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_mc, scl_coeff, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ n + 2)]; ring
    rw [e, hw, hw0]
    have h1 := mul_nonneg (mul_nonneg (h0 n) (sq_nonneg (1 + (n:ℝ) * p.ϖ))) (hS n)
    nlinarith [mul_nonneg h1 (Nat.cast_nonneg (α := ℝ) n)]
  · refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
    rw [hw, hw0]
    have h1 := mul_nonneg (mul_nonneg (h0 n) (sq_nonneg (1 + (n:ℝ) * p.ϖ))) (hS n)
    nlinarith [mul_nonneg h1 (Nat.cast_nonneg (α := ℝ) n)]
theorem iN_h_mul (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 3) (F G : Mu Fld) :
    p.iN a (p.h u (F * G)) ≤ p.sN 3 (p.h u F) * p.iN a (p.h u G) := by
  rw [p.h_mul]
  exact (sN_mul p a ha _ _).2.1.trans (mul_le_mul_left (p.sN_mono ha _) _)
theorem co_mul_le (p : Par fx) (F G : Mu Fld) : ‖p.co (F * G)‖ₑ ≤ ‖p.co F‖ₑ * ‖p.co G‖ₑ := by
  rw [map_mul]; simp only [enorm_eq_nnnorm]; exact_mod_cast nnnorm_mul_le _ _

theorem laws_dom (fx : Fx) : ∃ δ0 : ℝ≥0, 0 < δ0 ∧ ∀ δ1 ≤ δ0,
    Dom (fun c : Cx fx δ1 => c.p.iN 1 (c.p.h c.u (Q1 fx c.w))) (fun c => c.L) ∧ Dom (fun c : Cx fx δ1 => ‖c.p.co (Q1 fx c.w)‖ₑ) (fun c => c.L) ∧
    Dom (fun c : Cx fx δ1 => c.p.iN 3 (c.p.h c.u (Q2 fx c.w))) (fun c => c.L) ∧ Dom (fun c : Cx fx δ1 => ‖c.p.co (Q2 fx c.w)‖ₑ) (fun c => c.L) := by
  obtain ⟨C1, d1, hd1, H1⟩ := law_path fx
  obtain ⟨C2, H2⟩ := law_core fx
  obtain ⟨C3, d3, hd3, H3⟩ := chi0 fx
  refine ⟨min d1 d3, by positivity, fun δ0 hδ => ?_⟩
  have l1 := hδ.trans (min_le_left _ _); have l3 := hδ.trans (min_le_right _ _)
  replace H1 := fun (c : Cx fx δ0) E => H1 c.p c.u c.w (c.sm.mono (c.hδ.trans l1)) c.adp (c.eta.trans (by exact_mod_cast l1)) E
  replace H3 := fun (c : Cx fx δ0) => H3 c.p c.u (c.sm.mono (c.hδ.trans l3))
  replace H2 := fun (c : Cx fx δ0) E => H2 c.p c.w c.co E
  have LE : ∀ c : Cx fx δ0, c.p.lN 2 c.w.E ≤ c.L := fun c => le_self_add
  have Lb : ∀ c : Cx fx δ0, c.p.lN 0 c.w.be ≤ c.L := fun c => le_add_self
  have LE2 : ∀ c : Cx fx δ0, c.p.lN 0 (mc (scl fun n => (n:ℝ) + 2) c.w.E) ≤ 2 * c.L := fun c => (lN_two c.p _).1.trans (mul_le_mul_right (LE c) _)
  have smQ : ∀ (r : ℝ) (F G : Mu Fld), cF r * F * G = r • (F * G) := fun r F G => by rw [mul_assoc, cF_mul]
  refine ⟨⟨C1 + ‖fx.lam‖₊ * (C3 * (C1 * 2)), fun c => ?_⟩, ⟨C2 + ‖fx.lam‖₊ * (C3 * (C2 * 2)), fun c => ?_⟩, ⟨12 * (C3 * C1), fun c => ?_⟩, ⟨12 * (C3 * C2), fun c => ?_⟩⟩
  · unfold Q1
    beta_reduce
    rw [c.p.h_sub, smQ, c.p.h_smul]
    refine (c.p.iN_sub 1 _ _).trans ?_
    rw [c.p.iN_smul, ← Real.enorm_eq_ofReal_abs, enorm_eq_nnnorm]
    calc _ ≤ C1 * c.L + ‖fx.lam‖₊ * (C3 * (C1 * (2 * c.L))) := by
          refine add_le_add (((H1 c _).2.1 0 (by norm_num)).trans (mul_le_mul_right (Lb c) _)) (mul_le_mul_right ?_ _)
          refine (iN_h_mul c.p c.u 1 (by norm_num) _ _).trans (mul_le_mul' (H3 c).2.1 ?_)
          exact ((H1 c _).2.1 0 (by norm_num)).trans (mul_le_mul_right (LE2 c) _)
      _ = _ := by push_cast; ring
  · unfold Q1
    beta_reduce
    rw [map_sub, smQ, map_smul]
    refine (enorm_sub_le).trans ?_
    rw [enorm_smul, enorm_eq_nnnorm fx.lam]
    calc _ ≤ C2 * c.L + ‖fx.lam‖₊ * (C3 * (C2 * (2 * c.L))) := by
          refine add_le_add ((H2 c _).trans (mul_le_mul_right (Lb c) _)) (mul_le_mul_right ?_ _)
          refine (co_mul_le c.p _ _).trans (mul_le_mul' (H3 c).1 ((H2 c _).trans (mul_le_mul_right (LE2 c) _)))
      _ = _ := by push_cast; ring
  · unfold Q2
    beta_reduce
    rw [smQ, c.p.h_smul, c.p.iN_smul]
    calc _ ≤ 12 * (C3 * (C1 * c.L)) := by
          refine mul_le_mul' (by norm_num) ((iN_h_mul c.p c.u 3 le_rfl _ _).trans (mul_le_mul' (H3 c).2.1 ?_))
          exact ((H1 c _).2.1 2 (by norm_num)).trans (mul_le_mul_right (LE c) _)
      _ = _ := by push_cast; ring
  · unfold Q2
    beta_reduce
    rw [smQ, map_smul, enorm_smul, Real.enorm_eq_ofReal_abs]
    calc _ ≤ 12 * (C3 * (C2 * c.L)) := by
          refine mul_le_mul' (by norm_num) ((co_mul_le c.p _ _).trans (mul_le_mul' (H3 c).1 ((H2 c _).trans (mul_le_mul_right ?_ _))))
          exact (lN_two c.p _).2.trans (LE c)
      _ = _ := by push_cast; ring

theorem sf0_ge {δ0 : ℝ≥0} (c : Cx fx δ0) : c.p.sN 3 (c.p.h c.u c.f) ≤ c.sf0 ∧ c.p.K c.f ≤ c.sf0 :=
  ⟨le_self_add.trans (le_self_add.trans le_self_add), le_add_self⟩

/-- `Lap₅ f`, on the path and in the core. -/
theorem lap_f (fx : Fx) : ∃ δ0 : ℝ≥0, 0 < δ0 ∧ ∀ δ1 ≤ δ0,
    Dom (fun c : Cx fx δ1 => c.p.iN 1 (c.p.h c.u (mc (La 5) c.f + cF (fx.lam ^ 2) * c.f)) + ‖c.p.co (mc (La 5) c.f + cF (fx.lam ^ 2) * c.f)‖ₑ)
      (fun c => c.L + c.g1) ∧
    Dom (fun c : Cx fx δ1 => c.p.iN 1 (c.p.h c.u (mc (La 5) c.f)) + ‖c.p.co (mc (La 5) c.f)‖ₑ) (fun c => c.L + c.g1 + c.sf0) := by
  obtain ⟨δ0, h0, H⟩ := laws_dom fx
  refine ⟨δ0, h0, fun δ1 hδ => ?_⟩
  obtain ⟨⟨C1, h1⟩, ⟨C2, h2⟩, -, -⟩ := H δ1 hδ
  have a1 : ∀ c : Cx fx δ1, c.p.iN 1 (c.p.h c.u (mc (La 5) c.f + cF (fx.lam ^ 2) * c.f)) + ‖c.p.co (mc (La 5) c.f + cF (fx.lam ^ 2) * c.f)‖ₑ
      ≤ ↑(1 + C1 + C2) * (c.L + c.g1) := fun c => by
    rw [G1_eq c.w, c.p.h_add, map_add]
    calc _ ≤ (c.p.iN 1 (c.p.h c.u (c.w.G1 fx c.f)) + C1 * c.L) + (‖c.p.co (c.w.G1 fx c.f)‖ₑ + C2 * c.L) :=
          add_le_add ((c.p.iN_add 1 _ _).trans (add_le_add le_rfl (h1 c))) ((enorm_add_le _ _).trans (add_le_add le_rfl (h2 c)))
      _ = c.g1 + (C1 + C2) * c.L := by unfold Cx.g1; ring
      _ ≤ c.g1 + (C1 + C2) * c.L + (c.L + (C1 + C2) * c.g1) := le_self_add
      _ = _ := by push_cast; ring
  refine ⟨⟨_, a1⟩, ⟨(1 + C1 + C2) + 2 * ‖fx.lam ^ 2‖₊, fun c => ?_⟩⟩
  have e : mc (La 5) c.f = (mc (La 5) c.f + cF (fx.lam ^ 2) * c.f) - cF (fx.lam ^ 2) * c.f := by ring
  have h3 : c.p.iN 1 (c.p.h c.u (cF (fx.lam ^ 2) * c.f)) ≤ ‖fx.lam ^ 2‖₊ * c.sf0 := by
    rw [cF_mul, c.p.h_smul, c.p.iN_smul, ← Real.enorm_eq_ofReal_abs, enorm_eq_nnnorm]
    exact mul_le_mul_right ((c.p.iN_le_sN _ _).trans ((c.p.sN_mono (by norm_num) _).trans (sf0_ge c).1)) _
  have h4 : ‖c.p.co (cF (fx.lam ^ 2) * c.f)‖ₑ ≤ ‖fx.lam ^ 2‖₊ * c.sf0 := by
    rw [cF_mul, map_smul, enorm_smul, enorm_eq_nnnorm (fx.lam ^ 2)]
    exact mul_le_mul_right ((c.p.co_le_K _).1.trans (sf0_ge c).2) _
  beta_reduce
  rw [e, c.p.h_sub, map_sub]
  calc _ ≤ _ := add_le_add ((c.p.iN_sub 1 _ _).trans (add_le_add le_rfl h3)) (enorm_sub_le.trans (add_le_add le_rfl h4))
    _ = (c.p.iN 1 (c.p.h c.u (mc (La 5) c.f + cF (fx.lam ^ 2) * c.f)) + ‖c.p.co (mc (La 5) c.f + cF (fx.lam ^ 2) * c.f)‖ₑ) + 2 * ‖fx.lam ^ 2‖₊ * c.sf0 := by ring
    _ ≤ ↑(1 + C1 + C2) * (c.L + c.g1) + 2 * ‖fx.lam ^ 2‖₊ * c.sf0 := add_le_add (a1 c) le_rfl
    _ ≤ ↑(1 + C1 + C2) * (c.L + c.g1) + 2 * ‖fx.lam ^ 2‖₊ * c.sf0 + (↑(1 + C1 + C2) * c.sf0 + 2 * ‖fx.lam ^ 2‖₊ * (c.L + c.g1)) := le_self_add
    _ = _ := by push_cast; ring

end Block

namespace Block

theorem le_one {δ δ0 : ℝ≥0} {x : ℝ≥0∞} (h : x ≤ δ) (h1 : δ ≤ δ0) (h2 : δ0 ≤ 1) : x ≤ 1 :=
  h.trans (by exact_mod_cast h1.trans h2)
/-- The last step of an absorption. -/
theorem absorb' {x D : ℝ≥0∞} {C δ : ℝ≥0} (hx : x < ⊤) (h : x ≤ C * (D + δ * x)) (hd : δ * (2 * C) ≤ 1) : x ≤ ↑(2 * C) * D := by
  have h1 : ((C * δ : ℝ≥0) : ℝ≥0∞) ≤ 1 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    have : C * δ * 2 ≤ 1 := by rw [show C * δ * 2 = δ * (2 * C) by ring]; exact hd
    exact_mod_cast this
  have h2 := absorb hx h1 (a := C * D) (h.trans_eq (by push_cast; ring))
  exact h2.trans_eq (by push_cast; ring)
theorem inv_mul_le (δ C : ℝ≥0) (h : δ ≤ 1 / (C + 1)) : δ * C ≤ 1 := by
  have h1 : (0:ℝ≥0) < C + 1 := by positivity
  rw [le_div_iff₀ h1] at h
  exact (mul_le_mul' le_rfl le_self_add).trans h

/-- The bookkeeping of the estimate of `χ`, with abstract numbers. -/
theorem chi_num {ι : Type*} {δ L g b K cV cf0 cS iS iL cL eV eF iP e1 e2 sF sV sB iV iB : ι → ℝ≥0∞} (hδ : ∀ i, δ i ≤ 1)
    (hK : Dom K cS) (hcV : ∀ i, cV i ≤ K i) (hcf : ∀ i, cf0 i ≤ K i) (hS : Dom (fun i => iS i + cS i) (fun i => L i + g i))
    (hL : Dom (fun i => iL i + cL i) (fun i => L i + g i + (sF i + sV i + sB i + K i)))
    (hV : Dom eV (fun i => b i + cV i)) (hF : Dom eF cf0) (hP : Dom iP (fun i => iS i + cS i))
    (h1 : Dom e1 (fun i => δ i * (iL i + cL i + iV i + iB i + K i))) (h2 : Dom e2 (fun i => δ i * (sV i + sB i + K i)))
    (hiV : ∀ i, iV i ≤ sV i) (hiB : ∀ i, iB i ≤ sB i)
    (hsV : Dom sV (fun i => eV i + eF i + iP i + e1 i + e2 i + K i)) (hsF : Dom sF (fun i => eV i + eF i + iP i + e1 i + e2 i + K i))
    (hsB : Dom sB (fun i => sF i + sV i)) :
    Dom (fun i => sF i + sV i + sB i + K i) (fun i => L i + g i + b i + δ i * (sF i + sV i + sB i + K i)) := by
  have zL : Dom (fun i => L i + g i) (fun i => L i + g i + b i + δ i * (sF i + sV i + sB i + K i)) := .inl (.inl .refl)
  have zb : Dom b (fun i => L i + g i + b i + δ i * (sF i + sV i + sB i + K i)) := .inl (.inr .refl)
  have zs : Dom (fun i => δ i * (sF i + sV i + sB i + K i)) (fun i => L i + g i + b i + δ i * (sF i + sV i + sB i + K i)) := .inr .refl
  generalize (fun i => L i + g i + b i + δ i * (sF i + sV i + sB i + K i)) = Z at *
  have zS := hS.trans zL
  have zcS : Dom cS Z := Dom.le (fun i => le_add_self) zS
  have zK := hK.trans zcS
  have zV := hV.trans (zb.add (Dom.le hcV zK))
  have zF := hF.trans (Dom.le hcf zK)
  have zP := hP.trans zS
  have zd : ∀ {φ : ι → ℝ≥0∞}, (∀ i, φ i ≤ sF i + sV i + sB i + K i) → Dom (fun i => δ i * φ i) Z := fun h =>
    Dom.le (fun i => mul_le_mul_right (h i) _) zs
  have a1 : ∀ i, sV i ≤ sF i + sV i + sB i + K i := fun i => le_add_self.trans (le_self_add.trans le_self_add)
  have a2 : ∀ i, sB i ≤ sF i + sV i + sB i + K i := fun i => le_add_self.trans le_self_add
  have a3 : ∀ i, K i ≤ sF i + sV i + sB i + K i := fun i => le_add_self
  have zl : Dom (fun i => δ i * (iL i + cL i)) Z := (hL.mulc δ).trans (Dom.le2 (fun i => by
    rw [mul_add]; exact add_le_add (mul_le_of_le_one_left' (hδ i)) le_rfl) zL zs)
  have z1 := h1.trans (Dom.le (fun i => le_of_eq (by ring)) (((zl.add (zd fun i => (hiV i).trans (a1 i))).add
    (zd fun i => (hiB i).trans (a2 i))).add (zd a3)))
  have z2 := h2.trans (Dom.le (fun i => le_of_eq (by ring)) (((zd a1).add (zd a2)).add (zd a3)))
  have zX := ((((zV.add zF).add zP).add z1).add z2).add zK
  have ysV := hsV.trans zX
  have ysF := hsF.trans zX
  exact ((ysF.add ysV).add (hsB.trans (ysF.add ysV))).add zK

theorem chi_dom (fx : Fx) : ∃ δ0 : ℝ≥0, 0 < δ0 ∧ δ0 ≤ 1 ∧ ∀ δ1 ≤ δ0,
    Dom (fun c : Cx fx δ1 => c.sf0) (fun c => c.L + c.g1 + c.bV + c.δ * c.sf0) := by
  obtain ⟨C1, d1, hd1, H1⟩ := po_bounds fx
  obtain ⟨C2, d2, hd2, H2⟩ := mode_sum fx
  obtain ⟨C3, d3, hd3, H3⟩ := Vb_bound fx
  obtain ⟨d4, hd4, H4⟩ := lap_f fx
  obtain ⟨C5, H5⟩ := core_helmholtz fx
  obtain ⟨C6, d6, hd6, H6⟩ := err_bounds fx
  refine ⟨min (min (min d1 d2) (min d3 d4)) (min d6 (1 / (C5 + 1))) ⊓ 1, by positivity, inf_le_right, fun δ0 hδ0 => ?_⟩
  simp only [le_inf_iff] at hδ0
  obtain ⟨⟨⟨⟨l1, l2⟩, l3, l4⟩, l6, l5⟩, l0⟩ := hδ0
  have δle : ∀ c : Cx fx δ0, (c.δ : ℝ≥0∞) ≤ 1 := fun c => le_one le_rfl c.hδ l0
  have po1 : ∀ c : Cx fx δ0, ∀ F, C1 * ENNReal.ofReal c.p.Ro⁻¹ * ‖c.p.co F‖ₑ ≤ C1 * ‖c.p.co F‖ₑ := fun c F => by
    rw [mul_assoc]; exact mul_le_mul_right (mul_le_of_le_one_left' ((inv_Ro_le c.sm).trans (δle c))) _
  have two : ∀ {x y z : ℝ≥0∞}, x ≤ y + C1 * z → x ≤ ↑(1 + C1) * (y + z) := fun {x y z} h => h.trans (by
    push_cast
    calc y + C1 * z ≤ y + C1 * z + (z + C1 * y) := le_self_add
      _ = _ := by ring)
  refine chi_num (δ := fun c : Cx fx δ0 => (c.δ:ℝ≥0∞)) (L := fun c => c.L) (g := fun c => c.g1) (b := fun c => c.bV)
    (K := fun c => c.p.K c.f) (cV := fun c => ‖c.p.co (mc V c.f)‖ₑ) (cf0 := fun c => ‖c.p.co c.f‖ₑ)
    (cS := fun c => ‖c.p.co (mc (La 5) c.f + cF (fx.lam ^ 2) * c.f)‖ₑ)
    (iS := fun c => c.p.iN 1 (c.p.h c.u (mc (La 5) c.f + cF (fx.lam ^ 2) * c.f)))
    (iL := fun c => c.p.iN 1 (c.p.h c.u (mc (La 5) c.f))) (cL := fun c => ‖c.p.co (mc (La 5) c.f)‖ₑ)
    (eV := fun c => c.p.eN 1 (c.p.h c.u (mc V (mc po c.f)))) (eF := fun c => c.p.eN 3 (c.p.h c.u (mc po c.f)))
    (iP := fun c => c.p.iN 1 (c.p.h c.u (mc po (mc (La 5) c.f + cF (fx.lam ^ 2) * c.f))))
    (e1 := fun c => c.p.iN 1 (c.p.raw (c.p.err1 c.u 3 le_rfl 5 c.f))) (e2 := fun c => c.p.sN 1 (c.p.raw (c.p.err2 c.u 3 le_rfl (mc po c.f))))
    (sF := fun c => c.p.sN 3 (c.p.h c.u c.f)) (sV := fun c => c.p.sN 1 (c.p.h c.u (mc V c.f))) (sB := fun c => c.p.sN 1 (c.p.h c.u (mc Vb c.f)))
    (iV := fun c => c.p.iN 1 (c.p.h c.u (mc V c.f))) (iB := fun c => c.p.iN 1 (c.p.h c.u (mc Vb c.f)))
    δle ⟨C5, fun c => H5 c.p (Ro_ge c.sm (inv_mul_le _ _ (c.hδ.trans l5))) c.f c.sf c.vs⟩ (fun c => (c.p.co_le_K c.f).2.1)
    (fun c => (c.p.co_le_K c.f).1) (H4 δ0 l4).1 (H4 δ0 l4).2 ⟨1 + C1, fun c => two ?_⟩ ⟨C1, fun c => ?_⟩ ⟨1 + C1, fun c => two ?_⟩
    ⟨C6, fun c => ?_⟩ ⟨C6, fun c => ?_⟩ (fun c => c.p.iN_le_sN _ _) (fun c => c.p.iN_le_sN _ _)
    ⟨C2, fun c => (H2 c.p c.u (c.sm.mono (c.hδ.trans l2)) c.f c.sf).1⟩ ⟨C2, fun c => (H2 c.p c.u (c.sm.mono (c.hδ.trans l2)) c.f c.sf).2⟩
    ⟨C3, fun c => H3 c.p c.u (c.sm.mono (c.hδ.trans l3)) c.f⟩
  · have h := (H1 c.p c.u (c.sm.mono (c.hδ.trans l1)) 1 (by norm_num) (mc V c.f)).1
    rw [eN_eq _ _ 1 (by norm_num) (mc V c.f), ← V_po] at h
    exact h.trans (add_le_add le_rfl (po1 c _))
  · have h := (H1 c.p c.u (c.sm.mono (c.hδ.trans l1)) 3 le_rfl c.f).1
    rw [eN_eq _ _ 3 (by norm_num) c.f, enorm_eq_zero.2 (bd_VS _ _ _ _ _ c.vs), zero_add] at h
    exact h.trans (po1 c _)
  · exact ((H1 c.p c.u (c.sm.mono (c.hδ.trans l1)) 1 (by norm_num) _).2.1).trans (add_le_add le_rfl (po1 c _))
  · rw [← mul_assoc]; exact (H6 c.p c.u c.δ (c.hδ.trans l6) c.sm 1 (by norm_num) c.f c.sf 5 le_rfl).1
  · rw [← mul_assoc]; exact (H6 c.p c.u c.δ (c.hδ.trans l6) c.sm 1 (by norm_num) c.f c.sf 5 le_rfl).2.2

theorem szc_lt (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) : p.szc u F < ⊤ := by
  have h := fun F => (finite p u F 0 0).1
  have h1 := fun F => (p.sN_mono (by norm_num : 1 ≤ 3) (p.h u F)).trans_lt (h F)
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h _, h1 _⟩, h1 _⟩, (finite p u F 0 0).2.2.1⟩

/-! ### The sum over the modes -/

theorem om_two (p : Par fx) (n : ℕ) : om p.Ro p.ri (2 * (n:ℤ)) = p.Ro ^ (2 * n) := by
  unfold om; rw [if_pos (by positivity)]
  exact_mod_cast zpow_natCast p.Ro (2 * n)
theorem mainL_two (p : Par fx) (E : Mu ℝ[X]) (n i k : ℕ) (hi : i < 3) (hk : k < p.N) : p.mainL E (0, i, k) (2 * (n:ℤ)) =
    (((2 * n).choose i : ℝ) * p.ϖ ^ i * p.ν ^ k * (-fx.Λ) ^ n * (PowerSeries.coeff k E).coeff n) • Par.mf fx ^ n := by
  have e : (2 * (n:ℤ)).toNat = 2 * n := by omega
  unfold Par.mainL
  rw [if_pos ⟨rfl, hi, hk, by positivity, even_two_mul _⟩, e, Nat.mul_div_cancel_left n two_pos]
/-- One coefficient of the laws. -/
theorem laws_mode (fx : Fx) : ∃ C : ℝ≥0, 0 < C ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St) (f a : Mu Fld),
    IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl) → ∀ n i k : ℕ, i < 3 → k < p.N →
    let q : Ix := (0, i, k); let j : ℤ := 2 * n
    let b := ((2 * n).choose i : ℝ) * p.ϖ ^ i * p.ν ^ k * (-fx.Λ) ^ n
    (n + 1) * |b * (PowerSeries.coeff k w.E).coeff n| + |b * (PowerSeries.coeff k w.be).coeff n| ≤
      C * (pw 1 j * (|p.h u (mc V (mc po f)) q j ⟨1, by norm_num⟩| + |p.h u (mc po f) q j ⟨1, by norm_num⟩| + ‖p.raw (p.err2 u 3 le_rfl (mc po f)) q j‖
          + intA (p.g1 u w f q j)) + pw 3 j * (|p.h u (mc V (mc po a)) q j ⟨1, by norm_num⟩| + intA (p.g2 u w f a q j))) := by
  obtain ⟨C, hC, HC⟩ := ExB.mode_block_e fx.ht fx.hs fx.hmax
  refine ⟨C.toNNReal, Real.toNNReal_pos.2 hC, fun p u w f a hu n i k hi hk => ?_⟩
  rw [Real.coe_toNNReal _ hC.le]
  intro q j b
  have hjn : ((2 * (n:ℤ) : ℤ) : ℝ) = 2 * n := by push_cast; ring
  set eE := b * (PowerSeries.coeff k w.E).coeff n with heE
  set eb := b * (PowerSeries.coeff k w.be).coeff n with heb
  have m1 : p.mainL w.be q j = eb • Par.mf fx ^ n := mainL_two p _ n i k hi hk
  have m2 : p.mainL w.E q j = eE • Par.mf fx ^ n := mainL_two p _ n i k hi hk
  have m3 : p.mainL (mc (scl fun n => n + 2) w.E) q j = ((n + 2) * eE) • Par.mf fx ^ n := by
    refine (mainL_two p _ n i k hi hk).trans ?_
    rw [coeff_mc, scl_coeff, heE]; congr 1; ring
  set v := p.h u (mc V (mc po f)) q j with hv
  set F := p.h u (mc po f) q j with hF
  set W := p.h u (mc V (mc po a)) q j with hW
  set e2 := p.raw (p.err2 u 3 le_rfl (mc po f)) q j with he2
  have hm : ∀ x ∈ Ioo (0:ℝ) 1, Par.fr (Par.mf fx ^ n) x = (Analytic.M fx.t x / Analytic.M fx.t fx.ρs) ^ n := fun x hx => by
    rw [fr_val _ ⟨x, hx.1.le, hx.2.le⟩]; rfl
  have hGf : ∀ x ∈ Ioo (0:ℝ) 1, Par.fr (Par.Gf fx) x = Analytic.G fx.t x := fun x hx => by
    rw [fr_val _ ⟨x, hx.1.le, hx.2.le⟩]; rfl
  have key := HC n eE eb (Par.fr F) (Par.fr v) (Par.fr W) (Par.fr e2) (Par.fr (p.g1 u w f q j)) (Par.fr (p.g2 u w f a q j)) ‖e2‖
    (fr_cont _).continuousOn (fr_cont _).continuousOn (fr_cont _).continuousOn (fr_cont _).continuousOn (fr_cont _).continuousOn (fr_cont _).continuousOn
    (fun x _ => fr_le _ _)
    (fun x hx => by
      have h := p.ode_F u (mc po f) hu q j x hx
      rw [hjn] at h; exact h)
    (fun x hx => by
      have h := (p.ode_V u 5 f hu q j x hx).1
      have hg : Par.fr (p.g1 u w f q j) x = Par.fr (p.h u (mc po (mc (La 5) f)) q j) x + fx.lam ^ 2 * Par.fr F x - eb * Par.fr (Par.mf fx ^ n) x
          + fx.lam * fx.A * (Par.fr (Par.Gf fx) x * ((n + 2) * eE * Par.fr (Par.mf fx ^ n) x)) + 4 * Par.fr (p.raw (p.err1 u 3 le_rfl 5 f) q j) x := by
        unfold Par.g1; rw [m1, m3]; rfl
      convert h using 1
      rw [hg, hm x hx, hGf x hx]
      show (_ - (n + 2) * fx.lam * fx.A * eE * _ * _ + _ - fx.lam ^ 2 * _ - _) / 4 = _
      push_cast; ring)
    (fun x hx => by
      have h := (p.ode_V u 5 a hu q j x hx).1
      have hg : Par.fr (p.g2 u w f a q j) x = Par.fr (p.h u (mc po (mc (La 5) a)) q j) x - 12 * fx.lam * Par.fr F x
          - 12 * fx.A * (Par.fr (Par.Gf fx) x * (eE * Par.fr (Par.mf fx ^ n) x)) + 4 * Par.fr (p.raw (p.err1 u 3 le_rfl 5 a) q j) x := by
        unfold Par.g2; rw [m2]; rfl
      convert h using 1
      rw [hg, hm x hx, hGf x hx]
      show (12 * fx.lam * _ + 12 * fx.A * eE * _ * _ + _ - _) / 4 = _
      push_cast; ring)
  rw [fr_one, fr_one, fr_one] at key
  have hj' : |((j:ℤ):ℝ)| = 2 * n := by rw [show ((j:ℤ):ℝ) = 2 * n from hjn]; exact abs_of_nonneg (by positivity)
  have p1 : Real.sqrt (n + 1) ≤ pw 1 j := by
    unfold pw; rw [pow_one, hj']; exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have p3 : ((n:ℝ) + 1) * Real.sqrt (n + 1) ≤ pw 3 j := by
    rw [pw_three, hj', mul_comm]
    exact mul_le_mul p1 (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity) (Par.pw_pos 1 j).le
  have i1 : ∫ ρ in (0:ℝ)..1, |Par.fr (p.g1 u w f q j) ρ| = intA (p.g1 u w f q j) := rfl
  have i2 : ∫ ρ in (0:ℝ)..1, |Par.fr (p.g2 u w f a q j) ρ| = intA (p.g2 u w f a q j) := rfl
  have h1 := (intA_laws.1 (p.g1 u w f q j)).1
  have h2 := (intA_laws.1 (p.g2 u w f a q j)).1
  rw [i1, i2] at key
  refine key.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_right p3 (by positivity))) hC.le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right p1 (by positivity))
  ring

theorem choose_sum (n : ℕ) (ϖ : ℝ) (h : 0 ≤ ϖ) : (1 + n * ϖ) ^ 2 ≤ ∑ i ∈ Finset.range 3, ((2 * n).choose i : ℝ) * ϖ ^ i := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_choose_two]
  push_cast
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.2 h1)) (sq_nonneg ϖ)]

/-- The sum over the coefficients of the laws. -/
theorem laws_sum (p : Par fx) (w : St) (C : ℝ≥0) (v F e2 g1 W g2 : Par.Cf)
    (H : ∀ n i k : ℕ, i < 3 → k < p.N → (n + 1) * |((2 * n).choose i : ℝ) * p.ϖ ^ i * p.ν ^ k * (-fx.Λ) ^ n * (PowerSeries.coeff k w.E).coeff n| +
      |((2 * n).choose i : ℝ) * p.ϖ ^ i * p.ν ^ k * (-fx.Λ) ^ n * (PowerSeries.coeff k w.be).coeff n| ≤
      C * (pw 1 (2 * (n:ℤ)) * (|v (0, i, k) (2 * (n:ℤ)) ⟨1, by norm_num⟩| + |F (0, i, k) (2 * (n:ℤ)) ⟨1, by norm_num⟩| + ‖e2 (0, i, k) (2 * (n:ℤ))‖
          + intA (g1 (0, i, k) (2 * (n:ℤ)))) + pw 3 (2 * (n:ℤ)) * (|W (0, i, k) (2 * (n:ℤ)) ⟨1, by norm_num⟩| + intA (g2 (0, i, k) (2 * (n:ℤ)))))) :
    p.lN 2 w.E + p.lN 0 w.be ≤ C * (p.eN 1 v + p.eN 1 F + p.sN 1 e2 + p.iN 1 g1 + p.eN 3 W + p.iN 3 g2) := by
  let G : Ix → ℤ → ℝ≥0∞ := fun q j => ENNReal.ofReal (om p.Ro p.ri j * pw 1 j * |v q j ⟨1, by norm_num⟩|) + ENNReal.ofReal (om p.Ro p.ri j * pw 1 j * |F q j ⟨1, by norm_num⟩|)
    + ENNReal.ofReal (om p.Ro p.ri j * pw 1 j * ‖e2 q j‖) + ENNReal.ofReal (om p.Ro p.ri j * pw 1 j * intA (g1 q j))
    + ENNReal.ofReal (om p.Ro p.ri j * pw 3 j * |W q j ⟨1, by norm_num⟩|) + ENNReal.ofReal (om p.Ro p.ri j * pw 3 j * intA (g2 q j))
  have hG : ∑' (q : Ix) (j : ℤ), G q j = p.eN 1 v + p.eN 1 F + p.sN 1 e2 + p.iN 1 g1 + p.eN 3 W + p.iN 3 g2 := by
    simp only [G, ENNReal.tsum_add]; rfl
  have hGr : ∀ q j, ENNReal.ofReal (om p.Ro p.ri j * (pw 1 j * (|v q j ⟨1, by norm_num⟩| + |F q j ⟨1, by norm_num⟩| + ‖e2 q j‖ + intA (g1 q j))
      + pw 3 j * (|W q j ⟨1, by norm_num⟩| + intA (g2 q j)))) = G q j := fun q j => by
    have w1 := p.w_nonneg 1 j; have w3 := p.w_nonneg 3 j
    have i1 := (intA_laws.1 (g1 q j)).1; have i2 := (intA_laws.1 (g2 q j)).1
    have t1 := mul_nonneg w1 (abs_nonneg (v q j ⟨1, by norm_num⟩)); have t2 := mul_nonneg w1 (abs_nonneg (F q j ⟨1, by norm_num⟩))
    have t3 := mul_nonneg w1 (norm_nonneg (e2 q j)); have t4 := mul_nonneg w1 i1
    have t5 := mul_nonneg w3 (abs_nonneg (W q j ⟨1, by norm_num⟩)); have t6 := mul_nonneg w3 i2
    simp only [G]
    rw [← ENNReal.ofReal_add t1 t2, ← ENNReal.ofReal_add (by positivity) t3, ← ENNReal.ofReal_add (by positivity) t4,
      ← ENNReal.ofReal_add (by positivity) t5, ← ENNReal.ofReal_add (by positivity) t6]
    congr 1; ring
  rw [← hG]
  have hΛ := Λnn fx
  have hRo := p.Ro_pos.le
  -- one `n`
  have h1 : ∀ n : ℕ, ENNReal.ofReal ((fx.Λ * p.Ro ^ 2) ^ n * pw 2 n * (1 + n * p.ϖ) ^ 2 * ∑ k ∈ Finset.range p.N, p.ν ^ k * |(PowerSeries.coeff k w.E).coeff n|) +
      ENNReal.ofReal ((fx.Λ * p.Ro ^ 2) ^ n * pw 0 n * (1 + n * p.ϖ) ^ 2 * ∑ k ∈ Finset.range p.N, p.ν ^ k * |(PowerSeries.coeff k w.be).coeff n|) ≤
      ∑ x ∈ Finset.range p.N ×ˢ Finset.range 3, C * G (0, x.2, x.1) (2 * (n:ℤ)) := fun n => by
    have hw : pw 2 (n:ℤ) = n + 1 := by
      unfold pw; rw [Real.sq_sqrt (by positivity)]; simp [add_comm]
    have hw0 : pw 0 (n:ℤ) = 1 := pow_zero _
    rw [hw, hw0]
    have s1 : ∀ E : Mu ℝ[X], 0 ≤ ∑ k ∈ Finset.range p.N, p.ν ^ k * |(PowerSeries.coeff k E).coeff n| := fun E =>
      Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg p.νnn _) (abs_nonneg _)
    have hϖ := p.ϖpos.le; have hν := p.νnn
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (s1 _)) (mul_nonneg (by positivity) (s1 _))]
    calc _ ≤ ENNReal.ofReal (∑ x ∈ Finset.range p.N ×ˢ Finset.range 3, C * (om p.Ro p.ri (2 * (n:ℤ)) *
          (pw 1 (2 * (n:ℤ)) * (|v (0, x.2, x.1) (2 * (n:ℤ)) ⟨1, by norm_num⟩| + |F (0, x.2, x.1) (2 * (n:ℤ)) ⟨1, by norm_num⟩| + ‖e2 (0, x.2, x.1) (2 * (n:ℤ))‖
          + intA (g1 (0, x.2, x.1) (2 * (n:ℤ)))) + pw 3 (2 * (n:ℤ)) * (|W (0, x.2, x.1) (2 * (n:ℤ)) ⟨1, by norm_num⟩| + intA (g2 (0, x.2, x.1) (2 * (n:ℤ))))))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          refine le_trans (b := ∑ x ∈ Finset.range p.N ×ˢ Finset.range 3, p.Ro ^ (2 * n) * ((n + 1) * |((2 * n).choose x.2 : ℝ) * p.ϖ ^ x.2 * p.ν ^ x.1 * (-fx.Λ) ^ n * (PowerSeries.coeff x.1 w.E).coeff n| +
              |((2 * n).choose x.2 : ℝ) * p.ϖ ^ x.2 * p.ν ^ x.1 * (-fx.Λ) ^ n * (PowerSeries.coeff x.1 w.be).coeff n|)) ?_ (Finset.sum_le_sum fun x hx => ?_)
          · have hab : ∀ i k (y : ℝ), |((2 * n).choose i : ℝ) * p.ϖ ^ i * p.ν ^ k * (-fx.Λ) ^ n * y| = ((2 * n).choose i : ℝ) * p.ϖ ^ i * (p.ν ^ k * fx.Λ ^ n * |y|) := fun i k y => by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_of_nonneg hΛ, abs_of_nonneg hϖ, abs_of_nonneg hν, Nat.abs_cast]; ring
            simp only [hab]
            rw [Finset.sum_product]
            have e : ∀ k, ∑ i ∈ Finset.range 3, p.Ro ^ (2 * n) * ((n + 1) * (((2 * n).choose i : ℝ) * p.ϖ ^ i * (p.ν ^ k * fx.Λ ^ n * |(PowerSeries.coeff k w.E).coeff n|))
                + ((2 * n).choose i : ℝ) * p.ϖ ^ i * (p.ν ^ k * fx.Λ ^ n * |(PowerSeries.coeff k w.be).coeff n|)) =
                (∑ i ∈ Finset.range 3, ((2 * n).choose i : ℝ) * p.ϖ ^ i) * ((fx.Λ * p.Ro ^ 2) ^ n * ((n + 1) * (p.ν ^ k * |(PowerSeries.coeff k w.E).coeff n|) + p.ν ^ k * |(PowerSeries.coeff k w.be).coeff n|)) := fun k => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_pow, ← pow_mul]; ring
            simp only [e]
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
            have h2 := mul_le_mul_of_nonneg_right (choose_sum n p.ϖ hϖ) (mul_nonneg (pow_nonneg (mul_nonneg hΛ (sq_nonneg p.Ro)) n)
              (add_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ n + 1) (s1 w.E)) (s1 w.be)))
            refine le_trans (le_of_eq ?_) h2
            ring
          · obtain ⟨h3, h4⟩ := Finset.mem_product.1 hx
            have h5 := mul_le_mul_of_nonneg_left (H n x.2 x.1 (Finset.mem_range.1 h4) (Finset.mem_range.1 h3)) (pow_nonneg hRo (2 * n))
            rw [om_two]
            exact h5.trans_eq (by ring)
      _ = ∑ x ∈ Finset.range p.N ×ˢ Finset.range 3, C * G (0, x.2, x.1) (2 * (n:ℤ)) := by
          have hn0 : ∀ q (j : ℤ), 0 ≤ om p.Ro p.ri j * (pw 1 j * (|v q j ⟨1, by norm_num⟩| + |F q j ⟨1, by norm_num⟩| + ‖e2 q j‖ + intA (g1 q j))
              + pw 3 j * (|W q j ⟨1, by norm_num⟩| + intA (g2 q j))) := fun q j => by
            have := (p.om_pos j).le; have := (Par.pw_pos 1 j).le; have := (Par.pw_pos 3 j).le
            have := (intA_laws.1 (g1 q j)).1; have := (intA_laws.1 (g2 q j)).1; positivity
          rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg C.coe_nonneg (hn0 _ _)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [ENNReal.ofReal_mul C.coe_nonneg, hGr, ENNReal.ofReal_coe_nnreal]
  unfold Par.lN
  rw [← ENNReal.tsum_add]
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  have h2 : ∀ x : ℕ × ℕ, ∑' n : ℕ, C * G (0, x.2, x.1) (2 * (n:ℤ)) ≤ C * ∑' j, G (0, x.2, x.1) j := fun x => by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => 2 * (n:ℤ)) (fun a b h => by simp only at h; omega) _) _
  refine (Finset.sum_le_sum fun x _ => h2 x).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  let em : ℕ × ℕ ↪ Ix := ⟨fun x => (0, x.2, x.1), fun a b h => by
    have h3 := congrArg (fun q : Ix => q.2.1) h; have h4 := congrArg (fun q : Ix => q.2.2) h
    exact Prod.ext h4 h3⟩
  have h3 := Finset.sum_map (Finset.range p.N ×ˢ Finset.range 3) em (fun q => ∑' j, G q j)
  exact (le_of_eq h3.symm).trans (ENNReal.sum_le_tsum _)

end Block

/-- `mode_block_e` on every coefficient of `κ^. μ^k ς^{2n}`, summed. The part with `b ≥ a` does not vanish at the end of
the path, therefore its value there is on the right side; `restr_neg` bounds it if `f` vanishes on `S`. -/
theorem laws_raw (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ u → ∀ f a : Mu Fld,
    SymN p.N f → SymN p.N a →
    p.lN 2 w.E + p.lN 0 w.be ≤ C * (p.eN 1 (p.h u (mc V (mc po f))) + p.eN 1 (p.h u (mc po f))
      + p.sN 1 (p.raw (p.err2 u 3 le_rfl (mc po f)))
      + p.iN 1 (p.g1 u w f) + p.eN 3 (p.h u (mc V (mc po a))) + p.iN 3 (p.g2 u w f a)) := by
  obtain ⟨C0, δ, hδ, H⟩ := err_coeff fx
  obtain ⟨C, hC, HC⟩ := Block.laws_mode fx
  refine ⟨C, δ, hδ, fun p u w sm f a _ _ => ?_⟩
  exact Block.laws_sum p w C _ _ _ _ _ _ fun n i k hi hk => HC p u w f a (H p u sm).1 n i k hi hk

namespace Block

/-! ### The sources -/

theorem fn_mul_raw (p : Par fx) (g : CI) (f : p.PA 3 le_rfl) (q : Ix) (j : ℤ) : p.raw (p.fn 3 le_rfl g * f) q j = g * p.raw f q j := by
  show ((p.fn 3 le_rfl g * f).co q).co j = g * (f.co q).co j
  by_cases h : live p.N q
  · have h0 : live p.N (0, 0, 0) := ⟨by norm_num, p.Npos⟩
    rw [Tr.co_mul _ _ _ h, Finset.sum_eq_single ((0, 0, 0), q)]
    · show ((if ((0, 0, 0) : Ix) = (0, 0, 0) ∧ live p.N (0, 0, 0) then LA.sgl 0 g else 0 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) * f.co q).co j = _
      rw [if_pos ⟨rfl, h0⟩, LA.co_mul, tsum_eq_single 0]
      · unfold LA.sgl; simp
      · intro i hi; unfold LA.sgl; simp [hi]
    · intro x hx hne
      show (if x.1 = (0, 0, 0) ∧ live p.N x.1 then LA.sgl 0 g else 0 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) * f.co x.2 = 0
      rw [if_neg, zero_mul]
      rintro ⟨h1, -⟩
      refine hne (Prod.ext h1 ?_)
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [h1] at this
      exact (zero_add x.2).symm.trans this
    · intro hx; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add q)) hx
  · rw [(p.fn 3 le_rfl g * f).van q h, f.van q h]; exact (mul_zero g).symm
theorem iN_fmul (p : Par fx) (a : ℕ) (g : CI) (c : Par.Cf) : p.iN a (fun q j => g * c q j) ≤ ‖g‖₊ * p.iN a c := by
  unfold Par.iN
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [show ((‖g‖₊ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ‖g‖ from (ofReal_norm_eq_enorm g).symm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (intA_laws.2.2.2 g (c q j)).1 (p.w_nonneg a j)
  exact this.trans_eq (by ring)

/-- `χ₀ E(s)` against its leading part. -/
def dchi (p : Par fx) (u : Pth p.toRd) (w : St) (E : Mu ℝ[X]) : Par.Cf := fun q j =>
  p.h u (K0 fx.b.ch * cpl E w.s) q j - fx.A • (Par.Gf fx * p.mainL E q j)
theorem chi_law (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ u → p.Adp u w → p.eta u w ≤ δ → ∀ a ≤ 2, ∀ E,
    p.iN (a + 1) (dchi p u w E) ≤ C * ((p.eta u w + ENNReal.ofReal (Real.sqrt p.ϖ)) * p.lN a E) := by
  obtain ⟨C1, d1, hd1, H1⟩ := law_path fx
  obtain ⟨C2, d2, hd2, H2⟩ := chi0 fx
  refine ⟨C2 * C1 + ‖fx.A • Par.Gf fx‖₊ * C1, min d1 d2, by positivity, fun p u w sm adp he a ha E => ?_⟩
  obtain ⟨-, h1, h2⟩ := H1 p u w (sm.mono (min_le_left _ _)) adp (he.trans (by exact_mod_cast min_le_left _ _)) E
  obtain ⟨-, -, h3⟩ := H2 p u (sm.mono (min_le_right _ _))
  have e : dchi p u w E = p.raw ((p.ph u 3 le_rfl (K0 fx.b.ch) - p.fn 3 le_rfl (fx.A • Par.Gf fx)) * p.ph u 3 le_rfl (cpl E w.s))
      + fun q j => (fx.A • Par.Gf fx) * (p.h u (cpl E w.s) - p.mainL E) q j := by
    funext q j
    show p.h u (K0 fx.b.ch * cpl E w.s) q j - fx.A • (Par.Gf fx * p.mainL E q j) = p.raw _ q j + (fx.A • Par.Gf fx) * (p.h u (cpl E w.s) q j - p.mainL E q j)
    rw [p.h_mul, sub_mul, p.raw_sub]
    show _ = p.raw _ q j - p.raw (p.fn 3 le_rfl (fx.A • Par.Gf fx) * p.ph u 3 le_rfl (cpl E w.s)) q j + _
    rw [fn_mul_raw]
    show _ = _ - (fx.A • Par.Gf fx) * p.h u (cpl E w.s) q j + _
    rw [mul_sub, smul_mul_assoc, smul_mul_assoc]; abel
  have hz : p.pN u + ENNReal.ofReal p.ϖ ≤ p.eta u w + ENNReal.ofReal (Real.sqrt p.ϖ) := by
    unfold Par.eta
    calc _ ≤ p.pN u + ENNReal.ofReal p.ϖ + (ENNReal.ofReal p.Ro⁻¹ + ENNReal.ofReal (p.ϖ⁻¹ ^ 2) * p.szc u (w.dch fx) + ENNReal.ofReal (Real.sqrt p.ϖ)) := le_self_add
      _ = _ := by ring
  rw [e]
  refine (p.iN_add _ _ _).trans ?_
  calc _ ≤ C2 * (p.eta u w + ENNReal.ofReal (Real.sqrt p.ϖ)) * (C1 * p.lN a E) +
        ‖fx.A • Par.Gf fx‖₊ * (C1 * (p.eta u w + ENNReal.ofReal (Real.sqrt p.ϖ)) * p.lN a E) := by
        refine add_le_add ?_ ((iN_fmul p _ _ _).trans (mul_le_mul_right (h2 a ha) _))
        refine (sN_mul p (a + 1) (by omega) _ _).2.1.trans (mul_le_mul' ((p.sN_mono (by omega) _).trans (h3.trans (mul_le_mul_right hz _))) (h1 a ha))
    _ = _ := by push_cast; ring

namespace Cx

variable {δ0 : ℝ≥0} (c : Cx fx δ0)

def z : ℝ≥0∞ := c.p.eta c.u c.w + ENNReal.ofReal (Real.sqrt c.p.ϖ)
def S : ℝ≥0∞ := c.L + c.sf0 + c.sa0
def bW : ℝ≥0∞ := ‖c.p.bd c.u 3 (by norm_num) (mc V c.a)‖ₑ + ‖c.p.bd c.u 3 (by norm_num) c.a‖ₑ
theorem S_ge : c.L ≤ c.S ∧ c.sf0 ≤ c.S ∧ c.sa0 ≤ c.S := ⟨le_self_add.trans le_self_add, le_add_self.trans le_self_add, le_add_self⟩

end Cx

/-- `δ` is not larger than `η`. -/
abbrev Cy (fx : Fx) (δ0 : ℝ≥0) := {c : Cx fx δ0 // (c.δ : ℝ≥0∞) ≤ c.p.eta c.u c.w}
theorem small_dom {ι : Type*} {t z S g φ : ι → ℝ≥0∞} (h1 : ∀ i, t i ≤ 1) (h2 : ∀ i, t i ≤ z i) (H : Dom φ (fun i => S i + g i)) :
    Dom (fun i => t i * φ i) (fun i => g i + z i * S i) := by
  obtain ⟨C, hC⟩ := H
  refine ⟨C, fun i => (mul_le_mul_right (hC i) _).trans ?_⟩
  calc _ = C * (t i * g i + t i * S i) := by ring
    _ ≤ _ := mul_le_mul_right (add_le_add (mul_le_of_le_one_left' (h1 i)) (mul_le_mul_left (h2 i) _)) _
theorem Ro_le_eta (p : Par fx) (u : Pth p.toRd) (w : St) : ENNReal.ofReal p.Ro⁻¹ ≤ p.eta u w := le_self_add.trans (le_self_add.trans le_self_add)

/-- `Lap₅ a`, on the path and in the core. -/
theorem lap_a (fx : Fx) : ∃ δ0 : ℝ≥0, 0 < δ0 ∧ ∀ δ1 ≤ δ0,
    Dom (fun c : Cx fx δ1 => c.p.iN 3 (c.p.h c.u (mc (La 5) c.a)) + ‖c.p.co (mc (La 5) c.a)‖ₑ) (fun c => c.L + c.sf0 + c.g2) := by
  obtain ⟨δ0, h0, H⟩ := laws_dom fx
  refine ⟨δ0, h0, fun δ1 hδ => ?_⟩
  obtain ⟨-, -, ⟨C1, h1⟩, ⟨C2, h2⟩⟩ := H δ1 hδ
  refine ⟨1 + C1 + C2 + 2 * ‖12 * fx.lam‖₊, fun c => ?_⟩
  have h3 : c.p.iN 3 (c.p.h c.u (cF (12 * fx.lam) * c.f)) ≤ ‖12 * fx.lam‖₊ * c.sf0 := by
    rw [cF_mul, c.p.h_smul, c.p.iN_smul, ← Real.enorm_eq_ofReal_abs, enorm_eq_nnnorm]
    exact mul_le_mul_right ((c.p.iN_le_sN _ _).trans (sf0_ge c).1) _
  have h4 : ‖c.p.co (cF (12 * fx.lam) * c.f)‖ₑ ≤ ‖12 * fx.lam‖₊ * c.sf0 := by
    rw [cF_mul, map_smul, enorm_smul, enorm_eq_nnnorm (12 * fx.lam)]
    exact mul_le_mul_right ((c.p.co_le_K _).1.trans (sf0_ge c).2) _
  beta_reduce
  rw [G2_eq c.w c.f c.a, c.p.h_add, c.p.h_add, map_add, map_add]
  calc _ ≤ (c.p.iN 3 (c.p.h c.u (c.w.G2 fx c.f c.a)) + ‖12 * fx.lam‖₊ * c.sf0 + C1 * c.L) + (‖c.p.co (c.w.G2 fx c.f c.a)‖ₑ + ‖12 * fx.lam‖₊ * c.sf0 + C2 * c.L) :=
        add_le_add ((c.p.iN_add 3 _ _).trans (add_le_add ((c.p.iN_add 3 _ _).trans (add_le_add le_rfl h3)) (h1 c)))
          ((enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add le_rfl h4)) (h2 c)))
    _ = c.g2 + 2 * ‖12 * fx.lam‖₊ * c.sf0 + (C1 + C2) * c.L := by unfold Cx.g2; ring
    _ ≤ c.g2 + 2 * ‖12 * fx.lam‖₊ * c.sf0 + (C1 + C2) * c.L + ((C1 + C2 + 2 * ‖12 * fx.lam‖₊) * c.g2 + (1 + C1 + C2) * c.sf0 + (1 + 2 * ‖12 * fx.lam‖₊) * c.L) := le_self_add
    _ = _ := by push_cast; ring

/-- The two sources, bounded by the data and small multiples of the size. -/
theorem src_dom (fx : Fx) : ∃ δ0 : ℝ≥0, 0 < δ0 ∧ δ0 ≤ 1 ∧ ∀ δ1 ≤ δ0,
    Dom (fun c : Cy fx δ1 => c.1.p.iN 1 (c.1.p.g1 c.1.u c.1.w c.1.f)) (fun c => c.1.g1 + c.1.z * c.1.S) ∧
    Dom (fun c : Cy fx δ1 => c.1.p.iN 3 (c.1.p.g2 c.1.u c.1.w c.1.f c.1.a)) (fun c => c.1.g2 + c.1.z * c.1.S) := by
  obtain ⟨C1, d1, hd1, H1⟩ := po_bounds fx
  obtain ⟨C2, d2, hd2, H2⟩ := law_path fx
  obtain ⟨C3, d3, hd3, H3⟩ := chi_law fx
  obtain ⟨d4, hd4, H4⟩ := lap_f fx
  obtain ⟨d5, hd5, H5⟩ := lap_a fx
  obtain ⟨C6, d6, hd6, H6⟩ := err_bounds fx
  refine ⟨min (min (min d1 d2) (min d3 d4)) (min d5 d6) ⊓ 1, by positivity, inf_le_right, fun δ0 hδ0 => ?_⟩
  simp only [le_inf_iff] at hδ0
  obtain ⟨⟨⟨⟨l1, l2⟩, l3, l4⟩, l5, l6⟩, l0⟩ := hδ0
  have δle : ∀ c : Cy fx δ0, (c.1.δ : ℝ≥0∞) ≤ 1 := fun c => le_one le_rfl c.1.hδ l0
  have Rle : ∀ c : Cy fx δ0, ENNReal.ofReal c.1.p.Ro⁻¹ ≤ 1 := fun c => (inv_Ro_le c.1.sm).trans (δle c)
  have δz : ∀ c : Cy fx δ0, (c.1.δ : ℝ≥0∞) ≤ c.1.z := fun c => c.2.trans le_self_add
  have Rz : ∀ c : Cy fx δ0, ENNReal.ofReal c.1.p.Ro⁻¹ ≤ c.1.z := fun c => (Ro_le_eta _ _ _).trans le_self_add
  -- the ingredients
  have k1 : Dom (fun c : Cy fx δ0 => c.1.p.iN 1 (c.1.p.h c.1.u (mc (La 5) c.1.f)) + ‖c.1.p.co (mc (La 5) c.1.f)‖ₑ) (fun c => c.1.S + c.1.g1) :=
    ((H4 δ0 l4).2.comp Subtype.val).trans (Dom.of_le fun c => by
      calc c.1.L + c.1.g1 + c.1.sf0 = (c.1.L + c.1.sf0) + c.1.g1 := by ring
        _ ≤ _ := add_le_add le_self_add le_rfl)
  have k2 : Dom (fun c : Cy fx δ0 => c.1.p.iN 3 (c.1.p.h c.1.u (mc (La 5) c.1.a)) + ‖c.1.p.co (mc (La 5) c.1.a)‖ₑ) (fun c => c.1.S + c.1.g2) :=
    ((H5 δ0 l5).comp Subtype.val).trans (Dom.of_le fun c => add_le_add le_self_add le_rfl)
  have po1 : ∀ (c : Cy fx δ0) (a : ℕ), a ≤ 3 → ∀ F, c.1.p.iN a (c.1.p.h c.1.u F - c.1.p.h c.1.u (mc po F)) ≤ C1 * (ENNReal.ofReal c.1.p.Ro⁻¹ * ‖c.1.p.co F‖ₑ) :=
    fun c a ha F => ((H1 c.1.p c.1.u (c.1.sm.mono (c.1.hδ.trans l1)) a ha F).2.2.2.2).trans_eq (mul_assoc _ _ _)
  have lw : ∀ (c : Cy fx δ0) E, c.1.p.iN 1 (c.1.p.h c.1.u (cpl E c.1.w.s) - c.1.p.mainL E) ≤ C2 * (c.1.z * c.1.p.lN 0 E) := fun c E =>
    ((H2 c.1.p c.1.u c.1.w (c.1.sm.mono (c.1.hδ.trans l2)) c.1.adp (c.1.eta.trans (by exact_mod_cast l2)) E).2.2 0 (by norm_num)).trans_eq (mul_assoc _ _ _)
  have cw : ∀ (c : Cy fx δ0) a, a ≤ 2 → ∀ E, c.1.p.iN (a + 1) (dchi c.1.p c.1.u c.1.w E) ≤ C3 * (c.1.z * c.1.p.lN a E) := fun c a ha E =>
    H3 c.1.p c.1.u c.1.w (c.1.sm.mono (c.1.hδ.trans l3)) c.1.adp (c.1.eta.trans (by exact_mod_cast l3)) a ha E
  have zS : ∀ {g φ : Cy fx δ0 → ℝ≥0∞}, Dom φ (fun c => c.1.S) → Dom (fun c => c.1.z * φ c) (fun c => g c + c.1.z * c.1.S) := fun H => (H.mulc _).inr
  constructor
  · -- g1
    have hle : ∀ c : Cy fx δ0, c.1.p.iN 1 (c.1.p.g1 c.1.u c.1.w c.1.f) ≤ c.1.g1 + C1 * (ENNReal.ofReal c.1.p.Ro⁻¹ * ‖c.1.p.co (mc (La 5) c.1.f)‖ₑ)
        + ‖fx.lam ^ 2‖₊ * (C1 * (ENNReal.ofReal c.1.p.Ro⁻¹ * ‖c.1.p.co c.1.f‖ₑ)) + C2 * (c.1.z * c.1.p.lN 0 c.1.w.be)
        + ‖fx.lam‖₊ * (C3 * (c.1.z * (2 * c.1.p.lN 2 c.1.w.E)))
        + 4 * (C6 * (c.1.δ * (c.1.p.iN 1 (c.1.p.h c.1.u (mc (La 5) c.1.f)) + ‖c.1.p.co (mc (La 5) c.1.f)‖ₑ + c.1.p.iN 1 (c.1.p.h c.1.u (mc V c.1.f))
          + c.1.p.iN 1 (c.1.p.h c.1.u (mc Vb c.1.f)) + c.1.p.K c.1.f))) := fun c => by
      obtain ⟨⟨p, u, w, δ, f, a, hδ, sm, adp, eta, co, sf, sa, vs⟩, hc⟩ := c
      have e : p.g1 u w f = p.h u (w.G1 fx f) - (p.h u (mc (La 5) f) - p.h u (mc po (mc (La 5) f))) - (fx.lam ^ 2) • (p.h u f - p.h u (mc po f))
          + (p.h u (cpl w.be w.s) - p.mainL w.be) - fx.lam • dchi p u w (mc (scl fun n => n + 2) w.E) + (4:ℝ) • p.raw (p.err1 u 3 le_rfl 5 f) := by
        have h1 : p.h u (w.G1 fx f) = p.h u (mc (La 5) f) + (fx.lam ^ 2) • p.h u f - p.h u (cpl w.be w.s)
            + fx.lam • p.h u (K0 fx.b.ch * cpl (mc (scl fun n => n + 2) w.E) w.s) := by
          unfold St.G1; rw [mul_assoc (cF fx.lam), cF_mul, cF_mul, p.h_add, p.h_sub, p.h_add, p.h_smul, p.h_smul]
        rw [h1]
        funext q j; ext x
        simp only [Par.g1, dchi, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
          ContinuousMap.mul_apply, smul_eq_mul]
        ring
      show p.iN 1 (p.g1 u w f) ≤ _
      rw [e]
      refine (p.iN_add 1 _ _).trans (add_le_add ((p.iN_sub 1 _ _).trans (add_le_add ((p.iN_add 1 _ _).trans (add_le_add ((p.iN_sub 1 _ _).trans
        (add_le_add ((p.iN_sub 1 _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)) ?_)
      · exact le_self_add
      · exact po1 ⟨⟨p, u, w, δ, f, a, hδ, sm, adp, eta, co, sf, sa, vs⟩, hc⟩ 1 (by norm_num) _
      · rw [p.iN_smul, ← Real.enorm_eq_ofReal_abs, enorm_eq_nnnorm]
        exact mul_le_mul_right (po1 ⟨⟨p, u, w, δ, f, a, hδ, sm, adp, eta, co, sf, sa, vs⟩, hc⟩ 1 (by norm_num) _) _
      · exact lw ⟨⟨p, u, w, δ, f, a, hδ, sm, adp, eta, co, sf, sa, vs⟩, hc⟩ _
      · rw [p.iN_smul, ← Real.enorm_eq_ofReal_abs, enorm_eq_nnnorm]
        refine mul_le_mul_right ((cw ⟨⟨p, u, w, δ, f, a, hδ, sm, adp, eta, co, sf, sa, vs⟩, hc⟩ 0 (by norm_num) _).trans ?_) _
        exact mul_le_mul_right (mul_le_mul_right (lN_two p _).1 _) _
      · rw [p.iN_smul]
        refine mul_le_mul' (by norm_num) (((H6 p u δ (hδ.trans l6) sm 1 (by norm_num) f sf 5 le_rfl).1).trans_eq (mul_assoc _ _ _))
    have t1 := small_dom Rle Rz ((Dom.of_le fun c => le_add_self).trans k1)
    have t2 := small_dom (φ := fun c : Cy fx δ0 => ‖c.1.p.co c.1.f‖ₑ) (S := fun c => c.1.S) (g := fun c => c.1.g1) Rle Rz
      (Dom.of_le fun c => ((c.1.p.co_le_K _).1.trans ((sf0_ge c.1).2.trans c.1.S_ge.2.1)).trans le_self_add)
    have t3 := zS (g := fun c => c.1.g1) (φ := fun c => c.1.p.lN 0 c.1.w.be) (Dom.of_le fun c => (le_add_self : _ ≤ c.1.L).trans c.1.S_ge.1)
    have t4 := zS (g := fun c => c.1.g1) (φ := fun c => 2 * c.1.p.lN 2 c.1.w.E) ⟨2, fun c => mul_le_mul_right ((le_self_add : _ ≤ c.1.L).trans c.1.S_ge.1) _⟩
    have t5 := small_dom δle δz (((k1.add (Dom.of_le (f := fun c : Cy fx δ0 => c.1.p.iN 1 (c.1.p.h c.1.u (mc V c.1.f))) fun c =>
        ((c.1.p.iN_le_sN _ _).trans (show _ ≤ c.1.sf0 from le_add_self.trans (le_self_add.trans le_self_add))).trans (c.1.S_ge.2.1.trans le_self_add))).add
        (Dom.of_le (f := fun c : Cy fx δ0 => c.1.p.iN 1 (c.1.p.h c.1.u (mc Vb c.1.f))) fun c =>
        ((c.1.p.iN_le_sN _ _).trans (show _ ≤ c.1.sf0 from le_add_self.trans le_self_add)).trans (c.1.S_ge.2.1.trans le_self_add))).add
        (Dom.of_le (f := fun c : Cy fx δ0 => c.1.p.K c.1.f) fun c => (sf0_ge c.1).2.trans (c.1.S_ge.2.1.trans le_self_add)))
    exact Dom.le hle (((((Dom.inl .refl).add (t1.cmul C1)).add ((t2.cmul C1).cmul _)).add (t3.cmul C2)).add ((t4.cmul C3).cmul _) |>.add ((t5.cmul C6).cmul 4))
  · -- g2
    have hle : ∀ c : Cy fx δ0, c.1.p.iN 3 (c.1.p.g2 c.1.u c.1.w c.1.f c.1.a) ≤ c.1.g2 + C1 * (ENNReal.ofReal c.1.p.Ro⁻¹ * ‖c.1.p.co (mc (La 5) c.1.a)‖ₑ)
        + ‖12 * fx.lam‖₊ * (C1 * (ENNReal.ofReal c.1.p.Ro⁻¹ * ‖c.1.p.co c.1.f‖ₑ)) + 12 * (C3 * (c.1.z * c.1.p.lN 2 c.1.w.E))
        + 4 * (C6 * (c.1.δ * (c.1.p.iN 3 (c.1.p.h c.1.u (mc (La 5) c.1.a)) + ‖c.1.p.co (mc (La 5) c.1.a)‖ₑ + c.1.p.iN 3 (c.1.p.h c.1.u (mc V c.1.a))
          + c.1.p.iN 3 (c.1.p.h c.1.u (mc Vb c.1.a)) + c.1.p.K c.1.a))) := fun c => by
      obtain ⟨⟨p, u, w, δ, f, a, hδ, sm, adp, eta, co, sf, sa, vs⟩, hc⟩ := c
      have e : p.g2 u w f a = p.h u (w.G2 fx f a) - (p.h u (mc (La 5) a) - p.h u (mc po (mc (La 5) a))) + (12 * fx.lam) • (p.h u f - p.h u (mc po f))
          + (12:ℝ) • dchi p u w w.E + (4:ℝ) • p.raw (p.err1 u 3 le_rfl 5 a) := by
        have h1 : p.h u (w.G2 fx f a) = p.h u (mc (La 5) a) - (12 * fx.lam) • p.h u f - (12:ℝ) • p.h u (K0 fx.b.ch * cpl w.E w.s) := by
          unfold St.G2; rw [mul_assoc (cF 12), cF_mul, cF_mul, p.h_sub, p.h_sub, p.h_smul, p.h_smul]
        rw [h1]
        funext q j; ext x
        simp only [Par.g2, dchi, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
          ContinuousMap.mul_apply, smul_eq_mul]
        ring
      show p.iN 3 (p.g2 u w f a) ≤ _
      rw [e]
      refine (p.iN_add 3 _ _).trans (add_le_add ((p.iN_add 3 _ _).trans (add_le_add ((p.iN_add 3 _ _).trans (add_le_add ((p.iN_sub 3 _ _).trans
        (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
      · exact le_self_add
      · exact po1 ⟨⟨p, u, w, δ, f, a, hδ, sm, adp, eta, co, sf, sa, vs⟩, hc⟩ 3 le_rfl _
      · rw [p.iN_smul, ← Real.enorm_eq_ofReal_abs, enorm_eq_nnnorm]
        exact mul_le_mul_right (po1 ⟨⟨p, u, w, δ, f, a, hδ, sm, adp, eta, co, sf, sa, vs⟩, hc⟩ 3 le_rfl _) _
      · rw [p.iN_smul]
        exact mul_le_mul' (by norm_num) (cw ⟨⟨p, u, w, δ, f, a, hδ, sm, adp, eta, co, sf, sa, vs⟩, hc⟩ 2 le_rfl _)
      · rw [p.iN_smul]
        refine mul_le_mul' (by norm_num) (((H6 p u δ (hδ.trans l6) sm 3 le_rfl a sa 5 le_rfl).1).trans_eq (mul_assoc _ _ _))
    have t1 := small_dom Rle Rz ((Dom.of_le fun c => le_add_self).trans k2)
    have t2 := small_dom (φ := fun c : Cy fx δ0 => ‖c.1.p.co c.1.f‖ₑ) (S := fun c => c.1.S) (g := fun c => c.1.g2) Rle Rz
      (Dom.of_le fun c => ((c.1.p.co_le_K _).1.trans ((sf0_ge c.1).2.trans c.1.S_ge.2.1)).trans le_self_add)
    have t4 := zS (g := fun c => c.1.g2) (φ := fun c => c.1.p.lN 2 c.1.w.E) (Dom.of_le fun c => (le_self_add : _ ≤ c.1.L).trans c.1.S_ge.1)
    have t5 := small_dom δle δz (((k2.add (Dom.of_le (f := fun c : Cy fx δ0 => c.1.p.iN 3 (c.1.p.h c.1.u (mc V c.1.a))) fun c =>
        ((c.1.p.iN_le_sN _ _).trans (show _ ≤ c.1.sa0 from (le_add_self.trans (le_self_add.trans le_self_add)).trans le_self_add)).trans (c.1.S_ge.2.2.trans le_self_add))).add
        (Dom.of_le (f := fun c : Cy fx δ0 => c.1.p.iN 3 (c.1.p.h c.1.u (mc Vb c.1.a))) fun c =>
        (show _ ≤ c.1.sa0 from (le_add_self.trans le_self_add).trans le_self_add).trans (c.1.S_ge.2.2.trans le_self_add))).add
        (Dom.of_le (f := fun c : Cy fx δ0 => c.1.p.K c.1.a) fun c => (show _ ≤ c.1.sa0 from le_add_self.trans le_self_add).trans (c.1.S_ge.2.2.trans le_self_add)))
    exact Dom.le hle ((((Dom.inl .refl).add (t1.cmul C1)).add ((t2.cmul C1).cmul _)).add ((t4.cmul C3).cmul 12) |>.add ((t5.cmul C6).cmul 4))

/-- The situation of the theorems, with `δ = η`. -/
def toCy {δ0 : ℝ≥0} (p : Par fx) (u : Pth p.toRd) (w : St) (f a : Mu Fld) (adp : p.Adp u w) (he : p.eta u w ≤ δ0)
    (hc : ‖p.co (w.dch fx)‖ₑ ≤ 1) (sf : SymN p.N f) (sa : SymN p.N a) (vs : ∀ k < p.N, VS (PowerSeries.coeff k f)) : Cy fx δ0 :=
  have ht : p.eta u w ≠ ⊤ := (he.trans_lt ENNReal.coe_lt_top).ne
  ⟨{ p := p, u := u, w := w, δ := (p.eta u w).toNNReal, f := f, a := a
     hδ := by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ht]; exact he
     sm := ⟨(ENNReal.ofReal_le_iff_le_toReal ht).1 (Ro_le_eta p u w),
       (ENNReal.ofReal_le_iff_le_toReal ht).1 (le_add_self.trans (le_self_add.trans le_self_add)),
       by rw [ENNReal.coe_toNNReal ht]; exact le_add_self.trans le_self_add⟩
     adp := adp, eta := he, co := hc, sf := sf, sa := sa, vs := vs }, (ENNReal.coe_toNNReal ht).le⟩

theorem sz3_lt (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) : p.sz3 u F < ⊤ := by
  have h := fun F => (finite p u F 0 0).1
  have h1 := fun F => (p.sN_mono (by norm_num : 1 ≤ 3) (p.h u F)).trans_lt (h F)
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h _, h _⟩, (finite p u _ 0 0).2.1⟩, (finite p u F 0 0).2.2.1⟩, h1 _⟩

def Cx.dat {δ0 : ℝ≥0} (c : Cx fx δ0) : ℝ≥0∞ := c.g1 + c.g2 + c.bV + c.bW

theorem block_dom (fx : Fx) : ∃ δ0 : ℝ≥0, 0 < δ0 ∧ δ0 ≤ 1 ∧ ∀ δ1 ≤ δ0,
    Dom (fun c : Cy fx δ1 => c.1.S) (fun c => c.1.dat + c.1.z * c.1.S) := by
  obtain ⟨C1, d1, hd1, H1⟩ := po_bounds fx
  obtain ⟨d2, hd2, -, H2⟩ := src_dom fx
  obtain ⟨d3, hd3, -, H3⟩ := chi_dom fx
  obtain ⟨C4, d4, hd4, H4⟩ := laws_raw fx
  obtain ⟨d5, hd5, H5⟩ := lap_a fx
  obtain ⟨C6, d6, hd6, H6⟩ := err_bounds fx
  obtain ⟨C7, d7, hd7, H7⟩ := one_eq fx
  refine ⟨min (min (min d1 d2) (min d3 d4)) (min (min d5 d6) d7) ⊓ 1, by positivity, inf_le_right, fun δ0 hδ0 => ?_⟩
  simp only [le_inf_iff] at hδ0
  obtain ⟨⟨⟨⟨l1, l2⟩, l3, l4⟩, ⟨l5, l6⟩, l7⟩, l0⟩ := hδ0
  have δle : ∀ c : Cy fx δ0, (c.1.δ : ℝ≥0∞) ≤ 1 := fun c => le_one le_rfl c.1.hδ l0
  have Rle : ∀ c : Cy fx δ0, ENNReal.ofReal c.1.p.Ro⁻¹ ≤ 1 := fun c => (inv_Ro_le c.1.sm).trans (δle c)
  have δz : ∀ c : Cy fx δ0, (c.1.δ : ℝ≥0∞) ≤ c.1.z := fun c => c.2.trans le_self_add
  have Rz : ∀ c : Cy fx δ0, ENNReal.ofReal c.1.p.Ro⁻¹ ≤ c.1.z := fun c => (Ro_le_eta _ _ _).trans le_self_add
  have g1d : ∀ c : Cy fx δ0, c.1.g1 ≤ c.1.dat := fun c => le_self_add.trans (le_self_add.trans le_self_add)
  have g2d : ∀ c : Cy fx δ0, c.1.g2 ≤ c.1.dat := fun c => le_add_self.trans (le_self_add.trans le_self_add)
  have bVd : ∀ c : Cy fx δ0, c.1.bV ≤ c.1.dat := fun c => le_add_self.trans le_self_add
  have bWd : ∀ c : Cy fx δ0, c.1.bW ≤ c.1.dat := fun c => le_add_self
  have ds : ∀ {φ : Cy fx δ0 → ℝ≥0∞}, (∀ c, φ c ≤ c.1.dat) → Dom φ (fun c => c.1.dat + c.1.z * c.1.S) := fun h => Dom.inl (Dom.of_le h)
  -- terms `t φ`, `φ ≤ S`
  have rs : ∀ {φ : Cy fx δ0 → ℝ≥0∞}, (∀ c, φ c ≤ c.1.S) → Dom (fun c => ENNReal.ofReal c.1.p.Ro⁻¹ * φ c) (fun c => c.1.dat + c.1.z * c.1.S) :=
    fun h => small_dom Rle Rz (Dom.of_le fun c => (h c).trans le_self_add)
  have es : ∀ {φ : Cy fx δ0 → ℝ≥0∞}, (∀ c, φ c ≤ c.1.S) → Dom (fun c => c.1.δ * φ c) (fun c => c.1.dat + c.1.z * c.1.S) :=
    fun h => small_dom δle δz (Dom.of_le fun c => (h c).trans le_self_add)
  have fS : ∀ c : Cy fx δ0, c.1.sf0 ≤ c.1.S := fun c => c.1.S_ge.2.1
  have aS : ∀ c : Cy fx δ0, c.1.sa0 ≤ c.1.S := fun c => c.1.S_ge.2.2
  have Kf : ∀ c : Cy fx δ0, c.1.p.K c.1.f ≤ c.1.S := fun c => (sf0_ge c.1).2.trans (fS c)
  have Ka : ∀ c : Cy fx δ0, c.1.p.K c.1.a ≤ c.1.S := fun c => (show _ ≤ c.1.sa0 from le_add_self.trans le_self_add).trans (aS c)
  have sV : ∀ c : Cy fx δ0, c.1.p.sN 1 (c.1.p.h c.1.u (mc V c.1.f)) ≤ c.1.S := fun c =>
    (show _ ≤ c.1.sf0 from le_add_self.trans (le_self_add.trans le_self_add)).trans (fS c)
  have sB : ∀ c : Cy fx δ0, c.1.p.sN 1 (c.1.p.h c.1.u (mc Vb c.1.f)) ≤ c.1.S := fun c =>
    (show _ ≤ c.1.sf0 from le_add_self.trans le_self_add).trans (fS c)
  have s1 := (H2 δ0 l2).1.trans (Dom.of_le fun c => add_le_add (g1d c) le_rfl)
  have s2 := (H2 δ0 l2).2.trans (Dom.of_le fun c => add_le_add (g2d c) le_rfl)
  have hL : Dom (fun c : Cy fx δ0 => c.1.L) (fun c => c.1.dat + c.1.z * c.1.S) := by
    have hle : ∀ c : Cy fx δ0, c.1.L ≤ C4 * ((c.1.bV + C1 * (ENNReal.ofReal c.1.p.Ro⁻¹ * ‖c.1.p.co (mc V c.1.f)‖ₑ))
        + C1 * (ENNReal.ofReal c.1.p.Ro⁻¹ * ‖c.1.p.co c.1.f‖ₑ)
        + C6 * (c.1.δ * (c.1.p.sN 1 (c.1.p.h c.1.u (mc V c.1.f)) + c.1.p.sN 1 (c.1.p.h c.1.u (mc Vb c.1.f)) + c.1.p.K c.1.f))
        + c.1.p.iN 1 (c.1.p.g1 c.1.u c.1.w c.1.f)
        + (c.1.bW + C1 * (ENNReal.ofReal c.1.p.Ro⁻¹ * ‖c.1.p.co (mc V c.1.a)‖ₑ)) + c.1.p.iN 3 (c.1.p.g2 c.1.u c.1.w c.1.f c.1.a)) := fun c => by
      obtain ⟨⟨p, u, w, δ, f, a, hδ, sm, adp, eta, co, sf, sa, vs⟩, hc⟩ := c
      have h1 := H1 p u (sm.mono (hδ.trans l1))
      refine (H4 p u w (sm.mono (hδ.trans l4)) f a sf sa).trans (mul_le_mul_right ?_ _)
      refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl) ?_) le_rfl
      · have h := (h1 1 (by norm_num) (mc V f)).1
        rw [eN_eq _ _ 1 (by norm_num) (mc V f), ← V_po] at h
        exact h.trans_eq (by rw [mul_assoc]; rfl)
      · have h := (h1 1 (by norm_num) f).1
        rw [eN_eq _ _ 1 (by norm_num) f, enorm_eq_zero.2 (bd_VS _ _ _ _ _ vs), zero_add] at h
        exact h.trans_eq (mul_assoc _ _ _)
      · exact ((H6 p u δ (hδ.trans l6) sm 1 (by norm_num) f sf 5 le_rfl).2.2).trans_eq (mul_assoc _ _ _)
      · have h := (h1 3 le_rfl (mc V a)).1
        rw [eN_eq _ _ 3 (by norm_num) (mc V a), ← V_po] at h
        refine h.trans (add_le_add le_self_add (mul_assoc _ _ _).le)
    have x1 := (ds bVd).add ((rs (φ := fun c => ‖c.1.p.co (mc V c.1.f)‖ₑ) fun c => (c.1.p.co_le_K _).2.1.trans (Kf c)).cmul C1)
    have x2 := (rs (φ := fun c => ‖c.1.p.co c.1.f‖ₑ) fun c => (c.1.p.co_le_K _).1.trans (Kf c)).cmul C1
    have x3 : Dom (fun c : Cy fx δ0 => c.1.δ * (c.1.p.sN 1 (c.1.p.h c.1.u (mc V c.1.f)) + c.1.p.sN 1 (c.1.p.h c.1.u (mc Vb c.1.f)) + c.1.p.K c.1.f))
        (fun c => c.1.dat + c.1.z * c.1.S) :=
      Dom.le (f := fun c : Cy fx δ0 => c.1.δ * c.1.p.sN 1 (c.1.p.h c.1.u (mc V c.1.f)) + c.1.δ * c.1.p.sN 1 (c.1.p.h c.1.u (mc Vb c.1.f)) + c.1.δ * c.1.p.K c.1.f)
        (fun c => by rw [mul_add, mul_add]) (((es sV).add (es sB)).add (es Kf))
    have x5 := (ds bWd).add ((rs (φ := fun c => ‖c.1.p.co (mc V c.1.a)‖ₑ) fun c => (c.1.p.co_le_K _).2.1.trans (Ka c)).cmul C1)
    exact Dom.le hle (Dom.cmul C4 (((((x1.add x2).add (x3.cmul C6)).add s1).add x5).add s2))
  have hf : Dom (fun c : Cy fx δ0 => c.1.sf0) (fun c => c.1.dat + c.1.z * c.1.S) :=
    ((H3 δ0 l3).comp Subtype.val).trans (((hL.add (ds g1d)).add (ds bVd)).add (es fS))
  have ha : Dom (fun c : Cy fx δ0 => c.1.sa0) (fun c => c.1.dat + c.1.z * c.1.S) := by
    refine Dom.trans (g := fun c : Cy fx δ0 => (c.1.p.iN 3 (c.1.p.h c.1.u (mc (La 5) c.1.a)) + ‖c.1.p.co (mc (La 5) c.1.a)‖ₑ) + c.1.bW)
      ⟨C7, fun c => ((H7 c.1.p c.1.u (c.1.sm.mono (c.1.hδ.trans l7)) 5 (by norm_num) le_rfl c.1.a c.1.sa).1).trans
        (mul_le_mul_right (add_le_add le_rfl le_add_self) _)⟩ ?_
    exact (((H5 δ0 l5).comp Subtype.val).trans ((hL.add hf).add (ds g2d))).add (ds bWd)
  exact (hL.add hf).add ha

end Block

/-- **The estimate of the coupled block.** -/
theorem block (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ u → p.Adp u w → p.eta u w ≤ δ →
    ENNReal.ofReal (Real.sqrt p.ϖ) ≤ δ → ‖p.co (w.dch fx)‖ₑ ≤ 1 → ∀ f a : Mu Fld, SymN p.N f → SymN p.N a →
    (∀ k < p.N, VS (PowerSeries.coeff k f)) →
    p.lN 2 w.E + p.lN 0 w.be + p.szc u f + p.sz3 u a ≤ C * (p.iN 1 (p.h u (w.G1 fx f)) + ‖p.co (w.G1 fx f)‖ₑ +
      p.iN 3 (p.h u (w.G2 fx f a)) + ‖p.co (w.G2 fx f a)‖ₑ + ‖p.bd u 1 (by norm_num) (mc V f)‖ₑ +
      ‖p.bd u 3 (by norm_num) (mc V a)‖ₑ + ‖p.bd u 3 (by norm_num) a‖ₑ) := by
  obtain ⟨δ0, h0, h1, H⟩ := Block.block_dom fx
  obtain ⟨C, hC⟩ := H δ0 le_rfl
  refine ⟨2 * C, min δ0 (1 / (4 * C + 1)), by positivity, fun p u w sm adp he hϖ hc f a sf sa vs => ?_⟩
  set δ := min δ0 (1 / (4 * C + 1)) with hδ
  have hz : p.eta u w + ENNReal.ofReal (Real.sqrt p.ϖ) ≤ ↑(2 * δ) := (add_le_add he hϖ).trans_eq (by push_cast; ring)
  have h : p.lN 2 w.E + p.lN 0 w.be + p.szc u f + p.sz3 u a ≤ _ :=
    hC (Block.toCy p u w f a adp (he.trans (by exact_mod_cast min_le_left _ _)) hc sf sa vs)
  have hfin : p.lN 2 w.E + p.lN 0 w.be + p.szc u f + p.sz3 u a < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨(finite p u f w.E 2).2.2.2, (finite p u f w.be 0).2.2.2⟩, Block.szc_lt p u f⟩, Block.sz3_lt p u a⟩
  have h2 := Block.absorb' hfin (h.trans (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_left hz _)) _)) (by
    have := Block.inv_mul_le δ (4 * C) (min_le_right _ _)
    calc 2 * δ * (2 * C) = δ * (4 * C) := by ring
      _ ≤ 1 := this)
  have e : (Block.toCy p u w f a adp (he.trans (by exact_mod_cast min_le_left _ _)) hc sf sa vs : Block.Cy fx δ0).1.dat =
      (p.iN 1 (p.h u (w.G1 fx f)) + ‖p.co (w.G1 fx f)‖ₑ) + (p.iN 3 (p.h u (w.G2 fx f a)) + ‖p.co (w.G2 fx f a)‖ₑ)
        + ‖p.bd u 1 (by norm_num) (mc V f)‖ₑ + (‖p.bd u 3 (by norm_num) (mc V a)‖ₑ + ‖p.bd u 3 (by norm_num) a‖ₑ) := rfl
  refine h2.trans_eq (congrArg _ (e.trans ?_))
  abel

end

end ExA

end KerrPerfectFluid
