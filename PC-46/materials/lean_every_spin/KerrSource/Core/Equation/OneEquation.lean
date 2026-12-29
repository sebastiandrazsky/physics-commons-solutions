import KerrSource.Core.Equation.Errors
import KerrSource.Core.Equation.CoreDirichlet
import KerrSource.Core.Equation.SurfaceValues
import KerrSource.Analysis.Transport

/-! # The estimate for one linear equation `Lap_n F + Λ F = S`, from the core to `S` along the path -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace OneEq

/-! ### One coefficient -/

theorem fr_cont (c : CI) : Continuous (Par.fr c) := c.continuous.comp continuous_projIcc

theorem fr_mem (c : CI) (x : I01) : Par.fr c x = c x := by unfold Par.fr; rw [projIcc_val]
theorem norm_le_of (c : CI) {B : ℝ} (hB : 0 ≤ B) (h : ∀ x : I01, 0 < (x:ℝ) → |c x| ≤ B) : ‖c‖ ≤ B := by
  rw [ContinuousMap.norm_le _ hB]
  have h1 : ∀ x ∈ Icc (0:ℝ) 1, |Par.fr c x| ≤ B := by
    intro x hx
    have hcl : x ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hx
    refine closure_minimal (t := {x | |Par.fr c x| ≤ B}) (fun y hy => ?_) (isClosed_le (fr_cont c).abs continuous_const) hcl
    have := h ⟨y, hy.1.le, hy.2.le⟩ hy.1
    show |Par.fr c y| ≤ B
    rwa [fr_mem c ⟨y, hy.1.le, hy.2.le⟩]
  intro x
  have := h1 x x.2
  rwa [fr_mem] at this

open MeasureTheory intervalIntegral in
theorem tr_pow (k : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun x : ℝ => x ^ k) (k * x ^ k / x) x := by
  convert hasDerivAt_pow k x using 1
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; field_simp

open MeasureTheory intervalIntegral in
theorem tr_ftc {F F' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (h : ∀ x ∈ Ioo a b, HasDerivAt F (F' x) x) (hF' : ContinuousOn F' (Icc a b)) :
    ∫ x in a..b, F' x = F b - F a :=
  integral_eq_sub_of_hasDerivAt_of_le hab hF h (hF'.intervalIntegrable_of_Icc hab)

open MeasureTheory intervalIntegral in
theorem tr_zero {φ : ℝ → ℝ} {C : ℝ} (hφ : Continuous φ) (h : ∀ x ∈ Ioc (0:ℝ) 1, φ x ≤ C) : φ 0 ≤ C := by
  have hcl : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
  exact closure_minimal (t := {x | φ x ≤ C}) (fun y hy => h y ⟨hy.1, hy.2.le⟩) (isClosed_le hφ continuous_const) hcl

open MeasureTheory intervalIntegral in
/-- The majorant of `|f|`. -/
theorem tr_maj {k : ℕ} {f v : ℝ → ℝ} (hf : Continuous f) (hv : Continuous v)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((v x + k * f x) / x) x) :
    ∃ H : ℝ → ℝ, H 1 = |f 1| ∧ (∀ x ∈ Ioc (0:ℝ) 1, |f x| ≤ H x) ∧ ContinuousOn H (Ioc 0 1) ∧
      ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt H ((k * H x - |v x|) / x) x := by
  have hg : ∀ u : ℝ → ℝ, Continuous u → ContinuousOn (fun s => u s / (s * s ^ k)) (Ioi 0) := by
    intro u hu
    refine hu.continuousOn.div (by fun_prop) ?_
    intro s hs
    have : (0:ℝ) < s := hs
    positivity
  have hsub : ∀ x ∈ Ioc (0:ℝ) 1, Icc x 1 ⊆ Ioi 0 := fun x hx s hs => lt_of_lt_of_le hx.1 hs.1
  have hD : ∀ x ∈ Ioc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x ^ k * (|f 1| + ∫ s in x..1, |v s| / (s * s ^ k)))
      ((k * (x ^ k * (|f 1| + ∫ s in x..1, |v s| / (s * s ^ k))) - |v x|) / x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 := integral_hasDerivAt_left (((hg _ hv.abs).mono (hsub x hx)).intervalIntegrable_of_Icc hx.2)
      ((hg _ hv.abs).stronglyMeasurableAtFilter isOpen_Ioi x hx.1) ((hg _ hv.abs).continuousAt (Ioi_mem_nhds hx.1))
    have h2 := (tr_pow k hx0).mul (h1.const_add (|f 1|))
    convert h2 using 1
    have : x ^ k ≠ 0 := pow_ne_zero _ hx0
    field_simp
    ring
  refine ⟨fun x => x ^ k * (|f 1| + ∫ s in x..1, |v s| / (s * s ^ k)), by simp, ?_,
    fun x hx => (hD x hx).continuousAt.continuousWithinAt, fun x hx => hD x ⟨hx.1, hx.2.le⟩⟩
  intro x hx
  have hp : 0 < x ^ k := pow_pos hx.1 _
  have hc : ContinuousOn (fun s => f s / s ^ k) (Icc x 1) := by
    refine hf.continuousOn.div (by fun_prop) ?_
    intro s hs
    exact pow_ne_zero _ (hsub x hx hs).ne'
  have h3 := tr_ftc (F' := fun s => v s / (s * s ^ k)) hx.2 hc (fun s hs => by
    have hs0 : 0 < s := hx.1.trans hs.1
    have hs1 := (h s ⟨hs0, hs.2⟩).div (tr_pow k hs0.ne') (pow_ne_zero _ hs0.ne')
    convert hs1 using 1
    have : s ^ k ≠ 0 := pow_ne_zero _ hs0.ne'
    field_simp
    ring) ((hg v hv).mono (hsub x hx))
  have h4 : f x = x ^ k * (f 1 - ∫ s in x..1, v s / (s * s ^ k)) := by
    rw [h3]; field_simp; simp
  have h5 : |∫ s in x..1, v s / (s * s ^ k)| ≤ ∫ s in x..1, |v s| / (s * s ^ k) := by
    refine (abs_integral_le_integral_abs hx.2).trans (le_of_eq (integral_congr fun s hs => ?_))
    rw [uIcc_of_le hx.2] at hs
    have hs0 : 0 < s := hsub x hx hs
    show |v s / (s * s ^ k)| = _
    rw [abs_div, abs_of_pos (by positivity : 0 < s * s ^ k)]
  rw [h4, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by gcongr)) hp.le

open MeasureTheory intervalIntegral in
theorem tr_int {k : ℕ} {f v : ℝ → ℝ} (hf : Continuous f) (hv : Continuous v)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((v x + k * f x) / x) x) :
    (k + 1) * ∫ x in (0:ℝ)..1, |f x| ≤ |f 1| + ∫ x in (0:ℝ)..1, |v x| := by
  obtain ⟨H, H1, Hf, Hc, Hd⟩ := tr_maj hf hv h
  have hcont : Continuous fun x => ∫ s in x..1, |f s| := by
    have : (fun x => ∫ s in x..1, |f s|) = fun x => - ∫ s in (1:ℝ)..x, |f s| := by
      funext x; rw [integral_symm]
    rw [this]
    exact (continuous_primitive (fun a b => hf.abs.intervalIntegrable a b) 1).neg
  refine tr_zero (φ := fun x => (k + 1) * ∫ s in x..1, |f s|) (by fun_prop) ?_
  intro x hx
  have hsub : Icc x 1 ⊆ Ioc 0 1 := fun s hs => ⟨hx.1.trans_le hs.1, hs.2⟩
  have hc := Hc.mono hsub
  have h1 := tr_ftc (F := fun s => s * H s) (F' := fun s => (k + 1) * H s - |v s|) hx.2 (continuousOn_id.mul hc)
    (fun s hs => by
      have hs0 : 0 < s := hx.1.trans hs.1
      have hs1 := (hasDerivAt_id s).mul (Hd s ⟨hs0, hs.2⟩)
      refine hs1.congr_deriv ?_
      show 1 * H s + s * ((k * H s - |v s|) / s) = _
      field_simp
      ring) ((continuousOn_const.mul hc).sub hv.abs.continuousOn)
  have hHi : IntervalIntegrable H volume x 1 := hc.intervalIntegrable_of_Icc hx.2
  rw [integral_sub (hHi.const_mul _) (hv.abs.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h1
  have h2 : ∫ s in x..1, |f s| ≤ ∫ s in x..1, H s :=
    integral_mono_on hx.2 (hf.abs.intervalIntegrable _ _) hHi fun s hs => Hf s (hsub hs)
  have h3 : ∫ s in x..1, |v s| ≤ ∫ s in (0:ℝ)..1, |v s| :=
    integral_mono_interval hx.1.le hx.2 le_rfl (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hv.abs.intervalIntegrable _ _)
  have h4 : 0 ≤ x * H x := mul_nonneg hx.1.le ((abs_nonneg _).trans (Hf x hx))
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ k + 1)
  simp only [H1] at h1
  show (k + 1) * ∫ s in x..1, |f s| ≤ _
  linarith

open MeasureTheory intervalIntegral in
theorem tr_sup {k : ℕ} {f v : ℝ → ℝ} (hf : Continuous f) (hv : Continuous v)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt f ((v x + k * f x) / x) x) :
    ∀ x ∈ Ioc (0:ℝ) 1, |f x| ≤ |f 1| + 1 / x * ∫ x in (0:ℝ)..1, |v x| := by
  obtain ⟨H, H1, Hf, Hc, Hd⟩ := tr_maj hf hv h
  intro x hx
  have hsub : Icc x 1 ⊆ Ioc 0 1 := fun s hs => ⟨hx.1.trans_le hs.1, hs.2⟩
  -- `H + ∫_x |v|/x` is increasing
  have hi : ∀ y, HasDerivAt (fun y => ∫ s in x..y, |v s|) |v y| y := fun y =>
    integral_hasDerivAt_right (hv.abs.intervalIntegrable _ _) (hv.abs.stronglyMeasurableAtFilter _ _) hv.abs.continuousAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc x 1) (f := fun y => H y + 1 / x * ∫ s in x..y, |v s|)
    ((Hc.mono hsub).add (continuousOn_const.mul fun y _ => (hi y).continuousAt.continuousWithinAt))
    (by rw [interior_Icc]; exact fun y hy => ((Hd y ⟨hx.1.trans hy.1, hy.2⟩).add ((hi y).const_mul _)).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Icc]; intro y hy
      have hy0 : 0 < y := hx.1.trans hy.1
      have hd : HasDerivAt (fun y => H y + 1 / x * ∫ s in x..y, |v s|) ((k * H y - |v y|) / y + 1 / x * |v y|) y :=
        (Hd y ⟨hy0, hy.2⟩).add ((hi y).const_mul (1 / x))
      rw [hd.deriv]
      have h1 : 0 ≤ H y := (abs_nonneg _).trans (Hf y ⟨hy0, hy.2.le⟩)
      have h2 : |v y| / y ≤ 1 / x * |v y| := by
        rw [div_eq_inv_mul, ← one_div]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hx.1 hy.1.le) (abs_nonneg _)
      have h3 : 0 ≤ k * H y / y := by positivity
      rw [sub_div]; linarith) (left_mem_Icc.2 hx.2) (right_mem_Icc.2 hx.2) hx.2
  simp only [integral_same, mul_zero, add_zero, H1] at hm
  have h3 : ∫ s in x..1, |v s| ≤ ∫ s in (0:ℝ)..1, |v s| :=
    integral_mono_interval hx.1.le hx.2 le_rfl (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hv.abs.intervalIntegrable _ _)
  have h4 : 0 ≤ 1 / x := by have := hx.1; positivity
  have h5 := Hf x hx
  have h6 := mul_le_mul_of_nonneg_left h3 h4
  linarith

theorem fr_one (c : CI) : Par.fr c 1 = c ⟨1, by norm_num⟩ := fr_mem c ⟨1, by norm_num⟩

/-- `x f' - k f = v`. -/
theorem co_f {k : ℕ} {f v : CI} (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (Par.fr f) ((Par.fr v x + k * Par.fr f x) / x) x) :
    (k + 1) * intA f ≤ |f ⟨1, by norm_num⟩| + intA v ∧
    ∀ x : I01, 0 < (x:ℝ) → |f x| ≤ |f ⟨1, by norm_num⟩| + 1 / x * intA v := by
  refine ⟨?_, fun x hx => ?_⟩
  · have := tr_int (fr_cont f) (fr_cont v) h
    rwa [fr_one] at this
  · have := tr_sup (fr_cont f) (fr_cont v) h x ⟨hx, x.2.2⟩
    rwa [fr_one, fr_mem] at this

/-- `v' = S/4 - (ν/x) v + e`. -/
theorem co_v {ν : ℝ} (hν : 0 ≤ ν) {v S e : CI} (h0 : Par.fr v 0 = 0)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (Par.fr v) (1 / 4 * Par.fr S x - ν / x * Par.fr v x + Par.fr e x) x) :
    ‖v‖ ≤ intA S + intA e := by
  have h1 := ExB.flux_sup (ν := ν) (B := 0) hν (v := Par.fr v) (S := Par.fr ((1 / 4 : ℝ) • S + e)) (Φ := fun _ => 0)
    (fr_cont _).continuousOn (fr_cont _).continuousOn continuousOn_const h0
    (fun x hx => by
      simp only [sub_zero]
      refine (h x hx).congr_deriv ?_
      show _ = (1 / 4 * Par.fr S x + Par.fr e x) - _
      ring) (by simp)
  have h2 : intA ((1 / 4 : ℝ) • S + e) ≤ intA S + intA e := by
    refine (intA_laws.2.1 _ _).trans ?_
    rw [intA_laws.2.2.1]
    have := (intA_laws.1 S).1
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
    linarith
  refine norm_le_of v (add_nonneg (intA_laws.1 _).1 (intA_laws.1 _).1) fun x _ => ?_
  have := h1 x x.2
  rw [fr_mem, mul_zero, add_zero] at this
  exact this.trans h2

/-! ### Sums over the coefficients -/

variable (p : Par fx)

/-- The weighted sum of nonnegative numbers. -/
def nS (a : ℕ) (g : Ix → ℤ → ℝ) : ℝ≥0∞ := ∑' (q : Ix) (j : ℤ), ENNReal.ofReal (om p.Ro p.ri j * pw a j * g q j)
theorem sN_eq (a : ℕ) (c : Par.Cf) : p.sN a c = nS p a fun q j => ‖c q j‖ := rfl
theorem iN_eq (a : ℕ) (c : Par.Cf) : p.iN a c = nS p a fun q j => intA (c q j) := rfl
theorem nS_mono' {a b : ℕ} {g g' : Ix → ℤ → ℝ} (h : ∀ q j, pw a j * g q j ≤ pw b j * g' q j) : nS p a g ≤ nS p b g' :=
  ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left (h q j) (p.om_pos j).le)
theorem nS_mono {a : ℕ} {g g' : Ix → ℤ → ℝ} (h : ∀ q j, g q j ≤ g' q j) : nS p a g ≤ nS p a g' :=
  nS_mono' p fun q j => mul_le_mul_of_nonneg_left (h q j) (Par.pw_pos a j).le
theorem nS_add (a : ℕ) {g g' : Ix → ℤ → ℝ} (h : ∀ q j, 0 ≤ g q j) (h' : ∀ q j, 0 ≤ g' q j) :
    nS p a (fun q j => g q j + g' q j) = nS p a g + nS p a g' := by
  unfold nS
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun q => ?_
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  rw [mul_add, ENNReal.ofReal_add (mul_nonneg (p.w_nonneg a j) (h q j)) (mul_nonneg (p.w_nonneg a j) (h' q j))]
theorem nS_smul (a : ℕ) {g : Ix → ℤ → ℝ} {r : ℝ} (hr : 0 ≤ r) : nS p a (fun q j => r * g q j) = ENNReal.ofReal r * nS p a g := by
  unfold nS
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← ENNReal.ofReal_mul hr]; congr 1; ring

/-- `sup_{x ≤ θ/4} |c|`. -/
def lo (c : CI) : ℝ := ⨆ x : I01, if (x:ℝ) ≤ fx.θ / 4 then |c x| else 0
theorem lo_bdd (c : CI) : BddAbove (Set.range fun x : I01 => if (x:ℝ) ≤ fx.θ / 4 then |c x| else 0) := by
  refine ⟨‖c‖, ?_⟩; rintro _ ⟨x, rfl⟩
  show (if _ then _ else _) ≤ _
  split
  · exact c.norm_coe_le_norm x
  · exact norm_nonneg _
theorem le_lo (c : CI) {x : I01} (h : (x:ℝ) ≤ fx.θ / 4) : |c x| ≤ lo (fx := fx) c := by
  have := le_ciSup (lo_bdd (fx := fx) c) x
  simp only [ite_eq_left h] at this; exact this
theorem lo_nonneg (c : CI) : 0 ≤ lo (fx := fx) c :=
  (abs_nonneg _).trans (le_lo (fx := fx) c (x := ⟨0, by norm_num⟩) (by have := fx.θpos; simp only; linarith))
/-- `‖c_j‖` for `j < 0`. -/
def ng (c : CI) (j : ℤ) : ℝ := if j < 0 then ‖c‖ else 0
theorem ng_nonneg (c : CI) (j : ℤ) : 0 ≤ ng c j := by unfold ng; split; exacts [norm_nonneg _, le_rfl]
theorem sLow_eq (a : ℕ) (c : Par.Cf) : p.sLow a c = nS p a fun q j => lo (fx := fx) (c q j) := rfl
theorem sNeg_eq (a : ℕ) (c : Par.Cf) : p.sNeg a c = nS p a fun q j => ng (c q j) j := by
  refine tsum_congr fun q => tsum_congr fun j => ?_
  unfold ng; split <;> simp [*]
theorem bd_eq (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) :
    ‖p.bd u a ha F‖ₑ = nS p a fun q j => |p.h u F q j ⟨1, by norm_num⟩| := p.at_norm u a ha F ⟨1, by norm_num⟩

/-! ### Arithmetic of bounds -/

section

variable {x y Y : ℝ≥0∞} {a b : ℝ≥0}

theorem b_add (hx : x ≤ a * Y) (hy : y ≤ b * Y) : x + y ≤ ((a + b : ℝ≥0) : ℝ≥0∞) * Y := by
  rw [ENNReal.coe_add, add_mul]; exact add_le_add hx hy
theorem b_mul (c : ℝ≥0) (hx : x ≤ a * Y) : c * x ≤ ((c * a : ℝ≥0) : ℝ≥0∞) * Y := by
  rw [ENNReal.coe_mul, mul_assoc]; exact mul_le_mul_right hx _
theorem b_one (hx : x ≤ Y) : x ≤ ((1 : ℝ≥0) : ℝ≥0∞) * Y := by rwa [ENNReal.coe_one, one_mul]
theorem b_le (hx : x ≤ a * Y) (h : a ≤ b) : x ≤ b * Y := hx.trans (mul_le_mul_left (by exact_mod_cast h) _)

end

/-! ### The equations for one coefficient -/

section eqs

variable {p} (u : Pth p.toRd) (F : Mu Fld)

theorem V_po : mc V (mc po F) = mc po (mc V F) := by
  ext k : 1; rw [coeff_mc, coeff_mc, coeff_mc, coeff_mc]; exact (Par.po_ops 2 _).2.2.1
theorem Vb_po : mc Vb (mc po F) = mc po (mc Vb F) := by
  ext k : 1; rw [coeff_mc, coeff_mc, coeff_mc, coeff_mc]; exact (Par.po_ops 2 _).2.2.2

/-- The part of `err₂` that is not in the equation for `V̄F`. -/
def mix : p.PA 3 le_rfl := p.fn 3 le_rfl Par.xf * p.lt u 3 le_rfl * p.di u 3 le_rfl

/-- `V̄_F = j F + V_F + err₂ + …`. -/
theorem eq_Vb (hu : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)) (q : Ix) (j : ℤ) :
    p.h u (mc Vb F) q j = (j:ℝ) • p.h u F q j + p.h u (mc V F) q j + p.raw (p.err2 u 3 le_rfl F) q j
      + p.raw (mix u * p.ph u 3 le_rfl (mc Vb F)) q j := by
  rw [p.h_dsig u F hu q j]
  unfold Par.h
  show _ = (p.raw _ + p.raw _ + p.raw _ + p.raw _) q j
  rw [← p.raw_add, ← p.raw_add, ← p.raw_add]
  congr 2
  unfold Par.err2 mix
  ring

theorem c_v {n : ℕ} (hn : 2 ≤ n) (hu : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)) (q : Ix) (j : ℤ) :
    ‖p.h u (mc V (mc po F)) q j‖ ≤ intA (p.h u (mc po (mc (La n) F)) q j) + intA (p.raw (p.err1 u 3 le_rfl n F) q j) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact co_v (ν := ((n:ℝ) - 2) / 2) (by linarith) (p.ode_V u n F hu q j (1 / 2) (by norm_num)).2 fun x hx => (p.ode_V u n F hu q j x hx).1

theorem c_f (hu : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)) (q : Ix) (j : ℕ) :
    let v := p.h u (mc V F) q j
    let e := p.raw (p.err2 u 3 le_rfl F) q j
    let f := p.h u F q j
    (j + 1) * intA f ≤ |f ⟨1, by norm_num⟩| + (intA v + intA e) ∧
    ‖f‖ ≤ |f ⟨1, by norm_num⟩| + 4 / fx.θ * (intA v + intA e) + lo (fx := fx) f := by
  intro v e f
  have h := co_f (k := j) (f := f) (v := v + e) fun x hx => by
    have := p.ode_F u F hu q j x hx
    rw [Int.cast_natCast] at this
    exact this
  have h1 : intA (v + e) ≤ intA v + intA e := intA_laws.2.1 _ _
  have hv := (intA_laws.1 v).1
  have he := (intA_laws.1 e).1
  have hθ := fx.θpos
  refine ⟨h.1.trans (by linarith), norm_le_of f ?_ fun x hx => ?_⟩
  · have := lo_nonneg (fx := fx) f
    positivity
  · rcases le_or_gt (x:ℝ) (fx.θ / 4) with h2 | h2
    · have h3 := le_lo (fx := fx) f h2
      have : 0 ≤ |f ⟨1, by norm_num⟩| + 4 / fx.θ * (intA v + intA e) := by positivity
      linarith
    · have h3 := h.2 x hx
      have h4 : 1 / (x:ℝ) ≤ 4 / fx.θ := by rw [div_le_div_iff₀ hx hθ]; linarith
      have h5 := mul_le_mul h4 h1 (intA_laws.1 _).1 (by positivity)
      have := lo_nonneg (fx := fx) f
      linarith

end eqs

/-! ### The estimate before absorption, with one constant -/

section main

variable {p} {u : Pth p.toRd} {C : ℝ≥0}

/-- The bounds of the restriction and of the error coefficients that are used here. -/
structure Hyp (p : Par fx) (u : Pth p.toRd) (C : ℝ≥0) : Prop where
  C1 : 1 ≤ C
  θ : 4 / fx.θ ≤ C
  r1 : ∀ G, p.sN 3 (p.h u (G - mc po G)) ≤ C * ‖p.co G‖ₑ
  r2 : ∀ G, p.sLow 3 (p.h u (mc po G)) ≤ C * ‖p.co G‖ₑ
  r3 : ∀ G, p.sNeg 3 (p.h u (mc po G)) ≤ C * ‖p.co G‖ₑ
  un : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)
  mx : p.sN 3 (p.raw (mix u)) ≤ 1 / 2

theorem split_po (F : Mu Fld) : F = mc po F + (F - mc po F) := by abel

theorem Hyp.r1a (H : Hyp p u C) {a : ℕ} (ha : a ≤ 3) (G : Mu Fld) : p.sN a (p.h u (G - mc po G)) ≤ C * ‖p.co G‖ₑ :=
  (p.sN_mono ha _).trans (H.r1 G)
/-- From `F^≥` to `F`. -/
theorem Hyp.up (H : Hyp p u C) {a : ℕ} (ha : a ≤ 3) (G : Mu Fld) : p.sN a (p.h u G) ≤ p.sN a (p.h u (mc po G)) + C * ‖p.co G‖ₑ := by
  conv_lhs => rw [split_po G, p.h_add]
  exact (p.sN_add a _ _).trans (add_le_add le_rfl (H.r1a ha G))
theorem Hyp.upi (H : Hyp p u C) {a : ℕ} (ha : a ≤ 3) (G : Mu Fld) : p.iN a (p.h u G) ≤ p.iN a (p.h u (mc po G)) + C * ‖p.co G‖ₑ := by
  conv_lhs => rw [split_po G, p.h_add]
  exact (p.iN_add a _ _).trans (add_le_add le_rfl ((p.iN_le_sN a _).trans (H.r1a ha G)))
theorem Hyp.dn (H : Hyp p u C) {a : ℕ} (ha : a ≤ 3) (G : Mu Fld) : p.iN a (p.h u (mc po G)) ≤ p.iN a (p.h u G) + C * ‖p.co G‖ₑ := by
  conv_lhs => rw [show mc po G = G - (G - mc po G) by abel, p.h_sub]
  exact (p.iN_sub a _ _).trans (add_le_add le_rfl ((p.iN_le_sN a _).trans (H.r1a ha G)))
theorem Hyp.bd (H : Hyp p u C) {a : ℕ} (ha : a ≤ 3) (G : Mu Fld) :
    ‖p.bd u a (ha.trans (by norm_num)) (mc po G)‖ₑ ≤ ‖p.bd u a (ha.trans (by norm_num)) G‖ₑ + C * ‖p.co G‖ₑ := by
  conv_lhs => rw [show mc po G = G - (G - mc po G) by abel, map_sub]
  exact (enorm_sub_le).trans (add_le_add le_rfl ((p.bd_le_sN u a _ _).trans (H.r1a ha G)))

theorem i_nn (c : CI) : 0 ≤ intA c := (intA_laws.1 c).1

theorem s_V (H : Hyp p u C) {n : ℕ} (hn : 2 ≤ n) (a : ℕ) (F : Mu Fld) :
    p.sN a (p.h u (mc V (mc po F))) ≤ p.iN a (p.h u (mc po (mc (La n) F))) + p.iN a (p.raw (p.err1 u 3 le_rfl n F)) := by
  rw [sN_eq, iN_eq, iN_eq, ← nS_add p a (fun _ _ => i_nn _) (fun _ _ => i_nn _)]
  exact nS_mono p fun q j => c_v u F hn H.un q j

theorem s_f (H : Hyp p u C) (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) :
    p.sN a (p.h u F) ≤ ‖p.bd u a ha F‖ₑ + C * (p.iN a (p.h u (mc V F)) + p.iN a (p.raw (p.err2 u 3 le_rfl F)))
      + p.sLow a (p.h u F) + p.sNeg a (p.h u F) := by
  have hθ := fx.θpos
  have h0 : (0:ℝ) ≤ 4 / fx.θ := by positivity
  have e1 : ENNReal.ofReal (4 / fx.θ) ≤ C := by
    rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]; exact H.θ
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_left e1 _)) le_rfl) le_rfl)
  rw [sN_eq, iN_eq, iN_eq, bd_eq, sLow_eq, sNeg_eq, ← nS_add p a (fun _ _ => i_nn _) (fun _ _ => i_nn _), ← nS_smul p a h0,
    ← nS_add p a (fun _ _ => abs_nonneg _) (fun _ _ => mul_nonneg h0 (add_nonneg (i_nn _) (i_nn _))),
    ← nS_add p a (fun _ _ => add_nonneg (abs_nonneg _) (mul_nonneg h0 (add_nonneg (i_nn _) (i_nn _)))) (fun _ _ => lo_nonneg _),
    ← nS_add p a (fun _ _ => add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg h0 (add_nonneg (i_nn _) (i_nn _)))) (lo_nonneg _)) (fun _ _ => ng_nonneg _ _)]
  refine nS_mono p fun q j => ?_
  rcases lt_or_ge j 0 with hj | hj
  · have h1 : ng (p.h u F q j) j = ‖p.h u F q j‖ := by unfold ng; rw [ite_eq_left hj]
    rw [h1]
    have h2 := lo_nonneg (fx := fx) (p.h u F q j)
    have h3 := i_nn (p.h u (mc V F) q j)
    have h4 := i_nn (p.raw (p.err2 u 3 le_rfl F) q j)
    have : 0 ≤ |p.h u F q j ⟨1, by norm_num⟩| + 4 / fx.θ * (intA (p.h u (mc V F) q j) + intA (p.raw (p.err2 u 3 le_rfl F) q j)) := by positivity
    linarith
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    exact (c_f u F H.un q k).2.trans (le_add_of_nonneg_right (ng_nonneg _ _))

theorem pw_two (j : ℤ) (b : ℕ) : pw (b + 2) j = (1 + |(j:ℝ)|) * pw b j := by
  unfold pw
  rw [pow_add, Real.sq_sqrt (by positivity)]; ring

/-- The mode number times `∫|F|`. -/
theorem i_f (H : Hyp p u C) (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) :
    p.iN (a + 2) (p.h u F) ≤ ‖p.bd u a ha F‖ₑ + (p.iN a (p.h u (mc V F)) + p.iN a (p.raw (p.err2 u 3 le_rfl F)))
      + p.sNeg (a + 2) (p.h u F) := by
  have e : p.sNeg (a + 2) (p.h u F) = nS p a fun q j => (1 + |(j:ℝ)|) * ng (p.h u F q j) j := by
    rw [sNeg_eq]; unfold nS
    refine tsum_congr fun q => tsum_congr fun j => ?_
    rw [pw_two]; congr 1; ring
  rw [e, iN_eq, iN_eq, iN_eq, bd_eq, ← nS_add p a (fun _ _ => i_nn _) (fun _ _ => i_nn _),
    ← nS_add p a (fun _ _ => abs_nonneg _) (fun _ _ => (add_nonneg (i_nn _) (i_nn _))),
    ← nS_add p a (fun _ _ => add_nonneg (abs_nonneg _) ((add_nonneg (i_nn _) (i_nn _)))) (fun _ _ => mul_nonneg (by positivity) (ng_nonneg _ _))]
  refine nS_mono' p fun q j => ?_
  rw [pw_two, mul_comm (1 + |(j:ℝ)|), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Par.pw_pos a j).le
  have h3 := i_nn (p.h u (mc V F) q j)
  have h4 := i_nn (p.raw (p.err2 u 3 le_rfl F) q j)
  rcases lt_or_ge j 0 with hj | hj
  · have h1 : ng (p.h u F q j) j = ‖p.h u F q j‖ := by unfold ng; rw [ite_eq_left hj]
    rw [h1]
    have h5 := mul_le_mul_of_nonneg_left (intA_laws.1 (p.h u F q j)).2 (by positivity : (0:ℝ) ≤ 1 + |(j:ℝ)|)
    have := abs_nonneg (p.h u F q j ⟨1, by norm_num⟩)
    linarith
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have h5 := (c_f u F H.un q k).1
    have h6 : 0 ≤ (1 + |((k:ℤ):ℝ)|) * ng (p.h u F q k) k := mul_nonneg (by positivity) (ng_nonneg _ _)
    have h7 : |((k:ℤ):ℝ)| = k := by simp
    rw [h7] at h6 ⊢
    linarith

theorem mix_i (H : Hyp p u C) {a : ℕ} (ha : a ≤ 3) (G : Mu Fld) :
    p.iN a (p.raw (mix u * p.ph u 3 le_rfl G)) ≤ 1 / 2 * p.iN a (p.h u G) :=
  (sN_mul p a ha _ _).2.1.trans (mul_le_mul_left ((p.sN_mono ha _).trans H.mx) _)
theorem mix_s (H : Hyp p u C) {a : ℕ} (ha : a ≤ 3) (G : Mu Fld) :
    p.sN a (p.raw (mix u * p.ph u 3 le_rfl G)) ≤ 1 / 2 * p.sN a (p.h u G) :=
  (sN_mul p a ha _ _).1.trans (mul_le_mul_left ((p.sN_mono ha _).trans H.mx) _)

theorem fin_i (a : ℕ) (ha : a ≤ 3) (G : Mu Fld) : p.iN a (p.h u G) < ⊤ := (p.iN_mono ha _).trans_lt (finite p u G 0 0).2.1
theorem fin_s (a : ℕ) (ha : a ≤ 3) (G : Mu Fld) : p.sN a (p.h u G) < ⊤ := (p.sN_mono ha _).trans_lt (finite p u G 0 0).1

/-- `V̄_F` in the integral norm. -/
theorem i_Vb (H : Hyp p u C) (a : ℕ) (ha : a ≤ 3) (F : Mu Fld) :
    p.iN a (p.h u (mc Vb F)) ≤ 2 * (‖p.bd u a (ha.trans (by norm_num)) F‖ₑ + 2 * (p.iN a (p.h u (mc V F)) + p.iN a (p.raw (p.err2 u 3 le_rfl F)))
      + p.sNeg a (p.h u (mc Vb F))) := by
  refine absorb (c := 1 / 2) (fin_i a ha _) le_rfl (le_trans ?_ (add_le_add le_rfl (mix_i H ha _)))
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have n1 := fun q j => add_nonneg (i_nn (p.h u (mc V F) q j)) (i_nn (p.raw (p.err2 u 3 le_rfl F) q j))
  have n2 := fun q j => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (n1 q j)
  rw [e2, sNeg_eq, iN_eq, iN_eq, iN_eq, iN_eq, bd_eq, ← nS_add p a (fun _ _ => i_nn _) (fun _ _ => i_nn _), ← nS_smul p a (by norm_num),
    ← nS_add p a (fun _ _ => abs_nonneg _) n2,
    ← nS_add p a (fun _ _ => add_nonneg (abs_nonneg _) (n2 _ _)) (fun _ _ => ng_nonneg _ _),
    ← nS_add p a (fun _ _ => add_nonneg (add_nonneg (abs_nonneg _) (n2 _ _)) (ng_nonneg _ _)) (fun _ _ => i_nn _)]
  refine nS_mono p fun q j => ?_
  have h2 := n1 q j
  have h3 := i_nn (p.raw (mix u * p.ph u 3 le_rfl (mc Vb F)) q j)
  have h4 := abs_nonneg (p.h u F q j ⟨1, by norm_num⟩)
  rcases lt_or_ge j 0 with hj | hj
  · have h1 : ng (p.h u (mc Vb F) q j) j = ‖p.h u (mc Vb F) q j‖ := by unfold ng; rw [ite_eq_left hj]
    rw [h1]
    have h5 := (intA_laws.1 (p.h u (mc Vb F) q j)).2
    linarith
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have h5 := (c_f u F H.un q k).1
    have h6 := ng_nonneg (p.h u (mc Vb F) q k) k
    have h8 := i_nn (p.h u F q k)
    have h9 : intA (p.h u (mc Vb F) q k) ≤ k * intA (p.h u F q k) + intA (p.h u (mc V F) q k) + intA (p.raw (p.err2 u 3 le_rfl F) q k)
        + intA (p.raw (mix u * p.ph u 3 le_rfl (mc Vb F)) q k) := by
      conv_lhs => rw [eq_Vb u F H.un q k]
      refine (intA_laws.2.1 _ _).trans (add_le_add ((intA_laws.2.1 _ _).trans (add_le_add ((intA_laws.2.1 _ _).trans (add_le_add ?_ le_rfl)) le_rfl)) le_rfl)
      rw [intA_laws.2.2.1]; simp
    linarith

/-- `V̄_F` in the norm of the maximum, with two weights less than `F`. -/
theorem s_Vb (H : Hyp p u C) (F : Mu Fld) :
    p.sN 1 (p.h u (mc Vb F)) ≤ 2 * (p.sN 3 (p.h u F) + (p.sN 1 (p.h u (mc V F)) + p.sN 1 (p.raw (p.err2 u 3 le_rfl F)))) := by
  refine absorb (c := 1 / 2) (fin_s 1 (by norm_num) _) le_rfl (le_trans ?_ (add_le_add le_rfl (mix_s H (by norm_num) _)))
  have e : p.sN 3 (p.h u F) = nS p 1 fun q j => (1 + |(j:ℝ)|) * ‖p.h u F q j‖ := by
    rw [sN_eq]; unfold nS
    refine tsum_congr fun q => tsum_congr fun j => ?_
    rw [pw_two j 1]; congr 1; ring
  have n1 := fun q j => add_nonneg (norm_nonneg (p.h u (mc V F) q j)) (norm_nonneg (p.raw (p.err2 u 3 le_rfl F) q j))
  have n2 := fun q (j : ℤ) => mul_nonneg (by positivity : (0:ℝ) ≤ 1 + |(j:ℝ)|) (norm_nonneg (p.h u F q j))
  rw [e, sN_eq, sN_eq, sN_eq, sN_eq, ← nS_add p 1 (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _),
    ← nS_add p 1 n2 n1, ← nS_add p 1 (fun _ _ => add_nonneg (n2 _ _) (n1 _ _)) (fun _ _ => norm_nonneg _)]
  refine nS_mono p fun q j => ?_
  conv_lhs => rw [eq_Vb u F H.un q j]
  have h1 := norm_add_le ((j:ℝ) • p.h u F q j + p.h u (mc V F) q j + p.raw (p.err2 u 3 le_rfl F) q j) (p.raw (mix u * p.ph u 3 le_rfl (mc Vb F)) q j)
  have h2 := norm_add_le ((j:ℝ) • p.h u F q j + p.h u (mc V F) q j) (p.raw (p.err2 u 3 le_rfl F) q j)
  have h3 := norm_add_le ((j:ℝ) • p.h u F q j) (p.h u (mc V F) q j)
  rw [norm_smul, Real.norm_eq_abs] at h3
  have h4 := norm_nonneg (p.h u F q j)
  linarith

end main

theorem hyp (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd), p.Sm δ u → Hyp p u C := by
  obtain ⟨C1, δ1, d1, h1⟩ := restr_neg fx
  obtain ⟨C2, δ2, d2, h2⟩ := restr_low fx
  obtain ⟨C3, δ3, d3, h3⟩ := restr_neg_modes fx
  obtain ⟨C4, δ4, d4, h4⟩ := err_coeff fx
  have hC4 : 0 < 4 * (C4 * C4) + 1 := by positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, (T:ℝ) = 4 / fx.θ := ⟨⟨4 / fx.θ, by have := fx.θpos; positivity⟩, rfl⟩
  refine ⟨1 + T + C1 + C2 + C3, min 1 (min (min δ1 δ2) (min (min δ3 δ4) (1 / (4 * (C4 * C4) + 1)))),
    by positivity, fun p u hs => ?_⟩
  have s1 := h1 p u (hs.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have s2 := h2 p u (hs.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have s3 := h3 p u (hs.mono ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
  obtain ⟨m1, m2, _, _, m5, _, m7⟩ := h4 p u (hs.mono ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
  have s5 := hs.mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have s0 := hs.mono (min_le_left _ _)
  have hR : ENNReal.ofReal p.Ro⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast s0.R)
  have hc : ∀ {c c' : ℝ≥0} (G : Mu Fld), c ≤ c' → (c:ℝ≥0∞) * ‖p.co G‖ₑ ≤ c' * ‖p.co G‖ₑ := fun G h =>
    mul_le_mul_left (by exact_mod_cast h) _
  refine ⟨?_, ?_, fun G => ?_, fun G => (s2 G).trans (hc G ?_), fun G => (s3 G).trans (hc G ?_), m1, ?_⟩
  · rw [add_assoc, add_assoc, add_assoc]; exact le_self_add
  · rw [← hT]; push_cast
    linarith [NNReal.coe_nonneg C1, NNReal.coe_nonneg C2, NNReal.coe_nonneg C3]
  · refine (s1 G).trans ((mul_le_mul_left (mul_le_mul_right hR _) _).trans ?_)
    rw [mul_one]
    exact hc G (le_add_self.trans (le_self_add.trans le_self_add))
  · exact le_add_self.trans le_self_add
  · exact le_add_self
  · -- the small coefficient
    have hx : ENNReal.ofReal ‖(Par.xf : CI)‖ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ((ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_)
      show |(x:ℝ)| ≤ 1
      rw [abs_of_nonneg x.2.1]; exact x.2.2
    obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, d = 1 / (4 * (C4 * C4) + 1) := ⟨_, rfl⟩
    rw [← hd] at s5
    have hϖ : ENNReal.ofReal p.ϖ ≤ d := by
      rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]; exact s5.ϖ
    have e1 : p.sN 3 (p.raw (p.fn 3 le_rfl Par.xf * p.lt u 3 le_rfl)) ≤ 1 * (C4 * (d + d)) :=
      ((sN_mul p 3 le_rfl _ _).1).trans (mul_le_mul' ((m7 _).trans hx) (m2.trans (mul_le_mul_right (add_le_add s5.path hϖ) _)))
    have e2 : p.sN 3 (p.raw (mix u)) ≤ 1 * (C4 * (d + d)) * C4 :=
      ((sN_mul p 3 le_rfl _ _).1).trans (mul_le_mul' e1 m5)
    refine e2.trans ?_
    have e3 : 1 * (C4 * (d + d)) * C4 ≤ 1 / 2 := by
      rw [← NNReal.coe_le_coe, hd]
      push_cast
      have := mul_nonneg C4.2 C4.2
      have h4 : (0:ℝ) < 4 * (C4 * C4) + 1 := by exact_mod_cast hC4
      field_simp
      nlinarith
    calc (1 * (C4 * (d + d)) * C4 : ℝ≥0∞) = ((1 * (C4 * (d + d)) * C4 : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast e3
      _ = 1 / 2 := by rw [ENNReal.coe_div two_ne_zero]; rfl

end OneEq

/-- The integrated equations, one mode after the other, summed, before absorption. -/
theorem one_eq_raw (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd), p.Sm δ u → ∀ n : ℕ, 2 ≤ n → n ≤ 5 →
    ∀ (a : ℕ) (ha : a ≤ 3), ∀ F, SymN p.N F →
    let E1 := p.iN a (p.raw (p.err1 u 3 le_rfl n F))
    let E2 := p.iN a (p.raw (p.err2 u 3 le_rfl (mc po F)))
    let D := p.iN a (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ + ‖p.bd u a (ha.trans (by norm_num)) F‖ₑ + p.K F
    p.sN a (p.h u (mc V F)) ≤ C * (D + E1) ∧ p.sN a (p.h u F) ≤ C * (D + E1 + E2) ∧
    p.iN a (p.h u (mc Vb F)) ≤ C * (D + E1 + E2) ∧ (a = 1 → p.iN 3 (p.h u F) ≤ C * (D + E1 + E2)) ∧
    (a = 3 → p.sN 1 (p.h u (mc Vb F)) ≤ C * (D + E1 + E2 + p.sN 1 (p.raw (p.err2 u 3 le_rfl (mc po F))))) := by
  obtain ⟨C, δ, hδ, h⟩ := OneEq.hyp fx
  refine ⟨100 * C * C, δ, hδ, fun p u hs n hn hn5 a ha F hF => ?_⟩
  have H := h p u hs
  have hC := H.C1
  have hCC : C ≤ C * C := le_mul_of_one_le_left' hC
  intro E1 E2 D
  obtain ⟨k1, k2, k3⟩ := p.co_le_K F
  -- the data
  have dK : p.K F ≤ D := le_add_self
  have dB : ‖p.bd u a (ha.trans (by norm_num)) F‖ₑ ≤ D := le_add_self.trans le_self_add
  have dS : ‖p.co (mc (La n) F)‖ₑ ≤ D := le_add_self.trans (le_self_add.trans le_self_add)
  have dL : p.iN a (p.h u (mc (La n) F)) ≤ D := le_self_add.trans (le_self_add.trans le_self_add)
  have cK : ∀ {Y : ℝ≥0∞}, D ≤ Y → ∀ G, ‖p.co G‖ₑ ≤ p.K F → C * ‖p.co G‖ₑ ≤ C * Y := fun hY G hG =>
    mul_le_mul_right (hG.trans (dK.trans hY)) _
  have hY1 : D ≤ D + E1 := le_self_add
  have hY2 : D ≤ D + E1 + E2 := hY1.trans le_self_add
  have hE1 : E1 ≤ D + E1 := le_add_self
  have hE2 : E2 ≤ D + E1 + E2 := le_add_self
  -- `V_F`
  have v1 : p.iN a (p.h u (mc po (mc (La n) F))) ≤ ((1 + C : ℝ≥0) : ℝ≥0∞) * (D + E1) :=
    (H.dn ha _).trans (OneEq.b_add (OneEq.b_one (dL.trans hY1)) (mul_le_mul_right (dS.trans hY1) _))
  have v2 : p.sN a (p.h u (mc V (mc po F))) ≤ ((1 + C + 1 : ℝ≥0) : ℝ≥0∞) * (D + E1) :=
    (OneEq.s_V H hn a F).trans (OneEq.b_add v1 (OneEq.b_one hE1))
  have v3 : p.sN a (p.h u (mc V F)) ≤ ((1 + C + 1 + C : ℝ≥0) : ℝ≥0∞) * (D + E1) := by
    refine (H.up ha _).trans (OneEq.b_add ?_ (cK hY1 _ k2))
    rw [← OneEq.V_po]; exact v2
  -- with `E2`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = D + E1 + E2 := ⟨_, rfl⟩
  have v4 : p.sN a (p.h u (mc V (mc po F))) ≤ ((1 + C + 1 : ℝ≥0) : ℝ≥0∞) * Y := v2.trans (mul_le_mul_right (by rw [hY]; exact le_self_add) _)
  rw [← hY] at hY2 hE2 ⊢
  have w1 : p.iN a (p.h u (mc V (mc po F))) + E2 ≤ ((1 + C + 1 + 1 : ℝ≥0) : ℝ≥0∞) * Y :=
    OneEq.b_add ((p.iN_le_sN a _).trans v4) (OneEq.b_one hE2)
  have w2 : ‖p.bd u a (ha.trans (by norm_num)) (mc po F)‖ₑ ≤ ((1 + C : ℝ≥0) : ℝ≥0∞) * Y :=
    (H.bd ha F).trans (OneEq.b_add (OneEq.b_one (dB.trans hY2)) (cK hY2 _ k1))
  have m3 : ∀ {b : ℕ}, b ≤ 3 → ∀ G, ‖p.co G‖ₑ ≤ p.K F → p.sNeg b (p.h u (mc po G)) ≤ C * Y := fun {b} hb G hG => by
    refine le_trans ?_ ((H.r3 G).trans (cK hY2 G hG))
    rw [OneEq.sNeg_eq, OneEq.sNeg_eq]
    exact OneEq.nS_mono' p fun q j => mul_le_mul_of_nonneg_right (Par.pw_mono hb j) (OneEq.ng_nonneg _ _)
  have m2 : p.sLow a (p.h u (mc po F)) ≤ C * Y := by
    refine le_trans ?_ ((H.r2 F).trans (cK hY2 F k1))
    rw [OneEq.sLow_eq, OneEq.sLow_eq]
    exact OneEq.nS_mono' p fun q j => mul_le_mul_of_nonneg_right (Par.pw_mono ha j) (OneEq.lo_nonneg _)
  have f1 := (OneEq.s_f H a (ha.trans (by norm_num)) (mc po F)).trans (OneEq.b_add (OneEq.b_add (OneEq.b_add w2 (OneEq.b_mul C w1)) m2) (m3 ha F k1))
  have f2 := (H.up ha F).trans (OneEq.b_add f1 (cK hY2 F k1))
  have g1 := (OneEq.i_Vb H a ha (mc po F)).trans (OneEq.b_mul 2 (OneEq.b_add (OneEq.b_add w2 (OneEq.b_mul 2 w1))
    (by rw [OneEq.Vb_po]; exact m3 ha _ k3)))
  rw [OneEq.Vb_po] at g1
  have g2 := (H.upi ha _).trans (OneEq.b_add g1 (cK hY2 _ k3))
  have hC' : (1:ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨OneEq.b_le v3 ?_, OneEq.b_le f2 ?_, OneEq.b_le g2 ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]; push_cast; nlinarith
  · rw [← NNReal.coe_le_coe]; push_cast; nlinarith
  · rw [← NNReal.coe_le_coe]; push_cast; nlinarith
  · rintro rfl
    have i1 := (OneEq.i_f H 1 (by norm_num) (mc po F)).trans (OneEq.b_add (OneEq.b_add w2 w1) (m3 le_rfl F k1))
    have i2 := (H.upi le_rfl F).trans (OneEq.b_add i1 (cK hY2 F k1))
    refine OneEq.b_le i2 ?_
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith
  · rintro rfl
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y + p.sN 1 (p.raw (p.err2 u 3 le_rfl (mc po F))) := ⟨_, rfl⟩
    rw [← hZ]
    have hYZ : Y ≤ Z := by rw [hZ]; exact le_self_add
    have j1 := (OneEq.s_Vb H (mc po F)).trans (OneEq.b_mul 2 (OneEq.b_add (f1.trans (mul_le_mul_right hYZ _))
      (OneEq.b_add ((p.sN_mono (by norm_num) _).trans (v4.trans (mul_le_mul_right hYZ _))) (OneEq.b_one (by rw [hZ]; exact le_add_self)))))
    rw [OneEq.Vb_po] at j1
    have j2 := (H.up (by norm_num) _).trans (OneEq.b_add j1 (cK (hY2.trans hYZ) _ k3))
    refine OneEq.b_le j2 ?_
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith

/-- The absorption of the small terms. -/
theorem OneEq.close {C B d : ℝ≥0} {A K X E : ℝ≥0∞} (hX : X < ⊤) (hd : 4 * C * (3 * d) ≤ 1 / 2) (hK : K ≤ B * A)
    (hE : E ≤ 3 * d * (A + X)) (h : X ≤ 4 * C * (A + K + E) + K) : X ≤ ((2 * (4 * C * (1 + B + 3 * d) + B) : ℝ≥0) : ℝ≥0∞) * A := by
  have h1 : X ≤ (4 * C * (1 + B + 3 * d) + B : ℝ≥0) * A + ((4 * C * (3 * d) : ℝ≥0) : ℝ≥0∞) * X := by
    refine h.trans ((add_le_add (mul_le_mul_right (add_le_add (add_le_add le_rfl hK) hE) _) hK).trans (le_of_eq ?_))
    push_cast; ring
  have h2 : ((4 * C * (3 * d) : ℝ≥0) : ℝ≥0∞) ≤ 1 / 2 := by
    calc _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hd
      _ = 1 / 2 := by rw [ENNReal.coe_div two_ne_zero]; rfl
  refine (absorb hX h2 h1).trans (le_of_eq ?_)
  push_cast; ring

/-- **The estimate for one linear equation.** -/
theorem one_eq (fx : Fx) : Unif fx fun C p u => ∀ n : ℕ, 2 ≤ n → n ≤ 5 → ∀ F, SymN p.N F →
    p.sz3 u F ≤ C * (p.iN 3 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ + ‖p.bd u 3 (by norm_num) F‖ₑ) ∧
    p.szk u F ≤ C * (p.iN 1 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ + ‖p.bd u 1 (by norm_num) F‖ₑ) := by
  obtain ⟨C8, δ8, d8, h8⟩ := one_eq_raw fx
  obtain ⟨C7, δ7, d7, h7⟩ := err_bounds fx
  obtain ⟨C1, h1⟩ := core_dirichlet fx
  obtain ⟨C5, δ5, d5, h5⟩ := bd_recover fx
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, δ = min (min δ8 δ7) (min δ5 (min (1 / (C1 + 1)) (1 / (24 * C8 * C7 + 1)))) := ⟨_, rfl⟩
  have l8 : δ ≤ δ8 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have l7 : δ ≤ δ7 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have l5 : δ ≤ δ5 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have l1 : δ ≤ 1 / (C1 + 1) := by rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l0 : δ ≤ 1 / (24 * C8 * C7 + 1) := by rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hd : 4 * C8 * (3 * (C7 * δ)) ≤ 1 / 2 := by
    have h0 : 24 * C8 * C7 * δ ≤ 1 := by
      calc 24 * C8 * C7 * δ ≤ (24 * C8 * C7 + 1) * (1 / (24 * C8 * C7 + 1)) := mul_le_mul' le_self_add l0
        _ = 1 := mul_one_div_cancel (by positivity)
    rw [← NNReal.coe_le_coe] at h0 ⊢
    push_cast at h0 ⊢
    linarith
  refine ⟨2 * (4 * C8 * (1 + C1 * (C5 + 1) + 3 * (C7 * δ)) + C1 * (C5 + 1)), δ, by rw [hδ]; positivity, fun p u hs n hn hn5 F hF => ?_⟩
  have hR : (C1:ℝ) ≤ p.Ro := by
    have h2 := hs.R.trans (NNReal.coe_le_coe.2 l1)
    push_cast at h2
    have h3 := p.Ro_pos
    have h4 : (0:ℝ) < C1 + 1 := by positivity
    rw [inv_eq_one_div, div_le_div_iff₀ h3 h4] at h2
    linarith
  -- the core
  have k1 : ∀ (a : ℕ) (ha : a ≤ 5), p.K F ≤ ((C1 * (C5 + 1) : ℝ≥0) : ℝ≥0∞) *
      (p.iN a (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ + ‖p.bd u a ha F‖ₑ) := fun a ha => by
    refine (h1 p hR n hn hn5 F hF).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    have e1 := (h5 p u (hs.mono l5) F (symS_of_sym hF)).trans (mul_le_mul_right (p.bd_mono u (Nat.zero_le a) ha F) _)
    rw [ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul]
    exact add_le_add (e1.trans (mul_le_mul_right le_add_self _)) (le_add_self.trans le_self_add)
  have r8 := h8 p u (hs.mono l8) n hn hn5
  have r7 := fun a ha => h7 p u δ l7 hs a ha F hF n hn5
  have fK : p.K F < ⊤ := (finite p u F 0 0).2.2.1
  have fs : ∀ {a}, a ≤ 3 → ∀ G, p.sN a (p.h u G) < ⊤ := fun ha G => OneEq.fin_s _ ha G
  have fi : ∀ {a}, a ≤ 3 → ∀ G, p.iN a (p.h u G) < ⊤ := fun ha G => OneEq.fin_i _ ha G
  constructor
  · obtain ⟨A, hA⟩ : ∃ A, A = p.iN 3 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ + ‖p.bd u 3 (by norm_num) F‖ₑ := ⟨_, rfl⟩
    obtain ⟨g1, g2, g3, -, g5⟩ := r8 3 le_rfl F hF
    obtain ⟨e1, e2, -⟩ := r7 3 le_rfl
    obtain ⟨-, -, e3⟩ := r7 1 (by norm_num)
    have g5 := g5 rfl
    have k2 := k1 3 (by norm_num)
    rw [← hA] at g1 g2 g3 g5 k2 ⊢
    obtain ⟨X, hX⟩ : ∃ X, X = p.sz3 u F := ⟨_, rfl⟩
    have hX' := hX
    unfold Par.sz3 Par.szF at hX'
    have hfin : X < ⊤ := by
      rw [hX']
      exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨fs le_rfl _, fs le_rfl _⟩, fi le_rfl _⟩, fK⟩, fs (by norm_num) _⟩
    have t1 : p.iN 3 (p.h u (mc V F)) + p.iN 3 (p.h u (mc Vb F)) + p.K F ≤ X := by
      rw [hX']
      refine le_trans ?_ (le_self_add (b := p.sN 1 (p.h u (mc Vb F))))
      gcongr
      exact (p.iN_le_sN _ _).trans le_add_self
    have t2 : p.sN 1 (p.h u (mc V F)) + p.sN 1 (p.h u (mc Vb F)) + p.K F ≤ X := by
      rw [hX']
      calc _ = p.sN 1 (p.h u (mc V F)) + p.K F + p.sN 1 (p.h u (mc Vb F)) := by ring
        _ ≤ _ := by
          gcongr
          exact (p.sN_mono (by norm_num) _).trans (le_add_self.trans le_self_add)
    have hda : p.iN 3 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ ≤ A := by rw [hA]; exact le_self_add
    rw [← hX]
    refine OneEq.close (E := p.iN 3 (p.raw (p.err1 u 3 le_rfl n F)) + p.iN 3 (p.raw (p.err2 u 3 le_rfl (mc po F)))
      + p.sN 1 (p.raw (p.err2 u 3 le_rfl (mc po F)))) hfin hd k2 ?_ ?_
    · push_cast
      calc _ ≤ (C7:ℝ≥0∞) * δ * (A + X) + C7 * δ * (A + X) + C7 * δ * (A + X) := by
            refine add_le_add (add_le_add (e1.trans (mul_le_mul_right ?_ _)) (e2.trans (mul_le_mul_right ?_ _))) (e3.trans (mul_le_mul_right ?_ _))
            · calc _ = (p.iN 3 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ) + (p.iN 3 (p.h u (mc V F)) + p.iN 3 (p.h u (mc Vb F)) + p.K F) := by ring
                _ ≤ _ := add_le_add hda t1
            · exact t1.trans le_add_self
            · exact t2.trans le_add_self
        _ = _ := by ring
    · conv_lhs => rw [hX']
      set E1 := p.iN 3 (p.raw (p.err1 u 3 le_rfl n F))
      set E2 := p.iN 3 (p.raw (p.err2 u 3 le_rfl (mc po F)))
      set E3 := p.sN 1 (p.raw (p.err2 u 3 le_rfl (mc po F)))
      calc _ ≤ C8 * (A + p.K F + (E1 + E2 + E3)) + C8 * (A + p.K F + (E1 + E2 + E3)) + C8 * (A + p.K F + (E1 + E2 + E3)) + p.K F
              + C8 * (A + p.K F + (E1 + E2 + E3)) := by
            refine add_le_add (add_le_add (add_le_add (add_le_add (g2.trans (mul_le_mul_right ?_ _)) (g1.trans (mul_le_mul_right ?_ _)))
              (g3.trans (mul_le_mul_right ?_ _))) le_rfl) (g5.trans (mul_le_mul_right ?_ _))
            · rw [add_assoc (A + p.K F)]; exact add_le_add le_rfl le_self_add
            · exact add_le_add le_rfl (le_self_add.trans le_self_add)
            · rw [add_assoc (A + p.K F)]; exact add_le_add le_rfl le_self_add
            · rw [add_assoc (A + p.K F), add_assoc (A + p.K F)]
        _ = _ := by ring
  · obtain ⟨A, hA⟩ : ∃ A, A = p.iN 1 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ + ‖p.bd u 1 (by norm_num) F‖ₑ := ⟨_, rfl⟩
    obtain ⟨g1, g2, g3, g5, -⟩ := r8 1 (by norm_num) F hF
    obtain ⟨e1, e2, -⟩ := r7 1 (by norm_num)
    have g5 := g5 rfl
    have k2 := k1 1 (by norm_num)
    rw [← hA] at g1 g2 g3 g5 k2 ⊢
    obtain ⟨X, hX⟩ : ∃ X, X = p.szk u F := ⟨_, rfl⟩
    have hX' := hX
    unfold Par.szk Par.szF at hX'
    have hfin : X < ⊤ := by
      rw [hX']
      exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨fs (by norm_num) _, fs (by norm_num) _⟩, fi (by norm_num) _⟩, fK⟩, fi le_rfl _⟩
    have t1 : p.iN 1 (p.h u (mc V F)) + p.iN 1 (p.h u (mc Vb F)) + p.K F ≤ X := by
      rw [hX']
      refine le_trans ?_ (le_self_add (b := p.iN 3 (p.h u F)))
      gcongr
      exact (p.iN_le_sN _ _).trans le_add_self
    have hda : p.iN 1 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ ≤ A := by rw [hA]; exact le_self_add
    rw [← hX]
    refine OneEq.close (E := p.iN 1 (p.raw (p.err1 u 3 le_rfl n F)) + p.iN 1 (p.raw (p.err2 u 3 le_rfl (mc po F)))) hfin hd k2 ?_ ?_
    · push_cast
      calc _ ≤ (C7:ℝ≥0∞) * δ * (A + X) + C7 * δ * (A + X) := by
            refine add_le_add (e1.trans (mul_le_mul_right ?_ _)) (e2.trans (mul_le_mul_right ?_ _))
            · calc _ = (p.iN 1 (p.h u (mc (La n) F)) + ‖p.co (mc (La n) F)‖ₑ) + (p.iN 1 (p.h u (mc V F)) + p.iN 1 (p.h u (mc Vb F)) + p.K F) := by ring
                _ ≤ _ := add_le_add hda t1
            · exact t1.trans le_add_self
        _ ≤ (C7:ℝ≥0∞) * δ * (A + X) + C7 * δ * (A + X) + C7 * δ * (A + X) := le_self_add
        _ = _ := by ring
    · conv_lhs => rw [hX']
      set E1 := p.iN 1 (p.raw (p.err1 u 3 le_rfl n F))
      set E2 := p.iN 1 (p.raw (p.err2 u 3 le_rfl (mc po F)))
      calc _ ≤ C8 * (A + p.K F + (E1 + E2)) + C8 * (A + p.K F + (E1 + E2)) + C8 * (A + p.K F + (E1 + E2)) + p.K F
              + C8 * (A + p.K F + (E1 + E2)) := by
            refine add_le_add (add_le_add (add_le_add (add_le_add (g2.trans (mul_le_mul_right ?_ _)) (g1.trans (mul_le_mul_right ?_ _)))
              (g3.trans (mul_le_mul_right ?_ _))) le_rfl) (g5.trans (mul_le_mul_right ?_ _))
            · rw [add_assoc (A + p.K F)]
            · exact add_le_add le_rfl le_self_add
            · rw [add_assoc (A + p.K F)]
            · rw [add_assoc (A + p.K F)]
        _ = _ := by ring

end

end ExA

end KerrPerfectFluid
