import KerrSource.Core.Equation.DerivativeIdentities
import KerrSource.Core.Equation.PathODE

/-! # The coefficients of the errors: size, inverse, finiteness -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

variable {fx : Fx}

/-! ## First derivatives in the core: finiteness -/

theorem co_dY (p : Par fx) (F : Mu Fld) :
    ‖p.co (mc dY F)‖ₑ ≤ 2 * (‖p.co (mc PP F)‖ₑ + ‖p.co (mc V F)‖ₑ) := by
  have h1 : ‖p.co (mc dY F - mc po (mc dY F))‖ₑ ≤ 1 * ‖p.co (mc po (mc dY F))‖ₑ := by
    refine co_shift p _ _ _ Prod.swap Prod.swap_injective fun k _ q => ?_
    rw [one_mul, cf_npo, cf_po]
    refine ENNReal.ofReal_le_ofReal ?_
    have hZ : 0 < p.Z := by linarith [p.Zge]
    obtain ⟨a, b⟩ := q
    simp only [Prod.fst_swap, Prod.snd_swap]
    split
    · rw [abs_zero, zero_mul, zero_mul]; positivity
    · rw [if_pos (by omega), coeff_mc, dY_symm, min_comm, add_comm (a - b)]
  have h2 : ‖p.co (mc po (mc dY F) - mc PP F)‖ₑ ≤ 1 * ‖p.co (mc V F)‖ₑ := by
    refine co_shift p _ _ _ (fun q => (q.1 + 1, q.2 + 1)) (fun q r h => by simpa [Prod.ext_iff] using h) fun k _ q => ?_
    rw [one_mul, map_sub, cf_subF, cf_po, coeff_mc, coeff_mc, coeff_mc, cf_PP, cf_V]
    refine ENNReal.ofReal_le_ofReal ?_
    have hZ : 0 < p.Z := by linarith [p.Zge]
    obtain ⟨a, b⟩ := q
    simp only
    have e : (if a ≤ b then cf (dY (PowerSeries.coeff k F)).1 a b else 0) -
        (if a ≤ b then cf (dY (PowerSeries.coeff k F)).1 a b - (a + 1) * cf (PowerSeries.coeff k F).1 (a + 1) (b + 1) else 0) =
        if a ≤ b then (a + 1) * cf (PowerSeries.coeff k F).1 (a + 1) (b + 1) else 0 := by split <;> ring
    rw [e, show a + 1 - (b + 1) = a - b by omega, show b + 1 - (a + 1) = b - a by omega, show min (a + 1) (b + 1) = min a b + 1 by omega]
    have h3 : |if a ≤ b then ((a:ℝ) + 1) * cf (PowerSeries.coeff k F).1 (a + 1) (b + 1) else 0| ≤
        |((a + 1 : ℕ) : ℝ) * cf (PowerSeries.coeff k F).1 (a + 1) (b + 1)| := by
      push_cast; split
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
    have h4 : (6:ℝ) ^ min a b ≤ 6 ^ (min a b + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 (by positivity) (abs_nonneg _)) (by positivity)
  rw [one_mul] at h1 h2
  have h3 : ‖p.co (mc po (mc dY F))‖ₑ ≤ ‖p.co (mc PP F)‖ₑ + ‖p.co (mc V F)‖ₑ := by
    calc _ = ‖p.co (mc PP F) + p.co (mc po (mc dY F) - mc PP F)‖ₑ := by rw [← map_add, add_sub_cancel]
      _ ≤ _ := (enorm_add_le _ _).trans (add_le_add le_rfl h2)
  calc _ = ‖p.co (mc po (mc dY F)) + p.co (mc dY F - mc po (mc dY F))‖ₑ := by rw [← map_add, add_sub_cancel]
    _ ≤ ‖p.co (mc po (mc dY F))‖ₑ + ‖p.co (mc po (mc dY F))‖ₑ := (enorm_add_le _ _).trans (add_le_add le_rfl h1)
    _ ≤ _ := by rw [two_mul]; exact add_le_add h3 h3
theorem Ro_inv_le (p : Par fx) : ENNReal.ofReal p.Ro⁻¹ ≤ 1 := by
  refine ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ?_)
  linarith [p.Zge, Z_le_Ro p]

/-! ## Values at special fields -/

section ev

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

theorem evF_ze (z n : B) : evF z n ze = z := by
  show ∑' q : ℕ × ℕ, cf zeR q.1 q.2 • (z ^ q.1 * n ^ q.2) = z
  rw [tsum_eq_single (1, 0)]
  · simp [zeR]
  · rintro ⟨a, b⟩ hq
    have : ¬ (a = 1 ∧ b = 0) := fun h => hq (by rw [h.1, h.2])
    simp only [zeR, cf_mkF, this, ite_false, zero_smul]
theorem evF_et (z n : B) : evF z n et = n := by
  show ∑' q : ℕ × ℕ, cf etR q.1 q.2 • (z ^ q.1 * n ^ q.2) = n
  rw [tsum_eq_single (0, 1)]
  · simp [etR]
  · rintro ⟨a, b⟩ hq
    have : ¬ (a = 0 ∧ b = 1) := fun h => hq (by rw [h.1, h.2])
    simp only [etR, cf_mkF, this, ite_false, zero_smul]
theorem evN_K0 (φ : Fld →ₐ[ℝ] B) (N : ℕ) (hN : 0 < N) (m : B) (hm : m ^ N = 0) (G : Fld) : evN φ N m hm (K0 G) = φ G := by
  rw [evN_apply, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; rw [PowerSeries.coeff_C, if_neg hk, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hN) h
theorem evN_congr (φ : Fld →ₐ[ℝ] B) (N : ℕ) (m : B) (hm : m ^ N = 0) (F G : Mu Fld)
    (h : ∀ k < N, PowerSeries.coeff k F = PowerSeries.coeff k G) : evN φ N m hm F = evN φ N m hm G := by
  rw [evN_apply, evN_apply]
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

end ev

theorem norm_sgl_le {N : ℕ} {D : Type} [NormedCommRing D] (i : Ix) (d : D) : ‖(Tr.sgl i d : Tr N D)‖ ≤ ‖d‖ := by
  show ∑ q ∈ liveS N, ‖(if q = i ∧ live N q then d else 0)‖ ≤ ‖d‖
  calc _ ≤ ∑ q ∈ liveS N, if q = i then ‖d‖ else 0 := Finset.sum_le_sum fun q _ => by
        by_cases h1 : q = i <;> by_cases h2 : live N q <;> simp [h1, h2]
        all_goals split <;> simp
    _ ≤ _ := by rw [Finset.sum_ite_eq']; split; exacts [le_rfl, norm_nonneg _]
theorem co_rh (p : Par fx) (F : Mu Fld) : ‖p.co (K0 rhF * F)‖ₑ ≤ 6 * ‖p.co F‖ₑ := by
  have h1 : ‖p.co (K0 rhF)‖ ≤ 6 := by
    have h2 : p.co (K0 rhF) = Tr.cst p.N (LA.sgl (1, 1) 1) := by
      unfold Par.co
      rw [evN_K0 _ _ p.Npos, rhF, map_mul, evF_ze, evF_et, cst_mul, LA.sgl_mul, one_mul]; rfl
    rw [h2]
    refine (norm_sgl_le _ _).trans ?_
    rw [LA.norm_sgl]
    show (6:ℝ) ^ (min (1:ℤ) 1) * p.Z ^ |(1:ℤ) - 1| * |(1:ℝ)| ≤ 6
    simp
  rw [map_mul]
  rw [← ofReal_norm, ← ofReal_norm, show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))

/-! ## Finiteness -/

section fin

variable {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] {W : Wgt ℤ E} {N : ℕ} {w : ℤ → ℝ} {s : Sn E}

theorem pN_fin (p : Par fx) (u : Pth p.toRd) : p.pN u < ⊤ :=
  ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨enorm_lt_top, enorm_lt_top⟩, enorm_lt_top⟩)
theorem gN_fin (hw : ∀ j, 0 ≤ w j) (hm : ∀ i j, w (i + j) ≤ w i * w j) (h1 : w 0 * s.s 1 ≤ 1)
    (hs : ∀ a b, s.s (a * b) ≤ s.s a * s.s b) (z n : Tr N (LA W)) {ν : ℝ} (hν : 0 ≤ ν) (hz : gN w s z < ⊤) (hn : gN w s n < ⊤) (F : Mu Fld) :
    gN w s (evN (evF z n) N (Tr.km N ν) (Tr.km_pow _ _) F) < ⊤ := by
  refine (gN_evN hw hm h1 hs z n hν F).trans_lt (ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  set M : ℝ := max 1 (max (gN w s z).toReal (gN w s n).toReal) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  have h2 : gN w s z ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hz.ne]; exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))
  have h3 : gN w s n ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hn.ne]; exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))
  have h4 := (PowerSeries.coeff k F).2.2 M
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun q : ℕ × ℕ => ENNReal.ofReal (|cf (PowerSeries.coeff k F).1 q.1 q.2| * M ^ (q.1 + q.2))) fun q => ?_) ?_
  · rw [ENNReal.ofReal_mul (abs_nonneg _), pow_add, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hM0, ENNReal.ofReal_pow hM0]
    exact mul_le_mul_right ((gN_mul hw hm hs _ _).trans (mul_le_mul' ((gN_pow hw hm h1 hs _ _).trans (pow_le_pow_left' h2 _))
      ((gN_pow hw hm h1 hs _ _).trans (pow_le_pow_left' h3 _)))) _
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) h4]; exact ENNReal.ofReal_lt_top

end fin

theorem ph_fin (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) : gN (wo p 3) nrm (p.ph u 3 le_rfl F) < ⊤ := by
  have h : Gd p (wo p 3) nrm := gd_wo p 3 (by norm_num) nrm_one fun a b => norm_mul_le a b
  have hP := pN_fin p u
  have h1 : 1 + p.pN u < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hP⟩
  rw [ph_eq]
  refine gN_fin h.w0 h.wm h.one h.sm _ _ p.νnn ((gN_Pz u h (cst_toPA p 3 le_rfl)).trans_lt ?_) ((gN_Pn u h (cst_toPA p 3 le_rfl) _).trans_lt ?_) F
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by finiteness)) h1
  · refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ((gN_Pr u h (cst_toPA p 3 le_rfl) _).trans_lt ?_) ENNReal.ofReal_lt_top) (by finiteness)) h1
    finiteness

/-! ## Constant elements -/

section mulco

variable {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] {W : Wgt ℤ E} {N : ℕ}

/-- Coefficients of the product with a monomial. -/
theorem sgl_mul_co {D : Type} [NormedCommRing D] (i q : Ix) (hq : live N q) (a : D) (f : Tr N D) :
    (Tr.sgl i a * f).co q = if i ≤ q then a * f.co (q - i) else 0 := by
  rw [Tr.co_mul _ _ _ hq]
  split
  · rename_i h
    have hi : live N i := by
      obtain ⟨h1, h2, h3⟩ : i.1 ≤ q.1 ∧ i.2.1 ≤ q.2.1 ∧ i.2.2 ≤ q.2.2 := ⟨h.1, h.2.1, h.2.2⟩
      obtain ⟨h4, h5⟩ := hq
      exact ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (i, q - i)]
    · simp [Tr.sgl, hi]
    · rintro ⟨x, y⟩ h1 h2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1
      have h1 : x + y = q := h1
      have h3 : x ≠ i := fun h3 => h2 (by rw [← h1, h3, add_tsub_cancel_left])
      simp [Tr.sgl, h3]
    · intro h1; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_tsub_cancel_of_le h)) h1
  · rename_i h
    refine Finset.sum_eq_zero ?_
    rintro ⟨x, y⟩ h1
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1
    have h1 : x + y = q := h1
    have h3 : x ≠ i := fun h3 => h (by rw [← h1, h3]; exact le_self_add)
    simp [Tr.sgl, h3]
/-- The product with a constant. -/
theorem cst_mul_co (a : E) (f : Tr N (LA W)) (q : Ix) (j : ℤ) : ((Tr.cst N (LA.sgl 0 a) * f).co q).co j = a * (f.co q).co j := by
  by_cases hq : live N q
  · rw [Tr.cst, sgl_mul_co _ _ hq, if_pos (show ((0, 0, 0) : Ix) ≤ q from zero_le), show q - ((0, 0, 0) : Ix) = q from tsub_zero q, LA.co_mul, tsum_eq_single 0]
    · simp [LA.sgl]
    · intro i hi; simp [LA.sgl, hi]
  · rw [Tr.van _ q hq, Tr.van _ q hq]; simp

end mulco

/-! ## Inverse -/

section inv

variable (p : Par fx)

theorem norm_le_gN (f : p.PA 3 le_rfl) : ‖f‖ₑ ≤ 3 * gN (wo p 3) nrm f := by
  rw [← ofReal_norm, show ‖f‖ = ∑ q ∈ liveS p.N, ‖f.co q‖ from rfl, ENNReal.ofReal_sum_of_nonneg fun q _ => norm_nonneg _, gN_eq]
  refine le_trans ?_ (mul_le_mul_right (ENNReal.sum_le_tsum (liveS p.N)) 3)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [LA.norm_def, ENNReal.ofReal_tsum_of_nonneg (fun j => (Wpa _ _ _ _ 3 _).nonneg j _) (f.co q).sm, gL, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [nn, show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  show om p.Ro p.ri j * (2 * ‖(f.co q).co j‖ + pw 3 j * intA ((f.co q).co j)) ≤ 3 * (om p.Ro p.ri j * pw 3 j * ‖(f.co q).co j‖)
  have h1 := (intA_laws.1 ((f.co q).co j)).2
  have h2 := (pw_laws 3).1 j
  have h3 := norm_nonneg ((f.co q).co j)
  have h4 := p.om_pos j
  have h5 : 2 * ‖(f.co q).co j‖ + pw 3 j * intA ((f.co q).co j) ≤ 3 * (pw 3 j * ‖(f.co q).co j‖) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h2)]
  nlinarith [mul_le_mul_of_nonneg_left h5 h4.le]
theorem geo {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (X : B) (h1 : ‖-X‖ < 1) :
    IsUnit (1 + X) ∧ Ring.inverse (1 + X) = ∑' i : ℕ, (-X) ^ i ∧ Summable fun i : ℕ => (-X) ^ i := by
  have h3 : (1 + X) * ∑' i : ℕ, (-X) ^ i = 1 := by
    have h4 := mul_neg_geom_series (-X) h1
    rwa [sub_neg_eq_add] at h4
  have hu : IsUnit (1 + X) := IsUnit.of_mul_eq_one _ h3
  refine ⟨hu, ?_, summable_geometric_of_norm_lt_one h1⟩
  calc _ = Ring.inverse (1 + X) * ((1 + X) * ∑' i : ℕ, (-X) ^ i) := by rw [h3, mul_one]
    _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
theorem inv_small (X : p.PA 3 le_rfl) (hX : gN (wo p 3) nrm X ≤ ENNReal.ofReal (1 / 6)) :
    IsUnit (1 + X) ∧ gN (wo p 3) nrm (Ring.inverse (1 + X)) ≤ 2 := by
  have h : Gd p (wo p 3) nrm := gd_wo p 3 (by norm_num) nrm_one fun a b => norm_mul_le a b
  have h1 : ‖-X‖ < 1 := by
    have h2 : ‖X‖ₑ ≤ ENNReal.ofReal (1 / 2) := (norm_le_gN p X).trans ((mul_le_mul_right hX 3).trans_eq (by
      rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]; norm_num))
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
    rw [norm_neg]; linarith
  obtain ⟨hu, h4, h6⟩ := geo X h1
  refine ⟨hu, ?_⟩
  rw [h4]
  refine (gN_tsum h.w0 _ h6).trans ?_
  have h5 : gN (wo p 3) nrm (-X) ≤ 2⁻¹ := by
    rw [gN_neg]; refine hX.trans ?_
    rw [show (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc _ ≤ ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ i := ENNReal.tsum_le_tsum fun i => (gN_pow h.w0 h.wm h.one h.sm _ _).trans (pow_le_pow_left' h5 _)
    _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

end inv

/-! ## The coefficients of the errors -/

section coeff

variable (p : Par fx) (u : Pth p.toRd) {δ : ℝ≥0}

theorem gnrm (a : ℕ) (ha : a ≤ 5) : Gd p (wo p a) nrm := gd_wo p a ha nrm_one fun a b => norm_mul_le a b
theorem fn_le (f : CI) : gN (wo p 3) nrm (p.fn 3 le_rfl f) ≤ ENNReal.ofReal ‖f‖ := by
  refine (gN_cst (gnrm p 3 (by norm_num)) 0 f).trans_eq ?_
  rw [(gnrm p 3 (by norm_num)).w1, one_mul]; rfl
theorem lt_le : gN (wo p 3) nrm (p.lt u 3 le_rfl) ≤ p.pN u + ENNReal.ofReal p.ϖ := by
  have h := gnrm p 3 (by norm_num)
  exact (gN_add h.w0 _ _).trans (add_le_add ((gN_serP h (cst_toPA p 3 le_rfl) _).trans (ser_le_pN u).1) (gN_k h _ _ p.ϖpos.le))
theorem dl_le (f : p.LP) : gL (wo p 3) nrm (dl f 3 le_rfl) ≤ ‖f‖ₑ := by
  rw [LP_enorm]
  refine ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_
  have h1 : nrm.s ((dl f 3 le_rfl).co j) ≤ |(j:ℝ)| * |f.co j| :=
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => (abs_mul _ _).le
  have h2 : pw 5 j = pw 3 j * (1 + |(j:ℝ)|) := by
    unfold pw; rw [show 5 = 3 + 2 by norm_num, pow_add, Real.sq_sqrt (by positivity)]
  have h3 := p.w_nonneg 3 j
  calc wo p 3 j * nrm.s ((dl f 3 le_rfl).co j) ≤ wo p 3 j * ((1 + |(j:ℝ)|) * |f.co j|) :=
        mul_le_mul_of_nonneg_left (h1.trans (by nlinarith [abs_nonneg (f.co j)])) h3
    _ = _ := by rw [h2, wo]; ring
theorem dser_le (c : ℕ → p.LP) : gN (wo p 3) nrm (Tr.ser p.N fun k => p.ν ^ k • dl (c k) 3 le_rfl) ≤
    ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ‖c k‖ₑ := by
  refine (gN_ser _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [gL_smul, abs_of_nonneg (pow_nonneg p.νnn k)]
  exact mul_le_mul_right (dl_le p _) _
theorem dlt_le : gN (wo p 3) nrm (p.dlt u 3 le_rfl) ≤ p.pN u := (dser_le p _).trans (ser_le_pN u).1
theorem og_le : gN (wo p 3) nrm (p.og u 3 le_rfl) ≤ p.pN u * (1 + p.pN u) := by
  have h := gnrm p 3 (by norm_num)
  refine (gN_mul h.w0 h.wm h.sm _ _).trans (mul_le_mul' ((dser_le p _).trans (ser_le_pN u).2.1) ?_)
  exact (gN_add h.w0 _ _).trans (add_le_add (gN_one_le h.one) ((gN_serP h (cst_toPA p 3 le_rfl) _).trans (ser_le_pN u).2.2))
theorem norm1x : ‖(1 - Par.xf : CI)‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
  show |1 - (x:ℝ)| ≤ 1
  rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2]
theorem norm2x : ‖(1 - (2:ℝ) • Par.xf : CI)‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
  show |1 - 2 * (x:ℝ)| ≤ 1
  rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2]
theorem fnlt_le (f : CI) (hf : ‖f‖ ≤ 1) : gN (wo p 3) nrm (p.fn 3 le_rfl f * p.lt u 3 le_rfl) ≤ p.pN u + ENNReal.ofReal p.ϖ := by
  have h := gnrm p 3 (by norm_num)
  refine (gN_mul h.w0 h.wm h.sm _ _).trans ((mul_le_mul' ((fn_le p f).trans (ENNReal.ofReal_le_one.2 hf)) (lt_le p u)).trans_eq (one_mul _))
theorem sm2 (hs : p.Sm δ u) : p.pN u + ENNReal.ofReal p.ϖ ≤ ENNReal.ofReal (2 * δ) := by
  rw [two_mul, ENNReal.ofReal_add δ.coe_nonneg δ.coe_nonneg]
  exact add_le_add (by rw [ENNReal.ofReal_coe_nnreal]; exact hs.path) (ENNReal.ofReal_le_ofReal hs.ϖ)
theorem di_le (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 12) : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl) ∧
    gN (wo p 3) nrm (p.di u 3 le_rfl) ≤ 2 :=
  inv_small p _ ((fnlt_le p u _ norm1x).trans ((sm2 p u hs).trans (ENNReal.ofReal_le_ofReal (by linarith))))
theorem rd_le (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 12) : gN (wo p 3) nrm (p.rd u 3 le_rfl) ≤ 2 := by
  have h := gnrm p 3 (by norm_num)
  have h1 : gN (wo p 3) nrm (1 : p.PA 3 le_rfl) ≤ 1 := gN_one_le h.one
  have h2 : gN (wo p 3) nrm (p.fn 3 le_rfl (1 - (2:ℝ) • Par.xf) * p.lt u 3 le_rfl) ≤ 1 :=
    (fnlt_le p u _ norm2x).trans ((sm2 p u hs).trans (ENNReal.ofReal_le_one.2 (by linarith)))
  calc gN (wo p 3) nrm (p.rd u 3 le_rfl) ≤ 1 + 1 := (gN_add h.w0 _ _).trans (add_le_add h1 h2)
    _ = 2 := one_add_one_eq_two
theorem rP_eq {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] (N : ℕ) (ϖ : ℝ) (x : D) (l : ℕ → D) :
    Tr.rP N ϖ x l = Tr.cst N x * (1 + Tr.cst N (1 - x) * (Tr.ser N l + Tr.k1 N ϖ)) := by
  unfold Tr.rP; rw [← cst_mul]; ring
/-- `r̂ = x (1 + (1-x)(ℓ + ϖκ₁))`. -/
theorem Pr_eq : Pr (p.toPA 3 le_rfl) u Par.xf = p.fn 3 le_rfl Par.xf * (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl) := by
  have h2 : (1 - LA.sgl 0 Par.xf : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) = LA.sgl 0 (1 - Par.xf) := by
    refine LA.ext' fun j => ?_
    rw [sub_eq_add_neg, LA.co_add, LA.co_neg, show (1 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) = LA.sgl 0 1 from rfl]
    simp only [LA.sgl]
    split
    · rw [sub_eq_add_neg]
    · simp
  unfold Pr
  rw [rP_eq, h2]; rfl
theorem fn_mul (f g : CI) : p.fn 3 le_rfl f * p.fn 3 le_rfl g = p.fn 3 le_rfl (f * g) := by
  unfold Par.fn; rw [cst_mul, LA.sgl_mul]; rfl

end coeff

end RestrAux

end

end ExA

end KerrPerfectFluid
