import KerrSource.Core.Setup.Size

/-! # Common lemmas on the norms along the path

Functions with values in `Cf` are added pointwise: a sum of families is written as `f + g` (`Pi` instance). -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

/-! ## `ℝ≥0∞` -/

/-- Absorption. -/
theorem absorb {x a : ℝ≥0∞} {c : ℝ≥0∞} (hx : x < ⊤) (hc : c ≤ 1 / 2) (h : x ≤ a + c * x) : x ≤ 2 * a := by
  have h1 : c * x ≤ x / 2 := by
    calc c * x ≤ 1 / 2 * x := by gcongr
      _ = x / 2 := by rw [one_div, mul_comm, div_eq_mul_inv]
  have h2 : x / 2 + x / 2 ≤ a + x / 2 := by rw [ENNReal.add_halves]; exact h.trans (by gcongr)
  have h3 : x / 2 ≤ a := (ENNReal.add_le_add_iff_right (ENNReal.div_lt_top hx.ne two_ne_zero).ne).1 h2
  calc x = 2 * (x / 2) := by rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
    _ ≤ 2 * a := by gcongr

/-! ## `mc` is linear -/

theorem mcL_add (D : Fld →ₗ[ℝ] Fld) (x y : Mu Fld) : mc D (x + y) = mc D x + mc D y := by ext k; simp
theorem mcL_sub (D : Fld →ₗ[ℝ] Fld) (x y : Mu Fld) : mc D (x - y) = mc D x - mc D y := by ext k; simp
theorem mcL_neg (D : Fld →ₗ[ℝ] Fld) (x : Mu Fld) : mc D (-x) = -mc D x := by ext k; simp
theorem mcL_smul (D : Fld →ₗ[ℝ] Fld) (c : ℝ) (x : Mu Fld) : mc D (c • x) = c • mc D x := by ext k; simp
theorem mcL_zero (D : Fld →ₗ[ℝ] Fld) : mc D (0 : Mu Fld) = 0 := by ext k; simp
theorem cF_mul (c : ℝ) (x : Mu Fld) : cF c * x = c • x := by
  ext k : 1
  rw [cF, K0, PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, Algebra.smul_def]
theorem mcL_cF (D : Fld →ₗ[ℝ] Fld) (c : ℝ) (x : Mu Fld) : mc D (cF c * x) = cF c * mc D x := by
  rw [cF_mul, cF_mul, mcL_smul]

namespace Par

variable (p : Par fx) (u : Pth p.toRd)

/-! ## Coefficients -/

section raw

variable {a : ℕ} {ha : a ≤ 3} (f g : p.PA a ha)

theorem raw_add : p.raw (f + g) = p.raw f + p.raw g := rfl
theorem raw_neg : p.raw (-f) = -p.raw f := rfl
theorem raw_sub : p.raw (f - g) = p.raw f - p.raw g := by rw [sub_eq_add_neg, sub_eq_add_neg, raw_add, raw_neg]
theorem raw_smul (c : ℝ) : p.raw (c • f) = c • p.raw f := rfl

end raw

theorem h_add (F G : Mu Fld) : p.h u (F + G) = p.h u F + p.h u G := by unfold h; rw [map_add]; rfl
theorem h_sub (F G : Mu Fld) : p.h u (F - G) = p.h u F - p.h u G := by unfold h; rw [map_sub, raw_sub]

theorem h_smul (c : ℝ) (F : Mu Fld) : p.h u (c • F) = c • p.h u F := by unfold h; rw [map_smul]; rfl
theorem h_zero : p.h u 0 = 0 := by unfold h; rw [map_zero]; rfl
theorem h_mul (F G : Mu Fld) : p.h u (F * G) = p.raw (p.ph u 3 le_rfl F * p.ph u 3 le_rfl G) := by unfold h; rw [map_mul]

/-! ## The two norms -/

theorem om_pos (j : ℤ) : 0 < om p.Ro p.ri j := (om_laws p.ri_pos p.ri_le).1 j
theorem pw_pos (a : ℕ) (j : ℤ) : 0 < pw a j := zero_lt_one.trans_le ((pw_laws a).1 j)
theorem w_nonneg (a : ℕ) (j : ℤ) : 0 ≤ om p.Ro p.ri j * pw a j := (mul_pos (p.om_pos j) (pw_pos a j)).le
theorem pw_mono {a b : ℕ} (h : a ≤ b) (j : ℤ) : pw a j ≤ pw b j := by
  have h1 : 1 ≤ Real.sqrt (1 + |(j:ℝ)|) := by
    rw [Real.one_le_sqrt]; linarith [abs_nonneg (j:ℝ)]
  exact pow_le_pow_right₀ h1 h

theorem sN_add (a : ℕ) (c d : Cf) : p.sN a (c + d) ≤ p.sN a c + p.sN a d := by
  unfold sN
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun q => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (p.w_nonneg a j) (norm_nonneg _)) (mul_nonneg (p.w_nonneg a j) (norm_nonneg _)), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_add_le _ _) (p.w_nonneg a j))
theorem iN_add (a : ℕ) (c d : Cf) : p.iN a (c + d) ≤ p.iN a c + p.iN a d := by
  unfold iN
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun q => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (p.w_nonneg a j) (intA_laws.1 _).1) (mul_nonneg (p.w_nonneg a j) (intA_laws.1 _).1), ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (intA_laws.2.1 _ _) (p.w_nonneg a j))
theorem sN_smul (a : ℕ) (r : ℝ) (c : Cf) : p.sN a (r • c) = ENNReal.ofReal |r| * p.sN a c := by
  unfold sN
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg r)]
  congr 1
  rw [show (r • c) q j = r • c q j from rfl, norm_smul, Real.norm_eq_abs]; ring
theorem iN_smul (a : ℕ) (r : ℝ) (c : Cf) : p.iN a (r • c) = ENNReal.ofReal |r| * p.iN a c := by
  unfold iN
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg r)]
  congr 1
  rw [show (r • c) q j = r • c q j from rfl, intA_laws.2.2.1]; ring
theorem neg_eq (c : Cf) : -c = (-1 : ℝ) • c := by rw [neg_smul, one_smul]
theorem sN_neg (a : ℕ) (c : Cf) : p.sN a (-c) = p.sN a c := by rw [neg_eq, sN_smul]; simp
theorem iN_neg (a : ℕ) (c : Cf) : p.iN a (-c) = p.iN a c := by rw [neg_eq, iN_smul]; simp
theorem sN_sub (a : ℕ) (c d : Cf) : p.sN a (c - d) ≤ p.sN a c + p.sN a d := by
  rw [sub_eq_add_neg]; exact (p.sN_add a _ _).trans_eq (by rw [sN_neg])
theorem iN_sub (a : ℕ) (c d : Cf) : p.iN a (c - d) ≤ p.iN a c + p.iN a d := by
  rw [sub_eq_add_neg]; exact (p.iN_add a _ _).trans_eq (by rw [iN_neg])
theorem sN_mono {a b : ℕ} (h : a ≤ b) (c : Cf) : p.sN a c ≤ p.sN b c :=
  ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pw_mono h j) (p.om_pos j).le) (norm_nonneg _))
theorem iN_mono {a b : ℕ} (h : a ≤ b) (c : Cf) : p.iN a c ≤ p.iN b c :=
  ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pw_mono h j) (p.om_pos j).le) (intA_laws.1 _).1)
theorem iN_le_sN (a : ℕ) (c : Cf) : p.iN a c ≤ p.sN a c :=
  ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (intA_laws.1 _).2 (p.w_nonneg a j))

/-! ## Norms of values -/

/-- The norm in `PT a` is the weighted sum over the coefficients at the point. -/
theorem at_norm (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) (x : I01) :
    ‖p.at_ u a ha x F‖ₑ = ∑' (q : Ix) (j : ℤ), ENNReal.ofReal (om p.Ro p.ri j * pw a j * |p.h u F q j x|) := by
  have e1 : ∀ q, ‖(p.at_ u a ha x F).co q‖ₑ = ∑' j : ℤ, ENNReal.ofReal (om p.Ro p.ri j * pw a j * |p.h u F q j x|) := fun q => by
    rw [← ofReal_norm_eq_enorm, LA.norm_def, ENNReal.ofReal_tsum_of_nonneg (fun j => (Wpt _ _ _ _ a).nonneg j _) ((p.at_ u a ha x F).co q).sm]
    refine tsum_congr fun j => ?_
    rw [← p.at_ph u a ha F x q j]; rfl
  have e2 : ‖p.at_ u a ha x F‖ₑ = ∑ q ∈ liveS p.N, ‖(p.at_ u a ha x F).co q‖ₑ := by
    rw [← ofReal_norm_eq_enorm, show ‖p.at_ u a ha x F‖ = ∑ q ∈ liveS p.N, ‖(p.at_ u a ha x F).co q‖ from rfl,
      ENNReal.ofReal_sum_of_nonneg fun q _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun q _ => ofReal_norm_eq_enorm _
  rw [e2, tsum_eq_sum (s := liveS p.N)]
  · exact Finset.sum_congr rfl fun q _ => e1 q
  · intro q hq
    have hl : ¬ live p.N q := fun hl => hq (by
      obtain ⟨h1, h2⟩ := hl
      simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, h2⟩, h1, h2⟩)
    rw [← e1 q, (p.at_ u a ha x F).van q hl, enorm_zero]
theorem bd_mono {a b : ℕ} (h : a ≤ b) (hb : b ≤ 5) (F : Mu Fld) : ‖p.bd u a (h.trans hb) F‖ₑ ≤ ‖p.bd u b hb F‖ₑ := by
  have e : ∀ c (hc : c ≤ 5), ‖p.bd u c hc F‖ₑ = _ := fun c hc => p.at_norm u c hc F ⟨1, by norm_num⟩
  rw [e, e]
  exact ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pw_mono h j) (p.om_pos j).le) (abs_nonneg _))
/-- Values on `S` are bounded by the `sup` along the path. -/
theorem bd_le_sN (a : ℕ) (ha : a ≤ 5) (F : Mu Fld) : ‖p.bd u a ha F‖ₑ ≤ p.sN a (p.h u F) := by
  rw [show ‖p.bd u a ha F‖ₑ = _ from p.at_norm u a ha F ⟨1, by norm_num⟩]
  exact ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (p.h u F q j) _) (p.w_nonneg a j))

/-! ## The core -/

theorem K_add (F G : Mu Fld) : p.K (F + G) ≤ p.K F + p.K G := by
  unfold K
  rw [mcL_add, mcL_add, map_add, map_add, map_add]
  calc _ ≤ (‖p.co F‖ₑ + ‖p.co G‖ₑ) + (‖p.co (mc V F)‖ₑ + ‖p.co (mc V G)‖ₑ) + (‖p.co (mc Vb F)‖ₑ + ‖p.co (mc Vb G)‖ₑ) :=
        add_le_add (add_le_add (enorm_add_le _ _) (enorm_add_le _ _)) (enorm_add_le _ _)
    _ = _ := by ring
theorem co_le_K (F : Mu Fld) : ‖p.co F‖ₑ ≤ p.K F ∧ ‖p.co (mc V F)‖ₑ ≤ p.K F ∧ ‖p.co (mc Vb F)‖ₑ ≤ p.K F :=
  ⟨le_self_add.trans le_self_add, le_add_self.trans le_self_add, le_add_self⟩

theorem Sm.mono {p : Par fx} {δ δ' : ℝ≥0} {u : Pth p.toRd} (h : p.Sm δ u) (hd : δ ≤ δ') : p.Sm δ' u :=
  ⟨h.R.trans (by exact_mod_cast hd), h.ϖ.trans (by exact_mod_cast hd), h.path.trans (by exact_mod_cast hd)⟩

end Par

end

end ExA

end KerrPerfectFluid
