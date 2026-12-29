import KerrSource.Core.Equation.PathElements

/-! # Weights and seminorms on `CI`, and the bounds behind the restriction to the path -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

namespace RestrAux

variable {fx : Fx}

/-! ## The core -/

theorem co_mono (p : Par fx) (F G : Mu Fld)
    (h : ∀ k < p.N, ∀ a b, |cf (PowerSeries.coeff k F).1 a b| ≤ |cf (PowerSeries.coeff k G).1 a b|) : ‖p.co F‖ₑ ≤ ‖p.co G‖ₑ := by
  have hZ : 0 ≤ p.Z := by have := p.Zge; linarith
  rw [co_norm, co_norm]
  refine Finset.sum_le_sum fun k hk => mul_le_mul_right (ENNReal.tsum_le_tsum fun q => ENNReal.ofReal_le_ofReal ?_) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h k (Finset.mem_range.1 hk) _ _) (by positivity)) (by positivity)
theorem cf_po (F : Mu Fld) (k a b : ℕ) : cf (PowerSeries.coeff k (mc po F)).1 a b = if a ≤ b then cf (PowerSeries.coeff k F).1 a b else 0 := by
  rw [coeff_mc]; exact cf_mkF (fun a b => if a ≤ b then cf (PowerSeries.coeff k F).1 a b else 0) a b
theorem cf_sub (F G : FR) (a b : ℕ) : cf (F - G) a b = cf F a b - cf G a b := by simp [cf]
theorem cf_npo (F : Mu Fld) (k a b : ℕ) :
    cf (PowerSeries.coeff k (F - mc po F)).1 a b = if a ≤ b then 0 else cf (PowerSeries.coeff k F).1 a b := by
  rw [map_sub, AddSubgroupClass.coe_sub, cf_sub, cf_po]; split <;> simp
theorem co_po (p : Par fx) (F : Mu Fld) : ‖p.co (mc po F)‖ₑ ≤ ‖p.co F‖ₑ :=
  co_mono p _ _ fun k _ a b => by rw [cf_po]; split <;> simp
theorem co_npo (p : Par fx) (F : Mu Fld) : ‖p.co (F - mc po F)‖ₑ ≤ ‖p.co F‖ₑ :=
  co_mono p _ _ fun k _ a b => by rw [cf_npo]; split <;> simp

/-! ## Seminorms -/

def nrm : Sn CI := ⟨fun f => ‖f‖, norm_nonneg, norm_add_le, fun r a => by rw [norm_smul, Real.norm_eq_abs], fun _ => le_rfl⟩
def intS : Sn CI := ⟨intA, fun f => (intA_laws.1 f).1, intA_laws.2.1, intA_laws.2.2.1, fun f => (intA_laws.1 f).2⟩
def cut (m : C(I01, I01)) : Sn CI := ⟨fun f => ‖f.comp m‖, fun _ => norm_nonneg _, fun a b => norm_add_le (a.comp m) (b.comp m),
  fun r a => by rw [show (r • a).comp m = r • a.comp m from rfl, norm_smul, Real.norm_eq_abs],
  fun a => (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => a.norm_coe_le_norm (m x)⟩
theorem nrm_one : nrm.s 1 ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by simp
theorem cut_one (m : C(I01, I01)) : (cut m).s 1 ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by simp
theorem cut_mul (m : C(I01, I01)) (a b : CI) : (cut m).s (a * b) ≤ (cut m).s a * (cut m).s b := norm_mul_le (a.comp m) (b.comp m)

/-! ## Weights -/

section weights

variable (p : Par fx)

def wo (a : ℕ) (j : ℤ) : ℝ := om p.Ro p.ri j * pw a j
def wi (j : ℤ) : ℝ := p.ri ^ j * pw 3 j
theorem pw_zero (a : ℕ) : pw a 0 = 1 := (pw_laws a).2.2.2
theorem om_zero : om p.Ro p.ri 0 = 1 := (om_laws p.ri_pos p.ri_le).2.2
theorem ri_le_om (j : ℤ) : p.ri ^ j ≤ om p.Ro p.ri j := by
  unfold om; split
  · exact zpow_le_zpow_left₀ ‹_› p.ri_pos.le p.ri_le
  · exact le_rfl
theorem wo_sub (a : ℕ) (i j : ℤ) : wo p a (i + j) ≤ wo p a i * wo p a j := by
  unfold wo
  calc _ ≤ (om p.Ro p.ri i * om p.Ro p.ri j) * (pw a i * pw a j) :=
        mul_le_mul ((om_laws p.ri_pos p.ri_le).2.1 i j) ((pw_laws a).2.1 i j) (Par.pw_pos _ _).le (mul_pos (p.om_pos i) (p.om_pos j)).le
    _ = _ := by ring
theorem gd_wo {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] {s : Sn E} (a : ℕ) (ha : a ≤ 5) (h1 : s.s 1 ≤ 1)
    (hm : ∀ a b, s.s (a * b) ≤ s.s a * s.s b) : Gd p (wo p a) s :=
  ⟨p.w_nonneg a, wo_sub p a, by unfold wo; rw [om_zero, pw_zero, one_mul], h1, hm,
    fun j => mul_le_mul_of_nonneg_left (Par.pw_mono ha j) (p.om_pos j).le⟩
theorem gd_wi {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] {s : Sn E} (h1 : s.s 1 ≤ 1)
    (hm : ∀ a b, s.s (a * b) ≤ s.s a * s.s b) : Gd p (wi p) s :=
  ⟨fun j => mul_nonneg (zpow_nonneg p.ri_pos.le _) (Par.pw_pos _ _).le, fun i j => by
    unfold wi
    rw [zpow_add₀ p.ri_pos.ne']
    calc _ ≤ (p.ri ^ i * p.ri ^ j) * (pw 3 i * pw 3 j) :=
          mul_le_mul_of_nonneg_left ((pw_laws 3).2.1 i j) (mul_nonneg (zpow_nonneg p.ri_pos.le _) (zpow_nonneg p.ri_pos.le _))
      _ = _ := by ring, by unfold wi; rw [pw_zero, zpow_zero, one_mul], h1, hm,
    fun j => mul_le_mul (ri_le_om p j) (Par.pw_mono (by norm_num) j) (Par.pw_pos _ _).le (p.om_pos j).le⟩
theorem sqrt2_cube : Real.sqrt 2 ^ 3 ≤ 2.829 := by
  have h : Real.sqrt 2 ≤ 1.41422 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc Real.sqrt 2 ^ 3 ≤ 1.41422 ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 3
    _ ≤ _ := by norm_num
theorem pw31 : pw 3 1 ≤ 2.829 ∧ pw 3 (-1) ≤ 2.829 := by
  have h := sqrt2_cube
  constructor <;> unfold pw <;> norm_num <;> norm_num at h <;> exact h

end weights

/-! ## The path is small -/

section small

variable {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] {W : Wgt ℤ E} {p : Par fx} {u : Pth p.toRd}
  {w : ℤ → ℝ} {s : Sn E} {φ : p.LP →ₐ[ℝ] LA W} {δ : ℝ≥0}

theorem sm_P (hs : p.Sm δ u) : 1 + p.pN u ≤ ENNReal.ofReal (1 + δ) := by
  rw [ENNReal.ofReal_add zero_le_one δ.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]; exact add_le_add le_rfl hs.path
theorem Pz_le (h : Gd p w s) (hφ : Cst p φ) (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1) :
    gN w s (Pz φ u) ≤ ENNReal.ofReal (w (-1) * ((1 + 2 * δ) * (1 + δ))) := by
  have h0 := p.ϖpos
  have h1 := hs.ϖ
  refine (gN_Pz u h hφ).trans ?_
  rw [ENNReal.ofReal_mul (h.w0 _), ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  refine mul_le_mul' (mul_le_mul' le_rfl ?_) (sm_P hs)
  rw [← ENNReal.ofReal_pow h0.le, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)
theorem Pr_le (h : Gd p w s) (hφ : Cst p φ) (hs : p.Sm δ u) (x : E) :
    gN w s (Pr φ u x) ≤ ENNReal.ofReal (s.s x + s.s (x * (1 - x)) * (2 * δ)) := by
  refine (gN_Pr u h hφ x).trans ?_
  rw [ENNReal.ofReal_add (s.nonneg _) (mul_nonneg (s.nonneg _) (by positivity)), ENNReal.ofReal_mul (s.nonneg _)]
  refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
  rw [two_mul, ENNReal.ofReal_add δ.coe_nonneg δ.coe_nonneg]
  exact add_le_add (by rw [ENNReal.ofReal_coe_nnreal]; exact hs.path) (ENNReal.ofReal_le_ofReal hs.ϖ)
theorem Pn_le (h : Gd p w s) (hφ : Cst p φ) (hs : p.Sm δ u) (x : E) :
    gN w s (Pn φ u x) ≤ ENNReal.ofReal ((s.s x + s.s (x * (1 - x)) * (2 * δ)) * w 1 * (1 + δ) * (1 + δ)) := by
  have h0 := s.nonneg x
  have h1 := s.nonneg (x * (1 - x))
  have h2 := h.w0 1
  refine (gN_Pn u h hφ x).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (mul_le_mul' (mul_le_mul' (Pr_le h hφ hs x) le_rfl) ?_) (sm_P hs)
  rw [ENNReal.ofReal_add zero_le_one δ.coe_nonneg, ENNReal.ofReal_one]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hs.ϖ)
/-- A field without the part `b ≥ a`. -/
theorem neg_le (h : Gd p w s) (hφ : Cst p φ) (hs : p.Sm δ u) (hd : (δ:ℝ) ≤ 1 / 2) (x : E) (hx : s.s x ≤ 1) (hx' : s.s (x * (1 - x)) ≤ 1)
    (hw : w (-1) ≤ 9 / p.Z) (F : Mu Fld) :
    gN w s (evN (evF (Pz φ u) (Pn φ u x)) p.N (Tr.km p.N p.ν) (Tr.km_pow _ _) (F - mc po F)) ≤
      ENNReal.ofReal (9 / (2 * fx.θ)) * ENNReal.ofReal p.Ro⁻¹ * ‖p.co F‖ₑ := by
  have hZ := p.Zge
  have hZ0 : 0 < p.Z := by linarith
  have hR := p.Ro_pos
  have hθ := fx.θpos
  have hδ : (0:ℝ) ≤ δ := δ.coe_nonneg
  refine (gN_le_co h _ _ (ENNReal.ofReal (9 / (2 * fx.θ)) * ENNReal.ofReal p.Ro⁻¹) _ fun k _ a b h0 => ?_).trans (mul_le_mul' le_rfl (co_npo p F))
  have hab : b < a := by
    by_contra h1
    exact h0 (by rw [cf_npo, if_pos (not_lt.1 h1)])
  obtain ⟨n, rfl⟩ : ∃ n, a = b + (n + 1) := ⟨a - b - 1, by omega⟩
  have e1 : Pz φ u ^ (b + (n + 1)) * Pn φ u x ^ b = Pr φ u x ^ b * Pz φ u ^ (n + 1) := by rw [← Pz_mul_Pn]; ring
  have h1 : gN w s (Pr φ u x) ≤ ENNReal.ofReal 6 := (Pr_le h hφ hs x).trans (ENNReal.ofReal_le_ofReal (by nlinarith [s.nonneg (x * (1 - x))]))
  have h2 : gN w s (Pz φ u) ≤ ENNReal.ofReal (27 / p.Z) := (Pz_le h hφ hs (by linarith)).trans (ENNReal.ofReal_le_ofReal (by
    have h3 : (1 + 2 * (δ:ℝ)) * (1 + δ) ≤ 3 := by nlinarith
    calc w (-1) * ((1 + 2 * (δ:ℝ)) * (1 + δ)) ≤ 9 / p.Z * 3 := mul_le_mul hw h3 (by positivity) (by positivity)
      _ = _ := by ring))
  rw [e1]
  refine (gN_mul h.w0 h.wm h.sm _ _).trans ((mul_le_mul' ((gN_pow h.w0 h.wm h.one h.sm _ _).trans (pow_le_pow_left' h1 _))
    ((gN_pow h.w0 h.wm h.one h.sm _ _).trans (pow_le_pow_left' h2 _))).trans ?_)
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [min_eq_right (by omega), show b + (n + 1) - b + (b - (b + (n + 1))) = n + 1 by omega]
  have h4 : (27 / p.Z) ^ (n + 1) = (27 / p.Z ^ 2) ^ (n + 1) * p.Z ^ (n + 1) := by rw [← mul_pow]; congr 1; field_simp
  have h5 : 27 / p.Z ^ 2 ≤ 9 / (2 * fx.θ) * p.Ro⁻¹ := by
    have h6 : p.Z ^ 2 = p.Z * (fx.θ * p.Ro) := by rw [pow_two]; rfl
    rw [h6, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : 0 < fx.θ * p.Ro := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hZ h7.le]
  have h6 : 27 / p.Z ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h7 : (27 / p.Z ^ 2) ^ (n + 1) ≤ 9 / (2 * fx.θ) * p.Ro⁻¹ :=
    (pow_le_of_le_one (by positivity) h6 (by omega)).trans h5
  rw [h4]
  calc (6:ℝ) ^ b * ((27 / p.Z ^ 2) ^ (n + 1) * p.Z ^ (n + 1)) ≤ 6 ^ b * ((9 / (2 * fx.θ) * p.Ro⁻¹) * p.Z ^ (n + 1)) := by gcongr
    _ = _ := by ring
/-- A field with only the part `b ≥ a`. -/
theorem pos_le (h : Gd p w s) (x : E) (h1 : gN w s (Pr φ u x) ≤ ENNReal.ofReal 6) (h2 : gN w s (Pn φ u x) ≤ ENNReal.ofReal p.Z) (F : Mu Fld) :
    gN w s (evN (evF (Pz φ u) (Pn φ u x)) p.N (Tr.km p.N p.ν) (Tr.km_pow _ _) (mc po F)) ≤ ‖p.co F‖ₑ := by
  have hZ := p.Zge
  have hZ0 : 0 < p.Z := by linarith
  refine (gN_le_co h _ _ 1 _ fun k _ a b h0 => ?_).trans ((one_mul _).trans_le (co_po p F))
  have hab : a ≤ b := by
    by_contra h3
    exact h0 (by rw [cf_po, if_neg h3])
  obtain ⟨n, rfl⟩ : ∃ n, b = a + n := ⟨b - a, by omega⟩
  have e1 : Pz φ u ^ a * Pn φ u x ^ (a + n) = Pr φ u x ^ a * Pn φ u x ^ n := by rw [← Pz_mul_Pn]; ring
  rw [e1, one_mul, min_eq_left (by omega), show a - (a + n) + (a + n - a) = n by omega, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow hZ0.le]
  exact (gN_mul h.w0 h.wm h.sm _ _).trans (mul_le_mul' ((gN_pow h.w0 h.wm h.one h.sm _ _).trans (pow_le_pow_left' h1 _))
    ((gN_pow h.w0 h.wm h.one h.sm _ _).trans (pow_le_pow_left' h2 _)))

end small

end RestrAux

end

end ExA

end KerrPerfectFluid
