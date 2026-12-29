import KerrSource.Core.Estimate.Arguments
import KerrSource.Core.Estimate.CoupledBlock

/-! # The closed estimate of the laws, `χ` and `α`

The constants may depend on `Ro` and `ϖ`. -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

/-- `P C p u w` for all states that satisfy the assumptions of the a priori estimate; `δ` absolute, `C, r₀, ν₀` after `Ro, ϖ`. -/
def Chn (fx : Fx) (P : ℝ≥0 → ∀ p : Par fx, Pth p.toRd → St → Prop) : Prop :=
  ∃ δ : ℝ≥0, 0 < δ ∧ ∀ Ro ϖ : ℝ, 0 < ϖ → ϖ ≤ δ → ∃ C r0 ν0 : ℝ≥0, 0 < r0 ∧ 0 < ν0 ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St),
    p.Ro = Ro → p.ϖ = ϖ → p.In u δ r0 ν0 w → P C p u w

namespace Chain1

/-! ### The laws -/

theorem cpl_add (E E' : Mu ℝ[X]) (s : Mu Fld) : cpl (E + E') s = cpl E s + cpl E' s := by
  ext k : 1
  rw [map_add, cpl, cpl, cpl, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, map_add]
theorem cpl_zero (s : Mu Fld) : cpl 0 s = 0 := by
  have h := cpl_add 0 0 s
  rw [add_zero] at h; exact left_eq_add.1 h
theorem cpl_C (r : ℝ) (s : Mu Fld) : cpl (K0 (C r)) s = cF r := by
  ext k : 1
  rw [cpl, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · rw [K0, PowerSeries.coeff_zero_C, Nat.sub_zero, aeval_C, cF, K0, PowerSeries.algebraMap_apply]
  · intro i _ hi; rw [K0, PowerSeries.coeff_C, ite_eq_right hi, map_zero, map_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos k)) h
theorem scl_add (c : ℕ → ℝ) (p q : ℝ[X]) : scl c (p + q) = scl c p + scl c q := by
  unfold scl
  exact Polynomial.sum_add_index p q _ (fun i => by rw [mul_zero, map_zero]) (fun i a b => by rw [mul_add, map_add])
theorem scl_C (c : ℕ → ℝ) (r : ℝ) : scl c (C r) = C (c 0 * r) := by
  unfold scl; rw [Polynomial.sum_C_index (by simp)]; rfl
theorem scl_zero (c : ℕ → ℝ) : scl c 0 = 0 := by unfold scl; exact Polynomial.sum_zero_index _
theorem scl_coeff (c : ℕ → ℝ) (p : ℝ[X]) (k : ℕ) : (scl c p).coeff k = c k * p.coeff k := by
  unfold scl
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : k ∈ p.support
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, Polynomial.notMem_support_iff.1 h, mul_zero]
theorem scl_two (p : ℝ[X]) : scl (fun n => n + 2) p = scl (fun n => n + 1) p + p := by
  ext n; simp only [scl_coeff, coeff_add]; ring
/-- `E(s)`, `(E + xE')(s)`. -/
def E1 (w : St) : Mu Fld := cpl w.E w.s
def E1' (w : St) : Mu Fld := cpl (mc (scl fun n => n + 1) w.E) w.s
theorem E2_eq (w : St) : cpl (mc (scl fun n => n + 2) w.E) w.s = E1' w + E1 w := by
  rw [E1, E1', ← cpl_add]; congr 1; ext k : 1
  rw [coeff_mc, map_add, coeff_mc, scl_two]
theorem lead0 (t : ℝ) (w : St) : (w.ia t).lead (K0 rhF) 0 = mc (La 5) w.ch + w.ch * (cF (Analytic.lam t) + E1 w) * (cF (Analytic.lam t) + E1' w)
    - (cF (Analytic.lam t ^ 2 * Analytic.Amp t) + cpl w.be w.s) := by
  have h1 : cpl (w.L1 t) w.s = cF (Analytic.lam t) + E1 w := by rw [St.L1, cpl_add, cpl_C]; rfl
  have h2 : cpl (mc (scl fun n => n + 1) (w.L1 t)) w.s = cF (Analytic.lam t) + E1' w := by
    have : mc (scl fun n => n + 1) (w.L1 t) = K0 (C (Analytic.lam t)) + mc (scl fun n => n + 1) w.E := by
      ext k : 1
      rw [coeff_mc, St.L1, map_add, map_add, scl_add, coeff_mc, K0, PowerSeries.coeff_C]
      split
      · rw [scl_C]; norm_num
      · rw [scl_zero]
    rw [this, cpl_add, cpl_C]; rfl
  have h3 : cpl (w.Qp t) w.s = cF (Analytic.lam t ^ 2 * Analytic.Amp t) + cpl w.be w.s := by rw [St.Qp, cpl_add, cpl_C]
  rw [← h1, ← h2, ← h3]; rfl
theorem lead1 (t : ℝ) (w : St) : (w.ia t).lead (K0 rhF) 1 = mc (La 5) w.al - 12 * w.ch * (cF (Analytic.lam t) + E1 w) := by
  have h1 : cpl (w.L1 t) w.s = cF (Analytic.lam t) + E1 w := by rw [St.L1, cpl_add, cpl_C]; rfl
  rw [← h1]; rfl
theorem base_E (b : Base fx.t) : E1 b.st = 0 ∧ E1' b.st = 0 ∧ cpl b.st.be b.st.s = 0 := by
  refine ⟨cpl_zero _, ?_, cpl_zero _⟩
  rw [E1', show mc (scl fun n => n + 1) b.st.E = 0 by ext k : 1; rw [coeff_mc]; exact scl_zero _, cpl_zero]

/-! ### The sources -/

theorem G1_eq (w : St) : w.G1 fx (w.dch fx) = (w.ia fx.t).lead (K0 rhF) 0 - (cF fx.lam * w.dch fx * (E1' w + E1 w) + w.ch * E1 w * E1' w) := by
  have h := fx.lead.int 0
  obtain ⟨e1, e2, e3⟩ := base_E fx.b
  rw [lead0, e1, e2, e3] at h
  have h1 : fx.b.st.ch = K0 fx.b.ch := rfl
  have h2 : cF (fx.lam ^ 2) = cF fx.lam * cF fx.lam := by rw [Ids.cF_eq, Ids.cF_eq, pow_two, map_mul]
  have h3 : Analytic.lam fx.t = fx.lam := rfl
  rw [h1, h3] at h
  rw [St.G1, lead0, E2_eq, St.dch, mcL_sub, h2, h3]
  linear_combination -h
theorem G2_eq (w : St) : w.G2 fx (w.dch fx) (w.dal fx) = (w.ia fx.t).lead (K0 rhF) 1 + cF 12 * w.dch fx * E1 w := by
  have h := fx.lead.int 1
  obtain ⟨e1, e2, e3⟩ := base_E fx.b
  rw [lead1, e1] at h
  have h1 : fx.b.st.ch = K0 fx.b.ch := rfl
  have h1' : fx.b.st.al = K0 fx.b.al := rfl
  have h3 : Analytic.lam fx.t = fx.lam := rfl
  have h4 : cF 12 = (12 : Mu Fld) := by rw [Ids.cF_eq]; exact map_ofNat _ 12
  have h2 : cF (12 * fx.lam) = 12 * cF fx.lam := by rw [← h4, Ids.cF_eq, Ids.cF_eq, Ids.cF_eq, map_mul]
  rw [h1, h1', h3] at h
  rw [St.G2, lead1, St.dch, St.dal, mcL_sub, h2, h3, h4]
  change _ = _ at h
  show mc (La 5) w.al - mc (La 5) (K0 fx.b.al) - 12 * cF fx.lam * (w.ch - K0 fx.b.ch) - 12 * K0 fx.b.ch * E1 w = _
  linear_combination -h

/-! ### Symmetry and boundary values -/

theorem coeff_K (e : Fld) (P : Fld → Prop) (h : P e) (h0 : P 0) (k : ℕ) : P (PowerSeries.coeff k (K0 e)) := by
  rw [K0, PowerSeries.coeff_C]; split
  · exact h
  · exact h0
theorem VS_zero : VS 0 := fun d => by have := Ids.rS_sub 0 0 d; rwa [sub_self, sub_self] at this
theorem Sym_zero : Sym 0 := ⟨fun a b => (Ids.cf_zero a b).trans (Ids.cf_zero b a).symm, fun a b _ => Ids.cf_zero a b⟩
theorem Sym_sub {F G : Fld} (hF : Sym F) (hG : Sym G) : Sym (F - G) :=
  ⟨fun a b => by rw [RestrAux.cf_subF, RestrAux.cf_subF, hF.1 a b, hG.1 a b], fun a b h => by rw [RestrAux.cf_subF, hF.2 a b h, hG.2 a b h, sub_zero]⟩
theorem VS_sub {F G : Fld} (hF : VS F) (hG : VS G) : VS (F - G) := fun d => by rw [Ids.rS_sub, hF, hG, sub_zero]
theorem bd_K (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5) (e : Fld) (h : VS e) : p.bd u a ha (K0 e) = 0 :=
  bd_VS p u a ha _ fun k _ => coeff_K e VS h VS_zero k
theorem bd_al (p : Par fx) (u : Pth p.toRd) (w : St) (a : ℕ) (ha : a ≤ 5) :
    p.bd u a ha (w.dal fx) = p.bd u a ha (w.ba.lead 1) ∧
    p.bd u a ha (mc V (w.dal fx)) = p.bd u a ha (w.ba.lead 2) - (p.bd u a ha (w.dal fx) + p.bd u a ha (w.dal fx)) := by
  have two : (2 : Mu Fld) = K0 (2 : Fld) := (map_ofNat (PowerSeries.C (R := Fld)) 2).symm
  have cj : K0 (algebraMap ℝ Fld Spin.j) = algebraMap ℝ (Mu Fld) Spin.j := Ids.cF_eq Spin.j
  have b1 : fx.b.st.ba.lead 1 = K0 (fx.b.al + 2 * algebraMap ℝ Fld Spin.j) := by
    show K0 fx.b.al + 2 * algebraMap ℝ (Mu Fld) Spin.j = _
    rw [two, ← cj, K0, K0, K0, K0, map_add, map_mul]
  have b2 : fx.b.st.ba.lead 2 = K0 (V fx.b.al + 2 * fx.b.al + algebraMap ℝ Fld Spin.j) := by
    show mc V (K0 fx.b.al) + 2 * K0 fx.b.al + algebraMap ℝ (Mu Fld) Spin.j = _
    rw [Ids.mcK, two, ← cj, K0, K0, K0, K0, K0, map_add, map_add, map_mul]
  have h1 := fx.lead.bdy 1
  have h2 := fx.lead.bdy 2
  rw [b1, K0, PowerSeries.coeff_zero_C] at h1
  rw [b2, K0, PowerSeries.coeff_zero_C] at h2
  have z1 := bd_K p u a ha _ h1
  have z2 := bd_K p u a ha _ h2
  rw [← b1] at z1
  rw [← b2] at z2
  have e1 : w.dal fx = w.ba.lead 1 - fx.b.st.ba.lead 1 := by
    show w.al - K0 fx.b.al = (w.al + 2 * algebraMap ℝ (Mu Fld) Spin.j) - (K0 fx.b.al + 2 * algebraMap ℝ (Mu Fld) Spin.j); ring
  have e2 : mc V (w.dal fx) = w.ba.lead 2 - fx.b.st.ba.lead 2 - (w.dal fx + w.dal fx) := by
    rw [St.dal, mcL_sub]
    show _ = (mc V w.al + 2 * w.al + algebraMap ℝ (Mu Fld) Spin.j) - (mc V (K0 fx.b.al) + 2 * K0 fx.b.al + algebraMap ℝ (Mu Fld) Spin.j) - _; ring
  constructor
  · conv_lhs => rw [e1, map_sub, z1, sub_zero]
  · conv_lhs => rw [e2, map_sub, map_sub, z2, sub_zero, map_add]
theorem bd_Vch (p : Par fx) (u : Pth p.toRd) (w : St) (a : ℕ) (ha : a ≤ 5) : p.bd u a ha (mc V (w.dch fx)) = p.bd u a ha (mc V w.ch) := by
  rw [St.dch, mcL_sub, map_sub, Ids.mcK, bd_K p u a ha _ fx.b.chS.2, sub_zero]

/-! ### Products -/

section prod

variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] (φ : Mu Fld →ₐ[ℝ] A)

omit [NormedAlgebra ℝ A] in
theorem en_mul (x y : A) : ‖x * y‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_mul_le x y)
theorem pr2 {l : ℝ} {f E : Mu Fld} {S : ℝ≥0∞} {a b : ℝ≥0} (hf : ‖φ f‖ₑ ≤ a * S) (hE : ‖φ E‖ₑ ≤ b * S) :
    ‖φ (cF l * f * E)‖ₑ ≤ ((‖l‖₊ * a * b : ℝ≥0) : ℝ≥0∞) * S * S := by
  rw [mul_assoc, cF_mul, map_smul, map_mul]
  have h : ‖l • (φ f * φ E)‖ₑ ≤ ‖l‖₊ * (‖φ f‖ₑ * ‖φ E‖ₑ) := by
    rw [Algebra.smul_def, ← Algebra.smul_def, enorm_smul]
    exact mul_le_mul' le_rfl (en_mul _ _)
  refine h.trans ((mul_le_mul' le_rfl (mul_le_mul' hf hE)).trans_eq ?_)
  push_cast; ring
theorem pr3 {l : ℝ} {f E E' ch : Mu Fld} {S : ℝ≥0∞} {a b c q : ℝ≥0} (hf : ‖φ f‖ₑ ≤ a * S) (hE : ‖φ E‖ₑ ≤ b * S) (hE' : ‖φ E'‖ₑ ≤ c * S) (hc : ‖φ ch‖ₑ ≤ q) :
    ‖φ (cF l * f * (E' + E) + ch * E * E')‖ₑ ≤ ((‖l‖₊ * a * (c + b) + q * b * c : ℝ≥0) : ℝ≥0∞) * S * S := by
  rw [map_add]
  have h1 : ‖φ (E' + E)‖ₑ ≤ ((c + b : ℝ≥0) : ℝ≥0∞) * S := by
    rw [map_add]; refine (enorm_add_le _ _).trans ((add_le_add hE' hE).trans_eq ?_)
    push_cast; ring
  have h2 : ‖φ (ch * E * E')‖ₑ ≤ ((q * b * c : ℝ≥0) : ℝ≥0∞) * S * S := by
    rw [map_mul, map_mul]
    refine (en_mul _ _).trans ((mul_le_mul' ((en_mul _ _).trans (mul_le_mul' hc hE)) hE').trans_eq ?_)
    push_cast; ring
  refine (enorm_add_le _ _).trans ((add_le_add (pr2 φ hf h1) h2).trans_eq ?_)
  push_cast; ring

end prod

theorem mono {p : Par fx} {u : Pth p.toRd} {w : St} {δ δ' r r' n n' : ℝ≥0} (h : p.In u δ r n w) (h1 : δ ≤ δ') (h2 : r ≤ r')
    (h3 : n ≤ n') : p.In u δ' r' n' w :=
  ⟨h.toAp, ⟨h.R.trans (by exact_mod_cast h1), h.ϖ.trans (by exact_mod_cast h1), h.path.trans (by exact_mod_cast h1)⟩,
    h.size.trans (by exact_mod_cast h2), h.hν.trans (by exact_mod_cast h3)⟩
theorem eta_le {p : Par fx} {u : Pth p.toRd} {w : St} {δ r n W : ℝ≥0} (h : p.In u δ r n w) (hW : p.ϖ = W) (W0 : 0 < W) (hr : r ≤ δ * W ^ 2) :
    p.eta u w ≤ (4 * δ : ℝ≥0) := by
  have cv : ∀ {x : ℝ}, x ≤ δ → ENNReal.ofReal x ≤ (δ : ℝ≥0∞) := fun h => (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_coe_nnreal
  have h4 : ENNReal.ofReal (p.ϖ⁻¹ ^ 2) * p.szc u (w.dch fx) ≤ (δ : ℝ≥0∞) := by
    have hs : p.szc u (w.dch fx) ≤ r := (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans h.size
    refine (mul_le_mul' le_rfl hs).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal (p := r), ← ENNReal.ofReal_mul (by positivity)]
    refine cv ?_
    have W0' : (0:ℝ) < W := W0
    have hr' : (r:ℝ) ≤ δ * W ^ 2 := by exact_mod_cast hr
    rw [hW]
    calc (W:ℝ)⁻¹ ^ 2 * (r : ℝ) ≤ (W:ℝ)⁻¹ ^ 2 * (δ * W ^ 2) := mul_le_mul_of_nonneg_left hr' (by positivity)
      _ = δ := by field_simp
  calc p.eta u w ≤ δ + δ + δ + δ := add_le_add (add_le_add (add_le_add (cv h.R) (cv h.ϖ)) h.path) h4
    _ = _ := by push_cast; ring

end Chain1

/-- Row 1, row 2 and the block: laws, `χ`, `α`. Here the small terms are absorbed. -/
theorem ch_laws (fx : Fx) : Chn fx fun C p u w => p.lN 2 w.E + p.lN 0 w.be + p.szc u (w.dch fx) + p.sz3 u (w.dal fx) ≤
    C * ENNReal.ofReal p.ν := by
  obtain ⟨CM, dM, dM0, hM⟩ := block fx
  obtain ⟨CL, dL, dL0, hL⟩ := law_path fx
  obtain ⟨C7, h7⟩ := law_core fx
  obtain ⟨C8, h8⟩ := law_ops fx
  obtain ⟨da, da0, hA⟩ := args1 fx
  obtain ⟨dc, dc0, hC⟩ := argsC fx
  obtain ⟨dl, dl0, hl⟩ := leads fx
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, δ = min (min (dM / 4) (dM ^ 2)) (min (dL / 4) (min da (min dc dl))) := ⟨_, rfl⟩
  have lM : 4 * δ ≤ dM := by
    have : δ ≤ dM / 4 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_left _ _)
    calc 4 * δ ≤ 4 * (dM / 4) := by gcongr
      _ = dM := mul_div_cancel₀ _ (by norm_num)
  have lM2 : δ ≤ dM ^ 2 := by rw [hδ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have lL : 4 * δ ≤ dL := by
    have : δ ≤ dL / 4 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
    calc 4 * δ ≤ 4 * (dL / 4) := by gcongr
      _ = dL := mul_div_cancel₀ _ (by norm_num)
  have la : δ ≤ da := by rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have lc : δ ≤ dc := by rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ll : δ ≤ dl := by rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have l4 : δ ≤ 4 * δ := le_mul_of_one_le_left zero_le (by norm_num)
  refine ⟨δ, δ0, fun Ro ϖ h0 _ => ?_⟩
  obtain ⟨qa, ra, ra0, hA⟩ := hA Ro ϖ h0
  obtain ⟨qc, rc, rc0, hC⟩ := hC Ro ϖ h0
  obtain ⟨Cl, rl, νl, rl0, νl0, hl⟩ := hl Ro ϖ h0
  obtain ⟨b1, hb1⟩ : ∃ b : ℝ≥0, b = 3 * CL := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b : ℝ≥0, b = 3 * CL * C8 := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ D : ℝ≥0, D = ‖fx.lam‖₊ * 3 * (b2 + b1) + qa.toNNReal * b1 * b2 := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D : ℝ≥0, D = ‖fx.lam‖₊ * 1 * (C7 * C8 + C7) + qc.toNNReal * C7 * (C7 * C8) := ⟨_, rfl⟩
  obtain ⟨D3, hD3⟩ : ∃ D : ℝ≥0, D = ‖(12:ℝ)‖₊ * 3 * b1 := ⟨_, rfl⟩
  obtain ⟨D4, hD4⟩ : ∃ D : ℝ≥0, D = ‖(12:ℝ)‖₊ * 1 * C7 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, B = CM * (D1 + D2 + D3 + D4) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, (W:ℝ) = ϖ := ⟨⟨ϖ, h0.le⟩, rfl⟩
  have W0 : 0 < W := by rw [← NNReal.coe_pos, hW]; exact h0
  obtain ⟨r0, hr0⟩ : ∃ r : ℝ≥0, r = min (min ra rc) (min rl (min 1 (min (δ * W ^ 2) (1 / (2 * B + 1))))) := ⟨_, rfl⟩
  have ka : r0 ≤ ra := by rw [hr0]; exact (min_le_left _ _).trans (min_le_left _ _)
  have kc : r0 ≤ rc := by rw [hr0]; exact (min_le_left _ _).trans (min_le_right _ _)
  have kl : r0 ≤ rl := by rw [hr0]; exact (min_le_right _ _).trans (min_le_left _ _)
  have k1 : r0 ≤ 1 := by rw [hr0]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have kW : r0 ≤ δ * W ^ 2 := by rw [hr0]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have kB : r0 ≤ 1 / (2 * B + 1) := by rw [hr0]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨2 * (CM * 9 * Cl), r0, min νl 1, by rw [hr0]; positivity, lt_min νl0 one_pos, fun p u w hR hϖ hin => ?_⟩
  have hSa := (hA p u w hR hϖ (Chain1.mono hin la ka (min_le_right _ _))).1.1.2.2.2.2.2.2.2.1
  have hSc := (hC p u w hR hϖ (Chain1.mono hin lc kc (min_le_right _ _))).1.1.2.2.2.2.2.2.2.1
  obtain ⟨l1, l2, l3, l5, _, l7⟩ := hl p u w hR hϖ (Chain1.mono hin ll kl (min_le_left _ _))
  have qa' : ‖p.ph u 1 (by norm_num) w.ch‖ₑ ≤ qa.toNNReal := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hSa
  have qc' : ‖p.co w.ch‖ₑ ≤ qc.toNNReal := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hSc
  -- the size
  obtain ⟨S, hS⟩ : ∃ S, S = p.lN 2 w.E + p.lN 0 w.be + p.szc u (w.dch fx) + p.sz3 u (w.dal fx) := ⟨_, rfl⟩
  have Sr : S ≤ r0 := by rw [hS]; exact (le_self_add.trans le_self_add).trans hin.size
  have Sfin : S < ⊤ := Sr.trans_lt ENNReal.coe_lt_top
  have sE : p.lN 2 w.E ≤ S := by rw [hS]; exact le_self_add.trans (le_self_add.trans le_self_add)
  have sc : p.szc u (w.dch fx) ≤ S := by rw [hS]; exact le_add_self.trans le_self_add
  have sE0 : p.lN 0 w.E ≤ S := (h8 p w.E).2.2.2.2.trans sE
  have sE1 : p.lN 0 (mc (scl fun n => n + 1) w.E) ≤ C8 * S := (h8 p w.E).1.trans (mul_le_mul' le_rfl sE)
  have s3 : p.sN 3 (p.h u (w.dch fx)) ≤ S := (le_self_add.trans (le_self_add.trans le_self_add)).trans sc
  have sK : ‖p.co (w.dch fx)‖ₑ ≤ S := (p.co_le_K _).1.trans (le_add_self.trans sc)
  have sK1 : ‖p.co (w.dch fx)‖ₑ ≤ 1 := sK.trans (Sr.trans (by exact_mod_cast k1))
  have hsm := hin.toSm
  have eta : p.eta u w ≤ (4 * δ : ℝ≥0) := Chain1.eta_le hin (by rw [← hW] at hϖ; exact hϖ) W0 kW
  have hLw := hL p u w (hsm.mono (l4.trans lL)) hin.adp (eta.trans (by exact_mod_cast lL))
  -- the factors
  have f1 : ∀ E, ‖p.ph u 1 (by norm_num) (cpl E w.s)‖ₑ ≤ 3 * CL * p.lN 0 E := fun E => by
    rw [(p.raw_ph u _ _ _).2]
    refine (add_le_add (mul_le_mul' le_rfl ((hLw E).1 0 (by norm_num))) ((hLw E).2.1 0 (by norm_num))).trans_eq ?_
    ring
  have f3 : ‖p.ph u 3 le_rfl (Chain1.E1 w)‖ₑ ≤ b1 * S := by
    rw [(p.raw_ph u _ _ _).2]
    refine (add_le_add (mul_le_mul' le_rfl (((hLw w.E).1 0 (by norm_num)).trans (mul_le_mul' le_rfl sE0)))
      (((hLw w.E).2.1 2 (by norm_num)).trans (mul_le_mul' le_rfl sE))).trans_eq ?_
    rw [hb1]; push_cast; ring
  have g1 : ‖p.ph u 1 (by norm_num) (Chain1.E1 w)‖ₑ ≤ b1 * S := by
    refine (f1 _).trans ((mul_le_mul' le_rfl sE0).trans_eq ?_); rw [hb1]; push_cast; ring
  have g2 : ‖p.ph u 1 (by norm_num) (Chain1.E1' w)‖ₑ ≤ b2 * S := by
    refine (f1 _).trans ((mul_le_mul' le_rfl sE1).trans_eq ?_); rw [hb2]; push_cast; ring
  have g3 : ∀ a ha, ‖p.ph u a ha (w.dch fx)‖ₑ ≤ (3:ℝ≥0) * S := fun a ha => by
    rw [(p.raw_ph u _ _ _).2]
    refine (add_le_add (mul_le_mul' le_rfl ((p.sN_mono (Nat.zero_le 3) _).trans s3)) ((p.iN_le_sN _ _).trans ((p.sN_mono ha _).trans s3))).trans_eq ?_
    push_cast; ring
  have c1 : ‖p.co (Chain1.E1 w)‖ₑ ≤ C7 * S := (h7 p w sK1 _).trans (mul_le_mul' le_rfl sE0)
  have c2 : ‖p.co (Chain1.E1' w)‖ₑ ≤ (C7 * C8 : ℝ≥0) * S := by
    refine (h7 p w sK1 _).trans ((mul_le_mul' le_rfl sE1).trans_eq ?_); push_cast; ring
  have c3 : ‖p.co (w.dch fx)‖ₑ ≤ (1:ℝ≥0) * S := by rw [ENNReal.coe_one, one_mul]; exact sK
  have iph : ∀ a ha F, p.iN a (p.h u F) ≤ ‖p.ph u a ha F‖ₑ := fun a ha F => by rw [(p.raw_ph u a ha F).2]; exact le_add_self
  obtain ⟨L, hL'⟩ : ∃ L : ℝ≥0∞, L = Cl * ENNReal.ofReal p.ν := ⟨_, rfl⟩
  rw [← hL'] at l1 l2 l3 l5 l7
  -- the sources
  have t1 : p.iN 1 (p.h u (w.G1 fx (w.dch fx))) ≤ L + D1 * S * S := by
    rw [Chain1.G1_eq, p.h_sub]
    refine (p.iN_sub _ _ _).trans (add_le_add (l3 0) ((iph 1 (by norm_num) _).trans ?_))
    rw [hD1]; exact Chain1.pr3 _ (g3 _ _) g1 g2 qa'
  have t2 : ‖p.co (w.G1 fx (w.dch fx))‖ₑ ≤ L + D2 * S * S := by
    rw [Chain1.G1_eq, map_sub]
    refine enorm_sub_le.trans (add_le_add (l1 0) ?_)
    rw [hD2]; exact Chain1.pr3 _ c3 c1 c2 qc'
  have t3 : p.iN 3 (p.h u (w.G2 fx (w.dch fx) (w.dal fx))) ≤ L + D3 * S * S := by
    rw [Chain1.G2_eq, p.h_add]
    refine (p.iN_add _ _ _).trans (add_le_add (l2 1 (Or.inl rfl)) ((iph 3 le_rfl _).trans ?_))
    rw [hD3]; exact Chain1.pr2 _ (g3 _ _) f3
  have t4 : ‖p.co (w.G2 fx (w.dch fx) (w.dal fx))‖ₑ ≤ L + D4 * S * S := by
    rw [Chain1.G2_eq, map_add]
    refine (enorm_add_le _ _).trans (add_le_add (l1 1) ?_)
    rw [hD4]; exact Chain1.pr2 _ c3 c1
  have t5 : ‖p.bd u 1 (by norm_num) (mc V (w.dch fx))‖ₑ ≤ L := by rw [Chain1.bd_Vch]; exact l7
  have t7 : ‖p.bd u 3 (by norm_num) (w.dal fx)‖ₑ ≤ L := by rw [(Chain1.bd_al p u w 3 (by norm_num)).1]; exact l5 1 (by decide)
  have t6 : ‖p.bd u 3 (by norm_num) (mc V (w.dal fx))‖ₑ ≤ L + (L + L) := by
    rw [(Chain1.bd_al p u w 3 (by norm_num)).2]
    exact enorm_sub_le.trans (add_le_add (l5 2 (by decide)) ((enorm_add_le _ _).trans (add_le_add t7 t7)))
  have hsq : ENNReal.ofReal (Real.sqrt p.ϖ) ≤ dM := by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨dM.coe_nonneg, hsm.ϖ.trans (by exact_mod_cast lM2)⟩)
  have sol := hin.sol
  have m := hM p u w (hsm.mono (l4.trans lM)) hin.adp (eta.trans (by exact_mod_cast lM)) hsq sK1 (w.dch fx) (w.dal fx)
    (fun k hk => by
      rw [St.dch, map_sub]; exact Chain1.Sym_sub (sol.sym k hk).1 (Chain1.coeff_K _ Sym fx.b.sym.1 Chain1.Sym_zero k))
    (fun k hk => by
      rw [St.dal, map_sub]; exact Chain1.Sym_sub (sol.sym k hk).2.1 (Chain1.coeff_K _ Sym fx.b.sym.2.1 Chain1.Sym_zero k))
    (fun k hk => by
      rw [St.dch, map_sub]; exact Chain1.VS_sub (sol.chS k hk) (Chain1.coeff_K _ VS fx.b.chS.1 Chain1.VS_zero k))
  show p.lN 2 w.E + p.lN 0 w.be + p.szc u (w.dch fx) + p.sz3 u (w.dal fx) ≤ _
  rw [← hS] at m ⊢
  have m1 : S ≤ (CM * 9 : ℝ≥0) * L + (B * S) * S := by
    refine m.trans ((mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5) t6) t7)).trans_eq ?_)
    rw [hB]; push_cast; ring
  have m2 : (B : ℝ≥0∞) * S ≤ 1 / 2 := by
    have h1 : B * r0 ≤ 1 / 2 := by
      calc B * r0 ≤ B * (1 / (2 * B + 1)) := by gcongr
        _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos, one_mul, mul_comm]; exact le_self_add
    calc (B : ℝ≥0∞) * S ≤ B * r0 := mul_le_mul' le_rfl Sr
      _ = ((B * r0 : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul _ _).symm
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 h1
      _ = 1 / 2 := by rw [ENNReal.coe_div two_ne_zero]; rfl
  refine (absorb Sfin m2 m1).trans (le_of_eq ?_)
  rw [hL']; push_cast; ring

end

end ExA

end KerrPerfectFluid
