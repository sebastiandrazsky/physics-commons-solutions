import KerrSource.Core.Laws.OnPath
import KerrSource.Core.Estimate.HarmonicPart
import KerrSource.Core.Estimate.LeadingRows

/-! # The arguments of the rows are bounded, so the leading rows are `O(ν)` -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

variable {fx : Fx}

namespace Args

/-! ## Evaluation of formal series -/

section evn

variable {α B : Type} [CommRing α] [Algebra ℝ α] [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  (φ : α →ₐ[ℝ] B) (N : ℕ) (m : B) (hm : m ^ N = 0)

theorem evN_zero (F : Mu α) (h : ∀ k < N, φ (PowerSeries.coeff k F) = 0) : evN φ N m hm F = 0 := by
  rw [evN_apply]; exact Finset.sum_eq_zero fun k hk => by rw [h k (Finset.mem_range.1 hk), mul_zero]

theorem evN_K0 (hN : 0 < N) (a : α) : evN φ N m hm (K0 a) = φ a := by
  rw [evN_apply, Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, K0, PowerSeries.coeff_zero_C]
  · intro k _ hk; rw [K0, PowerSeries.coeff_C, if_neg hk, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hN) h

theorem evN_mu (hN : 0 < N) : evN φ N m hm mu = m := by
  rw [evN_apply]
  by_cases h1 : 1 < N
  · rw [Finset.sum_eq_single 1]
    · rw [pow_one, mu, PowerSeries.coeff_one_X, map_one, mul_one]
    · intro k _ hk; rw [mu, PowerSeries.coeff_X, if_neg hk, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 h1) h
  · have h2 : N = 1 := by omega
    subst h2
    rw [pow_one] at hm
    simp [mu, hm]

theorem evN_congr (F G : Mu α) (h : ∀ k < N, PowerSeries.coeff k F = PowerSeries.coeff k G) : evN φ N m hm F = evN φ N m hm G := by
  rw [evN_apply, evN_apply]; exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

end evn

/-! ## Norms of simple elements -/

section tr

variable {E : Type} [NormedCommRing E] {N : ℕ}

theorem norm_sgl_le (i : Ix) (c : E) : ‖(Tr.sgl i c : Tr N E)‖ ≤ ‖c‖ := by
  change ∑ q ∈ liveS N, ‖(if q = i ∧ live N q then c else 0)‖ ≤ ‖c‖
  calc _ ≤ ∑ q ∈ liveS N, if q = i then ‖c‖ else 0 := Finset.sum_le_sum fun q _ => by
        by_cases h : q = i
        · rw [if_pos h]; split
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
        · rw [if_neg h, if_neg (fun h' => h h'.1), norm_zero]
    _ ≤ ‖c‖ := by
        rw [Finset.sum_ite_eq']; split
        · exact le_rfl
        · exact norm_nonneg _

variable [NormedAlgebra ℝ E] [CompleteSpace E]

theorem km_pow_eq (ν : ℝ) (k : ℕ) (hk : 0 < k) : (Tr.km N ν : Tr N E) ^ k = Tr.sgl (0, 0, k) (algebraMap ℝ E (ν ^ k)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [Tr.km]
    · rw [pow_succ, ih h, Tr.km, Tr.sgl_mul, ← map_mul, ← pow_succ]; rfl

theorem km_norm (h1 : ‖(1:E)‖ ≤ 3) {ν : ℝ} (h0 : 0 ≤ ν) (k : ℕ) (hk : 0 < k) : ‖(Tr.km N ν : Tr N E) ^ k‖ ≤ 3 * ν ^ k := by
  rw [km_pow_eq ν k hk]
  refine (norm_sgl_le _ _).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k)]
  nlinarith [pow_nonneg h0 k]

theorem eps_gen {α : Type} [CommRing α] [Algebra ℝ α] (φ : α →ₐ[ℝ] Tr N E) (h1 : ‖(1:E)‖ ≤ 3) (hN : 0 < N) {ν : ℝ} (h0 : 0 ≤ ν) (hν : ν ≤ 1) :
    ‖evN φ N (Tr.km N ν) (Tr.km_pow _ _) eps‖ ≤ 6 * ν ^ 2 ∧ ‖evN φ N (Tr.km N ν) (Tr.km_pow _ _) csM - 1‖ ≤ 6 * ν ^ 2 ∧
    ‖evN φ N (Tr.km N ν) (Tr.km_pow _ _) epr - algebraMap ℝ _ (5 / 8)‖ ≤ 6 * ν ^ 2 := by
  have k2 := km_norm (N := N) h1 h0 2 (by norm_num)
  have k4 := km_norm (N := N) h1 h0 4 (by norm_num)
  have h4 : ν ^ 4 ≤ ν ^ 2 := pow_le_pow_of_le_one h0 hν (by norm_num)
  have n2 := sq_nonneg ν
  have em : evN φ N (Tr.km N ν) (Tr.km_pow _ _) mu = Tr.km N ν := evN_mu _ _ _ _ hN
  have e1 : evN φ N (Tr.km N ν) (Tr.km_pow _ _) epr = algebraMap ℝ _ (5 / 8) - (5 / 16 : ℝ) • Tr.km N ν ^ 2 := by
    rw [epr, map_sub, map_mul, map_pow, em, evN_K0 _ _ _ _ hN, evN_K0 _ _ _ _ hN, AlgHom.commutes, AlgHom.commutes, Algebra.smul_def]
  have e2 : evN φ N (Tr.km N ν) (Tr.km_pow _ _) eps = (5 / 8 : ℝ) • Tr.km N ν ^ 2 - (5 / 16 : ℝ) • Tr.km N ν ^ 4 := by
    rw [eps, map_mul, map_pow, em, e1, mul_sub, mul_smul_comm, ← pow_add, mul_comm, ← Algebra.smul_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
    linarith
  · rw [csM, map_sub, map_one, map_pow, em, sub_sub_cancel_left, norm_neg]; linarith
  · rw [e1, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith

end tr

theorem one_PA (p : Par fx) (a : ℕ) (ha : a ≤ 3) : ‖(1 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha))‖ ≤ 3 := by
  rw [show (1 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha)) = LA.sgl 0 1 from rfl, LA.norm_sgl]
  change om p.Ro p.ri 0 * (2 * ‖(1:CI)‖ + pw a 0 * intA 1) ≤ 3
  rw [(om_laws p.ri_pos p.ri_le).2.2, (pw_laws a).2.2.2]
  have := (intA_laws.1 1).2
  rw [norm_one] at *; linarith
theorem one_PT (p : Par fx) (a : ℕ) : ‖(1 : LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a))‖ ≤ 3 := by
  rw [show (1 : LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a)) = LA.sgl 0 1 from rfl, LA.norm_sgl]
  change om p.Ro p.ri 0 * pw a 0 * |1| ≤ 3
  rw [(om_laws p.ri_pos p.ri_le).2.2, (pw_laws a).2.2.2]; norm_num
theorem one_CO (p : Par fx) : ‖(1 : LA (Wco 6 p.Z (by norm_num) (by have := p.Zge; nlinarith) (by have := p.Zge; linarith)))‖ ≤ 3 := by
  rw [show (1 : LA (Wco 6 p.Z (by norm_num) (by have := p.Zge; nlinarith) (by have := p.Zge; linarith))) = LA.sgl 0 1 from rfl, LA.norm_sgl]
  change (6:ℝ) ^ (min (0:ℤ × ℤ).1 (0:ℤ × ℤ).2) * p.Z ^ |(0:ℤ × ℤ).1 - (0:ℤ × ℤ).2| * |1| ≤ 3
  simp

end Args

/-- The equations hold after evaluation. -/
theorem rows_zero (p : Par fx) (u : Pth p.toRd) (w : St) (hw : w.Sol fx.t p.N) (K : ℕ) (hK : p.N ≤ K) :
    (∀ a ha i, ((w.ia fx.t).map (p.ph u a ha)).rows K i = 0) ∧ (∀ i, ((w.ia fx.t).map p.co).rows K i = 0) ∧
    ∀ a ha i, (w.ba.map (p.bd u a ha)).rows K (p.bd u a ha epr) i = 0 := by
  refine ⟨fun a ha i => ?_, fun i => ?_, fun a ha i => ?_⟩
  · rw [IA.rows_map]; exact Args.evN_zero _ _ _ _ _ fun k hk => by rw [hw.int K hK k hk i, map_zero]
  · rw [IA.rows_map]; exact Args.evN_zero _ _ _ _ _ fun k hk => by rw [hw.int K hK k hk i, map_zero]
  · rw [BA.rows_map]; exact bd_VS p u a ha _ fun k hk => hw.bdy K hK k hk i

/-- `e`, `cs - 1`, `ε' - 5/8` are `O(ν²)` in all algebras. -/
theorem eps_small (p : Par fx) (u : Pth p.toRd) : (∀ a ha, ‖p.ph u a ha eps‖ ≤ 6 * p.ν ^ 2 ∧ ‖p.ph u a ha csM - 1‖ ≤ 6 * p.ν ^ 2) ∧
    (‖p.co eps‖ ≤ 6 * p.ν ^ 2 ∧ ‖p.co csM - 1‖ ≤ 6 * p.ν ^ 2) ∧
    ∀ a ha, ‖p.bd u a ha eps‖ ≤ 6 * p.ν ^ 2 ∧ ‖p.bd u a ha epr - algebraMap ℝ _ (5 / 8)‖ ≤ 6 * p.ν ^ 2 := by
  refine ⟨fun a ha => ?_, ?_, fun a ha => ?_⟩
  · exact ⟨(Args.eps_gen _ (Args.one_PA p a ha) p.Npos p.νnn p.νle).1, (Args.eps_gen _ (Args.one_PA p a ha) p.Npos p.νnn p.νle).2.1⟩
  · exact ⟨(Args.eps_gen _ (Args.one_CO p) p.Npos p.νnn p.νle).1, (Args.eps_gen _ (Args.one_CO p) p.Npos p.νnn p.νle).2.1⟩
  · exact ⟨(Args.eps_gen _ (Args.one_PT p a) p.Npos p.νnn p.νle).1, (Args.eps_gen _ (Args.one_PT p a) p.Npos p.νnn p.νle).2.2⟩

namespace Args

/-! ## Formal identities for the first derivatives -/

theorem zeR_eq : zeR = PowerSeries.C (PowerSeries.X : PowerSeries ℝ) := FR.ext fun a b => by
  rw [zeR, cf_mkF, cf, PowerSeries.coeff_C]
  by_cases hb : b = 0
  · simp [hb, PowerSeries.coeff_X]
  · simp [hb]
theorem etR_eq : etR = (PowerSeries.X : FR) := FR.ext fun a b => by
  rw [etR, cf_mkF, cf, PowerSeries.coeff_X]
  by_cases hb : b = 1
  · simp [hb, PowerSeries.coeff_one]
  · simp [hb]
theorem cf_ze_zero (F : FR) (b : ℕ) : cf (zeR * F) 0 b = 0 := by
  rw [zeR_eq, cf, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
theorem cf_ze_succ (F : FR) (a b : ℕ) : cf (zeR * F) (a + 1) b = cf F a b := by
  rw [zeR_eq, cf, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]; rfl
theorem cf_et_zero (F : FR) (a : ℕ) : cf (etR * F) a 0 = 0 := by
  rw [etR_eq, cf, PowerSeries.coeff_zero_X_mul, map_zero]
theorem cf_et_succ (F : FR) (a b : ℕ) : cf (etR * F) a (b + 1) = cf F a b := by
  rw [etR_eq, cf, PowerSeries.coeff_succ_X_mul]; rfl
theorem cf_sub (F G : FR) (a b : ℕ) : cf (F - G) a b = cf F a b - cf G a b := by simp [cf]

theorem ze_Dz (F : Fld) : ze * Dz F = V F := Subtype.ext (FR.ext fun a b => by
  change cf (zeR * DzR F) a b = cf (VR F) a b
  cases a with
  | zero => rw [cf_ze_zero, VR, cf_mkF]; simp
  | succ a => rw [cf_ze_succ, DzR, VR, cf_mkF, cf_mkF]; push_cast; ring)
theorem et_Dn (F : Fld) : et * Dn F = Vb F := Subtype.ext (FR.ext fun a b => by
  change cf (etR * DnR F) a b = cf (VbR F) a b
  cases b with
  | zero => rw [cf_et_zero, VbR, cf_mkF]; simp
  | succ b => rw [cf_et_succ, DnR, VbR, cf_mkF, cf_mkF]; push_cast; ring)

theorem dvR_anti {G : FR} (h : ∀ a b, cf G a b = -cf G b a) (a b : ℕ) :
    cf (dvR G) a b = -∑ i ∈ Finset.range (b + 1), cf G (a + 1 + i) (b - i) := by
  rw [dvR, cf_mkF, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (b - i) (a + 1 + i)]; ring

theorem anti_sum {G : FR} (h : ∀ a b, cf G a b = -cf G b a) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), cf G i (n - i) = 0 := by
  have h1 := Finset.sum_range_reflect (fun i => cf G i (n - i)) (n + 1)
  have h2 : ∑ j ∈ Finset.range (n + 1), cf G (n + 1 - 1 - j) (n - (n + 1 - 1 - j)) = -∑ i ∈ Finset.range (n + 1), cf G i (n - i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega, h]
  linarith

theorem dvR_mul {G : FR} (h : ∀ a b, cf G a b = -cf G b a) : (etR - zeR) * dvR G = G := FR.ext fun a b => by
  rw [sub_mul, cf_sub]
  cases b with
  | zero =>
    cases a with
    | zero => rw [cf_et_zero, cf_ze_zero]; linarith [h 0 0]
    | succ a => rw [cf_et_zero, cf_ze_succ, dvR_anti h]; simp
  | succ b =>
    cases a with
    | zero =>
      rw [cf_et_succ, cf_ze_zero, dvR_anti h]
      have h1 := anti_sum h (b + 1)
      rw [Finset.sum_range_succ'] at h1
      have h2 : ∀ i ∈ Finset.range (b + 1), cf G (0 + 1 + i) (b - i) = cf G (i + 1) (b + 1 - (i + 1)) := fun i _ => by
        rw [show 0 + 1 + i = i + 1 by omega, show b + 1 - (i + 1) = b - i by omega]
      rw [Finset.sum_congr rfl h2]; simp only [Nat.sub_zero] at h1; linarith
    | succ a =>
      rw [cf_et_succ, cf_ze_succ, dvR_anti h, dvR_anti h, Finset.sum_range_succ' _ (b + 1)]
      have h2 : ∀ i ∈ Finset.range (b + 1), cf G (a + 1 + (i + 1)) (b + 1 - (i + 1)) = cf G (a + 1 + 1 + i) (b - i) := fun i _ => by
        rw [show a + 1 + 1 + i = a + 1 + (i + 1) by omega, show b + 1 - (i + 1) = b - i by omega]
      rw [Finset.sum_congr rfl h2]; simp

theorem dY_mul {F : Fld} (h : Sym F) : (et - ze) * dY F = Dz F - Dn F := Subtype.ext (by
  change (etR - zeR) * dvR (DzR F - DnR F) = DzR F - DnR F
  refine dvR_mul fun a b => ?_
  rw [cf_sub, cf_sub, DzR, DnR]
  simp only [cf_mkF]
  rw [h.1 (a + 1) b, h.1 a (b + 1)]; ring)

/-! ## Norms on the path -/

theorem Ro_ge (p : Par fx) : 24 ≤ p.Ro := by
  have h := p.Zge; have h1 := fx.θle; have h2 := p.Ro_pos; have h3 := fx.θpos; unfold Rd.Z at h; nlinarith
theorem ri_ge (p : Par fx) : 2 ≤ p.ri := by have h := p.Zge; unfold Rd.ri; linarith
theorem pw_le (a : ℕ) (ha : a ≤ 5) (j : ℤ) (hj : |(j:ℝ)| ≤ 3) : pw a j ≤ 32 := by
  have h1 : 1 ≤ Real.sqrt (1 + |(j:ℝ)|) := by rw [Real.one_le_sqrt]; linarith [abs_nonneg (j:ℝ)]
  have h2 : Real.sqrt (1 + |(j:ℝ)|) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  calc pw a j ≤ Real.sqrt (1 + |(j:ℝ)|) ^ 5 := pow_le_pow_right₀ h1 ha
    _ ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) h2 5
    _ = 32 := by norm_num

theorem sgl_PA (p : Par fx) (a : ℕ) (ha : a ≤ 3) (j : ℤ) (hj : |(j:ℝ)| ≤ 3) (f : CI) :
    ‖(LA.sgl j f : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha))‖ ≤ 34 * om p.Ro p.ri j * ‖f‖ := by
  rw [LA.norm_sgl]
  change om p.Ro p.ri j * (2 * ‖f‖ + pw a j * intA f) ≤ _
  have h1 := pw_le a (by omega) j hj
  have h2 := intA_laws.1 f
  have h3 := p.om_pos j
  have h4 := Par.pw_pos a j
  have h5 : pw a j * intA f ≤ 32 * ‖f‖ := mul_le_mul h1 h2.2 h2.1 (by norm_num)
  nlinarith
theorem sgl_PA0 (p : Par fx) (a : ℕ) (ha : a ≤ 3) (f : CI) :
    ‖(LA.sgl 0 f : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha))‖ ≤ 3 * ‖f‖ := by
  rw [LA.norm_sgl]
  change om p.Ro p.ri 0 * (2 * ‖f‖ + pw a 0 * intA f) ≤ _
  rw [(om_laws p.ri_pos p.ri_le).2.2, (pw_laws a).2.2.2]
  linarith [(intA_laws.1 f).2]
theorem sgl_PT (p : Par fx) (a : ℕ) (ha : a ≤ 5) (j : ℤ) (hj : |(j:ℝ)| ≤ 3) (f : ℝ) :
    ‖(LA.sgl j f : LA (Wpt p.Ro p.ri p.ri_pos p.ri_le a))‖ ≤ 34 * om p.Ro p.ri j * |f| := by
  rw [LA.norm_sgl]
  change om p.Ro p.ri j * pw a j * |f| ≤ _
  have h1 := pw_le a ha j hj
  have h3 := p.om_pos j
  have : om p.Ro p.ri j * pw a j ≤ 34 * om p.Ro p.ri j := by nlinarith
  exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
theorem om_one (p : Par fx) : om p.Ro p.ri 1 = p.Ro := by simp [om]
theorem om_neg_one (p : Par fx) : om p.Ro p.ri (-1) = p.ri⁻¹ := by simp [om]
theorem om_neg_two (p : Par fx) : om p.Ro p.ri (-2) = (p.ri ^ 2)⁻¹ := by
  rw [om, if_neg (by norm_num), zpow_neg]; norm_cast

section tr

variable {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] {N : ℕ}

theorem ser_eq (c : ℕ → D) : (Tr.ser N c : Tr N D) = ∑ k ∈ Finset.range N, Tr.sgl (0, 0, k) (c k) := by
  have hc : ∀ (s : Finset ℕ) (f : ℕ → Tr N D) q, (∑ k ∈ s, f k).co q = ∑ k ∈ s, (f k).co q := fun s f q => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Tr.co_add, ih]
  refine Tr.ext' fun q hq => ?_
  rw [hc]
  obtain ⟨i, j, k⟩ := q
  change (if i = 0 ∧ j = 0 ∧ k < N then c k else 0) = ∑ l ∈ Finset.range N, if (i, j, k) = (0, 0, l) ∧ live N (i, j, k) then c l else 0
  by_cases h : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl, hq.2⟩, Finset.sum_eq_single k]
    · rw [if_pos ⟨rfl, hq⟩]
    · intro l _ hl; rw [if_neg]; rintro ⟨h, _⟩; simp at h; exact hl h.symm
    · intro h; exact absurd (Finset.mem_range.2 hq.2) h
  · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), Finset.sum_eq_zero]
    intro l _; rw [if_neg]; rintro ⟨h', _⟩; simp at h'; exact h ⟨h'.1, h'.2.1⟩
theorem ser_norm (c : ℕ → D) : ‖(Tr.ser N c : Tr N D)‖ ≤ ∑ k ∈ Finset.range N, ‖c k‖ := by
  rw [ser_eq]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sgl_le _ _)
theorem k2_norm (h1 : ‖(1:D)‖ ≤ 3) {ϖ : ℝ} (h0 : 0 ≤ ϖ) (h : ϖ ≤ 1) : ‖(Tr.k2 N ϖ : Tr N D)‖ ≤ 3 * ϖ ∧ ‖(Tr.k1 N ϖ : Tr N D)‖ ≤ 3 * ϖ := by
  have : ‖algebraMap ℝ D ϖ‖ ≤ 3 * ϖ := by
    rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]; nlinarith
  exact ⟨(norm_sgl_le _ _).trans this, (norm_sgl_le _ _).trans this⟩
theorem one_tr (h1 : ‖(1:D)‖ ≤ 3) : ‖(1 : Tr N D)‖ ≤ 3 := (norm_sgl_le (0,0,0) (1:D)).trans h1

theorem zP_norm (h1 : ‖(1:D)‖ ≤ 3) {ϖ R : ℝ} (h0 : 0 ≤ ϖ) (h : ϖ ≤ 1) (s : D) (gi : ℕ → D) (hs : ‖s‖ ≤ R)
    (hg : ∑ k ∈ Finset.range N, ‖gi k‖ ≤ 3) : ‖Tr.zP N ϖ s gi‖ ≤ 4000 * R := by
  have o := one_tr (N := N) h1
  have k := (k2_norm (N := N) h1 h0 h).1
  have hR : 0 ≤ R := (norm_nonneg _).trans hs
  have a1 : ‖(1 - Tr.k2 N ϖ + Tr.k2 N ϖ ^ 2 : Tr N D)‖ ≤ 15 := by
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (1 : Tr N D) (Tr.k2 N ϖ)
    have h2 : ‖(Tr.k2 N ϖ : Tr N D) ^ 2‖ ≤ 3 * 3 := by
      rw [sq]; exact (norm_mul_le _ _).trans (mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by norm_num))
    linarith
  have a2 : ‖(1 + Tr.ser N gi : Tr N D)‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [ser_norm (N := N) gi])
  calc ‖Tr.zP N ϖ s gi‖ ≤ ‖(Tr.cst N s : Tr N D) * (1 - Tr.k2 N ϖ + Tr.k2 N ϖ ^ 2)‖ * ‖(1 + Tr.ser N gi : Tr N D)‖ := norm_mul_le _ _
    _ ≤ (‖(Tr.cst N s : Tr N D)‖ * ‖(1 - Tr.k2 N ϖ + Tr.k2 N ϖ ^ 2 : Tr N D)‖) * ‖(1 + Tr.ser N gi : Tr N D)‖ := by
        gcongr; exact norm_mul_le _ _
    _ ≤ (R * 15) * 6 := by gcongr; exact (norm_sgl_le _ _).trans hs
    _ ≤ 4000 * R := by linarith
theorem nP_norm (h1 : ‖(1:D)‖ ≤ 3) {ϖ R : ℝ} (h0 : 0 ≤ ϖ) (h : ϖ ≤ 1) (x s : D) (l g : ℕ → D) (hs : ‖s‖ ≤ R) (hx : ‖x‖ ≤ 3)
    (hl : ∑ k ∈ Finset.range N, ‖l k‖ ≤ 3) (hg : ∑ k ∈ Finset.range N, ‖g k‖ ≤ 3) : ‖Tr.nP N ϖ x s l g‖ ≤ 4000 * R := by
  have o := one_tr (N := N) h1
  have k := k2_norm (N := N) h1 h0 h
  have hR : 0 ≤ R := (norm_nonneg _).trans hs
  have a0 : ‖x * (1 - x)‖ ≤ 3 * 6 := (norm_mul_le _ _).trans (mul_le_mul hx ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) (by norm_num))
  have a1 : ‖Tr.rP N ϖ x l‖ ≤ 111 := by
    have b1 : ‖(Tr.ser N l + Tr.k1 N ϖ : Tr N D)‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [ser_norm (N := N) l, k.2])
    calc ‖Tr.rP N ϖ x l‖ ≤ ‖(Tr.cst N x : Tr N D)‖ + ‖(Tr.cst N (x * (1 - x)) : Tr N D) * (Tr.ser N l + Tr.k1 N ϖ)‖ := norm_add_le _ _
      _ ≤ 3 + (3 * 6) * 6 := add_le_add ((norm_sgl_le _ _).trans hx) ((norm_mul_le _ _).trans
          (mul_le_mul ((norm_sgl_le _ _).trans a0) b1 (norm_nonneg _) (by norm_num)))
      _ = 111 := by norm_num
  have a2 : ‖(1 + Tr.k2 N ϖ : Tr N D)‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [k.1])
  have a3 : ‖(1 + Tr.ser N g : Tr N D)‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [ser_norm (N := N) g])
  calc ‖Tr.nP N ϖ x s l g‖ ≤ ‖Tr.rP N ϖ x l * Tr.cst N s * (1 + Tr.k2 N ϖ)‖ * ‖(1 + Tr.ser N g : Tr N D)‖ := norm_mul_le _ _
    _ ≤ (‖Tr.rP N ϖ x l‖ * ‖(Tr.cst N s : Tr N D)‖ * ‖(1 + Tr.k2 N ϖ : Tr N D)‖) * ‖(1 + Tr.ser N g : Tr N D)‖ := by
        gcongr; exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ (111 * R * 6) * 6 := by gcongr; exact (norm_sgl_le _ _).trans hs
    _ ≤ 4000 * R := by linarith

end tr

/-- The path in real numbers. -/
theorem pN_real (p : Par fx) (u : Pth p.toRd) {δ : ℝ≥0} (h : p.pN u ≤ δ) :
    ∑ k ∈ Finset.range p.N, p.ν ^ k * (‖u.l k‖ + ‖u.g k‖ + ‖u.gi k‖) ≤ δ := by
  have e : p.pN u = ENNReal.ofReal (∑ k ∈ Finset.range p.N, p.ν ^ k * (‖u.l k‖ + ‖u.g k‖ + ‖u.gi k‖)) := by
    have hν : ∀ k, 0 ≤ p.ν ^ k := fun k => pow_nonneg p.νnn k
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hν k) (by positivity)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (hν k), ENNReal.ofReal_add (by positivity) (norm_nonneg _), ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ofReal_norm_eq_enorm, ofReal_norm_eq_enorm, ofReal_norm_eq_enorm]
  rw [e, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at h
  exact h
theorem path_sums (p : Par fx) (u : Pth p.toRd) {δ : ℝ≥0} (h : p.pN u ≤ δ) (a : ℕ) :
    (∀ ha : a ≤ 3, ∑ k ∈ Finset.range p.N, ‖p.ν ^ k • p.toPA a ha (u.l k)‖ ≤ 3 * δ ∧
      ∑ k ∈ Finset.range p.N, ‖p.ν ^ k • p.toPA a ha (u.g k)‖ ≤ 3 * δ ∧ ∑ k ∈ Finset.range p.N, ‖p.ν ^ k • p.toPA a ha (u.gi k)‖ ≤ 3 * δ) ∧
    ∀ ha : a ≤ 5, ∑ k ∈ Finset.range p.N, ‖p.ν ^ k • p.toPT a ha (u.l k)‖ ≤ 3 * δ ∧
      ∑ k ∈ Finset.range p.N, ‖p.ν ^ k • p.toPT a ha (u.g k)‖ ≤ 3 * δ ∧ ∑ k ∈ Finset.range p.N, ‖p.ν ^ k • p.toPT a ha (u.gi k)‖ ≤ 3 * δ := by
  have h0 := pN_real p u h
  have hν : ∀ k, 0 ≤ p.ν ^ k := fun k => pow_nonneg p.νnn k
  have key : ∀ {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (Φ : p.LP → E) (hΦ : ∀ c, ‖Φ c‖ ≤ 3 * ‖c‖) (v : ℕ → p.LP)
      (hv : ∀ k, ‖v k‖ ≤ ‖u.l k‖ + ‖u.g k‖ + ‖u.gi k‖), ∑ k ∈ Finset.range p.N, ‖p.ν ^ k • Φ (v k)‖ ≤ 3 * δ := by
    intro E _ _ Φ hΦ v hv
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ) ≤ 3))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hν k)]
    calc p.ν ^ k * ‖Φ (v k)‖ ≤ p.ν ^ k * (3 * (‖u.l k‖ + ‖u.g k‖ + ‖u.gi k‖)) :=
          mul_le_mul_of_nonneg_left ((hΦ _).trans (mul_le_mul_of_nonneg_left (hv k) (by norm_num))) (hν k)
      _ = _ := by ring
  have v1 : ∀ k, ‖u.l k‖ ≤ ‖u.l k‖ + ‖u.g k‖ + ‖u.gi k‖ := fun k => by linarith [norm_nonneg (u.g k), norm_nonneg (u.gi k)]
  have v2 : ∀ k, ‖u.g k‖ ≤ ‖u.l k‖ + ‖u.g k‖ + ‖u.gi k‖ := fun k => by linarith [norm_nonneg (u.l k), norm_nonneg (u.gi k)]
  have v3 : ∀ k, ‖u.gi k‖ ≤ ‖u.l k‖ + ‖u.g k‖ + ‖u.gi k‖ := fun k => by linarith [norm_nonneg (u.g k), norm_nonneg (u.l k)]
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hΦ : ∀ c, ‖p.toPA a ha c‖ ≤ 3 * ‖c‖ := (LA.map_laws (Algebra.ofId ℝ CI) 3 (p.toPA_le a ha)).choose_spec.2
    exact ⟨key _ hΦ _ v1, key _ hΦ _ v2, key _ hΦ _ v3⟩
  · have hΦ : ∀ c, ‖p.toPT a ha c‖ ≤ 3 * ‖c‖ := fun c =>
      ((LA.map_laws (AlgHom.id ℝ ℝ) 1 (p.toPT_le a ha)).choose_spec.2 c).trans (by linarith [norm_nonneg c])
    exact ⟨key _ hΦ _ v1, key _ hΦ _ v2, key _ hΦ _ v3⟩

/-! ## Fixed fields are bounded in all algebras -/

theorem evF_bound (F : Fld) (R : ℝ) (hR : 0 ≤ R) : ∃ q : ℝ≥0, ∀ {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (z n : B),
    ‖(1:B)‖ ≤ 3 → ‖z‖ ≤ R → ‖n‖ ≤ R → ‖evF z n F‖ₑ ≤ q := by
  have hs : Summable fun q : ℕ × ℕ => |cf F.1 q.1 q.2| * R ^ (q.1 + q.2) := (show FinE F.1 from F.2).2 R
  refine ⟨(∑' q : ℕ × ℕ, |cf F.1 q.1 q.2| * R ^ (q.1 + q.2) * 9).toNNReal, fun {B} _ _ _ z n h1 hz hn => ?_⟩
  have hp : ∀ (x : B), ‖x‖ ≤ R → ∀ k : ℕ, ‖x ^ k‖ ≤ 3 * R ^ k := fun x hx k => by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simpa using h1
    · refine (norm_pow_le' x h).trans ((pow_le_pow_left₀ (norm_nonneg _) hx k).trans ?_)
      linarith [pow_nonneg hR k]
  rw [← ofReal_norm_eq_enorm]
  refine ENNReal.ofReal_le_ofReal ?_
  change ‖∑' q : ℕ × ℕ, cf F.1 q.1 q.2 • (z ^ q.1 * n ^ q.2)‖ ≤ _
  refine tsum_of_norm_bounded (hs.mul_right 9).hasSum fun q => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ‖z ^ q.1 * n ^ q.2‖ ≤ (3 * R ^ q.1) * (3 * R ^ q.2) := (norm_mul_le _ _).trans
        (mul_le_mul (hp z hz _) (hp n hn _) (norm_nonneg _) (by positivity))
    _ = _ := by rw [pow_add]; ring

theorem fld_bound (F : Fld) (Ro : ℝ) : ∃ q : ℝ≥0, ∀ (p : Par fx) (u : Pth p.toRd), p.Ro = Ro → p.Sm 1 u →
    (∀ a ha, ‖p.ph u a ha (K0 F)‖ₑ ≤ q) ∧ ‖p.co (K0 F)‖ₑ ≤ q ∧ ∀ a ha, ‖p.bd u a ha (K0 F)‖ₑ ≤ q := by
  obtain ⟨q, hq⟩ := evF_bound F (4000 * (34 * |Ro|)) (by positivity)
  refine ⟨q, fun p u hRo hS => ?_⟩
  subst hRo
  have r1 := Ro_ge p; have r2 := ri_ge p
  rw [abs_of_pos p.Ro_pos] at hq
  have i1 : p.ri⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have x1 : ‖(Par.xf : CI)‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
    change |(x:ℝ)| ≤ 1; rw [abs_of_nonneg x.2.1]; exact x.2.2
  have n1 : |((1:ℤ):ℝ)| ≤ 3 := by norm_num
  have n2 : |((-1:ℤ):ℝ)| ≤ 3 := by norm_num
  have S := path_sums p u hS.path
  simp only [NNReal.coe_one, mul_one] at S
  refine ⟨fun a ha => ?_, ?_, fun a ha => ?_⟩
  · rw [Par.ph, evN_K0 _ _ _ _ p.Npos]
    refine hq _ _ (one_tr (one_PA p a ha)) (zP_norm (one_PA p a ha) p.ϖpos.le p.ϖle _ _ ?_ ((S a).1 ha).2.2)
      (nP_norm (one_PA p a ha) p.ϖpos.le p.ϖle _ _ _ _ ?_ ?_ ((S a).1 ha).1 ((S a).1 ha).2.1)
    · refine (sgl_PA p a ha (-1) n2 1).trans ?_
      rw [om_neg_one, norm_one]; nlinarith
    · refine (sgl_PA p a ha 1 n1 1).trans ?_
      rw [om_one, norm_one, mul_one]
    · exact (sgl_PA0 p a ha _).trans (by linarith)
  · rw [Par.co, evN_K0 _ _ _ _ p.Npos]
    have hZ : p.Z ≤ 4000 * (34 * p.Ro) := by have := fx.θle; have := p.Ro_pos; unfold Rd.Z; nlinarith
    refine hq _ _ (one_tr (one_CO p)) ((norm_sgl_le _ _).trans ?_) ((norm_sgl_le _ _).trans ?_)
    · rw [LA.norm_sgl]
      change (6:ℝ) ^ (min (1:ℤ) 0) * p.Z ^ |(1:ℤ) - 0| * |1| ≤ _
      simpa using hZ
    · rw [LA.norm_sgl]
      change (6:ℝ) ^ (min (0:ℤ) 1) * p.Z ^ |(0:ℤ) - 1| * |1| ≤ _
      simpa using hZ
  · rw [Par.bd, Par.at_, evN_K0 _ _ _ _ p.Npos]
    refine hq _ _ (one_tr (one_PT p a)) (zP_norm (one_PT p a) p.ϖpos.le p.ϖle _ _ ?_ ((S a).2 ha).2.2)
      (nP_norm (one_PT p a) p.ϖpos.le p.ϖle _ _ _ _ ?_ ?_ ((S a).2 ha).1 ((S a).2 ha).2.1)
    · refine (sgl_PT p a ha (-1) n2 1).trans ?_
      rw [om_neg_one, abs_one]; nlinarith
    · refine (sgl_PT p a ha 1 n1 1).trans ?_
      rw [om_one, abs_one, mul_one]
    · rw [map_one]; exact one_PT p a

end Args

namespace Args

/-! ## Values of `ζ`, `η` -/

section ev

variable {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

theorem evF_ze (z n : B) : evF z n ze = z := by
  change ∑' q : ℕ × ℕ, cf zeR q.1 q.2 • (z ^ q.1 * n ^ q.2) = z
  rw [tsum_eq_single (1, 0)]
  · rw [zeR, cf_mkF]; simp
  · rintro ⟨a, b⟩ h
    rw [zeR, cf_mkF, if_neg, zero_smul]
    rintro ⟨h1, h2⟩; exact h (by simp only at h1 h2; rw [h1, h2])
theorem evF_et (z n : B) : evF z n et = n := by
  change ∑' q : ℕ × ℕ, cf etR q.1 q.2 • (z ^ q.1 * n ^ q.2) = n
  rw [tsum_eq_single (0, 1)]
  · rw [etR, cf_mkF]; simp
  · rintro ⟨a, b⟩ h
    rw [etR, cf_mkF, if_neg, zero_smul]
    rintro ⟨h1, h2⟩; exact h (by simp only at h1 h2; rw [h1, h2])

end ev

/-! ## Constants of `Tr` -/

section tr

variable {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] {N : ℕ}

theorem cst_mul (a b : D) : (Tr.cst N a * Tr.cst N b : Tr N D) = Tr.cst N (a * b) := by
  rw [Tr.cst, Tr.cst, Tr.sgl_mul]; rfl
theorem cst_one : (Tr.cst N (1:D) : Tr N D) = 1 := rfl
theorem cst_add (a b : D) : (Tr.cst N (a + b) : Tr N D) = Tr.cst N a + Tr.cst N b := Tr.ext' fun q hq => by
  change (if _ then a + b else 0) = (if _ then a else 0) + (if _ then b else 0)
  split <;> simp
/-- Constants, as a homomorphism. -/
def cstH (N : ℕ) : D →ₐ[ℝ] Tr N D where
  toFun := Tr.cst N
  map_one' := cst_one
  map_mul' a b := (cst_mul a b).symm
  map_zero' := Tr.ext' fun q hq => by change (if _ then (0:D) else 0) = 0; split <;> rfl
  map_add' := cst_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    refine Tr.ext' fun q hq => ?_
    change (if _ then r • (1:D) else 0) = r • (if _ then (1:D) else 0)
    split
    · rfl
    · rw [smul_zero]
theorem k2_cube (ϖ : ℝ) : (Tr.k2 N ϖ : Tr N D) ^ 3 = 0 := by
  rw [pow_succ, sq, Tr.k2, Tr.sgl_mul, Tr.sgl_mul]
  refine Tr.ext' fun q hq => ?_
  change (if _ then _ else 0) = (0:D)
  rw [if_neg]; rintro ⟨h, _⟩; rw [h] at hq; exact absurd hq.1 (by norm_num)
theorem co_cst_mul (a : D) (f : Tr N D) (q : Ix) : (Tr.cst N a * f).co q = a * f.co q := by
  by_cases hq : live N q
  · rw [Tr.co_mul _ _ _ hq, Finset.sum_eq_single (0, q)]
    · change (if (0:Ix) = (0,0,0) ∧ live N 0 then a else 0) * _ = _
      rw [if_pos]
      exact ⟨rfl, by norm_num, lt_of_le_of_lt (Nat.zero_le _) hq.2⟩
    · rintro ⟨i, j⟩ hij hne
      change (if i = (0,0,0) ∧ live N i then a else 0) * _ = _
      rw [if_neg, zero_mul]
      rintro ⟨h, _⟩
      apply hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      simp only at hij h
      subst h
      rw [← hij]; exact Prod.ext rfl (zero_add j).symm
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add q)) h
  · rw [(Tr.cst N a * f).van q hq, f.van q hq, mul_zero]

end tr

theorem LA_co_mul0 {W : Wgt ℤ CI} (φ : CI) (f : LA W) (j : ℤ) : (LA.sgl 0 φ * f).co j = φ * f.co j := by
  rw [LA.co_mul, tsum_eq_single 0]
  · simp [LA.sgl]
  · intro i hi
    simp [LA.sgl, hi]

/-- A function of `x` multiplies the coefficients. -/
theorem raw_fn (p : Par fx) (a : ℕ) (ha : a ≤ 3) (φ : CI) (f : p.PA a ha) (q : Ix) (j : ℤ) :
    p.raw (p.fn a ha φ * f) q j = φ * p.raw f q j := by
  change ((Tr.cst p.N (LA.sgl 0 φ) * f).co q).co j = φ * (f.co q).co j
  rw [co_cst_mul, LA_co_mul0]

theorem enorm_mul_le {B : Type} [NormedCommRing B] (x y : B) : ‖x * y‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_mul_le _ _)

/-- The norm of `PA a`, written out. -/
theorem nrm_eq (p : Par fx) (a : ℕ) (ha : a ≤ 3) (f : p.PA a ha) :
    ‖f‖ₑ = ∑' (q : Ix) (j : ℤ), ENNReal.ofReal (om p.Ro p.ri j * (2 * ‖p.raw f q j‖ + pw a j * intA (p.raw f q j))) := by
  have e1 : ∀ q, ‖f.co q‖ₑ = ∑' j : ℤ, ENNReal.ofReal (om p.Ro p.ri j * (2 * ‖p.raw f q j‖ + pw a j * intA (p.raw f q j))) := fun q => by
    rw [← ofReal_norm_eq_enorm, LA.norm_def, ENNReal.ofReal_tsum_of_nonneg (fun j => (Wpa _ _ _ _ a ha).nonneg j _) (f.co q).sm]
    rfl
  have e2 : ‖f‖ₑ = ∑ q ∈ liveS p.N, ‖f.co q‖ₑ := by
    rw [← ofReal_norm_eq_enorm, show ‖f‖ = ∑ q ∈ liveS p.N, ‖f.co q‖ from rfl,
      ENNReal.ofReal_sum_of_nonneg fun q _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun q _ => ofReal_norm_eq_enorm _
  rw [e2, tsum_eq_sum (s := liveS p.N)]
  · exact Finset.sum_congr rfl fun q _ => e1 q
  · intro q hq
    have hl : ¬ live p.N q := fun hl => hq (by
      obtain ⟨h1, h2⟩ := hl
      simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega, h2⟩, h1, h2⟩)
    rw [← e1 q, f.van q hl, enorm_zero]

/-- The cut-off `1 - x/max(x, θ/4)`; it lives on `x ≤ θ/4`. -/
def cx (fx : Fx) : CI := ⟨fun x => (max (x:ℝ) (fx.θ / 4))⁻¹, by
  refine Continuous.inv₀ (by fun_prop) fun x => ?_
  have := fx.θpos; exact (lt_of_lt_of_le (by linarith) (le_max_right _ _)).ne'⟩
def ct (fx : Fx) : CI := 1 - cx fx * Par.xf
theorem cx_norm (fx : Fx) : ‖cx fx‖ ≤ 4 / fx.θ := by
  have h := fx.θpos
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  change ‖(max (x:ℝ) (fx.θ / 4))⁻¹‖ ≤ _
  have h1 : fx.θ / 4 ≤ max (x:ℝ) (fx.θ / 4) := le_max_right _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (le_trans (by positivity) h1))]
  calc (max (x:ℝ) (fx.θ / 4))⁻¹ ≤ (fx.θ / 4)⁻¹ := inv_anti₀ (by positivity) h1
    _ = 4 / fx.θ := by rw [inv_div]
theorem ct_le (fx : Fx) (g : CI) : ‖ct fx * g‖ ≤ ⨆ x : I01, if (x:ℝ) ≤ fx.θ / 4 then |g x| else 0 := by
  have h := fx.θpos
  have hb : BddAbove (Set.range fun x : I01 => if (x:ℝ) ≤ fx.θ / 4 then |g x| else 0) := ⟨‖g‖, by
    rintro _ ⟨x, rfl⟩; simp only; split
    · exact ContinuousMap.norm_coe_le_norm g x
    · exact norm_nonneg _⟩
  have h0 : 0 ≤ ⨆ x : I01, if (x:ℝ) ≤ fx.θ / 4 then |g x| else 0 := Real.iSup_nonneg fun x => by split <;> positivity
  refine (ContinuousMap.norm_le _ h0).2 fun x => ?_
  change ‖(1 - (max (x:ℝ) (fx.θ / 4))⁻¹ * (x:ℝ)) * g x‖ ≤ _
  by_cases hx : (x:ℝ) ≤ fx.θ / 4
  · refine le_trans ?_ (le_ciSup hb x)
    simp only [if_pos hx]
    rw [max_eq_right hx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : 0 ≤ (fx.θ / 4)⁻¹ * (x:ℝ) := mul_nonneg (by positivity) x.2.1
    have h2 : (fx.θ / 4)⁻¹ * (x:ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
  · push Not at hx
    rw [max_eq_left hx.le, inv_mul_cancel₀ (by linarith), sub_self, zero_mul, norm_zero]; exact h0

theorem cut_low (p : Par fx) (a : ℕ) (ha : a ≤ 3) (f : p.PA a ha) : ‖p.fn a ha (ct fx) * f‖ₑ ≤ 3 * p.sLow 3 (p.raw f) := by
  rw [nrm_eq, Par.sLow, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [raw_fn, show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := ct_le fx (p.raw f q j)
  have h2 := intA_laws.1 (ct fx * p.raw f q j)
  have h3 := p.om_pos j
  have h4 : pw a j ≤ pw 3 j := Par.pw_mono ha j
  have h5 : 1 ≤ pw 3 j := (pw_laws 3).1 j
  set S := ⨆ x : I01, if (x:ℝ) ≤ fx.θ / 4 then |(p.raw f q j) x| else 0
  set M := ‖ct fx * p.raw f q j‖
  have h6 : 0 ≤ M := norm_nonneg _
  have h7 : pw a j * intA (ct fx * p.raw f q j) ≤ pw 3 j * M := mul_le_mul h4 h2.2 h2.1 (by linarith)
  calc om p.Ro p.ri j * (2 * M + pw a j * intA (ct fx * p.raw f q j)) ≤ om p.Ro p.ri j * (3 * (pw 3 j * S)) := by
        refine mul_le_mul_of_nonneg_left ?_ h3.le
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ pw 3 j), mul_nonneg (by linarith : 0 ≤ pw 3 j - 1) h6]
    _ = _ := by ring
theorem nrm_le (p : Par fx) (a : ℕ) (ha : a ≤ 3) (f : p.PA a ha) : ‖f‖ₑ ≤ 3 * p.sN 3 (p.raw f) := by
  rw [nrm_eq, Par.sN, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := intA_laws.1 (p.raw f q j)
  have h3 := p.om_pos j
  have h4 : pw a j ≤ pw 3 j := Par.pw_mono ha j
  have h5 : 1 ≤ pw 3 j := (pw_laws 3).1 j
  set M := ‖p.raw f q j‖
  have h6 : 0 ≤ M := norm_nonneg _
  have h7 : pw a j * intA (p.raw f q j) ≤ pw 3 j * M := mul_le_mul h4 h2.2 h2.1 (by linarith)
  calc om p.Ro p.ri j * (2 * M + pw a j * intA (p.raw f q j)) ≤ om p.Ro p.ri j * (3 * (pw 3 j * M)) := by
        refine mul_le_mul_of_nonneg_left ?_ h3.le
        nlinarith [mul_nonneg (by linarith : 0 ≤ pw 3 j - 1) h6]
    _ = _ := by ring

/-- The part near the centre is bounded by the core. -/
theorem cut_co (fx : Fx) : ∃ C δ : ℝ≥0, 0 < δ ∧ ∀ (p : Par fx) (u : Pth p.toRd), p.Sm δ u → ∀ (a : ℕ) (ha : a ≤ 3) (G : Mu Fld),
    ‖p.fn a ha (ct fx) * p.ph u a ha G‖ₑ ≤ C * ‖p.co G‖ₑ := by
  obtain ⟨C1, δ1, h1, H1⟩ := restr_neg fx
  obtain ⟨C2, δ2, h2, H2⟩ := restr_low fx
  refine ⟨18 * C1 + 3 * C2, min δ1 δ2, lt_min h1 h2, fun p u hS a ha G => ?_⟩
  have e : p.ph u a ha G = p.ph u a ha (mc po G) + p.ph u a ha (G - mc po G) := by rw [← map_add, add_sub_cancel]
  have hR : ENNReal.ofReal p.Ro⁻¹ ≤ 1 := by
    rw [ENNReal.ofReal_le_one]; exact inv_le_one_of_one_le₀ (by linarith [Ro_ge p])
  have b1 : ‖p.fn a ha (ct fx) * p.ph u a ha (mc po G)‖ₑ ≤ 3 * (C2 * ‖p.co G‖ₑ) := by
    refine (cut_low p a ha _).trans ?_
    rw [(p.raw_ph u a ha _).1]
    exact mul_le_mul_right (H2 p u (hS.mono (min_le_right _ _)) G) _
  have hf : ‖p.fn a ha (ct fx)‖ₑ ≤ 6 := by
    have : ‖ct fx‖ ≤ 1 := by
      refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
      change ‖(1 - (max (x:ℝ) (fx.θ / 4))⁻¹ * (x:ℝ))‖ ≤ _
      have hp := fx.θpos
      have hm : 0 < max (x:ℝ) (fx.θ / 4) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have q1 : 0 ≤ (max (x:ℝ) (fx.θ / 4))⁻¹ * (x:ℝ) := mul_nonneg (inv_nonneg.2 hm.le) x.2.1
      have q2 : (max (x:ℝ) (fx.θ / 4))⁻¹ * (x:ℝ) ≤ 1 := by
        rw [inv_mul_le_iff₀ hm, mul_one]; exact le_max_left _ _
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    rw [← ofReal_norm_eq_enorm, show (6:ℝ≥0∞) = ENNReal.ofReal 6 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    exact ((norm_sgl_le _ _).trans (sgl_PA0 p a ha _)).trans (by linarith)
  have b2 : ‖p.fn a ha (ct fx) * p.ph u a ha (G - mc po G)‖ₑ ≤ 6 * (3 * (C1 * 1 * ‖p.co G‖ₑ)) := by
    refine (enorm_mul_le _ _).trans (mul_le_mul' hf ((nrm_le p a ha _).trans ?_))
    rw [(p.raw_ph u a ha _).1]
    exact mul_le_mul_right ((H1 p u (hS.mono (min_le_left _ _)) G).trans (by gcongr)) _
  rw [e, mul_add]
  refine (enorm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  push_cast; ring

end Args

namespace Args

theorem km_cst {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (N : ℕ) (ν : ℝ) (k : ℕ) (d : D) :
    (Tr.km N ν : Tr N D) ^ k * Tr.cst N d = Tr.sgl (0, 0, k) (ν ^ k • d) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rw [pow_zero, one_mul, pow_zero, one_smul]; rfl
  · rw [km_pow_eq ν k h, Tr.cst, Tr.sgl_mul, ← Algebra.smul_def]; rfl

/-- `(1 + g)(1 + gi) = 1` along the path. -/
theorem g_inv (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 3) :
    (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA a ha (u.g k)) * (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA a ha (u.gi k)) = 1 := by
  let Φ : Mu p.LP →ₐ[ℝ] p.PA a ha := evN ((cstH p.N).comp (p.toPA a ha)) p.N (Tr.km p.N p.ν) (Tr.km_pow _ _)
  have e : ∀ v : ℕ → p.LP, Φ (PowerSeries.mk v) = Tr.ser p.N fun k => p.ν ^ k • p.toPA a ha (v k) := fun v => by
    rw [ser_eq]
    refine (evN_apply _ _ _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [PowerSeries.coeff_mk]; exact km_cst p.N p.ν k _
  have h : (1 + PowerSeries.mk u.g) * (1 + PowerSeries.mk u.gi) = (1 : Mu p.LP) := by
    rw [add_mul, one_mul, mul_add, mul_one]
    have : PowerSeries.mk u.gi + (PowerSeries.mk u.g + PowerSeries.mk u.g * PowerSeries.mk u.gi) = (0 : Mu p.LP) := by
      ext n
      rw [map_add, map_add, PowerSeries.coeff_mul]
      simp only [PowerSeries.coeff_mk, map_zero]
      rw [← u.inv n]; ring
    rw [add_assoc, this, add_zero]
  rw [← e, ← e, ← map_one Φ, ← map_add, ← map_add, ← map_mul, h]

theorem k2_inv {D : Type} [NormedCommRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (N : ℕ) (ϖ : ℝ) :
    (1 + Tr.k2 N ϖ : Tr N D) * (1 - Tr.k2 N ϖ + Tr.k2 N ϖ ^ 2) = 1 := by
  linear_combination (k2_cube (D := D) (N := N) ϖ)

theorem ph_ze (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 3) : p.ph u a ha (K0 ze) =
    Tr.cst p.N (LA.sgl (-1) 1) * (1 - Tr.k2 p.N p.ϖ + Tr.k2 p.N p.ϖ ^ 2) * (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA a ha (u.gi k)) := by
  rw [Par.ph, evN_K0 _ _ _ _ p.Npos, evF_ze]; rfl
theorem ph_et (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 3) : p.ph u a ha (K0 et) =
    p.fn a ha Par.xf * (1 + p.fn a ha (1 - Par.xf) * p.lt u a ha) * Tr.cst p.N (LA.sgl 1 1) * (1 + Tr.k2 p.N p.ϖ) *
      (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA a ha (u.g k)) := by
  rw [Par.ph, evN_K0 _ _ _ _ p.Npos, evF_et, Tr.nP, Tr.rP]
  have e : (Tr.cst p.N (LA.sgl 0 Par.xf * (1 - LA.sgl 0 Par.xf)) : p.PA a ha) = p.fn a ha Par.xf * p.fn a ha (1 - Par.xf) := by
    rw [Par.fn, Par.fn, cst_mul]
    congr 2
    refine LA.ext' fun j => ?_
    change (1 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha)).co j + -(LA.sgl 0 Par.xf : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha)).co j = _
    change (LA.sgl 0 1 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha)).co j + _ = _
    simp only [LA.sgl]; split <;> simp [sub_eq_add_neg]
  rw [e, Par.lt, Par.fn, Par.fn]; ring

theorem fn_mul (p : Par fx) (a : ℕ) (ha : a ≤ 3) (f g : CI) : p.fn a ha f * p.fn a ha g = p.fn a ha (f * g) := by
  rw [Par.fn, Par.fn, cst_mul, LA.sgl_mul]; rfl
theorem fn_ct (p : Par fx) (a : ℕ) (ha : a ≤ 3) : p.fn a ha (ct fx) = 1 - p.fn a ha (cx fx) * p.fn a ha Par.xf := by
  rw [fn_mul]
  refine Tr.ext' fun q hq => LA.ext' fun j => ?_
  change ((if _ then LA.sgl 0 (ct fx) else 0 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha))).co j =
    (if _ then (LA.sgl 0 1 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha)) else 0).co j + -(if _ then (LA.sgl 0 (cx fx * Par.xf) : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha)) else 0).co j
  split
  · simp only [LA.sgl, ct]; split <;> simp [sub_eq_add_neg]
  · simp
theorem fn_norm (p : Par fx) (a : ℕ) (ha : a ≤ 3) (f : CI) : ‖p.fn a ha f‖ ≤ 3 * ‖f‖ := (norm_sgl_le _ _).trans (sgl_PA0 p a ha f)

/-- The elements that divide by `η` for `x ≥ θ/4`. -/
theorem div_el (fx : Fx) : ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧ ∀ (p : Par fx) (u : Pth p.toRd), p.Sm δ u → ∀ (a : ℕ) (ha : a ≤ 3),
    ∃ g e : p.PA a ha, g * p.ph u a ha (K0 ze) = 1 ∧ e * p.ph u a ha (K0 et) = 1 - p.fn a ha (ct fx) ∧
      ‖g‖ ≤ 1300 * p.Ro ∧ ‖e‖ ≤ 146880 / fx.θ ∧ ‖e * p.ph u a ha (K0 ze)‖ ≤ 1 / 2 := by
  have hθ := fx.θpos
  have hθ' := fx.θle
  refine ⟨(fx.θ ^ 2 / 20000).toNNReal, by rw [Real.toNNReal_pos]; positivity, by
    rw [Real.toNNReal_le_one]; nlinarith, fun p u hS a ha => ?_⟩
  have hd : (((fx.θ ^ 2 / 20000).toNNReal : ℝ≥0) : ℝ) = fx.θ ^ 2 / 20000 := Real.coe_toNNReal _ (by positivity)
  have hR := hS.R; have hϖ := hS.ϖ
  rw [hd] at hR hϖ
  have hd1 : fx.θ ^ 2 / 20000 ≤ 1 / 300 := by nlinarith
  have P := (path_sums p u hS.path a).1 ha
  rw [hd] at P
  obtain ⟨P1, P2, P3⟩ := P
  have o := one_tr (N := p.N) (one_PA p a ha)
  have Rpos := p.Ro_pos
  have R24 := Ro_ge p
  have ri2 := ri_ge p
  have ht : ‖p.fn a ha (1 - Par.xf) * p.lt u a ha‖ ≤ 1 / 2 := by
    have x1 : ‖(1 - Par.xf : CI)‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x => by
      change |1 - (x:ℝ)| ≤ 1; rw [abs_le]; constructor <;> linarith [x.2.1, x.2.2]
    have h1 : ‖p.lt u a ha‖ ≤ 3 * (1 / 300) + 3 * (1 / 300) := by
      refine (norm_add_le _ _).trans (add_le_add ((ser_norm _).trans (P1.trans (by linarith))) ?_)
      exact ((k2_norm (N := p.N) (one_PA p a ha) p.ϖpos.le p.ϖle).2).trans (by linarith)
    calc _ ≤ ‖p.fn a ha (1 - Par.xf)‖ * ‖p.lt u a ha‖ := norm_mul_le _ _
      _ ≤ 3 * (3 * (1 / 300) + 3 * (1 / 300)) := mul_le_mul ((fn_norm p a ha _).trans (by linarith)) h1 (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  set t := p.fn a ha (1 - Par.xf) * p.lt u a ha with htd
  obtain ⟨i, hi, hin⟩ : ∃ i : p.PA a ha, (1 + t) * i = 1 ∧ ‖i‖ ≤ 4 := by
    have hn : ‖-t‖ < 1 := by rw [norm_neg]; linarith
    refine ⟨∑' n : ℕ, (-t) ^ n, ?_, ?_⟩
    · have := mul_neg_geom_series (-t) hn
      rwa [sub_neg_eq_add] at this
    · refine (_root_.tsum_geometric_le_of_norm_lt_one (-t) hn).trans ?_
      have : (1 - ‖-t‖)⁻¹ ≤ 2 := by
        rw [norm_neg, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
  have GG := g_inv p u a ha
  have KK := k2_inv (D := LA (Wpa p.Ro p.ri p.ri_pos p.ri_le a ha)) p.N p.ϖ
  set G : p.PA a ha := 1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA a ha (u.g k) with hG
  set Gi : p.PA a ha := 1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA a ha (u.gi k) with hGi
  set Kp : p.PA a ha := 1 + Tr.k2 p.N p.ϖ with hKp
  set Km : p.PA a ha := 1 - Tr.k2 p.N p.ϖ + Tr.k2 p.N p.ϖ ^ 2 with hKm
  set S : p.PA a ha := Tr.cst p.N (LA.sgl 1 1) with hS1
  set Si : p.PA a ha := Tr.cst p.N (LA.sgl (-1) 1) with hSi
  have SS : S * Si = 1 := by
    rw [hS1, hSi, cst_mul, LA.sgl_mul, mul_one, show (1:ℤ) + -1 = 0 by norm_num]; rfl
  have S2 : Si * Si = Tr.cst p.N (LA.sgl (-2) 1) := by
    rw [hSi, cst_mul, LA.sgl_mul, mul_one, show (-1:ℤ) + -1 = -2 by norm_num]
  have k2n := (k2_norm (N := p.N) (one_PA p a ha) p.ϖpos.le p.ϖle).1
  have nG : ‖G‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [ser_norm (N := p.N) fun k => p.ν ^ k • p.toPA a ha (u.g k)])
  have nGi : ‖Gi‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [ser_norm (N := p.N) fun k => p.ν ^ k • p.toPA a ha (u.gi k)])
  have nKp : ‖Kp‖ ≤ 6 := (norm_add_le _ _).trans (by linarith)
  have nKm : ‖Km‖ ≤ 15 := by
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_sub_le (1 : p.PA a ha) (Tr.k2 p.N p.ϖ)
    have h2 : ‖(Tr.k2 p.N p.ϖ : p.PA a ha) ^ 2‖ ≤ 3 * 3 := by
      rw [sq]; exact (norm_mul_le _ _).trans (mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by norm_num))
    linarith
  have nS : ‖S‖ ≤ 34 * p.Ro := by
    refine (norm_sgl_le _ _).trans ((sgl_PA p a ha 1 (by norm_num) 1).trans ?_)
    rw [om_one, norm_one, mul_one]
  have ii : p.ri⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have nSi : ‖Si‖ ≤ 34 := by
    refine (norm_sgl_le _ _).trans ((sgl_PA p a ha (-1) (by norm_num) 1).trans ?_)
    rw [om_neg_one, norm_one, mul_one]; linarith
  have nS2 : ‖Si * Si‖ ≤ 34 * (p.ri ^ 2)⁻¹ := by
    rw [S2]
    refine (norm_sgl_le _ _).trans ((sgl_PA p a ha (-2) (by norm_num) 1).trans ?_)
    rw [om_neg_two, norm_one, mul_one]
  have nc : ‖p.fn a ha (cx fx)‖ ≤ 12 / fx.θ := (fn_norm p a ha _).trans (by
    calc 3 * ‖cx fx‖ ≤ 3 * (4 / fx.θ) := by linarith [cx_norm fx]
      _ = _ := by ring)
  have m2 : ∀ {x y : p.PA a ha} {b c : ℝ}, ‖x‖ ≤ b → ‖y‖ ≤ c → ‖x * y‖ ≤ b * c := fun hx hy =>
    (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  refine ⟨S * Kp * G, p.fn a ha (cx fx) * i * Si * Km * Gi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ph_ze]
    calc S * Kp * G * (Si * Km * Gi) = (S * Si) * (Kp * Km) * (G * Gi) := by ring
      _ = 1 := by rw [SS, KK, GG]; ring
  · rw [ph_et, fn_ct]
    calc _ = p.fn a ha (cx fx) * p.fn a ha Par.xf * ((1 + t) * i) * (S * Si) * (Kp * Km) * (G * Gi) := by ring
      _ = _ := by rw [SS, KK, GG, hi]; ring
  · exact (m2 (m2 nS nKp) nG).trans (by linarith)
  · exact (m2 (m2 (m2 (m2 nc hin) nSi) nKm) nGi).trans (le_of_eq (by ring))
  · rw [ph_ze]
    have e : p.fn a ha (cx fx) * i * Si * Km * Gi * (Si * Km * Gi) = p.fn a ha (cx fx) * i * (Si * Si) * (Km * Km) * (Gi * Gi) := by ring
    rw [e]
    refine (m2 (m2 (m2 (m2 nc hin) nS2) (m2 nKm nKm)) (m2 nGi nGi)).trans ?_
    have hri : p.ri = fx.θ * p.Ro / 3 := rfl
    have h1 : (p.ri ^ 2)⁻¹ ≤ 9 / fx.θ ^ 2 * (fx.θ ^ 2 / 20000) ^ 2 := by
      calc (p.ri ^ 2)⁻¹ = 9 / fx.θ ^ 2 * (p.Ro⁻¹) ^ 2 := by rw [hri]; field_simp; norm_num
        _ ≤ _ := by gcongr
    calc _ ≤ 12 / fx.θ * 4 * (34 * (9 / fx.θ ^ 2 * (fx.θ ^ 2 / 20000) ^ 2)) * (15 * 15) * (6 * 6) := by gcongr
      _ = fx.θ * (12 * 4 * 34 * 9 * 225 * 36 / 20000 ^ 2) := by field_simp; norm_num
      _ ≤ 1 / 2 := by nlinarith

end Args

open Args in
/-- `∂_ζ`, `∂_η`, `∂_y` along the path. The constant depends on `Ro` only. -/
theorem first_order (fx : Fx) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ Ro : ℝ, ∃ C : ℝ≥0, ∀ (p : Par fx) (u : Pth p.toRd), p.Ro = Ro → p.Sm δ u →
    ∀ (a : ℕ) (ha : a ≤ 3) F, SymN p.N F →
      ‖p.ph u a ha (mc Dz F)‖ₑ + ‖p.ph u a ha (mc Dn F)‖ₑ + ‖p.ph u a ha (mc dY F)‖ₑ ≤
        C * (p.sN 0 (p.h u (mc V F)) + p.sN 0 (p.h u (mc Vb F)) + p.iN a (p.h u (mc V F)) + p.iN a (p.h u (mc Vb F)) + p.K F) := by
  obtain ⟨δ1, h1, h1', H1⟩ := div_el fx
  obtain ⟨Cc, δ2, h2, H2⟩ := cut_co fx
  obtain ⟨C4, H4⟩ := core_ops fx
  refine ⟨min δ1 δ2, lt_min h1 h2, fun Ro => ?_⟩
  set A : ℝ≥0 := (1300 * Ro).toNNReal
  set E : ℝ≥0 := (146880 / fx.θ).toNNReal
  set R : ℝ≥0 := Ro.toNNReal
  refine ⟨2 * A + (2 * E + Cc * (C4 * R)) + 2 * (Cc * C4 + E * (2 * A + (2 * E + Cc * (C4 * R)))), fun p u hRo hS a ha F hF => ?_⟩
  obtain ⟨g, e, eg, ee, ng, ne, nz⟩ := H1 p u (hS.mono (min_le_left _ _)) a ha
  have c1 := H2 p u (hS.mono (min_le_right _ _)) a ha
  obtain ⟨k1, k2, -, k4⟩ := H4 p F
  set T := p.sN 0 (p.h u (mc V F)) + p.sN 0 (p.h u (mc Vb F)) + p.iN a (p.h u (mc V F)) + p.iN a (p.h u (mc Vb F)) + p.K F with hT
  have tK : p.K F ≤ T := le_add_self
  have tV : ‖p.ph u a ha (mc V F)‖ₑ ≤ 2 * T := by
    rw [(p.raw_ph u a ha _).2, two_mul T]
    calc _ = p.sN 0 (p.h u (mc V F)) + (p.sN 0 (p.h u (mc V F)) + p.iN a (p.h u (mc V F))) := by ring
      _ ≤ T + T := by
        refine add_le_add ?_ ?_
        · rw [hT, add_assoc, add_assoc, add_assoc]; exact le_self_add
        · calc _ ≤ _ + (p.sN 0 (p.h u (mc Vb F)) + p.iN a (p.h u (mc Vb F)) + p.K F) := le_self_add
            _ = T := by rw [hT]; ring
  have tVb : ‖p.ph u a ha (mc Vb F)‖ₑ ≤ 2 * T := by
    rw [(p.raw_ph u a ha _).2, two_mul T]
    calc _ = p.sN 0 (p.h u (mc Vb F)) + (p.sN 0 (p.h u (mc Vb F)) + p.iN a (p.h u (mc Vb F))) := by ring
      _ ≤ T + T := by
        refine add_le_add ?_ ?_
        · calc _ ≤ _ + (p.sN 0 (p.h u (mc V F)) + p.iN a (p.h u (mc V F)) + p.iN a (p.h u (mc Vb F)) + p.K F) := le_self_add
            _ = T := by rw [hT]; ring
        · calc _ ≤ _ + (p.sN 0 (p.h u (mc V F)) + p.iN a (p.h u (mc V F)) + p.K F) := le_self_add
            _ = T := by rw [hT]; ring
  have cv : ∀ {x : p.PA a ha} {b : ℝ}, ‖x‖ ≤ b → ‖x‖ₑ ≤ (b.toNNReal : ℝ≥0∞) := fun h => by
    rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal h
  have mcK : ∀ (z : Fld) (D D' : Fld → Fld) (h : ∀ k < p.N, z * D (PowerSeries.coeff k F) = D' (PowerSeries.coeff k F)),
      p.ph u a ha (K0 z) * p.ph u a ha (mc D F) = p.ph u a ha (mc D' F) := fun z D D' h => by
    rw [← map_mul]
    refine evN_congr _ _ _ _ _ _ fun k hk => ?_
    rw [K0, PowerSeries.coeff_C_mul, coeff_mc, coeff_mc]; exact h k hk
  have ez := mcK ze Dz V fun k _ => ze_Dz _
  have en := mcK et Dn Vb fun k _ => et_Dn _
  have ey : (p.ph u a ha (K0 et) - p.ph u a ha (K0 ze)) * p.ph u a ha (mc dY F) = p.ph u a ha (mc Dz F) - p.ph u a ha (mc Dn F) := by
    have h := mcK (et - ze) dY (fun x => Dz x - Dn x) fun k hk => dY_mul (hF k hk)
    rw [← map_sub, ← map_sub, h, ← map_sub]
    exact congrArg _ (by ext k : 1; rw [map_sub, coeff_mc, coeff_mc, coeff_mc])
  -- `∂_ζ`
  have b1 : ‖p.ph u a ha (mc Dz F)‖ₑ ≤ (2 * A : ℝ≥0) * T := by
    have : p.ph u a ha (mc Dz F) = g * p.ph u a ha (mc V F) := by rw [← ez, ← mul_assoc, eg, one_mul]
    rw [this]
    refine (Args.enorm_mul_le _ _).trans ((mul_le_mul' (cv (b := 1300 * Ro) (by rw [← hRo]; exact ng)) tV).trans (le_of_eq ?_))
    push_cast; ring
  have b2 : ‖p.ph u a ha (mc Dn F)‖ₑ ≤ (2 * E + Cc * (C4 * R) : ℝ≥0) * T := by
    have : p.ph u a ha (mc Dn F) = e * p.ph u a ha (mc Vb F) + p.fn a ha (ct fx) * p.ph u a ha (mc Dn F) := by
      rw [← en, ← mul_assoc, ee]; ring
    rw [this]
    refine (enorm_add_le _ _).trans ((add_le_add ((Args.enorm_mul_le _ _).trans (mul_le_mul' (cv ne) tVb))
      ((c1 _).trans (mul_le_mul' le_rfl (k2.trans (mul_le_mul' le_rfl tK))))).trans (le_of_eq ?_))
    rw [hRo, show ENNReal.ofReal Ro = (R : ℝ≥0∞) from rfl]
    push_cast; ring
  have b3 : ‖p.ph u a ha (mc dY F)‖ₑ ≤ 2 * ((Cc * C4 + E * (2 * A + (2 * E + Cc * (C4 * R))) : ℝ≥0) * T) := by
    set X := p.ph u a ha (mc dY F) with hX
    have : X = p.fn a ha (ct fx) * X + e * (p.ph u a ha (mc Dz F) - p.ph u a ha (mc Dn F)) + (e * p.ph u a ha (K0 ze)) * X := by
      rw [← ey]
      calc X = p.fn a ha (ct fx) * X + (1 - p.fn a ha (ct fx)) * X := by ring
        _ = p.fn a ha (ct fx) * X + (e * p.ph u a ha (K0 et)) * X := by rw [ee]
        _ = _ := by ring
    refine absorb (c := 1 / 2) (enorm_lt_top) le_rfl ?_
    conv_lhs => rw [this]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans ?_) ((Args.enorm_mul_le _ _).trans (mul_le_mul' ?_ le_rfl)))
    · refine (add_le_add ((c1 _).trans (mul_le_mul' le_rfl ((k4 hF).trans (mul_le_mul' le_rfl tK))))
        ((Args.enorm_mul_le _ _).trans (mul_le_mul' (cv ne) (enorm_sub_le.trans (add_le_add b1 b2))))).trans (le_of_eq ?_)
      push_cast; ring
    · rw [← ofReal_norm_eq_enorm]
      refine (ENNReal.ofReal_le_ofReal nz).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  refine (add_le_add (add_le_add b1 b2) b3).trans (le_of_eq ?_)
  push_cast; ring

namespace Args

/-! ## Bounded families -/

/-- All admissible data. -/
structure Cx (fx : Fx) (δ : ℝ≥0) (Ro ϖ : ℝ) (r0 : ℝ≥0) where
  p : Par fx
  u : Pth p.toRd
  w : St
  hRo : p.Ro = Ro
  hϖ : p.ϖ = ϖ
  hin : p.In u δ r0 1 w

section fam

variable {X : Type} {N : X → Mu Fld → ℝ≥0∞}

/-- A family of norms of algebras in which the fields are evaluated. -/
structure AN (N : X → Mu Fld → ℝ≥0∞) : Prop where
  add : ∀ c F G, N c (F + G) ≤ N c F + N c G
  neg : ∀ c F, N c (-F) = N c F
  mul : ∀ c F G, N c (F * G) ≤ N c F * N c G
  fld : ∀ F : Fld, ∃ q : ℝ≥0, ∀ c, N c (K0 F) ≤ q
def BN (N : X → Mu Fld → ℝ≥0∞) (F : X → Mu Fld) : Prop := ∃ q : ℝ≥0, ∀ c, N c (F c) ≤ q

theorem AN.badd (h : AN N) {F G : X → Mu Fld} (hF : BN N F) (hG : BN N G) : BN N fun c => F c + G c := by
  obtain ⟨a, ha⟩ := hF; obtain ⟨b, hb⟩ := hG
  exact ⟨a + b, fun c => (h.add c _ _).trans (by push_cast; exact add_le_add (ha c) (hb c))⟩
theorem AN.bneg (h : AN N) {F : X → Mu Fld} (hF : BN N F) : BN N fun c => -F c := by
  obtain ⟨a, ha⟩ := hF; exact ⟨a, fun c => (h.neg c _).trans_le (ha c)⟩
theorem AN.bsub (h : AN N) {F G : X → Mu Fld} (hF : BN N F) (hG : BN N G) : BN N fun c => F c - G c := by
  simp only [sub_eq_add_neg]; exact h.badd hF (h.bneg hG)
theorem AN.bmul (h : AN N) {F G : X → Mu Fld} (hF : BN N F) (hG : BN N G) : BN N fun c => F c * G c := by
  obtain ⟨a, ha⟩ := hF; obtain ⟨b, hb⟩ := hG
  exact ⟨a * b, fun c => (h.mul c _ _).trans (by push_cast; exact mul_le_mul' (ha c) (hb c))⟩
theorem AN.bfld (h : AN N) (F : Fld) : BN N fun _ => K0 F := h.fld F
theorem AN.bcF (h : AN N) (r : ℝ) : BN N fun _ => cF r := h.fld _
theorem AN.bone (h : AN N) : BN N fun _ => 1 := by
  have := h.fld 1; rwa [K0, map_one] at this
theorem BN.congr {F G : X → Mu Fld} (h : BN N F) (e : ∀ c, G c = F c) : BN N G := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, fun c => by rw [e]; exact ha c⟩
theorem AN.bsum0 (h : AN N) {F G : X → Mu Fld} (hF : BN N fun c => F c - G c) (hG : BN N G) : BN N F :=
  (h.badd hF hG).congr fun c => by ring

/-- Monotone bounds. -/
def MB (R : ℝ≥0 → X → Prop) : Prop := (∀ q q' c, q ≤ q' → R q c → R q' c) ∧ ∃ q, ∀ c, R q c
theorem MB.and {R R' : ℝ≥0 → X → Prop} (h : MB R) (h' : MB R') : MB fun q c => R q c ∧ R' q c := by
  obtain ⟨m, a, ha⟩ := h; obtain ⟨m', b, hb⟩ := h'
  exact ⟨fun q q' c hq x => ⟨m q q' c hq x.1, m' q q' c hq x.2⟩, max a b, fun c =>
    ⟨m _ _ c (le_max_left _ _) (ha c), m' _ _ c (le_max_right _ _) (hb c)⟩⟩
theorem BN.mb {F : X → Mu Fld} (h : BN N F) : MB fun q c => N c (F c) ≤ q :=
  ⟨fun q q' c hq h => h.trans (by exact_mod_cast hq), h⟩

end fam

variable {δ r0 : ℝ≥0} {Ro ϖ : ℝ}

/-- The norms. -/
def Na (a : ℕ) (ha : a ≤ 3) (c : Cx fx δ Ro ϖ r0) (F : Mu Fld) : ℝ≥0∞ := ‖c.p.ph c.u a ha F‖ₑ
def Nc (c : Cx fx δ Ro ϖ r0) (F : Mu Fld) : ℝ≥0∞ := ‖c.p.co F‖ₑ
def Ns (a : ℕ) (ha : a ≤ 5) (c : Cx fx δ Ro ϖ r0) (F : Mu Fld) : ℝ≥0∞ := ‖c.p.bd c.u a ha F‖ₑ

theorem an_of {X : Type} {B : X → Type} [∀ c, NormedCommRing (B c)] [∀ c, NormedAlgebra ℝ (B c)] (φ : ∀ c, Mu Fld →ₐ[ℝ] B c)
    (h : ∀ F : Fld, ∃ q : ℝ≥0, ∀ c, ‖φ c (K0 F)‖ₑ ≤ q) : AN fun c F => ‖φ c F‖ₑ where
  add c F G := by rw [map_add]; exact enorm_add_le _ _
  neg c F := by rw [map_neg, enorm_neg]
  mul c F G := by rw [map_mul]; exact enorm_mul_le _ _
  fld := h

theorem an_a (hδ : δ ≤ 1) (a : ℕ) (ha : a ≤ 3) : AN (Na (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0) a ha) :=
  an_of (fun c : Cx fx δ Ro ϖ r0 => c.p.ph c.u a ha) fun F => by
    obtain ⟨q, hq⟩ := fld_bound (fx := fx) F Ro
    exact ⟨q, fun c => (hq c.p c.u c.hRo (c.hin.toSm.mono hδ)).1 a ha⟩
theorem an_c (hδ : δ ≤ 1) : AN (Nc (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0)) :=
  an_of (fun c : Cx fx δ Ro ϖ r0 => c.p.co) fun F => by
    obtain ⟨q, hq⟩ := fld_bound (fx := fx) F Ro
    exact ⟨q, fun c => (hq c.p c.u c.hRo (c.hin.toSm.mono hδ)).2.1⟩
theorem an_s (hδ : δ ≤ 1) (a : ℕ) (ha : a ≤ 5) : AN (Ns (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0) a ha) :=
  an_of (fun c : Cx fx δ Ro ϖ r0 => c.p.bd c.u a ha) fun F => by
    obtain ⟨q, hq⟩ := fld_bound (fx := fx) F Ro
    exact ⟨q, fun c => (hq c.p c.u c.hRo (c.hin.toSm.mono hδ)).2.2 a ha⟩

/-- Everything that is used about small `1/Ro`, `ϖ`, path. -/
structure Tb (fx : Fx) (δ : ℝ≥0) : Prop where
  one : δ ≤ 1
  fo : ∀ Ro : ℝ, ∃ C : ℝ≥0, ∀ (p : Par fx) (u : Pth p.toRd), p.Ro = Ro → p.Sm δ u → ∀ (a : ℕ) (ha : a ≤ 3) F, SymN p.N F →
      ‖p.ph u a ha (mc Dz F)‖ₑ + ‖p.ph u a ha (mc Dn F)‖ₑ + ‖p.ph u a ha (mc dY F)‖ₑ ≤
        C * (p.sN 0 (p.h u (mc V F)) + p.sN 0 (p.h u (mc Vb F)) + p.iN a (p.h u (mc V F)) + p.iN a (p.h u (mc Vb F)) + p.K F)
  harm : ∃ C : ℝ≥0, ∀ (p : Par fx) (u : Pth p.toRd), p.Sm δ u → ∀ w : St,
    p.sz3 u w.bhh ≤ C * p.sz3 u w.Fh ∧ p.sz3 u w.hz ≤ C * p.sz3 u w.Fh ∧ p.sz3 u w.hn ≤ C * p.sz3 u w.Fh
  hs : ∃ C : ℝ≥0, ∀ (p : Par fx) (u : Pth p.toRd), p.Sm δ u → ∀ (a : ℕ) (ha : a ≤ 3) (F : Mu Fld), SymS p.N F →
    ‖p.bd u a (ha.trans (by norm_num)) (mc hsL F)‖ₑ ≤ C * ‖p.bd u a (ha.trans (by norm_num)) ((1 - K0 (et ^ 2)) * F)‖ₑ
  law : ∃ C : ℝ≥0, ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Sm δ u → p.Adp u w → p.eta u w ≤ 4 * δ → ∀ E,
    (∀ a ≤ 3, p.sN a (p.h u (cpl E w.s)) ≤ C * p.lN a E) ∧ (∀ a ≤ 2, p.iN (a + 1) (p.h u (cpl E w.s)) ≤ C * p.lN a E)

theorem tb_exists (fx : Fx) : ∃ δ : ℝ≥0, 0 < δ ∧ Tb fx δ := by
  obtain ⟨d1, h1, H1⟩ := first_order fx
  obtain ⟨C2, d2, h2, H2⟩ := harm_bound fx
  obtain ⟨C3, d3, h3, H3⟩ := hs_bound fx
  obtain ⟨C4, d4, h4, H4⟩ := law_path fx
  refine ⟨min (min 1 d1) (min (min d2 d3) (d4 / 4)), by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · intro Ro; obtain ⟨C, hC⟩ := H1 Ro
    exact ⟨C, fun p u hR hS => hC p u hR (hS.mono ((min_le_left _ _).trans (min_le_right _ _)))⟩
  · exact ⟨C2, fun p u hS => H2 p u (hS.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))⟩
  · exact ⟨C3, fun p u hS => H3 p u (hS.mono ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))⟩
  · have hd : min (min 1 d1) (min (min d2 d3) (d4 / 4)) ≤ d4 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hd' : 4 * min (min 1 d1) (min (min d2 d3) (d4 / 4)) ≤ d4 := by
      calc _ ≤ 4 * (d4 / 4) := mul_le_mul_right hd 4
        _ = d4 := by field_simp
    refine ⟨C4, fun p u w hS hA he E => ?_⟩
    have := H4 p u w (hS.mono (hd.trans (by
      calc d4 / 4 ≤ d4 := div_le_self (by positivity) (by norm_num)))) hA (he.trans (by exact_mod_cast hd')) E
    exact ⟨this.1, this.2.1⟩

/-! ## Derivations and `ρ` -/

theorem cf_rh (F : Fld) (a b : ℕ) : cf (rhF * F).1 (a + 1) (b + 1) = cf F.1 a b ∧ cf (rhF * F).1 0 b = 0 ∧ cf (rhF * F).1 a 0 = 0 := by
  have e : (rhF * F).1 = zeR * (etR * F.1) := by change zeR * etR * F.1 = _; rw [mul_assoc]
  rw [e]
  refine ⟨by rw [cf_ze_succ, cf_et_succ], cf_ze_zero _ _, ?_⟩
  cases a with
  | zero => exact cf_ze_zero _ _
  | succ a => rw [cf_ze_succ, cf_et_zero]
theorem V_rh (F : Fld) : V (rhF * F) = rhF * (F + V F) ∧ Vb (rhF * F) = rhF * (F + Vb F) := by
  constructor
  · refine Subtype.ext (FR.ext fun a b => ?_)
    change cf (VR (rhF * F).1) a b = _
    rw [VR, cf_mkF]
    cases a with
    | zero => rw [(cf_rh _ 0 b).2.1, (cf_rh _ 0 b).2.1, mul_zero]
    | succ a =>
      cases b with
      | zero => rw [(cf_rh _ _ 0).2.2, (cf_rh _ _ 0).2.2, mul_zero]
      | succ b =>
        rw [(cf_rh _ _ _).1, (cf_rh _ _ _).1]
        change _ = cf (F.1 + VR F.1) a b
        rw [cf_add, VR, cf_mkF]; push_cast; ring
  · refine Subtype.ext (FR.ext fun a b => ?_)
    change cf (VbR (rhF * F).1) a b = _
    rw [VbR, cf_mkF]
    cases a with
    | zero => rw [(cf_rh _ 0 b).2.1, (cf_rh _ 0 b).2.1, mul_zero]
    | succ a =>
      cases b with
      | zero => rw [(cf_rh _ _ 0).2.2, (cf_rh _ _ 0).2.2, mul_zero]
      | succ b =>
        rw [(cf_rh _ _ _).1, (cf_rh _ _ _).1]
        change _ = cf (F.1 + VbR F.1) a b
        rw [cf_add, VbR, cf_mkF]; push_cast; ring
theorem mcV_rh (F : Mu Fld) : mc V (K0 rhF * F) = K0 rhF * (F + mc V F) ∧ mc Vb (K0 rhF * F) = K0 rhF * (F + mc Vb F) := by
  constructor <;> ext k : 1 <;> rw [coeff_mc, K0, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, map_add, coeff_mc]
  · exact (V_rh _).1
  · exact (V_rh _).2
theorem mc_K0 (D : Fld →ₗ[ℝ] Fld) (F : Fld) : mc D (K0 F) = K0 (D F) := by
  ext k : 1
  rw [coeff_mc, K0, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split
  · rfl
  · rw [map_zero]

/-! ## Symmetry -/

theorem sym_add {F G : Fld} (h : Sym F) (h' : Sym G) : Sym (F + G) :=
  ⟨fun a b => by rw [show (F + G).1 = F.1 + G.1 from rfl, cf_add, cf_add, h.1, h'.1],
   fun a b o => by rw [show (F + G).1 = F.1 + G.1 from rfl, cf_add, h.2 a b o, h'.2 a b o, add_zero]⟩
theorem sym_smul (c : ℝ) {F : Fld} (h : Sym F) : Sym (c • F) :=
  ⟨fun a b => by rw [show (c • F).1 = c • F.1 from rfl, cf_smul, cf_smul, h.1],
   fun a b o => by rw [show (c • F).1 = c • F.1 from rfl, cf_smul, h.2 a b o, mul_zero]⟩
theorem sym_zero : Sym (0 : Fld) := ⟨fun a b => by simp [cf], fun a b _ => by simp [cf]⟩
theorem sym_neg {F : Fld} (h : Sym F) : Sym (-F) := by rw [← neg_one_smul ℝ F]; exact sym_smul _ h
theorem sym_sub {F G : Fld} (h : Sym F) (h' : Sym G) : Sym (F - G) := by rw [sub_eq_add_neg]; exact sym_add h (sym_neg h')
theorem sym_rh {F : Fld} (h : Sym F) : Sym (rhF * F) := by
  constructor
  · intro a b
    cases a with
    | zero => rw [(cf_rh _ 0 b).2.1, (cf_rh _ b 0).2.2]
    | succ a =>
      cases b with
      | zero => rw [(cf_rh _ _ 0).2.2, (cf_rh _ 0 _).2.1]
      | succ b => rw [(cf_rh _ _ _).1, (cf_rh _ _ _).1, h.1]
  · intro a b o
    cases a with
    | zero => exact (cf_rh _ 0 b).2.1
    | succ a =>
      cases b with
      | zero => exact (cf_rh _ _ 0).2.2
      | succ b => rw [(cf_rh _ _ _).1]; exact h.2 a b (by rw [Nat.odd_iff] at *; omega)
theorem sym_one : Sym (1 : Fld) := by
  have : ∀ a b, cf (1 : Fld).1 a b = if a = 0 ∧ b = 0 then 1 else 0 := fun a b => by
    change cf (1 : FR) a b = _
    rw [cf, PowerSeries.coeff_one]
    by_cases hb : b = 0 <;> simp [hb, PowerSeries.coeff_one]
  refine ⟨fun a b => by rw [this, this]; congr 1; exact propext and_comm, fun a b o => by
    rw [this, if_neg]; rintro ⟨rfl, rfl⟩; exact absurd o (by decide)⟩
theorem sym_alg (c : ℝ) : Sym (algebraMap ℝ Fld c) := by rw [Algebra.algebraMap_eq_smul_one]; exact sym_smul _ sym_one
theorem sym_rhF : Sym rhF := by have := sym_rh sym_one; rwa [mul_one] at this
theorem symN_K0 {F : Fld} (h : Sym F) (N : ℕ) : SymN N (K0 F) := fun k _ => by
  rw [K0, PowerSeries.coeff_C]; split
  · exact h
  · exact sym_zero

/-! ## Class II -/

/-- A symmetric family with `F`, `V_F`, `V̄_F` bounded in `PA a` and in the core. -/
structure WW (a : ℕ) (ha : a ≤ 3) (F : Cx fx δ Ro ϖ r0 → Mu Fld) : Prop where
  sym : ∀ c, SymN c.p.N (F c)
  n0 : BN (Na a ha) F
  n1 : BN (Na a ha) fun c => mc V (F c)
  n2 : BN (Na a ha) fun c => mc Vb (F c)
  c0 : BN Nc F
  c1 : BN Nc fun c => mc V (F c)
  c2 : BN Nc fun c => mc Vb (F c)
/-- The first derivatives. -/
structure DD {X : Type} (N : X → Mu Fld → ℝ≥0∞) (F : X → Mu Fld) : Prop where
  n : BN N F
  z : BN N fun c => mc Dz (F c)
  e : BN N fun c => mc Dn (F c)
  y : BN N fun c => mc dY (F c)

theorem WW.dd {a : ℕ} {ha : a ≤ 3} {F : Cx fx δ Ro ϖ r0 → Mu Fld} (tb : Tb fx δ) (h : WW a ha F) : DD (Na a ha) F ∧ DD Nc F := by
  obtain ⟨C, hC⟩ := tb.fo Ro
  obtain ⟨C4, H4⟩ := core_ops fx
  obtain ⟨q1, h1⟩ := h.n1; obtain ⟨q2, h2⟩ := h.n2
  obtain ⟨k0, g0⟩ := h.c0; obtain ⟨k1, g1⟩ := h.c1; obtain ⟨k2, g2⟩ := h.c2
  have hK : ∀ c : Cx fx δ Ro ϖ r0, c.p.K (F c) ≤ (k0 + k1 + k2 : ℝ≥0) := fun c => by
    push_cast; exact add_le_add (add_le_add (g0 c) (g1 c)) (g2 c)
  have hT : ∀ c : Cx fx δ Ro ϖ r0, ‖c.p.ph c.u a ha (mc Dz (F c))‖ₑ + ‖c.p.ph c.u a ha (mc Dn (F c))‖ₑ + ‖c.p.ph c.u a ha (mc dY (F c))‖ₑ
      ≤ (C * (q1 + q2 + q1 + q2 + (k0 + k1 + k2)) : ℝ≥0) := fun c => by
    refine (hC c.p c.u c.hRo c.hin.toSm a ha _ (h.sym c)).trans ?_
    push_cast
    have e1 := (c.p.raw_ph c.u a ha (mc V (F c))).2.symm.trans_le (h1 c)
    have e2 := (c.p.raw_ph c.u a ha (mc Vb (F c))).2.symm.trans_le (h2 c)
    have s1 : c.p.sN 0 (c.p.h c.u (mc V (F c))) ≤ q1 := le_trans (by rw [two_mul, add_assoc]; exact le_self_add) e1
    have s2 : c.p.sN 0 (c.p.h c.u (mc Vb (F c))) ≤ q2 := le_trans (by rw [two_mul, add_assoc]; exact le_self_add) e2
    have s3 : c.p.iN a (c.p.h c.u (mc V (F c))) ≤ q1 := le_add_self.trans e1
    have s4 : c.p.iN a (c.p.h c.u (mc Vb (F c))) ≤ q2 := le_add_self.trans e2
    have s5 := hK c; push_cast at s5
    exact mul_le_mul' le_rfl (add_le_add (add_le_add (add_le_add (add_le_add s1 s2) s3) s4) s5)
  refine ⟨⟨h.n0, ⟨_, fun c => (le_self_add.trans le_self_add).trans (hT c)⟩, ⟨_, fun c => (le_add_self.trans le_self_add).trans (hT c)⟩,
    ⟨_, fun c => le_add_self.trans (hT c)⟩⟩, h.c0, ⟨C4 * Ro.toNNReal * (k0 + k1 + k2), fun c => ?_⟩,
    ⟨C4 * Ro.toNNReal * (k0 + k1 + k2), fun c => ?_⟩, ⟨C4 * (k0 + k1 + k2), fun c => ?_⟩⟩
  · refine (H4 c.p (F c)).1.trans ?_
    rw [c.hRo, ENNReal.coe_mul, ENNReal.coe_mul]; exact mul_le_mul' le_rfl (hK c)
  · refine (H4 c.p (F c)).2.1.trans ?_
    rw [c.hRo, ENNReal.coe_mul, ENNReal.coe_mul]; exact mul_le_mul' le_rfl (hK c)
  · refine ((H4 c.p (F c)).2.2.2 (h.sym c)).trans ?_
    rw [ENNReal.coe_mul]; exact mul_le_mul' le_rfl (hK c)

section ww

variable {a : ℕ} {ha : a ≤ 3} {F G : Cx fx δ Ro ϖ r0 → Mu Fld}

theorem WW.add (hδ : δ ≤ 1) (h : WW a ha F) (h' : WW a ha G) : WW a ha fun c => F c + G c := by
  have A := an_a (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ a ha
  have B := an_c (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ
  refine ⟨fun c k hk => by rw [map_add]; exact sym_add (h.sym c k hk) (h'.sym c k hk), A.badd h.n0 h'.n0, ?_, ?_, B.badd h.c0 h'.c0, ?_, ?_⟩
  · exact (A.badd h.n1 h'.n1).congr fun c => mcL_add _ _ _
  · exact (A.badd h.n2 h'.n2).congr fun c => mcL_add _ _ _
  · exact (B.badd h.c1 h'.c1).congr fun c => mcL_add _ _ _
  · exact (B.badd h.c2 h'.c2).congr fun c => mcL_add _ _ _
theorem WW.cmul (hδ : δ ≤ 1) (r : ℝ) (h : WW a ha F) : WW a ha fun c => cF r * F c := by
  have A := an_a (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ a ha
  have B := an_c (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ
  refine ⟨fun c k hk => by rw [cF_mul, PowerSeries.coeff_smul]; exact sym_smul _ (h.sym c k hk), A.bmul (A.bcF r) h.n0, ?_, ?_, B.bmul (B.bcF r) h.c0, ?_, ?_⟩
  · exact (A.bmul (A.bcF r) h.n1).congr fun c => mcL_cF _ _ _
  · exact (A.bmul (A.bcF r) h.n2).congr fun c => mcL_cF _ _ _
  · exact (B.bmul (B.bcF r) h.c1).congr fun c => mcL_cF _ _ _
  · exact (B.bmul (B.bcF r) h.c2).congr fun c => mcL_cF _ _ _
theorem WW.rh (hδ : δ ≤ 1) (h : WW a ha F) : WW a ha fun c => K0 rhF * F c := by
  have A := an_a (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ a ha
  have B := an_c (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ
  refine ⟨fun c k hk => by rw [K0, PowerSeries.coeff_C_mul]; exact sym_rh (h.sym c k hk), A.bmul (A.bfld _) h.n0, ?_, ?_, B.bmul (B.bfld _) h.c0, ?_, ?_⟩
  · exact (A.bmul (A.bfld _) (A.badd h.n0 h.n1)).congr fun c => (mcV_rh _).1
  · exact (A.bmul (A.bfld _) (A.badd h.n0 h.n2)).congr fun c => (mcV_rh _).2
  · exact (B.bmul (B.bfld _) (B.badd h.c0 h.c1)).congr fun c => (mcV_rh _).1
  · exact (B.bmul (B.bfld _) (B.badd h.c0 h.c2)).congr fun c => (mcV_rh _).2
theorem WW.fld (hδ : δ ≤ 1) {G : Fld} (h : Sym G) : WW (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0) a ha fun _ => K0 G := by
  have A := an_a (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ a ha
  have B := an_c (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ
  exact ⟨fun c => symN_K0 h _, A.bfld _, (A.bfld (V G)).congr fun _ => mc_K0 _ _, (A.bfld (Vb G)).congr fun _ => mc_K0 _ _,
    B.bfld _, (B.bfld (V G)).congr fun _ => mc_K0 _ _, (B.bfld (Vb G)).congr fun _ => mc_K0 _ _⟩
theorem WW.congr (h : WW a ha F) (e : ∀ c, G c = F c) : WW a ha G := by rw [funext e]; exact h
theorem BN.of3 (h : BN (Na 3 le_rfl) F) : BN (Na a ha) F := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, fun c => le_trans ?_ (hq c)⟩
  unfold Na
  rw [(c.p.raw_ph c.u _ _ _).2, (c.p.raw_ph c.u _ _ _).2]
  exact add_le_add le_rfl (c.p.iN_mono ha _)

end ww

end Args

namespace Args

/-! ## Parts of the size -/

theorem size_parts (p : Par fx) (u : Pth p.toRd) (w : St) {r : ℝ≥0∞} (h : p.sz u w ≤ r) :
    (p.lN 2 w.E ≤ r ∧ p.lN 0 w.be ≤ r ∧ p.szc u (w.dch fx) ≤ r ∧ p.sz3 u (w.dal fx) ≤ r) ∧
    (p.sz3 u w.bs ≤ r ∧ p.szk u w.ks ≤ r ∧ p.sz3 u (w.dvs fx) ≤ r ∧ p.sz3 u (w.dFh fx) ≤ r) ∧
    (‖p.bd u 1 (by norm_num) (w.dX fx)‖ₑ ≤ r ∧ ‖p.bd u 3 (by norm_num) (w.drr fx)‖ₑ ≤ r ∧ ‖p.co (w.dth fx)‖ₑ ≤ r) := by
  unfold Par.sz at h
  have h1 := (le_self_add.trans le_self_add).trans h
  have h2 := (le_add_self.trans le_self_add).trans h
  have h3 := le_add_self.trans h
  exact ⟨⟨(le_self_add.trans (le_self_add.trans le_self_add)).trans h1, (le_add_self.trans (le_self_add.trans le_self_add)).trans h1,
      (le_add_self.trans le_self_add).trans h1, le_add_self.trans h1⟩,
    ⟨(le_self_add.trans (le_self_add.trans le_self_add)).trans h2, (le_add_self.trans (le_self_add.trans le_self_add)).trans h2,
      (le_add_self.trans le_self_add).trans h2, le_add_self.trans h2⟩,
    ⟨(le_self_add.trans le_self_add).trans h3, (le_add_self.trans le_self_add).trans h3, le_add_self.trans h3⟩⟩

variable {δ r0 : ℝ≥0} {Ro ϖ : ℝ}

theorem ph_le3 (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) : ‖p.ph u 3 le_rfl F‖ₑ ≤ 3 * p.sN 3 (p.h u F) := by
  have := nrm_le p 3 le_rfl (p.ph u 3 le_rfl F); exact this
theorem co_K {F : Cx fx δ Ro ϖ r0 → Mu Fld} (h : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.K (F c) ≤ q) :
    BN Nc F ∧ BN Nc (fun c => mc V (F c)) ∧ BN Nc fun c => mc Vb (F c) := by
  obtain ⟨q, hq⟩ := h
  exact ⟨⟨q, fun c => (c.p.co_le_K _).1.trans (hq c)⟩, ⟨q, fun c => (c.p.co_le_K _).2.1.trans (hq c)⟩, ⟨q, fun c => (c.p.co_le_K _).2.2.trans (hq c)⟩⟩

theorem ww_sz3 {F : Cx fx δ Ro ϖ r0 → Mu Fld} (hs : ∀ c, SymN c.p.N (F c)) (h : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.sz3 c.u (F c) ≤ q) : WW 3 le_rfl F := by
  obtain ⟨q, hq⟩ := h
  have k := co_K (F := F) ⟨q, fun c => (le_add_self.trans le_self_add).trans (hq c)⟩
  refine ⟨hs, ⟨3 * q, fun c => ?_⟩, ⟨3 * q, fun c => ?_⟩, ⟨3 * q, fun c => ?_⟩, k.1, k.2.1, k.2.2⟩
  · refine (ph_le3 _ _ _).trans ?_
    push_cast
    exact mul_le_mul' le_rfl ((le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans (hq c))
  · refine (ph_le3 _ _ _).trans ?_
    push_cast
    exact mul_le_mul' le_rfl ((le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans (hq c))
  · unfold Na
    rw [(c.p.raw_ph c.u _ _ _).2]
    push_cast
    rw [show (3:ℝ≥0∞) * q = 2 * q + q by ring]
    refine add_le_add (mul_le_mul' le_rfl ((c.p.sN_mono (Nat.zero_le 1) _).trans (le_add_self.trans (hq c)))) ?_
    exact (le_add_self.trans (le_self_add.trans le_self_add)).trans (hq c)
theorem ww_szc {F : Cx fx δ Ro ϖ r0 → Mu Fld} (hs : ∀ c, SymN c.p.N (F c)) (h : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.szc c.u (F c) ≤ q) :
    WW 1 (by norm_num) F ∧ BN (Na 3 le_rfl) F := by
  obtain ⟨q, hq⟩ := h
  have k := co_K (F := F) ⟨q, fun c => le_add_self.trans (hq c)⟩
  have n3 : BN (Na 3 le_rfl) F := ⟨3 * q, fun c => by
    refine (ph_le3 _ _ _).trans ?_
    push_cast
    exact mul_le_mul' le_rfl ((le_self_add.trans (le_self_add.trans le_self_add)).trans (hq c))⟩
  have key : ∀ (c : Cx fx δ Ro ϖ r0) (G : Mu Fld), c.p.sN 1 (c.p.h c.u G) ≤ q → Na 1 (by norm_num) c G ≤ (3 * q : ℝ≥0) := fun c G hG => by
    unfold Na
    rw [(c.p.raw_ph c.u _ _ _).2]
    push_cast
    rw [show (3:ℝ≥0∞) * q = 2 * q + q by ring]
    exact add_le_add (mul_le_mul' le_rfl ((c.p.sN_mono (Nat.zero_le 1) _).trans hG)) ((c.p.iN_le_sN _ _).trans hG)
  exact ⟨⟨hs, n3.of3, ⟨_, fun c => key c _ ((le_add_self.trans (le_self_add.trans le_self_add)).trans (hq c))⟩,
    ⟨_, fun c => key c _ ((le_add_self.trans le_self_add).trans (hq c))⟩, k.1, k.2.1, k.2.2⟩, n3⟩

/-! ## Values on `S` -/

structure BB (F : Cx fx δ Ro ϖ r0 → Mu Fld) : Prop where
  n0 : BN (Ns 3 (by norm_num)) F
  n1 : BN (Ns 3 (by norm_num)) fun c => mc V (F c)
  n2 : BN (Ns 1 (by norm_num)) fun c => mc Vb (F c)
theorem bb_sz3 {F : Cx fx δ Ro ϖ r0 → Mu Fld} (h : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.sz3 c.u (F c) ≤ q) : BB F := by
  obtain ⟨q, hq⟩ := h
  exact ⟨⟨q, fun c => (c.p.bd_le_sN c.u 3 _ _).trans ((le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans (hq c))⟩,
    ⟨q, fun c => (c.p.bd_le_sN c.u 3 _ _).trans ((le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans (hq c))⟩,
    ⟨q, fun c => (c.p.bd_le_sN c.u 1 _ _).trans (le_add_self.trans (hq c))⟩⟩

section bb

variable {F G : Cx fx δ Ro ϖ r0 → Mu Fld}

theorem BN.s1 (h : BN (Ns 3 (by norm_num)) F) : BN (Ns 1 (by norm_num)) F := by
  obtain ⟨q, hq⟩ := h; exact ⟨q, fun c => (c.p.bd_mono c.u (by norm_num : 1 ≤ 3) (by norm_num) _).trans (hq c)⟩
theorem BB.add (hδ : δ ≤ 1) (h : BB F) (h' : BB G) : BB fun c => F c + G c := by
  have A := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ 3 (by norm_num)
  have B := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ 1 (by norm_num)
  exact ⟨A.badd h.n0 h'.n0, (A.badd h.n1 h'.n1).congr fun c => mcL_add _ _ _, (B.badd h.n2 h'.n2).congr fun c => mcL_add _ _ _⟩
theorem BB.cmul (hδ : δ ≤ 1) (r : ℝ) (h : BB F) : BB fun c => cF r * F c := by
  have A := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ 3 (by norm_num)
  have B := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ 1 (by norm_num)
  exact ⟨A.bmul (A.bcF r) h.n0, (A.bmul (A.bcF r) h.n1).congr fun c => mcL_cF _ _ _, (B.bmul (B.bcF r) h.n2).congr fun c => mcL_cF _ _ _⟩
theorem BB.rh (hδ : δ ≤ 1) (h : BB F) : BB fun c => K0 rhF * F c := by
  have A := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ 3 (by norm_num)
  have B := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ 1 (by norm_num)
  exact ⟨A.bmul (A.bfld _) h.n0, (A.bmul (A.bfld _) (A.badd h.n0 h.n1)).congr fun c => (mcV_rh _).1,
    (B.bmul (B.bfld _) (B.badd h.n0.s1 h.n2)).congr fun c => (mcV_rh _).2⟩
theorem BB.fld (hδ : δ ≤ 1) (G : Fld) : BB (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0) fun _ => K0 G := by
  have A := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ 3 (by norm_num)
  have B := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) hδ 1 (by norm_num)
  exact ⟨A.bfld _, (A.bfld (V G)).congr fun _ => mc_K0 _ _, (B.bfld (Vb G)).congr fun _ => mc_K0 _ _⟩
theorem BB.congr (h : BB F) (e : ∀ c, G c = F c) : BB G := by rw [funext e]; exact h

end bb

/-! ## The harmonic part is symmetric -/

theorem cf_pow (m : ℕ) (a b : ℕ) : cf (zeR ^ m) a b = (if a = m ∧ b = 0 then 1 else 0) ∧ cf (etR ^ m) a b = if a = 0 ∧ b = m then 1 else 0 := by
  induction m generalizing a b with
  | zero =>
    have : cf (1 : FR) a b = if a = 0 ∧ b = 0 then 1 else 0 := by
      rw [cf, PowerSeries.coeff_one]
      by_cases hb : b = 0 <;> simp [hb, PowerSeries.coeff_one]
    exact ⟨by rw [pow_zero]; exact this, by rw [pow_zero]; exact this⟩
  | succ m ih =>
    constructor
    · rw [pow_succ']
      cases a with
      | zero => rw [cf_ze_zero, if_neg (by omega)]
      | succ a => rw [cf_ze_succ, (ih a b).1]; congr 1; exact propext ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    · rw [pow_succ']
      cases b with
      | zero => rw [cf_et_zero, if_neg (by omega)]
      | succ b => rw [cf_et_succ, (ih a b).2]; congr 1; exact propext ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
theorem aev_swap (h : ℝ[X]) : (∀ a b, cf (aeval (ze ^ 2) h : Fld).1 a b = cf (aeval (et ^ 2) h : Fld).1 b a) ∧
    (∀ a b, Odd (a + b) → cf (aeval (ze ^ 2) h : Fld).1 a b = 0) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨fun a b => ?_, fun a b o => ?_⟩
    · rw [map_add, map_add]
      change cf ((aeval (ze ^ 2) p : Fld).1 + (aeval (ze ^ 2) q : Fld).1) a b = cf ((aeval (et ^ 2) p : Fld).1 + (aeval (et ^ 2) q : Fld).1) b a
      rw [cf_add, cf_add, hp.1, hq.1]
    · rw [map_add]
      change cf ((aeval (ze ^ 2) p : Fld).1 + (aeval (ze ^ 2) q : Fld).1) a b = 0
      rw [cf_add, hp.2 a b o, hq.2 a b o, add_zero]
  | monomial n r =>
    have e1 : (aeval (ze ^ 2) (monomial n r) : Fld).1 = r • zeR ^ (2 * n) := by
      rw [aeval_monomial, ← Algebra.smul_def, ← pow_mul]; rfl
    have e2 : (aeval (et ^ 2) (monomial n r) : Fld).1 = r • etR ^ (2 * n) := by
      rw [aeval_monomial, ← Algebra.smul_def, ← pow_mul]; rfl
    refine ⟨fun a b => ?_, fun a b o => ?_⟩
    · rw [e1, e2, cf_smul, cf_smul, (cf_pow _ _ _).1, (cf_pow _ _ _).2]; congr 2; exact propext and_comm
    · rw [e1, cf_smul, (cf_pow _ _ _).1, if_neg, mul_zero]
      rintro ⟨rfl, rfl⟩; rw [Nat.odd_iff] at o; omega
theorem sym_Fh (w : St) (N : ℕ) : SymN N w.Fh := fun k _ => by
  have h := aev_swap (PowerSeries.coeff k w.hh)
  rw [St.Fh, map_add, St.hz, St.hn, coeff_mc, coeff_mc]
  refine ⟨fun a b => ?_, fun a b o => ?_⟩
  · change cf (_ + _) a b = cf (_ + _) b a
    rw [cf_add, cf_add, h.1 a b, h.1 b a, add_comm]
  · change cf (_ + _) a b = 0
    rw [cf_add, h.2 a b o, ← h.1 b a, h.2 b a (by rwa [add_comm]), add_zero]

theorem sym_dv {G : FR} (h : ∀ a b, cf G a b = -cf G b a) (o : ∀ a b, Even (a + b) → cf G a b = 0) :
    (∀ a b, cf (dvR G) a b = cf (dvR G) b a) ∧ ∀ a b, Odd (a + b) → cf (dvR G) a b = 0 := by
  constructor
  · intro a b
    rw [dvR_anti h, dvR_anti h]
    have h1 := anti_sum h (a + b + 1)
    rw [show a + b + 1 + 1 = (a + 1) + (b + 1) by ring, Finset.sum_range_add] at h1
    have h2 : ∑ i ∈ Finset.range (b + 1), cf G (a + 1 + i) (a + b + 1 - (a + 1 + i)) = ∑ i ∈ Finset.range (b + 1), cf G (a + 1 + i) (b - i) :=
      Finset.sum_congr rfl fun i _ => by congr 1; omega
    have h3 : ∑ i ∈ Finset.range (a + 1), cf G i (a + b + 1 - i) = -∑ i ∈ Finset.range (a + 1), cf G (b + 1 + i) (a - i) := by
      rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.1 hi
      rw [show a + 1 - 1 - i = a - i by omega, show a + b + 1 - (a - i) = b + 1 + i by omega, h]
    linarith
  · intro a b hab
    rw [dvR_anti h, Finset.sum_eq_zero, neg_zero]
    intro i hi
    have := Finset.mem_range.1 hi
    exact o _ _ (by rw [Nat.odd_iff] at hab; rw [Nat.even_iff]; omega)
theorem sym_bhh (w : St) (N : ℕ) : SymN N w.bhh := fun k _ => by
  have h := aev_swap (PowerSeries.coeff k w.hh)
  rw [St.bhh, coeff_mc, map_sub, K0, K0, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, St.hz, St.hn, coeff_mc, coeff_mc]
  set P : Fld := aeval (ze ^ 2) (PowerSeries.coeff k w.hh)
  set Q : Fld := aeval (et ^ 2) (PowerSeries.coeff k w.hh)
  have sw : ∀ a b, cf (etR * Q.1) a b = cf (zeR * P.1) b a := fun a b => by
    cases b with
    | zero => rw [cf_et_zero, cf_ze_zero]
    | succ b => rw [cf_et_succ, cf_ze_succ, h.1]
  have od : ∀ a b, Even (a + b) → cf (zeR * P.1) a b = 0 := fun a b e => by
    cases a with
    | zero => rw [cf_ze_zero]
    | succ a => rw [cf_ze_succ]; exact h.2 a b (by rw [Nat.even_iff] at e; rw [Nat.odd_iff]; omega)
  exact sym_dv (G := etR * Q.1 - zeR * P.1) (fun a b => by rw [cf_sub, cf_sub, sw, sw]; ring)
    (fun a b e => by rw [cf_sub, sw, od a b e, od b a (by rwa [add_comm]), sub_zero])

end Args

namespace Args

/-! ## The laws -/

theorem cpl_add (E E' : Mu ℝ[X]) (s : Mu Fld) : cpl (E + E') s = cpl E s + cpl E' s := by
  ext k : 1
  rw [map_add, cpl, cpl, cpl, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, map_add]
theorem cpl_K0 (P : ℝ[X]) (s : Mu Fld) : cpl (K0 P) s = aeval s P := by
  ext k : 1
  rw [cpl, PowerSeries.coeff_mk, Finset.sum_eq_single 0]
  · rw [K0, PowerSeries.coeff_zero_C, Nat.sub_zero]
  · intro i _ hi; rw [K0, PowerSeries.coeff_C, if_neg hi, map_zero, map_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos k)) h
theorem mc_split (φ : ℝ[X] → ℝ[X]) (h : ∀ p q, φ (p + q) = φ p + φ q) (P : ℝ[X]) (E : Mu ℝ[X]) : mc φ (K0 P + E) = K0 (φ P) + mc φ E := by
  have h0 : φ 0 = 0 := by have := h 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  ext k : 1
  rw [coeff_mc, map_add, map_add, h, coeff_mc, K0, K0, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split
  · rfl
  · rw [h0]
theorem scl_add (c : ℕ → ℝ) (p q : ℝ[X]) : scl c (p + q) = scl c p + scl c q := by
  unfold scl
  exact Polynomial.sum_add_index p q _ (fun i => by rw [mul_zero, map_zero]) (fun i a b => by rw [mul_add, map_add])
theorem scl_C (c : ℕ → ℝ) (r : ℝ) : scl c (C r) = C (c 0 * r) := by
  unfold scl; rw [Polynomial.sum_C_index (by simp)]; rfl
theorem law_eqs (t : ℝ) (w : St) :
    cpl (w.L1 t) w.s = cF (Analytic.lam t) + cpl w.E w.s ∧
    cpl (mc (scl fun n => n + 1) (w.L1 t)) w.s = cF (Analytic.lam t) + cpl (mc (scl fun n => n + 1) w.E) w.s ∧
    cpl (mc (scl fun n => 1 / (n + 2)) (w.L1 t)) w.s = cF (1 / 2 * Analytic.lam t) + cpl (mc (scl fun n => 1 / (n + 2)) w.E) w.s ∧
    cpl (w.Qp t) w.s = cF (Analytic.lam t ^ 2 * Analytic.Amp t) + cpl w.be w.s ∧
    cpl (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (w.Qp t)) w.s =
      cF (Analytic.lam t ^ 2 * Analytic.Amp t) * w.s + cpl (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) w.be) w.s ∧
    cpl (mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p) (w.Qp t)) w.s =
      cF (1 / 2 * (Analytic.lam t ^ 2 * Analytic.Amp t)) * w.s + cpl (mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p) w.be) w.s := by
  have aC : ∀ r : ℝ, aeval w.s (C r) = cF r := fun r => by
    rw [aeval_C, cF, K0, PowerSeries.algebraMap_apply]
  have m1 : ∀ c : ℕ → ℝ, ∀ p q : ℝ[X], X * scl c (p + q) = X * scl c p + X * scl c q := fun c p q => by rw [scl_add, mul_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [St.L1, cpl_add, cpl_K0, aC]
  · rw [St.L1, mc_split _ (scl_add _), cpl_add, cpl_K0, scl_C, aC]; norm_num
  · rw [St.L1, mc_split _ (scl_add _), cpl_add, cpl_K0, scl_C, aC]; norm_num
  · rw [St.Qp, cpl_add, cpl_K0, aC]
  · rw [St.Qp, mc_split _ (m1 _), cpl_add, cpl_K0, scl_C, map_mul, aeval_X, aC, mul_comm w.s]; norm_num
  · rw [St.Qp, mc_split _ (m1 _), cpl_add, cpl_K0, scl_C, map_mul, aeval_X, aC, mul_comm w.s]; norm_num

variable {δ r0 : ℝ≥0} {Ro ϖ : ℝ}

/-- The choice of the constants. -/
structure Hy (fx : Fx) (δ : ℝ≥0) (ϖ : ℝ) (r0 : ℝ≥0) : Prop where
  tb : Tb fx δ
  r1 : r0 ≤ 1
  r2 : (r0 : ℝ) ≤ δ * ϖ ^ 2

theorem eta_le (H : Hy fx δ ϖ r0) (c : Cx fx δ Ro ϖ r0) : c.p.eta c.u c.w ≤ 4 * δ := by
  have cv : ∀ {x : ℝ}, x ≤ δ → ENNReal.ofReal x ≤ (δ : ℝ≥0∞) := fun h => (ENNReal.ofReal_le_ofReal h).trans_eq ENNReal.ofReal_coe_nnreal
  have h1 := cv c.hin.toSm.R
  have h2 := cv c.hin.toSm.ϖ
  have h3 := c.hin.toSm.path
  have h4 : ENNReal.ofReal (c.p.ϖ⁻¹ ^ 2) * c.p.szc c.u (c.w.dch fx) ≤ (δ : ℝ≥0∞) := by
    refine (mul_le_mul' le_rfl (size_parts c.p c.u c.w c.hin.size).1.2.2.1).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal (p := r0), ← ENNReal.ofReal_mul (by positivity)]
    refine cv ?_
    have := c.p.ϖpos
    rw [c.hϖ] at this ⊢
    calc ϖ⁻¹ ^ 2 * (r0 : ℝ) ≤ ϖ⁻¹ ^ 2 * (δ * ϖ ^ 2) := mul_le_mul_of_nonneg_left H.r2 (by positivity)
      _ = δ := by field_simp
  calc c.p.eta c.u c.w ≤ δ + δ + δ + δ := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = 4 * δ := by ring

theorem dch_one (H : Hy fx δ ϖ r0) (c : Cx fx δ Ro ϖ r0) : ‖c.p.co (c.w.dch fx)‖ₑ ≤ 1 :=
  ((c.p.co_le_K _).1.trans le_add_self).trans ((size_parts c.p c.u c.w c.hin.size).1.2.2.1.trans (by exact_mod_cast H.r1))

theorem law_B (H : Hy fx δ ϖ r0) (E : Cx fx δ Ro ϖ r0 → Mu ℝ[X]) (hE : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.lN 2 (E c) ≤ q) :
    BN (Na 3 le_rfl) (fun c => cpl (E c) c.w.s) ∧ BN Nc fun c => cpl (E c) c.w.s := by
  obtain ⟨q, hq⟩ := hE
  obtain ⟨C, hC⟩ := H.tb.law
  obtain ⟨C7, h7⟩ := law_core fx
  obtain ⟨C8, h8⟩ := law_ops fx
  have l0 : ∀ c : Cx fx δ Ro ϖ r0, c.p.lN 0 (E c) ≤ q := fun c => (h8 c.p (E c)).2.2.2.2.trans (hq c)
  refine ⟨⟨3 * (C * q), fun c => ?_⟩, ⟨C7 * q, fun c => ?_⟩⟩
  · have h := hC c.p c.u c.w c.hin.toSm c.hin.adp (eta_le H c) (E c)
    unfold Na
    rw [(c.p.raw_ph c.u _ _ _).2]
    push_cast
    rw [show (3:ℝ≥0∞) * (C * q) = 2 * (C * q) + C * q by ring]
    exact add_le_add (mul_le_mul' le_rfl ((h.1 0 (by norm_num)).trans (mul_le_mul' le_rfl (l0 c)))) ((h.2 2 le_rfl).trans (mul_le_mul' le_rfl (hq c)))
  · rw [ENNReal.coe_mul]
    exact (h7 c.p c.w (dch_one H c) (E c)).trans (mul_le_mul' le_rfl (l0 c))
theorem law_B1 (H : Hy fx δ ϖ r0) (E : Cx fx δ Ro ϖ r0 → Mu ℝ[X]) (hE : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.lN 0 (E c) ≤ q) :
    BN (Na 1 (by norm_num)) (fun c => cpl (E c) c.w.s) ∧ BN Nc fun c => cpl (E c) c.w.s := by
  obtain ⟨q, hq⟩ := hE
  obtain ⟨C, hC⟩ := H.tb.law
  obtain ⟨C7, h7⟩ := law_core fx
  refine ⟨⟨3 * (C * q), fun c => ?_⟩, ⟨C7 * q, fun c => ?_⟩⟩
  · have h := hC c.p c.u c.w c.hin.toSm c.hin.adp (eta_le H c) (E c)
    unfold Na
    rw [(c.p.raw_ph c.u _ _ _).2]
    push_cast
    rw [show (3:ℝ≥0∞) * (C * q) = 2 * (C * q) + C * q by ring]
    exact add_le_add (mul_le_mul' le_rfl ((h.1 0 (by norm_num)).trans (mul_le_mul' le_rfl (hq c)))) ((h.2 0 (by norm_num)).trans (mul_le_mul' le_rfl (hq c)))
  · rw [ENNReal.coe_mul]
    exact (h7 c.p c.w (dch_one H c) (E c)).trans (mul_le_mul' le_rfl (hq c))

/-! ## The number `ϑ` -/

theorem cM_gen {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] {N : ℕ} (φ : Fld →ₐ[ℝ] Tr N E) (h1 : ‖(1:E)‖ ≤ 3)
    {ν : ℝ} (h0 : 0 ≤ ν) (x : Mu ℝ) :
    ‖evN φ N (Tr.km N ν) (Tr.km_pow _ _) (cM x)‖ₑ ≤ 3 * ∑ k ∈ Finset.range N, ENNReal.ofReal (ν ^ k) * ENNReal.ofReal |PowerSeries.coeff k x| := by
  rw [evN_apply, Finset.mul_sum]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [cM, coeff_mc, AlgHom.commutes, mul_comm, ← Algebra.smul_def, ← ofReal_norm_eq_enorm, norm_smul, Real.norm_eq_abs,
    show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (pow_nonneg h0 k), ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ‖(Tr.km N ν : Tr N E) ^ k‖ ≤ 3 * ν ^ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simpa using one_tr (N := N) h1
    · exact km_norm h1 h0 k h
  calc |PowerSeries.coeff k x| * ‖(Tr.km N ν : Tr N E) ^ k‖ ≤ |PowerSeries.coeff k x| * (3 * ν ^ k) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = _ := by ring
theorem cM_co (p : Par fx) (x : Mu ℝ) : ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) * ENNReal.ofReal |PowerSeries.coeff k x| ≤ ‖p.co (cM x)‖ₑ := by
  rw [co_norm]
  refine Finset.sum_le_sum fun k _ => mul_le_mul' le_rfl ?_
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum ((0, 0) : ℕ × ℕ))
  have : cf (PowerSeries.coeff k (cM x)).1 0 0 = PowerSeries.coeff k x := by
    rw [cM, coeff_mc]
    change cf (algebraMap ℝ FR _) 0 0 = _
    rw [Algebra.algebraMap_eq_smul_one, cf_smul, cf, PowerSeries.coeff_zero_one, PowerSeries.coeff_zero_one, mul_one]
  simp only [this]; simp
theorem dth_eq (w : St) : w.dth fx = cM (w.th - K0 fx.b.th) := by
  rw [St.dth, cF, cM, cM]
  ext k : 1
  rw [map_sub, coeff_mc, coeff_mc, map_sub, map_sub, K0, K0, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split
  · rfl
  · rw [map_zero]
theorem th_B (H : Hy fx δ ϖ r0) : (∀ a ha, BN (Na (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0) a ha) fun c => cM c.w.th) ∧
    BN (Nc (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0)) (fun c => cM c.w.th) ∧
    ∀ a ha, BN (Ns (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0) a ha) fun c => cM c.w.th := by
  have e : ∀ c : Cx fx δ Ro ϖ r0, cM c.w.th = c.w.dth fx + cF fx.b.th := fun c => by rw [St.dth, sub_add_cancel]
  have s : ∀ c : Cx fx δ Ro ϖ r0, ‖c.p.co (c.w.dth fx)‖ₑ ≤ r0 := fun c => (size_parts c.p c.u c.w c.hin.size).2.2.2.2
  have s' : ∀ c : Cx fx δ Ro ϖ r0, ∑ k ∈ Finset.range c.p.N, ENNReal.ofReal (c.p.ν ^ k) * ENNReal.ofReal |PowerSeries.coeff k (c.w.th - K0 fx.b.th)| ≤ r0 :=
    fun c => (cM_co c.p _).trans (by rw [← dth_eq]; exact s c)
  refine ⟨fun a ha => ?_, ?_, fun a ha => ?_⟩
  · have A := an_a (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) H.tb.one a ha
    refine (A.badd ⟨3 * r0, fun c => ?_⟩ (A.bcF fx.b.th)).congr e
    rw [dth_eq, ENNReal.coe_mul]
    exact (cM_gen _ (one_PA c.p a ha) c.p.νnn _).trans (mul_le_mul' (by norm_num) (s' c))
  · have A := an_c (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) H.tb.one
    exact (A.badd ⟨r0, s⟩ (A.bcF fx.b.th)).congr e
  · have A := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) H.tb.one a ha
    refine (A.badd ⟨3 * r0, fun c => ?_⟩ (A.bcF fx.b.th)).congr e
    rw [dth_eq, ENNReal.coe_mul]
    exact (cM_gen _ (one_PT c.p a) c.p.νnn _).trans (mul_le_mul' (by norm_num) (s' c))

/-! ## The fields of a state -/

theorem mc_K0' {α β : Type} [Semiring α] [Semiring β] (φ : α → β) (h : φ 0 = 0) (a : α) : mc φ (K0 a) = K0 (φ a) := by
  ext k : 1
  rw [coeff_mc, K0, K0, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split
  · rfl
  · exact h
theorem base_h (b : Base fx.t) : ∃ P Q : Fld, b.st.hz = K0 P ∧ b.st.hn = K0 Q := by
  refine ⟨aeval (ze ^ 2) (C b.h1 + C b.h3 * X), aeval (et ^ 2) (C b.h1 + C b.h3 * X), ?_, ?_⟩
  · exact mc_K0' _ (map_zero _) _
  · exact mc_K0' _ (map_zero _) _
theorem base_F (b : Base fx.t) : (∃ F : Fld, Sym F ∧ b.st.Fh = K0 F) ∧ ∃ F : Fld, Sym F ∧ b.st.bhh = K0 F := by
  obtain ⟨P, Q, hP, hQ⟩ := base_h b
  have key : ∀ {G : Mu Fld} {F : Fld}, SymN 1 G → G = K0 F → Sym F := fun h e => by
    have := h 0 one_pos; rwa [e, K0, PowerSeries.coeff_zero_C] at this
  have e1 : b.st.Fh = K0 (P + Q) := by rw [St.Fh, hP, hQ, K0, K0, K0, map_add]
  have e2 : b.st.bhh = K0 (dv (et * Q - ze * P)) := by
    rw [St.bhh, hP, hQ, ← map_mul, ← map_mul, ← map_sub]; exact mc_K0 _ _
  exact ⟨⟨_, key (sym_Fh _ 1) e1, e1⟩, ⟨_, key (sym_bhh _ 1) e2, e2⟩⟩

/-- The state with the difference of the harmonic parts. -/
def dst (fx : Fx) (w : St) : St := { w with hh := w.hh - fx.b.st.hh }
theorem dst_eq (w : St) : (dst fx w).hz = w.hz - fx.b.st.hz ∧ (dst fx w).hn = w.hn - fx.b.st.hn ∧ (dst fx w).Fh = w.dFh fx ∧
    (dst fx w).bhh = w.bhh - fx.b.st.bhh := by
  have e : ∀ (φ : ℝ[X] →ₐ[ℝ] Fld) (x y : Mu ℝ[X]), mc φ (x - y) = mc φ x - mc φ y := fun φ x y => by
    ext k : 1; rw [coeff_mc, map_sub, map_sub, map_sub, coeff_mc, coeff_mc]
  have h1 : (dst fx w).hz = w.hz - fx.b.st.hz := e _ _ _
  have h2 : (dst fx w).hn = w.hn - fx.b.st.hn := e _ _ _
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [St.Fh, h1, h2, St.dFh, St.Fh, St.Fh]; ring
  · rw [St.bhh, h1, h2, St.bhh, St.bhh, ← mcL_sub]; congr 1; ring

section fields

variable (H : Hy fx δ ϖ r0)
include H

theorem F_al : WW 3 le_rfl (fun c : Cx fx δ Ro ϖ r0 => c.w.al) ∧ BB fun c : Cx fx δ Ro ϖ r0 => c.w.al := by
  have e : ∀ c : Cx fx δ Ro ϖ r0, c.w.al = c.w.dal fx + K0 fx.b.al := fun c => by rw [St.dal, sub_add_cancel]
  have s : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.sz3 c.u (c.w.dal fx) ≤ q := ⟨r0, fun c => (size_parts c.p c.u c.w c.hin.size).1.2.2.2⟩
  exact ⟨((ww_sz3 (fun c k hk => by
      rw [St.dal, map_sub]; exact sym_sub (c.hin.sol.sym k hk).2.1 (symN_K0 fx.b.sym.2.1 _ k hk)) s).add H.tb.one (WW.fld H.tb.one fx.b.sym.2.1)).congr e,
    ((bb_sz3 s).add H.tb.one (BB.fld H.tb.one _)).congr e⟩
theorem F_vs : WW 3 le_rfl (fun c : Cx fx δ Ro ϖ r0 => c.w.vs) ∧ BB fun c : Cx fx δ Ro ϖ r0 => c.w.vs := by
  have e : ∀ c : Cx fx δ Ro ϖ r0, c.w.vs = c.w.dvs fx + K0 fx.b.v := fun c => by rw [St.dvs, sub_add_cancel]
  have s : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.sz3 c.u (c.w.dvs fx) ≤ q := ⟨r0, fun c => (size_parts c.p c.u c.w c.hin.size).2.1.2.2.1⟩
  exact ⟨((ww_sz3 (fun c k hk => by
      rw [St.dvs, map_sub]; exact sym_sub (c.hin.sol.sym k hk).2.2.2.2.1 (symN_K0 fx.b.sym.2.2 _ k hk)) s).add H.tb.one (WW.fld H.tb.one fx.b.sym.2.2)).congr e,
    ((bb_sz3 s).add H.tb.one (BB.fld H.tb.one _)).congr e⟩
theorem F_bs : WW 3 le_rfl (fun c : Cx fx δ Ro ϖ r0 => c.w.bs) ∧ BB fun c : Cx fx δ Ro ϖ r0 => c.w.bs := by
  have s : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.sz3 c.u c.w.bs ≤ q := ⟨r0, fun c => (size_parts c.p c.u c.w c.hin.size).2.1.1⟩
  exact ⟨ww_sz3 (fun c k hk => (c.hin.sol.sym k hk).2.2.1) s, bb_sz3 s⟩
theorem F_Fh : WW 3 le_rfl (fun c : Cx fx δ Ro ϖ r0 => c.w.Fh) ∧ BB fun c : Cx fx δ Ro ϖ r0 => c.w.Fh := by
  obtain ⟨F, hF, eF⟩ := (base_F fx.b).1
  have e : ∀ c : Cx fx δ Ro ϖ r0, c.w.Fh = c.w.dFh fx + K0 F := fun c => by rw [St.dFh, ← eF, sub_add_cancel]
  have s : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.sz3 c.u (c.w.dFh fx) ≤ q := ⟨r0, fun c => (size_parts c.p c.u c.w c.hin.size).2.1.2.2.2⟩
  exact ⟨((ww_sz3 (fun c k hk => by
      rw [St.dFh, map_sub, eF]; exact sym_sub (sym_Fh _ _ k hk) (symN_K0 hF _ k hk)) s).add H.tb.one (WW.fld H.tb.one hF)).congr e,
    ((bb_sz3 s).add H.tb.one (BB.fld H.tb.one _)).congr e⟩
theorem F_harm : WW 3 le_rfl (fun c : Cx fx δ Ro ϖ r0 => c.w.bhh) ∧ BB (fun c : Cx fx δ Ro ϖ r0 => c.w.bhh) ∧
    BB (fun c : Cx fx δ Ro ϖ r0 => c.w.hz) ∧ BB fun c : Cx fx δ Ro ϖ r0 => c.w.hn := by
  obtain ⟨F, hF, eF⟩ := (base_F fx.b).2
  obtain ⟨P, Q, hP, hQ⟩ := base_h fx.b
  obtain ⟨C, hC⟩ := H.tb.harm
  have s0 : ∀ c : Cx fx δ Ro ϖ r0, c.p.sz3 c.u (dst fx c.w).Fh ≤ r0 := fun c => by
    rw [(dst_eq c.w).2.2.1]; exact (size_parts c.p c.u c.w c.hin.size).2.1.2.2.2
  have mk : ∀ {G : St → Mu Fld} {K : Mu Fld}, (∀ c : Cx fx δ Ro ϖ r0, c.p.sz3 c.u (G (dst fx c.w)) ≤ C * c.p.sz3 c.u (dst fx c.w).Fh) →
      (∀ w, G (dst fx w) = G w - K) → ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.sz3 c.u (G c.w - K) ≤ q := fun h e =>
    ⟨C * r0, fun c => by rw [← e, ENNReal.coe_mul]; exact (h c).trans (mul_le_mul' le_rfl (s0 c))⟩
  have s1 := mk (G := St.bhh) (fun c => (hC c.p c.u c.hin.toSm _).1) fun w => (dst_eq w).2.2.2
  have s2 := mk (G := St.hz) (fun c => (hC c.p c.u c.hin.toSm _).2.1) fun w => (dst_eq w).1
  have s3 := mk (G := St.hn) (fun c => (hC c.p c.u c.hin.toSm _).2.2) fun w => (dst_eq w).2.1
  refine ⟨((ww_sz3 (fun c k hk => by
      rw [map_sub, eF]; exact sym_sub (sym_bhh _ _ k hk) (symN_K0 hF _ k hk)) s1).add H.tb.one (WW.fld H.tb.one hF)).congr fun c => by rw [eF, sub_add_cancel],
    ((bb_sz3 s1).add H.tb.one (BB.fld H.tb.one F)).congr fun c => by rw [eF, sub_add_cancel],
    ((bb_sz3 s2).add H.tb.one (BB.fld H.tb.one P)).congr fun c => by rw [hP, sub_add_cancel],
    ((bb_sz3 s3).add H.tb.one (BB.fld H.tb.one Q)).congr fun c => by rw [hQ, sub_add_cancel]⟩
theorem F_ch : WW 1 (by norm_num) (fun c : Cx fx δ Ro ϖ r0 => c.w.ch) ∧ BN (Na 3 le_rfl) fun c : Cx fx δ Ro ϖ r0 => c.w.ch := by
  have e : ∀ c : Cx fx δ Ro ϖ r0, c.w.ch = c.w.dch fx + K0 fx.b.ch := fun c => by rw [St.dch, sub_add_cancel]
  have s : ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, c.p.szc c.u (c.w.dch fx) ≤ q := ⟨r0, fun c => (size_parts c.p c.u c.w c.hin.size).1.2.2.1⟩
  have h := ww_szc (fun c k hk => by rw [St.dch, map_sub]; exact sym_sub (c.hin.sol.sym k hk).1 (symN_K0 fx.b.sym.1 _ k hk)) s
  have A := an_a (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) H.tb.one 3 le_rfl
  exact ⟨(h.1.add H.tb.one (WW.fld H.tb.one fx.b.sym.1)).congr e, (A.badd h.2 (A.bfld _)).congr e⟩
theorem F_ks : BN (Na 3 le_rfl) (fun c : Cx fx δ Ro ϖ r0 => c.w.ks) ∧ BN Nc (fun c : Cx fx δ Ro ϖ r0 => c.w.ks) ∧
    BN (Ns 1 (by norm_num)) fun c : Cx fx δ Ro ϖ r0 => c.w.ks := by
  have s : ∀ c : Cx fx δ Ro ϖ r0, c.p.szk c.u c.w.ks ≤ r0 := fun c => (size_parts c.p c.u c.w c.hin.size).2.1.2.1
  have s1 : ∀ c : Cx fx δ Ro ϖ r0, c.p.sN 1 (c.p.h c.u c.w.ks) ≤ r0 := fun c =>
    (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans (s c)
  refine ⟨⟨3 * r0, fun c => ?_⟩, ⟨r0, fun c => (c.p.co_le_K _).1.trans ((le_add_self.trans le_self_add).trans (s c))⟩,
    ⟨r0, fun c => (c.p.bd_le_sN c.u 1 _ _).trans (s1 c)⟩⟩
  unfold Na
  rw [(c.p.raw_ph c.u _ _ _).2]
  push_cast
  rw [show (3:ℝ≥0∞) * r0 = 2 * r0 + r0 by ring]
  exact add_le_add (mul_le_mul' le_rfl ((c.p.sN_mono (Nat.zero_le 1) _).trans (s1 c))) (le_add_self.trans (s c))
theorem F_uu : WW 3 le_rfl (fun c : Cx fx δ Ro ϖ r0 => c.w.uu) ∧ BB fun c : Cx fx δ Ro ϖ r0 => c.w.uu :=
  ⟨((((F_Fh H).1.rh H.tb.one).cmul H.tb.one (1 / 2)).add H.tb.one (F_vs H).1), ((((F_Fh H).2.rh H.tb.one).cmul H.tb.one (1 / 2)).add H.tb.one (F_vs H).2)⟩
omit H in
theorem be1_eq : be1 = cF (3 / 4) * K0 rhF + cF (-1 / 4) * (K0 rhF * K0 rhF) := by
  rw [be1, show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, show cF (-(1 / 4)) = -cF (1 / 4) by rw [cF, cF, map_neg, K0, map_neg]]; ring
omit H in
theorem U0_eq : U0F = cF (1 / 2) * K0 rhF + K0 (algebraMap ℝ Fld (-(3 / 2))) := by
  rw [U0F, map_neg, show K0 (-algebraMap ℝ Fld (3 / 2)) = -cF (3 / 2) by rw [cF, K0, map_neg]]; exact sub_eq_add_neg _ _
omit H in
theorem U1_eq : U1F = cF (9 / 10) * K0 rhF + cF (-9 / 20) * (K0 rhF * K0 rhF) + K0 (algebraMap ℝ Fld (-(9 / 20))) := by
  rw [U1F, show (-9 / 20 : ℝ) = -(9 / 20) by norm_num, show cF (-(9 / 20)) = -cF (9 / 20) by rw [cF, cF, map_neg, K0, map_neg], map_neg,
    show K0 (-algebraMap ℝ Fld (9 / 20)) = -cF (9 / 20) by rw [cF, K0, map_neg]]; ring
theorem F_expl : WW 3 le_rfl (fun _ : Cx fx δ Ro ϖ r0 => be1) ∧ WW 3 le_rfl (fun _ : Cx fx δ Ro ϖ r0 => U0F) ∧ WW 3 le_rfl fun _ : Cx fx δ Ro ϖ r0 => U1F := by
  have o := H.tb.one
  have r : WW (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0) 3 le_rfl fun _ => K0 rhF := WW.fld o sym_rhF
  exact ⟨((r.cmul o _).add o ((r.rh o).cmul o _)).congr fun _ => be1_eq, ((r.cmul o _).add o (WW.fld o (sym_alg _))).congr fun _ => U0_eq,
    (((r.cmul o _).add o ((r.rh o).cmul o _)).add o (WW.fld o (sym_alg _))).congr fun _ => U1_eq⟩
theorem F_bb : WW 3 le_rfl fun c : Cx fx δ Ro ϖ r0 => c.w.bb := (((F_expl H).1.add H.tb.one (F_harm H).1).add H.tb.one (F_bs H).1)
theorem F_kk {N : Cx fx δ Ro ϖ r0 → Mu Fld → ℝ≥0∞} (A : AN N) (h1 : BN N fun c => c.w.Fh) (h2 : BN N fun c => mc V c.w.Fh)
    (h3 : BN N fun c => mc Vb c.w.Fh) (h4 : BN N fun c => c.w.ks) : BN N (fun c => c.w.kk) ∧ BN N fun c => c.w.kah + c.w.ks := by
  have k : BN N fun c => c.w.kah := (A.bmul (A.bcF (1 / 2)) (A.badd (A.badd h1 h2) h3)).congr fun c => (harm_id c.w).1
  have b : BN N fun _ => be1 := (A.badd (A.bmul (A.bcF _) (A.bfld _)) (A.bmul (A.bcF _) (A.bmul (A.bfld _) (A.bfld _)))).congr fun _ => be1_eq
  exact ⟨A.badd (A.badd b k) h4, A.badd k h4⟩

end fields

end Args

/-- A bound for the entries that depends only on `Ro`, `ϖ` (not on `ν ≤ 1`, `N`, the state). -/
def ArgB (fx : Fx) (P : ℝ → ∀ p : Par fx, Pth p.toRd → St → Prop) : Prop :=
  ∃ δ : ℝ≥0, 0 < δ ∧ ∀ Ro ϖ : ℝ, 0 < ϖ → ∃ q : ℝ, ∃ r0 : ℝ≥0, 0 < r0 ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St), p.Ro = Ro → p.ϖ = ϖ →
    p.In u δ r0 1 w → P q p u w

namespace Args

section dd

variable {X : Type} {N : X → Mu Fld → ℝ≥0∞} {F G : X → Mu Fld}

theorem DD.gM (A : AN N) (hF : DD N F) (hG : DD N G) : BN N fun c => gM (F c) (G c) :=
  A.bmul (A.bcF 2) (A.badd (A.bmul hF.z hG.e) (A.bmul hF.e hG.z))
theorem DD.GyM (A : AN N) (hF : DD N F) : BN N fun c => GyM (F c) := by
  have h := A.badd (A.badd (A.bmul (A.bfld yF) (hF.gM A hF)) (A.bmul (A.bcF 8) (A.bmul (A.bmul (A.bfld yF) hF.n) hF.y)))
    (A.bmul (A.bcF 4) (A.bmul hF.n hF.n))
  exact h.congr fun c => by rw [ExA.GyM, sq]

end dd

variable {δ r0 : ℝ≥0} {Ro ϖ : ℝ}

/-- The entries of rows 2, 3, 5. -/
structure EN (N : Cx fx δ Ro ϖ r0 → Mu Fld → ℝ≥0∞) : Prop where
  A : AN N
  al : DD N fun c => c.w.al
  bb : DD N fun c => c.w.bb
  uu : DD N fun c => c.w.uu
  U0 : DD N fun _ => U0F
  U1 : DD N fun _ => U1F
  kk : BN N fun c => c.w.kk
  ch : BN N fun c => c.w.ch
  L1 : BN N fun c => cpl (c.w.L1 fx.t) c.w.s
  Q : BN N fun c => cpl (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) (c.w.Qp fx.t)) c.w.s
  J : BN N fun c => cpl (mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p) (c.w.Qp fx.t)) c.w.s
  I2 : BN N fun c => cpl (mc (scl fun n => 1 / (n + 2)) (c.w.L1 fx.t)) c.w.s
  th : BN N fun c => cM c.w.th
/-- And those of rows 1, 4. -/
structure EN1 (N : Cx fx δ Ro ϖ r0 → Mu Fld → ℝ≥0∞) : Prop extends EN N where
  dc : DD N fun c => c.w.ch
  Lp : BN N fun c => cpl (mc (scl fun n => n + 1) (c.w.L1 fx.t)) c.w.s
  Qp : BN N fun c => cpl (c.w.Qp fx.t) c.w.s

theorem EN.all' {N : Cx fx δ Ro ϖ r0 → Mu Fld → ℝ≥0∞} (h : EN N) : MB fun q (c : Cx fx δ Ro ϖ r0) => (c.w.ia fx.t).All' fun F => N c F ≤ q := by
  have y : BN N fun _ => K0 yF := h.A.bfld _
  have h1 := y.mb.and (h.U0.n.mb.and (h.U1.n.mb.and (h.uu.n.mb.and (h.bb.n.mb.and (h.kk.mb.and (h.al.n.mb.and (h.ch.mb.and
    (h.L1.mb.and (h.Q.mb.and (h.J.mb.and (h.I2.mb.and h.th.mb)))))))))))
  have h2 := (h.al.gM h.A h.U0).mb.and ((h.al.gM h.A h.U1).mb.and ((h.al.gM h.A h.uu).mb.and ((h.al.gM h.A h.bb).mb.and
    ((h.bb.gM h.A h.U0).mb.and ((h.bb.gM h.A h.U1).mb.and ((h.bb.gM h.A h.uu).mb.and ((h.U0.gM h.A h.U0).mb.and ((h.U0.gM h.A h.U1).mb.and
    ((h.U0.gM h.A h.uu).mb.and ((h.U1.gM h.A h.U1).mb.and ((h.U1.gM h.A h.uu).mb.and ((h.uu.gM h.A h.uu).mb.and ((h.al.GyM h.A).mb.and
    (h.U0.y.mb.and (h.U1.y.mb.and (h.uu.y.mb.and h.bb.y.mb))))))))))))))))
  exact h1.and h2
theorem EN1.all {N : Cx fx δ Ro ϖ r0 → Mu Fld → ℝ≥0∞} (h : EN1 N) : MB fun q (c : Cx fx δ Ro ϖ r0) => (c.w.ia fx.t).All fun F => N c F ≤ q := by
  have y : BN N fun _ => K0 yF := h.A.bfld _
  have h1 := y.mb.and (h.U0.n.mb.and (h.U1.n.mb.and (h.uu.n.mb.and (h.bb.n.mb.and (h.kk.mb.and (h.al.n.mb.and (h.ch.mb.and
    (h.L1.mb.and (h.Lp.mb.and (h.Q.mb.and (h.Qp.mb.and (h.J.mb.and (h.I2.mb.and h.th.mb)))))))))))))
  have h2 := (h.al.gM h.A h.U0).mb.and ((h.al.gM h.A h.U1).mb.and ((h.al.gM h.A h.uu).mb.and ((h.al.gM h.A h.bb).mb.and
    ((h.bb.gM h.A h.U0).mb.and ((h.bb.gM h.A h.U1).mb.and ((h.bb.gM h.A h.uu).mb.and ((h.dc.gM h.A h.bb).mb.and ((h.U0.gM h.A h.U0).mb.and
    ((h.U0.gM h.A h.U1).mb.and
    ((h.U0.gM h.A h.uu).mb.and ((h.U1.gM h.A h.U1).mb.and ((h.U1.gM h.A h.uu).mb.and ((h.uu.gM h.A h.uu).mb.and ((h.al.GyM h.A).mb.and
    ((h.dc.GyM h.A).mb.and (h.U0.y.mb.and (h.U1.y.mb.and (h.uu.y.mb.and h.bb.y.mb))))))))))))))))))
  exact h1.and h2

theorem DD.of3 {a : ℕ} {ha : a ≤ 3} {F : Cx fx δ Ro ϖ r0 → Mu Fld} (h : DD (Na 3 le_rfl) F) : DD (Na a ha) F :=
  ⟨BN.of3 h.n, BN.of3 h.z, BN.of3 h.e, BN.of3 h.y⟩

section en

variable (H : Hy fx δ ϖ r0)
include H

/-- The laws in `PA 3`, `PA 1` and in the core. -/
theorem laws_B : ((BN (Na 3 le_rfl) (fun c : Cx fx δ Ro ϖ r0 => cpl c.w.E c.w.s) ∧ BN Nc fun c : Cx fx δ Ro ϖ r0 => cpl c.w.E c.w.s) ∧
    (BN (Na 3 le_rfl) (fun c : Cx fx δ Ro ϖ r0 => cpl (mc (scl fun n => 1 / (n + 2)) c.w.E) c.w.s) ∧
      BN Nc fun c : Cx fx δ Ro ϖ r0 => cpl (mc (scl fun n => 1 / (n + 2)) c.w.E) c.w.s) ∧
    (BN (Na 3 le_rfl) (fun c : Cx fx δ Ro ϖ r0 => cpl (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) c.w.be) c.w.s) ∧
      BN Nc fun c : Cx fx δ Ro ϖ r0 => cpl (mc (fun p => X * scl (fun n => 1 / (n + 1)) p) c.w.be) c.w.s) ∧
    (BN (Na 3 le_rfl) (fun c : Cx fx δ Ro ϖ r0 => cpl (mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p) c.w.be) c.w.s) ∧
      BN Nc fun c : Cx fx δ Ro ϖ r0 => cpl (mc (fun p => X * scl (fun n => 1 / ((n + 1) * (n + 2))) p) c.w.be) c.w.s)) ∧
    (BN (Na 1 (by norm_num)) (fun c : Cx fx δ Ro ϖ r0 => cpl (mc (scl fun n => n + 1) c.w.E) c.w.s) ∧
      BN Nc fun c : Cx fx δ Ro ϖ r0 => cpl (mc (scl fun n => n + 1) c.w.E) c.w.s) ∧
    (BN (Na 1 (by norm_num)) (fun c : Cx fx δ Ro ϖ r0 => cpl c.w.be c.w.s) ∧ BN Nc fun c : Cx fx δ Ro ϖ r0 => cpl c.w.be c.w.s) := by
  obtain ⟨C, hC⟩ := law_ops fx
  have s := fun c : Cx fx δ Ro ϖ r0 => (size_parts c.p c.u c.w c.hin.size).1
  refine ⟨⟨law_B H _ ⟨r0, fun c => (s c).1⟩, law_B H _ ⟨C * r0, fun c => ?_⟩, law_B H _ ⟨C * (Ro ^ 2).toNNReal * r0, fun c => ?_⟩,
    law_B H _ ⟨C * (Ro ^ 2).toNNReal * r0, fun c => ?_⟩⟩, law_B1 H _ ⟨C * r0, fun c => ?_⟩, law_B1 H _ ⟨r0, fun c => (s c).2.1⟩⟩
  · rw [ENNReal.coe_mul]; exact (hC c.p _).2.1.trans (mul_le_mul' le_rfl (s c).1)
  · rw [ENNReal.coe_mul, ENNReal.coe_mul]; refine (hC c.p _).2.2.1.trans ?_
    rw [c.hRo]; exact mul_le_mul' le_rfl (s c).2.1
  · rw [ENNReal.coe_mul, ENNReal.coe_mul]; refine (hC c.p _).2.2.2.1.trans ?_
    rw [c.hRo]; exact mul_le_mul' le_rfl (s c).2.1
  · rw [ENNReal.coe_mul]; exact (hC c.p _).1.trans (mul_le_mul' le_rfl (s c).1)

theorem en3 : EN (Na (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0) 3 le_rfl) := by
  have A := an_a (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) H.tb.one 3 le_rfl
  have L := (laws_B (Ro := Ro) H).1
  have s : BN (Na 3 le_rfl) fun c : Cx fx δ Ro ϖ r0 => c.w.s := A.bmul (A.bfld yF) (F_ch H).2
  exact ⟨A, ((F_al H).1.dd H.tb).1, ((F_bb H).dd H.tb).1, ((F_uu H).1.dd H.tb).1, ((F_expl H).2.1.dd H.tb).1, ((F_expl H).2.2.dd H.tb).1,
    (F_kk H A (F_Fh H).1.n0 (F_Fh H).1.n1 (F_Fh H).1.n2 (F_ks H).1).1, (F_ch H).2,
    (A.badd (A.bcF _) L.1.1).congr fun c => (law_eqs fx.t c.w).1,
    (A.badd (A.bmul (A.bcF _) s) L.2.2.1.1).congr fun c => (law_eqs fx.t c.w).2.2.2.2.1,
    (A.badd (A.bmul (A.bcF _) s) L.2.2.2.1).congr fun c => (law_eqs fx.t c.w).2.2.2.2.2,
    (A.badd (A.bcF _) L.2.1.1).congr fun c => (law_eqs fx.t c.w).2.2.1, (th_B H).1 3 le_rfl⟩
theorem en1 : EN1 (Na (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0) 1 (by norm_num)) := by
  have A := an_a (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) H.tb.one 1 (by norm_num)
  have L := (laws_B (Ro := Ro) H).2
  have h := en3 (Ro := Ro) H
  exact { A := A, al := h.al.of3, bb := h.bb.of3, uu := h.uu.of3, U0 := h.U0.of3, U1 := h.U1.of3, kk := BN.of3 h.kk, ch := BN.of3 h.ch,
          L1 := BN.of3 h.L1, Q := BN.of3 h.Q, J := BN.of3 h.J, I2 := BN.of3 h.I2, th := BN.of3 h.th,
          dc := ((F_ch H).1.dd H.tb).1,
          Lp := (A.badd (A.bcF _) L.1.1).congr fun c => (law_eqs fx.t c.w).2.1,
          Qp := (A.badd (A.bcF _) L.2.1).congr fun c => (law_eqs fx.t c.w).2.2.2.1 }
theorem enc : EN1 (Nc (fx := fx) (δ := δ) (Ro := Ro) (ϖ := ϖ) (r0 := r0)) := by
  have A := an_c (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) H.tb.one
  have L := laws_B (Ro := Ro) H
  have hc := (F_ch (Ro := Ro) H).1
  have s : BN Nc fun c : Cx fx δ Ro ϖ r0 => c.w.s := A.bmul (A.bfld yF) hc.c0
  exact { A := A, al := ((F_al H).1.dd H.tb).2, bb := ((F_bb H).dd H.tb).2, uu := ((F_uu H).1.dd H.tb).2, U0 := ((F_expl H).2.1.dd H.tb).2,
          U1 := ((F_expl H).2.2.dd H.tb).2, kk := (F_kk H A (F_Fh H).1.c0 (F_Fh H).1.c1 (F_Fh H).1.c2 (F_ks H).2.1).1, ch := hc.c0,
          L1 := (A.badd (A.bcF _) L.1.1.2).congr fun c => (law_eqs fx.t c.w).1,
          Q := (A.badd (A.bmul (A.bcF _) s) L.1.2.2.1.2).congr fun c => (law_eqs fx.t c.w).2.2.2.2.1,
          J := (A.badd (A.bmul (A.bcF _) s) L.1.2.2.2.2).congr fun c => (law_eqs fx.t c.w).2.2.2.2.2,
          I2 := (A.badd (A.bcF _) L.1.2.1.2).congr fun c => (law_eqs fx.t c.w).2.2.1, th := (th_B H).2.1,
          dc := (hc.dd H.tb).2,
          Lp := (A.badd (A.bcF _) L.2.1.2).congr fun c => (law_eqs fx.t c.w).2.1,
          Qp := (A.badd (A.bcF _) L.2.2.2).congr fun c => (law_eqs fx.t c.w).2.2.2.1 }

/-! ## The rows on `S` -/

theorem F_hs : BN (Ns 3 (by norm_num)) fun c : Cx fx δ Ro ϖ r0 => c.w.hs := by
  obtain ⟨C, hC⟩ := H.tb.hs
  have A := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) H.tb.one 3 (by norm_num)
  obtain ⟨q, hq⟩ := A.bmul (A.bsub A.bone (A.bfld (et ^ 2))) (F_bs H).2.n1
  refine ⟨C * q, fun c => ?_⟩
  have h := hC c.p c.u c.hin.toSm 3 le_rfl c.w.bS (symS_V (fun k hk => (c.hin.sol.sym k hk).2.2.1) fun k hk => c.hin.sol.bsS k hk)
  rw [ENNReal.coe_mul]
  exact h.trans (mul_le_mul' le_rfl (hq c))
theorem ents : MB (fun q (c : Cx fx δ Ro ϖ r0) => c.w.ba.All' fun F => Ns 3 (by norm_num) c F ≤ q) ∧
    MB fun q (c : Cx fx δ Ro ϖ r0) => c.w.ba.All fun F => Ns 1 (by norm_num) c F ≤ q := by
  have A := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) H.tb.one 3 (by norm_num)
  have B := an_s (fx := fx) (Ro := Ro) (ϖ := ϖ) (r0 := r0) H.tb.one 1 (by norm_num)
  have T := A.bfld (et ^ 2)
  have Ti := A.bfld (ze ^ 2)
  have Fh := (F_Fh (Ro := Ro) H).2
  obtain ⟨-, hb, hz, hn⟩ := F_harm (Ro := Ro) H
  have bs := (F_bs (Ro := Ro) H).2
  have hs := F_hs (Ro := Ro) H
  have uu := (F_uu (Ro := Ro) H).2
  have al := (F_al (Ro := Ro) H).2
  have p1 := A.badd (A.badd (A.badd (A.bcF (3 / 4)) (A.bmul (A.bcF (1 / 4)) T)) hz.n0) hs
  have p2 := A.badd (A.badd (A.badd (A.bcF (3 / 4)) (A.bmul (A.bcF (1 / 4)) Ti)) hn.n0) (A.bmul Ti hs)
  have z1 : BN (Ns 3 (by norm_num)) fun c : Cx fx δ Ro ϖ r0 => mc Dz (K0 ze * c.w.hz) :=
    (A.badd hz.n0 Fh.n1).congr fun c => (harm_id c.w).2.2.2.2.2.2.1
  have z2 : BN (Ns 1 (by norm_num)) fun c : Cx fx δ Ro ϖ r0 => mc Dn (K0 et * c.w.hn) :=
    (B.badd hn.n0.s1 Fh.n2).congr fun c => (harm_id c.w).2.2.2.2.2.2.2.1
  have q1 := A.badd (A.badd (A.bsub (A.bcF (3 / 4)) (A.bmul (A.bcF (1 / 4)) T)) z1) (A.bmul (A.bsub A.bone T) bs.n1)
  have q2 := B.badd (B.badd (B.bsub (B.bcF (3 / 4)) (B.bmul (B.bcF (1 / 4)) (B.bfld (ze ^ 2)))) z2) (B.bmul (B.bsub B.bone (B.bfld (ze ^ 2))) bs.n1.s1)
  have rr : BN (Ns 3 (by norm_num)) fun c : Cx fx δ Ro ϖ r0 => c.w.rr := by
    have b : BN (Ns 3 (by norm_num)) fun _ : Cx fx δ Ro ϖ r0 => fx.b.st.rr :=
      A.badd (A.badd (A.badd (A.bcF (1 - Spin.j ^ 2 / 4)) (A.bmul (A.bcF (Spin.j ^ 2 / 8)) (A.badd T Ti))) (A.bcF fx.b.h1)) (A.bmul (A.bcF (fx.b.h3 / 2)) (A.badd T Ti))
    refine A.bsum0 ⟨r0, fun c => ?_⟩ b
    exact (size_parts c.p c.u c.w c.hin.size).2.2.2.1
  have Xs : BN (Ns 1 (by norm_num)) fun c : Cx fx δ Ro ϖ r0 => c.w.Xs :=
    B.bsum0 ⟨r0, fun c => (size_parts c.p c.u c.w c.hin.size).2.2.1⟩ (B.bcF fx.b.X0)
  have Vb := A.badd hb.n1 bs.n1
  have ka := (F_kk H B Fh.n0.s1 Fh.n1.s1 Fh.n2 (F_ks H).2.2).2
  have th := (th_B (Ro := Ro) H).2.2 1 (by norm_num)
  constructor
  · have h := T.mb.and (Ti.mb.and (p1.mb.and (p2.mb.and (q1.mb.and (rr.mb.and (hb.n0.mb.and (Vb.mb.and (uu.n0.mb.and (uu.n1.mb.and
      (al.n0.mb.and al.n1.mb))))))))))
    exact h
  · have h := T.s1.mb.and (Ti.s1.mb.and (p1.s1.mb.and (p2.s1.mb.and (q1.s1.mb.and (q2.mb.and (rr.s1.mb.and (hb.n0.s1.mb.and (Vb.s1.mb.and
      (uu.n0.s1.mb.and (uu.n1.s1.mb.and (ka.mb.and (al.n0.s1.mb.and (al.n1.s1.mb.and (Xs.mb.and th.mb))))))))))))))
    exact h

end en

theorem enorm_iff {B : Type} [NormedCommRing B] (a : B) (q : ℝ≥0) : ‖a‖ₑ ≤ q ↔ ‖a‖ ≤ (q : ℝ) := by
  rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]; rfl
theorem enorm_fun {B : Type} [NormedCommRing B] (q : ℝ≥0) : (fun a : B => ‖a‖ ≤ (q : ℝ)) = fun a : B => ‖a‖ₑ ≤ q :=
  funext fun a => propext (enorm_iff a q).symm

theorem argB_of (P : ℝ → ∀ p : Par fx, Pth p.toRd → St → Prop)
    (h : ∀ (δ : ℝ≥0) (Ro ϖ : ℝ) (r0 : ℝ≥0), Hy fx δ ϖ r0 → ∃ q : ℝ≥0, ∀ c : Cx fx δ Ro ϖ r0, P q c.p c.u c.w) : ArgB fx P := by
  obtain ⟨δ, hδ, tb⟩ := tb_exists fx
  refine ⟨δ, hδ, fun Ro ϖ hϖ => ?_⟩
  have hp : 0 < ϖ.toNNReal := Real.toNNReal_pos.2 hϖ
  have h2 : ((min 1 (δ * ϖ.toNNReal ^ 2) : ℝ≥0) : ℝ) ≤ δ * ϖ ^ 2 := by
    have h : ((min 1 (δ * ϖ.toNNReal ^ 2) : ℝ≥0) : ℝ) ≤ ((δ * ϖ.toNNReal ^ 2 : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 (min_le_right _ _)
    rwa [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ hϖ.le] at h
  obtain ⟨q, hq⟩ := h δ Ro ϖ (min 1 (δ * ϖ.toNNReal ^ 2)) ⟨tb, min_le_left _ _, h2⟩
  exact ⟨q, _, lt_min one_pos (by positivity), fun p u w h1 h2 h3 => hq ⟨p, u, w, h1, h2, h3⟩⟩

end Args

open Args in
/-- Rows 2, 3, 5 on the path. -/
theorem args3 (fx : Fx) : ArgB fx fun q p u w => ((w.ia fx.t).map (p.ph u 3 le_rfl)).All' (fun a => ‖a‖ ≤ q) ∧
    ‖p.ph u 3 le_rfl (K0 rhF)‖ ≤ q := by
  refine argB_of _ fun δ Ro ϖ r0 H => ?_
  obtain ⟨-, q, hq⟩ := (en3 (Ro := Ro) H).all'.and (BN.mb ((en3 (Ro := Ro) H).A.bfld rhF))
  exact ⟨q, fun c => ⟨by rw [enorm_fun]; exact (hq c).1, (enorm_iff _ _).1 (hq c).2⟩⟩
open Args in
/-- Rows 1, 4 on the path. -/
theorem args1 (fx : Fx) : ArgB fx fun q p u w => ((w.ia fx.t).map (p.ph u 1 (by norm_num))).All (fun a => ‖a‖ ≤ q) ∧
    ‖p.ph u 1 (by norm_num) (K0 rhF)‖ ≤ q := by
  refine argB_of _ fun δ Ro ϖ r0 H => ?_
  obtain ⟨-, q, hq⟩ := (en1 (Ro := Ro) H).all.and (BN.mb ((en1 (Ro := Ro) H).A.bfld rhF))
  exact ⟨q, fun c => ⟨by rw [enorm_fun]; exact (hq c).1, (enorm_iff _ _).1 (hq c).2⟩⟩
open Args in
/-- All rows in the core. -/
theorem argsC (fx : Fx) : ArgB fx fun q p _ w => ((w.ia fx.t).map p.co).All (fun a => ‖a‖ ≤ q) ∧ ‖p.co (K0 rhF)‖ ≤ q := by
  refine argB_of _ fun δ Ro ϖ r0 H => ?_
  obtain ⟨-, q, hq⟩ := (enc (Ro := Ro) H).all.and (BN.mb ((enc (Ro := Ro) H).A.bfld rhF))
  exact ⟨q, fun c => ⟨by rw [enorm_fun]; exact (hq c).1, (enorm_iff _ _).1 (hq c).2⟩⟩
open Args in
/-- The rows on `S`. -/
theorem argsS (fx : Fx) : ArgB fx fun q p u w => (w.ba.map (p.bd u 3 (by norm_num))).All' (fun a => ‖a‖ ≤ q) ∧
    (w.ba.map (p.bd u 1 (by norm_num))).All (fun a => ‖a‖ ≤ q) := by
  refine argB_of _ fun δ Ro ϖ r0 H => ?_
  obtain ⟨-, q, hq⟩ := (ents (Ro := Ro) H).1.and (ents (Ro := Ro) H).2
  exact ⟨q, fun c => ⟨by rw [enorm_fun]; exact (hq c).1, by rw [enorm_fun]; exact (hq c).2⟩⟩

namespace Args

theorem IA_lead_map {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (x : IA B) (r : B) (i : Fin 5) :
    (x.map φ).lead (φ r) i = φ (x.lead r i) := by
  have c : ∀ r : ℝ, φ (algebraMap ℝ B r) = algebraMap ℝ B' r := φ.commutes
  fin_cases i <;> simp only [IA.lead, c, IA.map, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg]
theorem BA_lead_map {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') (x : BA B) (i : Fin 7) :
    (x.map φ).lead i = φ (x.lead i) := by
  have c : ∀ r : ℝ, φ (algebraMap ℝ B r) = algebraMap ℝ B' r := φ.commutes
  fin_cases i <;> simp only [BA.lead, BA.map, BA.y, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, c]
theorem Std_map {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B'] (φ : B →ₐ[ℝ] B') {x : IA B} {r : B} (h : x.Std r) :
    (x.map φ).Std (φ r) where
  U0 := by have := congrArg φ h.U0; simpa only [IA.map, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg] using this
  U1 := by have := congrArg φ h.U1; simpa only [IA.map, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg] using this
  LU0 := by have := congrArg φ h.LU0; simpa only [IA.map, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg] using this
  LU1 := by have := congrArg φ h.LU1; simpa only [IA.map, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg] using this
  g00 := congrArg φ h.g00
  g01 := by have := congrArg φ h.g01; simpa only [IA.map, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, map_neg] using this

/-- `ζη = 1` on `S`. -/
theorem TT (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 5) : p.bd u a ha (K0 (et ^ 2)) * p.bd u a ha (K0 (ze ^ 2)) = 1 := by
  have h : p.bd u a ha (K0 (rhF * rhF) - 1) = 0 := by
    refine bd_VS p u a ha _ fun k _ => ?_
    have e : ∀ a b, cf (rhF * rhF - 1 : Fld).1 a b = (if a = 2 ∧ b = 2 then 1 else 0) - if a = 0 ∧ b = 0 then 1 else 0 := fun a b => by
      have h1 : cf (1 : Fld).1 a b = if a = 0 ∧ b = 0 then 1 else 0 := (cf_pow 0 a b).1.trans (by simp)
      have h2 : ∀ a b, cf rhF.1 a b = if a = 1 ∧ b = 1 then 1 else 0 := fun a b => by
        have := cf_rh 1 
        rw [show rhF = rhF * 1 by rw [mul_one]]
        cases a with
        | zero => rw [(this 0 b).2.1, if_neg (by omega)]
        | succ a =>
          cases b with
          | zero => rw [(this _ 0).2.2, if_neg (by omega)]
          | succ b =>
            rw [(this a b).1]
            refine ((cf_pow 0 a b).1.trans ?_)
            congr 1; exact propext (by omega)
      change cf ((rhF * rhF).1 - (1 : Fld).1) a b = _
      rw [cf_sub, h1]
      congr 1
      cases a with
      | zero => rw [(cf_rh _ 0 b).2.1, if_neg (by omega)]
      | succ a =>
        cases b with
        | zero => rw [(cf_rh _ _ 0).2.2, if_neg (by omega)]
        | succ b => rw [(cf_rh _ a b).1, h2]; congr 1; exact propext (by omega)
    have c : PowerSeries.coeff k (K0 (rhF * rhF) - 1 : Mu Fld) = if k = 0 then rhF * rhF - 1 else 0 := by
      rw [map_sub, K0, PowerSeries.coeff_C, PowerSeries.coeff_one]; split <;> simp
    rw [c]
    split
    · intro d
      rw [rS]
      by_cases hd : d = 0
      · subst hd
        simp only [le_refl, if_true, Int.toNat_zero, add_zero, e, and_self]
        rw [Summable.tsum_sub (summable_of_ne_finset_zero (s := {2}) fun a ha => by simp at ha; simp [ha])
          (summable_of_ne_finset_zero (s := {0}) fun a ha => by simp at ha; simp [ha]), tsum_ite_eq, tsum_ite_eq, sub_self]
      · refine (tsum_congr fun a => ?_).trans tsum_zero
        split
        · rw [e, if_neg (by omega), if_neg (by omega), sub_zero]
        · rw [e, if_neg (by omega), if_neg (by omega), sub_zero]
    · intro d; simp [rS, cf]
  rw [map_sub, map_one, sub_eq_zero] at h
  rw [← map_mul, ← h]; congr 1
  rw [K0, K0, K0, ← map_mul]; congr 1; rw [rhF]; ring

theorem In.mono {p : Par fx} {u : Pth p.toRd} {w : St} {δ δ' r r' n n' : ℝ≥0} (h : p.In u δ r n w) (h1 : δ ≤ δ') (h2 : r ≤ r') (h3 : n ≤ n') :
    p.In u δ' r' n' w :=
  { toAp := h.toAp, toSm := h.toSm.mono h1, size := h.size.trans (by exact_mod_cast h2), hν := h.hν.trans (by exact_mod_cast h3) }

/-- `C ν² ≤ C' ν`. -/
theorem to_nu {B : Type} [NormedCommRing B] {x : B} {C ν : ℝ} {D : ℝ≥0} (hC : 0 < C) (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (h : ‖x‖ ≤ C * (6 * ν ^ 2 + 6 * ν ^ 2))
    (hD : 12 * C ≤ D) : ‖x‖ₑ ≤ D * ENNReal.ofReal ν := by
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg D)]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  have : ν ^ 2 ≤ ν := by nlinarith
  calc C * (6 * ν ^ 2 + 6 * ν ^ 2) = 12 * C * ν ^ 2 := by ring
    _ ≤ 12 * C * ν := mul_le_mul_of_nonneg_left this (by linarith)
    _ ≤ D * ν := mul_le_mul_of_nonneg_right hD h0
theorem iN_le (p : Par fx) (u : Pth p.toRd) (a : ℕ) (ha : a ≤ 3) (F : Mu Fld) : p.iN a (p.h u F) ≤ ‖p.ph u a ha F‖ₑ := by
  rw [(p.raw_ph u a ha F).2]; exact le_add_self

end Args

open Args in
/-- **The leading rows are `O(ν)`.** `C` depends on `Ro` and `ϖ`. -/
theorem leads (fx : Fx) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ Ro ϖ : ℝ, 0 < ϖ → ∃ C r0 ν0 : ℝ≥0, 0 < r0 ∧ 0 < ν0 ∧ ∀ (p : Par fx) (u : Pth p.toRd) (w : St),
    p.Ro = Ro → p.ϖ = ϖ → p.In u δ r0 ν0 w →
    (∀ i, ‖p.co ((w.ia fx.t).lead (K0 rhF) i)‖ₑ ≤ C * ENNReal.ofReal p.ν) ∧
    (∀ i, i = 1 ∨ i = 2 ∨ i = 4 → p.iN 3 (p.h u ((w.ia fx.t).lead (K0 rhF) i)) ≤ C * ENNReal.ofReal p.ν) ∧
    (∀ i, p.iN 1 (p.h u ((w.ia fx.t).lead (K0 rhF) i)) ≤ C * ENNReal.ofReal p.ν) ∧
    (∀ i : Fin 7, i.1 < 5 → ‖p.bd u 3 (by norm_num) (w.ba.lead i)‖ₑ ≤ C * ENNReal.ofReal p.ν) ∧
    (∀ i, ‖p.bd u 1 (by norm_num) (w.ba.lead i)‖ₑ ≤ C * ENNReal.ofReal p.ν) ∧
    ‖p.bd u 1 (by norm_num) (mc V w.ch)‖ₑ ≤ C * ENNReal.ofReal p.ν := by
  obtain ⟨d1, hd1, A1⟩ := args3 fx
  obtain ⟨d2, hd2, A2⟩ := args1 fx
  obtain ⟨d3, hd3, A3⟩ := argsC fx
  obtain ⟨d4, hd4, A4⟩ := argsS fx
  refine ⟨min (min d1 d2) (min d3 d4), by positivity, fun Ro ϖ hϖ => ?_⟩
  obtain ⟨q1, r1, hr1, A1⟩ := A1 Ro ϖ hϖ
  obtain ⟨q2, r2, hr2, A2⟩ := A2 Ro ϖ hϖ
  obtain ⟨q3, r3, hr3, A3⟩ := A3 Ro ϖ hϖ
  obtain ⟨q4, r4, hr4, A4⟩ := A4 Ro ϖ hϖ
  obtain ⟨C1, c1, L1⟩ := IA.rows_lead' q1
  obtain ⟨C2, c2, L2⟩ := IA.rows_lead q2
  obtain ⟨C3, c3, L3⟩ := IA.rows_lead q3
  obtain ⟨C4, c4, L4⟩ := BA.rows_lead' q4
  obtain ⟨C5, c5, L5⟩ := BA.rows_lead q4
  set S := C1 + C2 + C3 + C4 + C5 + |q4| + 1 with hS
  have hS0 : 1 ≤ S := by have := abs_nonneg q4; linarith
  have hD : ((12 * S).toNNReal : ℝ) = 12 * S := Real.coe_toNNReal _ (by linarith)
  have hN : ((1 / (6 * S)).toNNReal : ℝ) = 1 / (6 * S) := Real.coe_toNNReal _ (by positivity)
  have hN1 : (1 / (6 * S)).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one, div_le_one (by linarith)]; linarith
  refine ⟨(12 * S).toNNReal, min (min r1 r2) (min r3 r4), (1 / (6 * S)).toNNReal, by positivity, Real.toNNReal_pos.2 (by positivity), fun p u w hRo hϖ' hin => ?_⟩
  have hν : p.ν ≤ 1 / (6 * S) := hN ▸ hin.hν
  have h0 := p.νnn
  have h1 := p.νle
  have hν2 : 6 * p.ν ^ 2 * S ≤ 1 := by
    have : p.ν * (6 * S) ≤ 1 := by rwa [le_div_iff₀ (by linarith)] at hν
    nlinarith
  have sm : ∀ {C e : ℝ}, 0 < C → C ≤ S → e ≤ 6 * p.ν ^ 2 → C * e ≤ 1 := fun hC hCS he => by
    refine le_trans ?_ hν2
    calc _ ≤ _ * (6 * p.ν ^ 2) := mul_le_mul_of_nonneg_left he hC.le
      _ ≤ S * (6 * p.ν ^ 2) := mul_le_mul_of_nonneg_right hCS (by positivity)
      _ = _ := by ring
  have s1 : 6 * p.ν ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.ν]
  have q0 := abs_nonneg q4
  have A1 := A1 p u w hRo hϖ' (In.mono hin ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_left _ _)) hN1)
  have A2 := A2 p u w hRo hϖ' (In.mono hin ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_right _ _)) hN1)
  have A3 := A3 p u w hRo hϖ' (In.mono hin ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _)) hN1)
  have A4 := A4 p u w hRo hϖ' (In.mono hin ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _)) hN1)
  obtain ⟨Z1, Z2, Z3⟩ := rows_zero p u w hin.sol (max p.N 4) (le_max_left _ _)
  obtain ⟨E1, E2, E3⟩ := eps_small p u
  have St := ia_std fx.t w
  have K4 : 4 ≤ max p.N 4 := le_max_right _ _
  refine ⟨fun i => ?_, fun i hi => ?_, fun i => ?_, fun i hi => ?_, fun i => ?_, ?_⟩
  · have h := L3 (max p.N 4) ((w.ia fx.t).map p.co) (p.co (K0 rhF)) (one_tr (one_CO p)) A3.2 (Std_map _ St) A3.1
      (sm c3 (by linarith) E2.1) (E2.2.trans s1) K4 i
    rw [Z2 i, zero_sub, norm_neg, IA_lead_map] at h
    exact to_nu c3 h0 h1 (h.trans (mul_le_mul_of_nonneg_left (add_le_add E2.1 E2.2) c3.le)) (by rw [hD]; linarith)
  · have h := L1 (max p.N 4) ((w.ia fx.t).map (p.ph u 3 le_rfl)) (p.ph u 3 le_rfl (K0 rhF)) (one_tr (one_PA p 3 le_rfl)) A1.2 (Std_map _ St) A1.1
      (sm c1 (by linarith) (E1 3 le_rfl).1) ((E1 3 le_rfl).2.trans s1) K4 i hi
    rw [Z1 3 le_rfl i, zero_sub, norm_neg, IA_lead_map] at h
    exact (iN_le p u 3 le_rfl _).trans (to_nu c1 h0 h1 (h.trans (mul_le_mul_of_nonneg_left (add_le_add (E1 3 le_rfl).1 (E1 3 le_rfl).2) c1.le))
      (by rw [hD]; linarith))
  · have o : (1:ℕ) ≤ 3 := by norm_num
    have h := L2 (max p.N 4) ((w.ia fx.t).map (p.ph u 1 o)) (p.ph u 1 o (K0 rhF)) (one_tr (one_PA p 1 o)) A2.2 (Std_map _ St) A2.1
      (sm c2 (by linarith) (E1 1 o).1) ((E1 1 o).2.trans s1) K4 i
    rw [Z1 1 o i, zero_sub, norm_neg, IA_lead_map] at h
    exact (iN_le p u 1 o _).trans (to_nu c2 h0 h1 (h.trans (mul_le_mul_of_nonneg_left (add_le_add (E1 1 o).1 (E1 1 o).2) c2.le))
      (by rw [hD]; linarith))
  · have o : (3:ℕ) ≤ 5 := by norm_num
    have h := L4 (max p.N 4) (w.ba.map (p.bd u 3 o)) (p.bd u 3 o epr) (one_tr (one_PT p 3)) (TT p u 3 o) A4.1
      (sm c4 (by linarith) (E3 3 o).1) K4 i hi
    rw [Z3 3 o i, zero_sub, norm_neg, BA_lead_map] at h
    refine to_nu c4 h0 h1 (h.trans (mul_le_mul_of_nonneg_left ((E3 3 o).1.trans ?_) c4.le)) (by rw [hD]; linarith)
    linarith [sq_nonneg p.ν]
  · have o : (1:ℕ) ≤ 5 := by norm_num
    have h := L5 (max p.N 4) (w.ba.map (p.bd u 1 o)) (p.bd u 1 o epr) (one_tr (one_PT p 1)) (TT p u 1 o) A4.2 ((E3 1 o).2.trans s1)
      (sm c5 (by linarith) (E3 1 o).1) K4 i
    rw [Z3 1 o i, zero_sub, norm_neg, BA_lead_map] at h
    exact to_nu c5 h0 h1 (h.trans (mul_le_mul_of_nonneg_left (add_le_add (E3 1 o).1 (E3 1 o).2) c5.le)) (by rw [hD]; linarith)
  · have o : (1:ℕ) ≤ 5 := by norm_num
    have hX : ‖p.bd u 1 o w.Xs‖ ≤ q4 := A4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h := bd_VS p u 1 o _ hin.sol.bch
    have em : p.bd u 1 o mu = Tr.km p.N p.ν := evN_mu _ _ _ _ p.Npos
    rw [map_sub, sub_eq_zero, mul_assoc, cF_mul, map_smul, map_mul, em] at h
    rw [h, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), hD]
    refine ENNReal.ofReal_le_ofReal ?_
    have k := km_norm (N := p.N) (one_PT p 1) h0 1 one_pos
    rw [pow_one, pow_one] at k
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    calc 1 / 2 * ‖(Tr.km p.N p.ν : p.PT 1) * p.bd u 1 o w.Xs‖ ≤ 1 / 2 * ((3 * p.ν) * |q4|) :=
          mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul k (hX.trans (le_abs_self _)) (norm_nonneg _) (by positivity))) (by norm_num)
      _ ≤ 12 * S * p.ν := by nlinarith [mul_nonneg h0 q0]

end

end ExA

end KerrPerfectFluid
