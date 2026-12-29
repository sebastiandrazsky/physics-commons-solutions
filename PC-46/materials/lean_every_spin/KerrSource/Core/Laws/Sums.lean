import KerrSource.Core.Laws.Composition

/-! # Composition with the laws: the sum over the powers, the core, derived laws -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace Laws2P

theorem Lpos (fx : Fx) : 0 < fx.Λ := by
  have ha : 0 < Analytic.Amp fx.t := by
    have := Real.sqrt_pos.2 fx.ht.1
    unfold Analytic.Amp Analytic.lam; positivity
  obtain ⟨_, _, _, hG, _⟩ := Analytic.profile_facts' fx.ht
  have hM : 0 < Analytic.M fx.t fx.ρs := mul_pos (pow_pos fx.hs.1 2) (hG _ ⟨fx.hs.1.le, fx.hs.2⟩)
  exact div_pos (mul_pos ha hM) (by norm_num)

/-! ## Polynomials -/

/-- A common bound of the degrees of the coefficients of `μ^k`, `k < N`. -/
def degB (N : ℕ) (E : Mu ℝ[X]) : ℕ := (Finset.range N).sup (fun k => (PowerSeries.coeff k E).natDegree) + 1
theorem aeval_degB {R : Type} [CommRing R] [Algebra ℝ R] {N : ℕ} {E : Mu ℝ[X]} {k : ℕ} (hk : k ∈ Finset.range N) (x : R) :
    aeval x (PowerSeries.coeff k E) = ∑ n ∈ Finset.range (degB N E), (PowerSeries.coeff k E).coeff n • x ^ n :=
  aeval_eq_sum_range' (Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (PowerSeries.coeff k E).natDegree) hk)) x
theorem scl_coeff (c : ℕ → ℝ) (p : ℝ[X]) (k : ℕ) : (scl c p).coeff k = c k * p.coeff k := by
  unfold scl
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : k ∈ p.support
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, Polynomial.notMem_support_iff.1 h, mul_zero]

/-! ## The sum over `n` -/

theorem sgl_km {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (ν r : ℝ) (k : ℕ) :
    (Tr.sgl (0, 0, k) (algebraMap ℝ E (ν ^ k * r)) : Tr N E) = r • Tr.km N ν ^ k := by
  rw [Core.km_pw]
  refine Tr.ext' fun q _ => ?_
  show (if q = (0, 0, k) ∧ live N q then algebraMap ℝ E (ν ^ k * r) else 0) = r • (if q = (0, 0, k) ∧ live N q then algebraMap ℝ E (ν ^ k) else 0)
  split_ifs
  · rw [mul_comm, map_mul, Algebra.smul_def]
  · rw [smul_zero]
theorem ser_alg {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (D S M : Tr N E) (ν L : ℝ) (hL : L ≠ 0) (n : ℕ) (e : ℕ → ℝ)
    (h : D * M ^ n = (-1 / L) ^ n • S ^ n) :
    D * Tr.ser N (fun k => algebraMap ℝ E (ν ^ k * (-L) ^ n * e k)) * M ^ n = ∑ k ∈ Finset.range N, e k • (Tr.km N ν ^ k * S ^ n) := by
  have hl : (-L) ^ n * (-1 / L) ^ n = 1 := by
    rw [← mul_pow, show -L * (-1 / L) = 1 by field_simp, one_pow]
  rw [mul_right_comm, h, Laws1.ser_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc (ν ^ k), sgl_km, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (S ^ n)]
  congr 1
  linear_combination e k * hl

theorem mh_alg {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (D T S : Tr N E) (c : ℝ) (n : ℕ) (h : D * T ^ n = 1) :
    D * (c • (T * S)) ^ n = c ^ n • S ^ n := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_pow, mul_pow, map_pow]
  linear_combination (algebraMap ℝ (Tr N E) c) ^ n * S ^ n * h

/-! ## The core -/

theorem norm_sgl_le {N : ℕ} {E : Type} [NormedCommRing E] (i : Ix) (c : E) : ‖(Tr.sgl i c : Tr N E)‖ ≤ ‖c‖ := by
  classical
  show ∑ q ∈ liveS N, ‖(if q = i ∧ live N q then c else 0)‖ ≤ ‖c‖
  calc _ ≤ ∑ q ∈ liveS N, (if q = i then ‖c‖ else 0) := Finset.sum_le_sum fun q _ => by
        by_cases h : q = i
        · rw [ite_eq_left h]; split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
        · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1, norm_zero]
    _ ≤ ‖c‖ := by
        rw [Finset.sum_ite_eq']; split_ifs
        · exact le_rfl
        · exact norm_nonneg _
/-- A polynomial at a point of norm `≤ T`. -/
theorem poly_le {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R] (h1 : ‖(1:R)‖ ≤ 1) {x m : R} {T ν : ℝ} (hν : 0 ≤ ν) (hx : ‖x‖ ≤ T)
    (hm : ∀ k : ℕ, ‖m ^ k‖ ≤ ν ^ k) (N d : ℕ) (e : ℕ → ℕ → ℝ) :
    ‖∑ k ∈ Finset.range N, m ^ k * ∑ n ∈ Finset.range d, e k n • x ^ n‖ ≤ ∑ n ∈ Finset.range d, T ^ n * ∑ k ∈ Finset.range N, ν ^ k * |e k n| := by
  have hp : ∀ n : ℕ, ‖x ^ n‖ ≤ T ^ n := fun n => by
    rcases n with _ | n
    · simpa using h1
    · exact (norm_pow_le' x n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
  calc _ ≤ ∑ k ∈ Finset.range N, ν ^ k * ∑ n ∈ Finset.range d, |e k n| * T ^ n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_mul_le _ _).trans ?_)
        refine mul_le_mul (hm k) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) (norm_nonneg _) (pow_nonneg hν _)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hp n) (abs_nonneg _)
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring

section core

variable (p : Par fx)

theorem one_LA : ‖(1 : LA (Core.Wc p))‖ = 1 := by
  refine (LA.norm_sgl (W := Core.Wc p) 0 1).trans ?_
  show (6:ℝ) ^ (min (0:ℤ) 0) * p.Z ^ |(0:ℤ) - 0| * |(1:ℝ)| = 1
  simp
theorem one_CO : ‖(1 : p.CO)‖ ≤ 1 := (norm_sgl_le (N := p.N) (0, 0, 0) (1 : LA (Core.Wc p))).trans (one_LA p).le
theorem km_CO (k : ℕ) : ‖(Tr.km p.N p.ν : p.CO) ^ k‖ ≤ p.ν ^ k := by
  rw [Core.km_pw]
  refine (norm_sgl_le _ _).trans ?_
  have h := norm_algebraMap (𝕜' := LA (Core.Wc p)) (p.ν ^ k)
  rw [one_LA, mul_one, Real.norm_of_nonneg (pow_nonneg p.νnn k)] at h
  exact h.le
theorem co_K0 (F : Fld) : p.co (K0 F) = Tr.cst p.N (Core.Gt p F) := by
  rw [← Core.evF_co]
  unfold Par.co
  rw [evN_apply, Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, K0, PowerSeries.coeff_zero_C]
  · intro _ _ hk; rw [K0, PowerSeries.coeff_C, ite_eq_right hk, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 p.Npos) h
theorem evF_ze {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (z n : B) : evF z n ze = z := by
  change ∑' q : ℕ × ℕ, cf zeR q.1 q.2 • (z ^ q.1 * n ^ q.2) = z
  rw [tsum_eq_single (1, 0)]
  · rw [zeR, cf_mkF]; simp
  · rintro ⟨a, b⟩ h
    rw [zeR, cf_mkF, ite_eq_right, zero_smul]
    rintro ⟨h1, h2⟩; exact h (by simp only at h1 h2; rw [h1, h2])
theorem evF_et {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (z n : B) : evF z n et = n := by
  change ∑' q : ℕ × ℕ, cf etR q.1 q.2 • (z ^ q.1 * n ^ q.2) = n
  rw [tsum_eq_single (0, 1)]
  · rw [etR, cf_mkF]; simp
  · rintro ⟨a, b⟩ h
    rw [etR, cf_mkF, ite_eq_right, zero_smul]
    rintro ⟨h1, h2⟩; exact h (by simp only at h1 h2; rw [h1, h2])
theorem co_yF : ‖p.co (K0 yF)‖ ≤ p.Z ^ 2 := by
  have hZ := p.Zge
  have hz : ‖(Tr.cst p.N (LA.sgl (1, 0) 1) : p.CO)‖ ≤ p.Z := by
    refine (norm_sgl_le _ _).trans (le_of_eq ((LA.norm_sgl (W := Core.Wc p) (1, 0) 1).trans ?_))
    show (6:ℝ) ^ (min (1:ℤ) 0) * p.Z ^ |(1:ℤ) - 0| * |(1:ℝ)| = p.Z
    simp
  have hn : ‖(Tr.cst p.N (LA.sgl (0, 1) 1) : p.CO)‖ ≤ p.Z := by
    refine (norm_sgl_le _ _).trans (le_of_eq ((LA.norm_sgl (W := Core.Wc p) (0, 1) 1).trans ?_))
    show (6:ℝ) ^ (min (0:ℤ) 1) * p.Z ^ |(0:ℤ) - 1| * |(1:ℝ)| = p.Z
    simp
  rw [co_K0, ← Core.evF_co, yF, map_smul, map_pow, map_sub, evF_ze, evF_et, norm_smul]
  generalize (Tr.cst p.N (LA.sgl (1, 0) 1) : p.CO) = a at *
  generalize (Tr.cst p.N (LA.sgl (0, 1) 1) : p.CO) = b at *
  have h2 : ‖(a - b) ^ 2‖ ≤ (2 * p.Z) ^ 2 := (norm_pow_le' _ two_pos).trans
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2)
  rw [show ‖(-1 / 4 : ℝ)‖ = 1 / 4 by rw [Real.norm_eq_abs]; norm_num]
  linarith
theorem co_b : ‖p.co (K0 fx.b.ch)‖ ≤ ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a := by
  have hs : Summable fun a : ℕ => |cf fx.b.ch.1 a a| * 6 ^ a := by
    have h := (fx.b.ch.2.2 6).comp_injective (i := fun a : ℕ => (a, a)) fun a b h => (Prod.mk.inj h).1
    refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) h
    show |cf fx.b.ch.1 a a| * 6 ^ a ≤ |cf fx.b.ch.1 a a| * 6 ^ (a + a)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)
  have h0 : 0 ≤ ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a := tsum_nonneg fun a => by positivity
  rw [co_K0]
  refine (norm_sgl_le _ _).trans ?_
  have h := Core.Gt_norm p fx.b.ch
  rw [← ENNReal.ofReal_le_ofReal_iff h0, ofReal_norm, h, ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) hs,
    ENNReal.tsum_prod (f := fun a b : ℕ => ENNReal.ofReal (|cf fx.b.ch.1 a b| * 6 ^ min a b * p.Z ^ ((a - b) + (b - a))))]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    rw [fx.b.ch_rad a b hb.symm]; simp
/-- `‖s‖ ≤ Λ Ro²` in the core. -/
theorem co_s (w : St) (h : ‖p.co (w.dch fx)‖ₑ ≤ 1) : ‖p.co w.s‖ ≤ fx.Λ * p.Ro ^ 2 := by
  have h1 : ‖p.co (w.dch fx)‖ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h
  have h2 : ‖p.co w.ch‖ ≤ 1 + ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a := by
    have e : w.ch = w.dch fx + K0 fx.b.ch := by unfold St.dch; ring
    rw [e, map_add]
    exact (norm_add_le _ _).trans (add_le_add h1 (co_b p))
  have h3 := fx.θlaw
  have hL := Lpos fx
  have e : Analytic.Amp fx.t * Analytic.M fx.t fx.ρs / 8 = fx.Λ / 2 := by unfold Fx.Λ Fx.A; ring
  rw [e] at h3
  unfold St.s
  rw [map_mul]
  calc _ ≤ p.Z ^ 2 * (1 + ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a) :=
        (norm_mul_le _ _).trans (mul_le_mul (co_yF p) h2 (norm_nonneg _) (sq_nonneg _))
    _ = p.Ro ^ 2 * (fx.θ ^ 2 * (1 + ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a)) := by unfold Rd.Z; ring
    _ ≤ p.Ro ^ 2 * (fx.Λ / 2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ ≤ _ := by nlinarith [mul_nonneg hL.le (sq_nonneg p.Ro)]

end core

/-- In the core `|s| ≤ Λ Ro²/2`. -/
theorem law_core (fx : Fx) : ∃ C : ℝ≥0, ∀ (p : Par fx) (w : St), ‖p.co (w.dch fx)‖ₑ ≤ 1 → ∀ E, ‖p.co (cpl E w.s)‖ₑ ≤ C * p.lN 0 E := by
  refine ⟨1, fun p w hw E => ?_⟩
  have h : p.co (cpl E w.s) = ∑ k ∈ Finset.range p.N, Tr.km p.N p.ν ^ k *
      ∑ n ∈ Finset.range (degB p.N E), (PowerSeries.coeff k E).coeff n • p.co w.s ^ n :=
    (evN_cpl _ _ _ _ _ _).trans (Finset.sum_congr rfl fun _ hk => by rw [aeval_degB hk]; rfl)
  have hL := Lpos fx
  have hT : 0 ≤ fx.Λ * p.Ro ^ 2 := by positivity
  have hS : ∀ n, 0 ≤ ∑ k ∈ Finset.range p.N, p.ν ^ k * |(PowerSeries.coeff k E).coeff n| := fun n =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg p.νnn _) (abs_nonneg _)
  have h1 := poly_le (one_CO p) p.νnn (co_s p w hw) (km_CO p) p.N (degB p.N E) fun k n => (PowerSeries.coeff k E).coeff n
  rw [← h] at h1
  rw [ENNReal.coe_one, one_mul, ← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (pow_nonneg hT _) (hS n)]
  refine le_trans (Finset.sum_le_sum fun n _ => ENNReal.ofReal_le_ofReal ?_) (ENNReal.sum_le_tsum (Finset.range (degB p.N E)))
  refine mul_le_mul_of_nonneg_right ?_ (hS n)
  have h2 : (1:ℝ) ≤ (1 + n * p.ϖ) ^ 2 := one_le_pow₀ (by have := mul_nonneg n.cast_nonneg p.ϖpos.le; linarith)
  rw [show pw 0 n = 1 from pow_zero _, mul_one]
  exact le_mul_of_one_le_right (pow_nonneg hT _) h2

/-! ## Derived laws -/

section ops

variable (p : Par fx)

/-- `Σ_k ν^k |E_{k,n}|`. -/
def SS (E : Mu ℝ[X]) (n : ℕ) : ℝ := ∑ k ∈ Finset.range p.N, p.ν ^ k * |(PowerSeries.coeff k E).coeff n|
theorem SS_nn (E : Mu ℝ[X]) (n : ℕ) : 0 ≤ SS p E n := Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg p.νnn _) (abs_nonneg _)
theorem SS_scl (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (E : Mu ℝ[X]) (n : ℕ) : SS p (mc (scl c) E) n = c n * SS p E n := by
  unfold SS; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_mc, scl_coeff, abs_mul, abs_of_nonneg (hc n)]; ring
theorem SS_X (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (E : Mu ℝ[X]) (n : ℕ) : SS p (mc (fun q => X * scl c q) E) (n + 1) = c n * SS p E n := by
  unfold SS; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_mc, Polynomial.coeff_X_mul, scl_coeff, abs_mul, abs_of_nonneg (hc n)]; ring
theorem SS_X0 (c : ℕ → ℝ) (E : Mu ℝ[X]) : SS p (mc (fun q => X * scl c q) E) 0 = 0 := by
  unfold SS
  exact Finset.sum_eq_zero fun k _ => by rw [coeff_mc, Polynomial.coeff_X_mul_zero, abs_zero, mul_zero]
/-- The weight of `lN`. -/
def ww (a n : ℕ) : ℝ := (fx.Λ * p.Ro ^ 2) ^ n * pw a n * (1 + n * p.ϖ) ^ 2
theorem ww_nn (a n : ℕ) : 0 ≤ ww p a n := by
  have h1 := Lpos fx
  have h2 := (Par.pw_pos a n).le
  unfold ww; positivity
theorem lN_eq (a : ℕ) (E : Mu ℝ[X]) : p.lN a E = ∑' n : ℕ, ENNReal.ofReal (ww p a n * SS p E n) := rfl
theorem lN_le {a b : ℕ} {E E' : Mu ℝ[X]} {c : ℝ} (hc : 0 ≤ c) (h : ∀ n, ww p a n * SS p E' n ≤ c * (ww p b n * SS p E n)) :
    p.lN a E' ≤ ENNReal.ofReal c * p.lN b E := by
  rw [lN_eq, lN_eq, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n => by rw [← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (h n)
theorem lN_shift {a b : ℕ} {E E' : Mu ℝ[X]} {c : ℝ} (hc : 0 ≤ c) (h0 : SS p E' 0 = 0)
    (h : ∀ n, ww p a (n + 1) * SS p E' (n + 1) ≤ c * (ww p b n * SS p E n)) : p.lN a E' ≤ ENNReal.ofReal c * p.lN b E := by
  rw [lN_eq, lN_eq, tsum_eq_zero_add' ENNReal.summable, h0, mul_zero, ENNReal.ofReal_zero, zero_add, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n => by rw [← ENNReal.ofReal_mul hc]; exact ENNReal.ofReal_le_ofReal (h n)
theorem pw2 (n : ℕ) : pw 2 n = n + 1 := by
  unfold pw
  rw [Real.sq_sqrt (by positivity)]
  push_cast
  rw [abs_of_nonneg n.cast_nonneg]; ring
theorem ww_two (n : ℕ) : ww p 2 n = (n + 1) * ww p 0 n := by
  unfold ww; rw [pw2, show pw 0 n = 1 from pow_zero _]; ring
theorem ww_succ (n : ℕ) : ww p 2 (n + 1) ≤ 8 * fx.Λ * p.Ro ^ 2 * ((n + 1) * ww p 0 n) := by
  have hL := Lpos fx
  have hn : (0:ℝ) ≤ n := n.cast_nonneg
  have h1 : (1 + ((n:ℝ) + 1) * p.ϖ) ^ 2 ≤ 4 * (1 + n * p.ϖ) ^ 2 := by
    have h3 : 1 + ((n:ℝ) + 1) * p.ϖ ≤ 2 * (1 + n * p.ϖ) := by nlinarith [mul_nonneg hn p.ϖpos.le, p.ϖle]
    have h4 : 0 ≤ 1 + ((n:ℝ) + 1) * p.ϖ := by have := p.ϖpos; positivity
    calc _ ≤ (2 * (1 + n * p.ϖ)) ^ 2 := pow_le_pow_left₀ h4 h3 2
      _ = _ := by ring
  have h2 : (n:ℝ) + 1 + 1 ≤ 2 * (n + 1) := by linarith
  have hT : 0 ≤ (fx.Λ * p.Ro ^ 2) ^ (n + 1) := by positivity
  rw [ww_two]
  unfold ww
  rw [show pw 0 (n:ℤ) = 1 from pow_zero _, show pw 0 ((n + 1 : ℕ):ℤ) = 1 from pow_zero _]
  push_cast
  calc _ = (fx.Λ * p.Ro ^ 2) ^ (n + 1) * (((n:ℝ) + 1 + 1) * (1 + ((n:ℝ) + 1) * p.ϖ) ^ 2) := by ring
    _ ≤ (fx.Λ * p.Ro ^ 2) ^ (n + 1) * ((2 * (n + 1)) * (4 * (1 + n * p.ϖ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (sq_nonneg _) (by positivity)) hT
    _ = _ := by ring

end ops

/-- The laws derived from `E` and `be`. The factor `Λ Ro²` belongs to one more power of `x`. -/
theorem law_ops (fx : Fx) : ∃ C : ℝ≥0, ∀ (p : Par fx) (E : Mu ℝ[X]),
    p.lN 0 (mc (scl fun n => n + 1) E) ≤ C * p.lN 2 E ∧ p.lN 2 (mc (scl fun n => 1 / (n + 2)) E) ≤ C * p.lN 2 E ∧
    p.lN 2 (mc (fun q => X * scl (fun n => 1 / (n + 1)) q) E) ≤ C * ENNReal.ofReal (p.Ro ^ 2) * p.lN 0 E ∧
    p.lN 2 (mc (fun q => X * scl (fun n => 1 / ((n + 1) * (n + 2))) q) E) ≤ C * ENNReal.ofReal (p.Ro ^ 2) * p.lN 0 E ∧
    p.lN 0 E ≤ p.lN 2 E := by
  have hL := Lpos fx
  refine ⟨(1 + 8 * fx.Λ).toNNReal, fun p E => ?_⟩
  have hc : ((1 + 8 * fx.Λ).toNNReal : ℝ≥0∞) = ENNReal.ofReal (1 + 8 * fx.Λ) := rfl
  have hR := sq_nonneg p.Ro
  have hw := ww_nn p
  have hS := SS_nn p E
  have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 + 8 * fx.Λ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hX : ENNReal.ofReal (8 * fx.Λ * p.Ro ^ 2) ≤ ENNReal.ofReal (1 + 8 * fx.Λ) * ENNReal.ofReal (p.Ro ^ 2) := by
    rw [← ENNReal.ofReal_mul (by linarith)]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have h0 : 0 ≤ 8 * fx.Λ * p.Ro ^ 2 := by positivity
  rw [hc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (lN_le p zero_le_one fun n => le_of_eq ?_).trans (mul_le_mul' h1 le_rfl)
    rw [SS_scl p _ (fun n => by positivity), ww_two]; ring
  · refine (lN_le p zero_le_one fun n => ?_).trans (mul_le_mul' h1 le_rfl)
    rw [SS_scl p _ (fun n => by positivity), one_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hS n) ?_) (hw 2 n)
    rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := n.cast_nonneg; linarith
  · refine (lN_shift p h0 (SS_X0 p _ _) fun n => ?_).trans (mul_le_mul' hX le_rfl)
    rw [SS_X p _ (fun n => by positivity)]
    have hn : (0:ℝ) < n + 1 := by positivity
    calc _ ≤ 8 * fx.Λ * p.Ro ^ 2 * ((n + 1) * ww p 0 n) * (1 / (n + 1) * SS p E n) :=
          mul_le_mul_of_nonneg_right (ww_succ p n) (mul_nonneg (by positivity) (hS n))
      _ = _ := by field_simp
  · refine (lN_shift p h0 (SS_X0 p _ _) fun n => ?_).trans (mul_le_mul' hX le_rfl)
    rw [SS_X p _ (fun n => by positivity)]
    have hn : (0:ℝ) < n + 1 := by positivity
    have h2 : 1 / (((n:ℝ) + 1) * (n + 2)) ≤ 1 / (n + 1) := one_div_le_one_div_of_le hn (by nlinarith)
    calc _ ≤ 8 * fx.Λ * p.Ro ^ 2 * ((n + 1) * ww p 0 n) * (1 / (n + 1) * SS p E n) :=
          mul_le_mul (ww_succ p n) (mul_le_mul_of_nonneg_right h2 (hS n)) (mul_nonneg (by positivity) (hS n))
            (mul_nonneg h0 (mul_nonneg hn.le (hw 0 n)))
      _ = _ := by field_simp
  · refine (lN_le p zero_le_one fun n => ?_).trans (by rw [ENNReal.ofReal_one, one_mul])
    rw [one_mul, ww_two]
    refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hw 0 n) ?_) (hS n)
    have : (0:ℝ) ≤ n := n.cast_nonneg; linarith

end Laws2P

end

end ExA

end KerrPerfectFluid
