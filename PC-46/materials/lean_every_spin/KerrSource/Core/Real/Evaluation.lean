import KerrSource.Core.Equation.CoreNorm
import KerrSource.Core.Estimate.LeadingRows
import KerrSource.Analysis.Harmonics

/-! # From formal series to functions of a real `μ` -/

open Polynomial Set Filter Topology
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

/-- Weighted `ℓ¹` norm of a formal series of fields: `|ρ| ≤ q`, `|ζ|, |η| ≤ Z`, `|μ| ≤ ν`. -/
def Nq (q Z ν : ℝ) (F : Mu Fld) : ℝ≥0∞ := ∑' x : ℕ × ℕ × ℕ, ENNReal.ofReal (ν ^ x.1 *
  |cf (PowerSeries.coeff x.1 F).1 x.2.1 x.2.2| * q ^ min x.2.1 x.2.2 * Z ^ ((x.2.1 - x.2.2) + (x.2.2 - x.2.1)))
/-- The value at `μ`, `ζ = z`, `η = n`. -/
def ce (μ : ℝ) (z n : ℂ) (F : Mu Fld) : ℂ := ∑' x : ℕ × ℕ × ℕ, ((μ ^ x.1 * cf (PowerSeries.coeff x.1 F).1 x.2.1 x.2.2 : ℝ) : ℂ) *
  (z ^ x.2.1 * n ^ x.2.2)

/-- Radii that are allowed. -/
structure Ra (q Z ν : ℝ) : Prop where
  q1 : 1 ≤ q
  qZ : q ≤ Z ^ 2
  Z0 : 0 < Z
  ν0 : 0 < ν
  ν1 : ν ≤ 1

namespace RealEv

/-! ### Coefficients, weights, monomials -/

abbrev I3 := ℕ × ℕ × ℕ
def cc (F : Mu Fld) (x : I3) : ℝ := cf (PowerSeries.coeff x.1 F).1 x.2.1 x.2.2
def wt (q Z ν : ℝ) (x : I3) : ℝ := ν ^ x.1 * (q ^ min x.2.1 x.2.2 * Z ^ ((x.2.1 - x.2.2) + (x.2.2 - x.2.1)))
def mo (μ : ℝ) (z n : ℂ) (x : I3) : ℂ := (μ : ℂ) ^ x.1 * (z ^ x.2.1 * n ^ x.2.2)

theorem Nq_eq (q Z ν : ℝ) (F : Mu Fld) : Nq q Z ν F = ∑' x, ENNReal.ofReal (|cc F x| * wt q Z ν x) :=
  tsum_congr fun x => by congr 1; simp only [cc, wt]; ring
theorem ce_eq (μ : ℝ) (z n : ℂ) (F : Mu Fld) : ce μ z n F = ∑' x, (cc F x : ℂ) * mo μ z n x :=
  tsum_congr fun x => by simp only [cc, mo]; push_cast; ring

theorem cc_add (F G : Mu Fld) (x : I3) : cc (F + G) x = cc F x + cc G x := by
  simp only [cc, map_add]; exact cf_add _ _ _ _

theorem cf_sum {ι : Type*} (s : Finset ι) (f : ι → FR) (a b : ℕ) : cf (∑ i ∈ s, f i) a b = ∑ i ∈ s, cf (f i) a b := by
  simp [cf, map_sum]

theorem cf_mul (F G : FR) (a b : ℕ) : cf (F * G) a b =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal b, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal a, cf F r.1 p.1 * cf G r.2 p.2 := by
  simp only [cf, PowerSeries.coeff_mul, map_sum]
theorem cc_mul (F G : Mu Fld) (x : I3) : cc (F * G) x = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal x, cc F p.1 * cc G p.2 := by
  obtain ⟨k, a, b⟩ := x
  have e : cc (F * G) (k, a, b) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal a,
      ∑ s ∈ Finset.HasAntidiagonal.antidiagonal b, cc F (p.1, r.1, s.1) * cc G (p.2, r.2, s.2) := by
    show cf (PowerSeries.coeff k (F * G)).1 a b = _
    rw [PowerSeries.coeff_mul, AddSubmonoidClass.coe_finsetSum, cf_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Subalgebra.coe_mul, cf_mul, Finset.sum_comm]; rfl
  rw [e, ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij' (fun y _ => ((y.1.1.1, y.1.2.1, y.2.1), (y.1.1.2, y.1.2.2, y.2.2)))
    (fun y _ => (((y.1.1, y.2.1), (y.1.2.1, y.2.2.1)), (y.1.2.2, y.2.2.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, ⟨c1, c2⟩⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    simp [h.1.1, h.1.2, h.2]
  · rintro ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal, Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
theorem cf_const (r : ℝ) (a b : ℕ) : cf (algebraMap ℝ FR r) a b = if a = 0 ∧ b = 0 then r else 0 := by
  rw [cf, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs with h1 h2 h2
  · rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, ite_eq_left h2.1]; rfl
  · rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, ite_eq_right fun h => h2 ⟨h, h1⟩]
  · exact absurd h2.2 h1
  · simp
theorem cc_K0 (f : Fld) (x : I3) : cc (K0 f) x = if x.1 = 0 then cf f.1 x.2.1 x.2.2 else 0 := by
  rw [cc, K0, PowerSeries.coeff_C]; split_ifs <;> simp [cf]
theorem cc_const (r : ℝ) (x : I3) : cc (algebraMap ℝ (Mu Fld) r) x = if x = (0, 0, 0) then r else 0 := by
  rw [show algebraMap ℝ (Mu Fld) r = K0 (algebraMap ℝ Fld r) from PowerSeries.algebraMap_apply .., cc_K0,
    show (algebraMap ℝ Fld r).1 = algebraMap ℝ FR r from rfl, cf_const]
  obtain ⟨k, a, b⟩ := x
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all
theorem cc_mu (x : I3) : cc mu x = if x = (1, 0, 0) then 1 else 0 := by
  obtain ⟨k, a, b⟩ := x
  rw [cc, mu, PowerSeries.coeff_X]
  simp only [Prod.mk.injEq]
  by_cases h : k = 1
  · rw [ite_eq_left h, show ((1 : Fld)).1 = algebraMap ℝ FR 1 by simp, cf_const]; simp [h]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]; simp [cf]

theorem wt_nn {q Z ν : ℝ} (hq : 0 ≤ q) (hZ : 0 ≤ Z) (hν : 0 ≤ ν) (x : I3) : 0 ≤ wt q Z ν x := by unfold wt; positivity
theorem wt_mul {q Z ν : ℝ} (hq : 1 ≤ q) (hqZ : q ≤ Z ^ 2) (hZ : 0 < Z) (hν : 0 ≤ ν) (x y : I3) :
    wt q Z ν (x + y) ≤ wt q Z ν x * wt q Z ν y := by
  obtain ⟨k, a, b⟩ := x
  obtain ⟨l, c, d⟩ := y
  obtain ⟨m, h1, h2⟩ : ∃ m, min (a + c) (b + d) = min a b + min c d + m ∧
      (a - b + (b - a)) + (c - d + (d - c)) = (a + c - (b + d) + (b + d - (a + c))) + 2 * m :=
    ⟨min (a + c) (b + d) - (min a b + min c d), by omega, by omega⟩
  simp only [wt, Prod.mk_add_mk, h1]
  have h3 : q ^ m ≤ Z ^ (2 * m) := by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hqZ m
  calc ν ^ (k + l) * (q ^ (min a b + min c d + m) * Z ^ (a + c - (b + d) + (b + d - (a + c))))
      = ν ^ (k + l) * (q ^ (min a b + min c d) * Z ^ (a + c - (b + d) + (b + d - (a + c)))) * q ^ m := by ring
    _ ≤ ν ^ (k + l) * (q ^ (min a b + min c d) * Z ^ (a + c - (b + d) + (b + d - (a + c)))) * Z ^ (2 * m) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ν ^ (k + l) * (q ^ (min a b + min c d) * Z ^ ((a - b + (b - a)) + (c - d + (d - c)))) := by rw [h2]; ring
    _ = _ := by ring
theorem mo_mul (μ : ℝ) (z n : ℂ) (x y : I3) : mo μ z n (x + y) = mo μ z n x * mo μ z n y := by
  simp only [mo, Prod.fst_add, Prod.snd_add]; ring
theorem mo_le {q Z ν μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z n : ℂ} (hz : ‖z‖ ≤ Z) (hn : ‖n‖ ≤ Z) (hzn : ‖z * n‖ ≤ q) (x : I3) :
    ‖mo μ z n x‖ ≤ wt q Z ν x := by
  obtain ⟨k, a, b⟩ := x
  have hZ : 0 ≤ Z := (norm_nonneg z).trans hz
  have hν : 0 ≤ ν := h0.trans hμ
  have hq : 0 ≤ q := (norm_nonneg _).trans hzn
  have e : z ^ a * n ^ b = (z * n) ^ min a b * (z ^ (a - b) * n ^ (b - a)) := by
    rcases le_total a b with h | h
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
      simp; ring
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
      simp; ring
  simp only [mo, wt, e]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0, pow_add]
  gcongr

/-- Reindexing. -/
theorem tsum_anti (f g : I3 → ℝ≥0∞) : ∑' x, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal x, f p.1 * g p.2 = (∑' x, f x) * ∑' x, g x := by
  have e1 : ∀ x : I3, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal x, f p.1 * g p.2 =
      ∑' p : Finset.HasAntidiagonal.antidiagonal x, f p.1.1 * g p.1.2 := fun x => by
    rw [Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal x) fun p => f p.1 * g p.2]
  rw [tsum_congr e1, ← ENNReal.tsum_sigma (f := fun (x : I3) (p : Finset.HasAntidiagonal.antidiagonal x) => f p.1.1 * g p.1.2),
    ← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  exact Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq fun p : I3 × I3 => f p.1 * g p.2

end RealEv

open RealEv

/-- The norm is submultiplicative. -/
theorem Nq_alg {q Z ν : ℝ} (h : Ra q Z ν) : (∀ F G, Nq q Z ν (F * G) ≤ Nq q Z ν F * Nq q Z ν G) ∧
    (∀ F G, Nq q Z ν (F + G) ≤ Nq q Z ν F + Nq q Z ν G) ∧ (∀ c : ℝ, Nq q Z ν (algebraMap ℝ (Mu Fld) c) = ENNReal.ofReal |c|) ∧
    Nq q Z ν mu = ENNReal.ofReal ν := by
  have hw : ∀ x, 0 ≤ wt q Z ν x := wt_nn (by linarith [h.q1]) h.Z0.le h.ν0.le
  refine ⟨fun F G => ?_, fun F G => ?_, fun c => ?_, ?_⟩
  · rw [Nq_eq, Nq_eq, Nq_eq, ← tsum_anti]
    refine ENNReal.tsum_le_tsum fun x => ?_
    simp_rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (hw _))]
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (mul_nonneg (abs_nonneg _) (hw _)) (mul_nonneg (abs_nonneg _) (hw _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [cc_mul]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hw x)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [abs_mul, ← hp]
    refine (mul_le_mul_of_nonneg_left (wt_mul h.q1 h.qZ h.Z0 h.ν0.le _ _) (by positivity)).trans_eq (by ring)
  · rw [Nq_eq, Nq_eq, Nq_eq, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (hw _)) (mul_nonneg (abs_nonneg _) (hw _)), cc_add, ← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw x))
  · rw [Nq_eq, tsum_eq_single (0, 0, 0)]
    · simp [cc_const, wt]
    · intro x hx; simp [cc_const, hx]
  · rw [Nq_eq, tsum_eq_single (1, 0, 0)]
    · simp [cc_mu, wt]
    · intro x hx; simp [cc_mu, hx]
def SA {q Z ν : ℝ} (h : Ra q Z ν) : Subalgebra ℝ (Mu Fld) where
  carrier := {F | Nq q Z ν F < ⊤}
  mul_mem' ha hb := ((Nq_alg h).1 _ _).trans_lt (ENNReal.mul_lt_top ha hb)
  add_mem' ha hb := ((Nq_alg h).2.1 _ _).trans_lt (ENNReal.add_lt_top.2 ⟨ha, hb⟩)
  algebraMap_mem' c := by
    show Nq q Z ν _ < ⊤
    rw [(Nq_alg h).2.2.1]; exact ENNReal.ofReal_lt_top

namespace RealEv

theorem ce_sm {q Z ν μ : ℝ} (hq : 0 ≤ q) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z n : ℂ} (hz : ‖z‖ ≤ Z) (hn : ‖n‖ ≤ Z) (hzn : ‖z * n‖ ≤ q)
    {F : Mu Fld} (hF : Nq q Z ν F < ⊤) : Summable fun x => ‖(cc F x : ℂ) * mo μ z n x‖ := by
  have hw := wt_nn hq ((norm_nonneg z).trans hz) (h0.trans hμ)
  rw [Nq_eq] at hF
  have h1 := ENNReal.summable_toReal hF.ne
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) h1
  rw [ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (hw x)), norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (mo_le h0 hμ hz hn hzn x) (abs_nonneg _)
theorem ce_le {q Z ν μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z n : ℂ} (hz : ‖z‖ ≤ Z) (hn : ‖n‖ ≤ Z) (hzn : ‖z * n‖ ≤ q)
    (F : Mu Fld) : ‖ce μ z n F‖ₑ ≤ Nq q Z ν F := by
  rw [Nq_eq, ce_eq]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun x => ?_)
  rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mo_le h0 hμ hz hn hzn x) (abs_nonneg _))
theorem ce_add {q Z ν μ : ℝ} (hq : 0 ≤ q) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z n : ℂ} (hz : ‖z‖ ≤ Z) (hn : ‖n‖ ≤ Z) (hzn : ‖z * n‖ ≤ q)
    {F G : Mu Fld} (hF : Nq q Z ν F < ⊤) (hG : Nq q Z ν G < ⊤) : ce μ z n (F + G) = ce μ z n F + ce μ z n G := by
  have h1 := (ce_sm hq h0 hμ hz hn hzn hF).of_norm
  have h2 := (ce_sm hq h0 hμ hz hn hzn hG).of_norm
  rw [ce_eq, ce_eq, ce_eq, ← h1.tsum_add h2]
  exact tsum_congr fun x => by rw [cc_add]; push_cast; ring
theorem ce_mul {q Z ν μ : ℝ} (hq : 0 ≤ q) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z n : ℂ} (hz : ‖z‖ ≤ Z) (hn : ‖n‖ ≤ Z) (hzn : ‖z * n‖ ≤ q)
    {F G : Mu Fld} (hF : Nq q Z ν F < ⊤) (hG : Nq q Z ν G < ⊤) : ce μ z n (F * G) = ce μ z n F * ce μ z n G := by
  have h1 := ce_sm hq h0 hμ hz hn hzn hF
  have h2 := ce_sm hq h0 hμ hz hn hzn hG
  have h3 := summable_mul_of_summable_norm h1 h2
  rw [ce_eq, ce_eq, ce_eq, h1.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2.of_norm h3]
  refine tsum_congr fun x => ?_
  rw [cc_mul, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, mo_mul]; push_cast; ring

end RealEv

/-- Evaluation is a homomorphism; high orders are small. -/
theorem ce_hom {q Z ν : ℝ} (h : Ra q Z ν) {μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z n : ℂ} (hz : ‖z‖ ≤ Z) (hn : ‖n‖ ≤ Z) (hzn : ‖z * n‖ ≤ q) :
    (∃ Φ : SA h →ₐ[ℝ] ℂ, ∀ F, Φ F = ce μ z n F.1) ∧ ∀ F, Nq q Z ν F < ⊤ → ‖ce μ z n F‖ₑ ≤ Nq q Z ν F ∧
      ∀ K, (∀ k < K, ∑' x : ℕ × ℕ, (cf (PowerSeries.coeff k F).1 x.1 x.2 : ℂ) * (z ^ x.1 * n ^ x.2) = 0) →
        ‖ce μ z n F‖ₑ ≤ ENNReal.ofReal ((μ / ν) ^ K) * Nq q Z ν F := by
  have hq : 0 ≤ q := by linarith [h.q1]
  have hs := fun {F : Mu Fld} (hF : Nq q Z ν F < ⊤) => ce_sm hq h0 hμ hz hn hzn hF
  have hc : ∀ c : ℝ, ce μ z n (algebraMap ℝ (Mu Fld) c) = c := fun c => by
    rw [ce_eq, tsum_eq_single (0, 0, 0)]
    · simp [cc_const, mo]
    · intro x hx; simp [cc_const, hx]
  refine ⟨⟨{ toFun := fun F => ce μ z n F.1, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ },
    fun F => rfl⟩, fun F hF => ⟨ce_le h0 hμ hz hn hzn F, fun K hK => ?_⟩⟩
  · have := hc 1; rwa [map_one, Complex.ofReal_one] at this
  · intro F G; exact ce_mul hq h0 hμ hz hn hzn F.2 G.2
  · have := hc 0; rwa [map_zero, Complex.ofReal_zero] at this
  · intro F G; exact ce_add hq h0 hμ hz hn hzn F.2 G.2
  · intro c; exact hc c
  · have hw := wt_nn hq h.Z0.le h.ν0.le
    rw [ce_eq, (hs hF).of_norm.tsum_prod, Nq_eq, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun k => ?_)
    rcases lt_or_ge k K with hk | hk
    · have e : ∑' x : ℕ × ℕ, (cc F (k, x) : ℂ) * mo μ z n (k, x) = 0 := by
        rw [← mul_zero ((μ : ℂ) ^ k), ← hK k hk, ← tsum_mul_left]
        exact tsum_congr fun x => by simp only [cc, mo]; ring
      rw [e, enorm_zero]; exact zero_le
    · rw [← ENNReal.tsum_mul_left]
      refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun x => ?_)
      have hr : 0 ≤ μ / ν := div_nonneg h0 h.ν0.le
      have hr1 : μ / ν ≤ 1 := (div_le_one h.ν0).2 hμ
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (pow_nonneg hr K), norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := mo_le (q := q) (Z := Z) (ν := μ) h0 le_rfl hz hn hzn (k, x)
      have h2 : wt q Z μ (k, x) ≤ (μ / ν) ^ K * wt q Z ν (k, x) := by
        have h3 : μ ^ k ≤ (μ / ν) ^ K * ν ^ k := by
          calc μ ^ k = (μ / ν) ^ k * ν ^ k := by rw [← mul_pow, div_mul_cancel₀ _ h.ν0.ne']
            _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr1 hk) (pow_nonneg h.ν0.le _)
        simp only [wt]
        exact (mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg hq _) (pow_nonneg h.Z0.le _))).trans_eq (mul_assoc _ _ _)
      calc |cc F (k, x)| * ‖mo μ z n (k, x)‖ ≤ |cc F (k, x)| * ((μ / ν) ^ K * wt q Z ν (k, x)) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
        _ = _ := by ring

namespace RealEv

/-! ### Operators lose a little bit of the radii -/

def W2 (q Z : ℝ) (a b : ℕ) : ℝ := q ^ min a b * Z ^ ((a - b) + (b - a))
def Nf (q Z : ℝ) (f : FR) : ℝ≥0∞ := ∑' x : ℕ × ℕ, ENNReal.ofReal (|cf f x.1 x.2| * W2 q Z x.1 x.2)
theorem W2_nn {q Z : ℝ} (hq : 0 ≤ q) (hZ : 0 ≤ Z) (a b : ℕ) : 0 ≤ W2 q Z a b := by unfold W2; positivity
theorem W2_symm (q Z : ℝ) (a b : ℕ) : W2 q Z a b = W2 q Z b a := by unfold W2; rw [min_comm, add_comm (a - b)]
theorem Nq_Nf {q Z ν : ℝ} (hν : 0 ≤ ν) (F : Mu Fld) : Nq q Z ν F = ∑' k : ℕ, ENNReal.ofReal (ν ^ k) * Nf q Z (PowerSeries.coeff k F).1 := by
  rw [Nq_eq, ENNReal.tsum_prod']
  refine tsum_congr fun k => ?_
  rw [Nf, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hν k)]
  congr 1; simp only [cc, wt, W2]; ring

/-- `D` is bounded. -/
def Op (q Z q' Z' : ℝ) (D : Fld →ₗ[ℝ] Fld) : Prop := ∃ C : ℝ≥0, ∀ f : Fld, Nf q' Z' (D f).1 ≤ C * Nf q Z f.1

theorem Op.nq {q Z q' Z' : ℝ} {D : Fld →ₗ[ℝ] Fld} : Op q Z q' Z' D → ∃ C : ℝ≥0, ∀ ν : ℝ, 0 ≤ ν → ∀ F, Nq q' Z' ν (mc D F) ≤ C * Nq q Z ν F := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun ν hν F => ?_⟩
  rw [Nq_Nf hν, Nq_Nf hν, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [coeff_mc]
  exact (mul_le_mul' le_rfl (hC _)).trans_eq (mul_left_comm _ _ _)
theorem Nf_add {q Z : ℝ} (hq : 0 ≤ q) (hZ : 0 ≤ Z) (f g : FR) : Nf q Z (f + g) ≤ Nf q Z f + Nf q Z g := by
  rw [Nf, Nf, Nf, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have := W2_nn hq hZ x.1 x.2
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), cf_add, ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (abs_add_le _ _) this)
theorem Nf_smul {q Z : ℝ} (c : ℝ) (f : FR) : Nf q Z (c • f) = ENNReal.ofReal |c| * Nf q Z f := by
  rw [Nf, Nf, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), cf_smul, abs_mul, mul_assoc]
theorem Op.add {q Z q' Z' : ℝ} (hq : 0 ≤ q') (hZ : 0 ≤ Z') {D E : Fld →ₗ[ℝ] Fld} : Op q Z q' Z' D → Op q Z q' Z' E → Op q Z q' Z' (D + E) := by
  rintro ⟨C, hC⟩ ⟨C', hC'⟩
  refine ⟨C + C', fun f => (Nf_add hq hZ (D f).1 (E f).1).trans ((add_le_add (hC f) (hC' f)).trans_eq ?_)⟩
  push_cast; ring
theorem Op.smul {q Z q' Z' : ℝ} (c : ℝ) {D : Fld →ₗ[ℝ] Fld} : Op q Z q' Z' D → Op q Z q' Z' (c • D) := by
  rintro ⟨C, hC⟩
  refine ⟨Real.toNNReal |c| * C, fun f => (Nf_smul c (D f).1).trans_le ((mul_le_mul' le_rfl (hC f)).trans_eq ?_)⟩
  push_cast; rw [mul_assoc]; rfl
theorem Op.comp {q Z q' Z' q'' Z'' : ℝ} {D E : Fld →ₗ[ℝ] Fld} : Op q' Z' q'' Z'' D → Op q Z q' Z' E → Op q Z q'' Z'' (D ∘ₗ E) := by
  rintro ⟨C, hC⟩ ⟨C', hC'⟩
  refine ⟨C * C', fun f => (hC (E f)).trans ((mul_le_mul' le_rfl (hC' f)).trans_eq ?_)⟩
  push_cast; rw [mul_assoc]

section basic

variable {q Z q' Z' : ℝ} (h1 : 1 ≤ q') (h2 : q' < q) (h3 : 0 < Z') (h4 : Z' < Z)
include h1 h2 h3 h4

/-- `sup_n (n+1) θ^n < ∞`. -/
theorem W2_gain : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b n : ℕ, n ≤ max a b + 1 → n * W2 q' Z' a b ≤ K * W2 q Z a b := by
  have hq : 0 < q := by linarith
  have hZ : 0 < Z := by linarith
  have a1 : q' / q < 1 := (div_lt_one hq).2 h2
  have a2 : Z' / Z < 1 := (div_lt_one hZ).2 h4
  have b1 : 0 < q' / q := div_pos (by linarith) hq
  have b2 : 0 < Z' / Z := div_pos h3 hZ
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = max (q' / q) (Z' / Z) := ⟨_, rfl⟩
  have t1 : θ < 1 := by rw [hθ]; exact max_lt a1 a2
  have t0 : 0 < θ := by rw [hθ]; exact b1.trans_le (le_max_left _ _)
  refine ⟨1 / (1 - θ), by have : 0 < 1 - θ := by linarith
                          positivity, fun a b n hn => ?_⟩
  have e1 : q' ≤ θ * q := by rw [← div_le_iff₀ hq, hθ]; exact le_max_left _ _
  have e2 : Z' ≤ θ * Z := by rw [← div_le_iff₀ hZ, hθ]; exact le_max_right _ _
  have e3 : W2 q' Z' a b ≤ θ ^ max a b * W2 q Z a b := by
    unfold W2
    calc q' ^ min a b * Z' ^ ((a - b) + (b - a)) ≤ (θ * q) ^ min a b * (θ * Z) ^ ((a - b) + (b - a)) := by gcongr
      _ = θ ^ (min a b + ((a - b) + (b - a))) * (q ^ min a b * Z ^ ((a - b) + (b - a))) := by rw [mul_pow, mul_pow, pow_add]; ring
      _ = _ := by congr 2; omega
  have e4 := ExB.Ev_pow t0 t1 (max a b)
  rw [one_pow] at e4
  have e5 := W2_nn hq.le hZ.le a b
  calc (n:ℝ) * W2 q' Z' a b ≤ ((max a b : ℕ) + 1) * (θ ^ max a b * W2 q Z a b) := by
        refine mul_le_mul (by exact_mod_cast hn) e3 (W2_nn (by linarith) h3.le a b) (by positivity)
    _ = ((max a b : ℕ) + 1) * θ ^ max a b * W2 q Z a b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right e4 e5

theorem Op_V : Op q Z q' Z' V ∧ Op q Z q' Z' Vb := by
  obtain ⟨K, k0, hK⟩ := W2_gain h1 h2 h3 h4
  have t : ∀ (f : Fld) (a b n : ℕ), n ≤ max a b + 1 → |n * cf f.1 a b| * W2 q' Z' a b ≤ K * (|cf f.1 a b| * W2 q Z a b) := fun f a b n hn => by
    rw [abs_mul, Nat.abs_cast]
    calc _ = |cf f.1 a b| * (n * W2 q' Z' a b) := by ring
      _ ≤ |cf f.1 a b| * (K * W2 q Z a b) := mul_le_mul_of_nonneg_left (hK a b n hn) (abs_nonneg _)
      _ = _ := by ring
  constructor <;> refine ⟨K.toNNReal, fun f => ?_⟩ <;> rw [Nf, Nf, ← ENNReal.tsum_mul_left] <;> refine ENNReal.tsum_le_tsum fun x => ?_
  · show ENNReal.ofReal (|cf (VR f.1) x.1 x.2| * _) ≤ ENNReal.ofReal K * _
    rw [← ENNReal.ofReal_mul k0, VR, cf_mkF]
    exact ENNReal.ofReal_le_ofReal (t f _ _ _ ((le_max_left _ _).trans (Nat.le_succ _)))
  · show ENNReal.ofReal (|cf (VbR f.1) x.1 x.2| * _) ≤ ENNReal.ofReal K * _
    rw [← ENNReal.ofReal_mul k0, VbR, cf_mkF]
    exact ENNReal.ofReal_le_ofReal (t f _ _ _ ((le_max_right _ _).trans (Nat.le_succ _)))

omit h2 h4 in
theorem W2_step (a b : ℕ) : W2 q' Z' a b ≤ (1 / Z' + Z' / q') * W2 q' Z' (a + 1) b := by
  have hq : 0 < q' := by linarith
  have h0 := W2_nn hq.le h3.le a b
  rcases le_or_gt b a with h | h
  · have e : W2 q' Z' (a + 1) b = W2 q' Z' a b * Z' := by
      unfold W2
      rw [min_eq_right h, min_eq_right (by omega), show a + 1 - b + (b - (a + 1)) = (a - b + (b - a)) + 1 by omega, pow_succ]; ring
    rw [e]
    have : (1 / Z' + Z' / q') * (W2 q' Z' a b * Z') = W2 q' Z' a b + W2 q' Z' a b * (Z' ^ 2 / q') := by field_simp
    rw [this]; exact le_add_of_nonneg_right (by positivity)
  · have e : W2 q' Z' a b * q' = W2 q' Z' (a + 1) b * Z' := by
      unfold W2
      rw [min_eq_left h.le, min_eq_left (by omega), show a - b + (b - a) = (a + 1 - b + (b - (a + 1))) + 1 by omega, pow_succ, pow_succ]; ring
    have e' : W2 q' Z' (a + 1) b = W2 q' Z' a b * q' / Z' := by rw [e]; field_simp
    rw [e']
    have : (1 / Z' + Z' / q') * (W2 q' Z' a b * q' / Z') = W2 q' Z' a b + W2 q' Z' a b * (q' / Z' ^ 2) := by field_simp; ring
    rw [this]; exact le_add_of_nonneg_right (by positivity)

theorem Op_D : Op q Z q' Z' Dz ∧ Op q Z q' Z' Dn := by
  obtain ⟨K, k0, hK⟩ := W2_gain h1 h2 h3 h4
  have hq : 0 < q' := by linarith
  have hL : 0 ≤ 1 / Z' + Z' / q' := by positivity
  have t : ∀ (c : ℝ) (a b : ℕ), |((a:ℝ) + 1) * c| * W2 q' Z' a b ≤ (1 / Z' + Z' / q') * K * (|c| * W2 q Z (a + 1) b) := fun c a b => by
    have e : |((a:ℝ) + 1)| = (a + 1 : ℕ) := by rw [abs_of_nonneg (by positivity)]; push_cast; ring
    rw [abs_mul, e]
    calc _ ≤ ((a + 1 : ℕ) : ℝ) * |c| * ((1 / Z' + Z' / q') * W2 q' Z' (a + 1) b) :=
          mul_le_mul_of_nonneg_left (W2_step h1 h3 a b) (by positivity)
      _ = (1 / Z' + Z' / q') * |c| * ((a + 1 : ℕ) * W2 q' Z' (a + 1) b) := by ring
      _ ≤ (1 / Z' + Z' / q') * |c| * (K * W2 q Z (a + 1) b) :=
          mul_le_mul_of_nonneg_left (hK _ _ _ ((le_max_left _ _).trans (Nat.le_succ _))) (by positivity)
      _ = _ := by ring
  constructor
  · refine ⟨((1 / Z' + Z' / q') * K).toNNReal, fun f => ?_⟩
    rw [Nf, Nf, ← ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun x : ℕ × ℕ => (x.1 + 1, x.2))
      (fun x y h => by simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2) _)
    show ENNReal.ofReal (|cf (DzR f.1) x.1 x.2| * _) ≤ ENNReal.ofReal ((1 / Z' + Z' / q') * K) * _
    rw [← ENNReal.ofReal_mul (mul_nonneg hL k0), DzR, cf_mkF]
    exact ENNReal.ofReal_le_ofReal (t _ _ _)
  · refine ⟨((1 / Z' + Z' / q') * K).toNNReal, fun f => ?_⟩
    rw [Nf, Nf, ← ENNReal.tsum_mul_left]
    refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun x : ℕ × ℕ => (x.1, x.2 + 1))
      (fun x y h => by simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2) _)
    show ENNReal.ofReal (|cf (DnR f.1) x.1 x.2| * _) ≤ ENNReal.ofReal ((1 / Z' + Z' / q') * K) * _
    rw [← ENNReal.ofReal_mul (mul_nonneg hL k0), DnR, cf_mkF, W2_symm q' Z', W2_symm q Z]
    exact ENNReal.ofReal_le_ofReal (t _ _ _)

end basic

theorem cf_sub (F G : FR) (a b : ℕ) : cf (F - G) a b = cf F a b - cf G a b := by simp [cf]
/-- The sum in `dv`: the terms with both indices `> a` cancel. -/
theorem dv_sum (g : ℕ → ℕ → ℝ) (hg : ∀ a b, g a b = -g b a) (a b : ℕ) :
    ∑ i ∈ Finset.range (b + 1), g (a + 1 + i) (b - i) = ∑ c ∈ Finset.range (min a b + 1), g (a + b + 1 - c) c := by
  have e1 : ∑ i ∈ Finset.range (b + 1), g (a + 1 + i) (b - i) = ∑ c ∈ Finset.range (b + 1), g (a + b + 1 - c) c := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    congr 1 <;> omega
  rw [e1]
  rcases le_total b a with h | h
  · rw [min_eq_right h]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [min_eq_left h, show a + d + 1 = (a + 1) + d by ring, Finset.sum_range_add]
    have e2 : ∑ x ∈ Finset.range d, g (a + (a + d) + 1 - (a + 1 + x)) (a + 1 + x) = 0 := by
      have e3 := Finset.sum_range_reflect (fun x => g (a + (a + d) + 1 - (a + 1 + x)) (a + 1 + x)) d
      have e4 : ∑ j ∈ Finset.range d, g (a + (a + d) + 1 - (a + 1 + (d - 1 - j))) (a + 1 + (d - 1 - j)) =
          -∑ x ∈ Finset.range d, g (a + (a + d) + 1 - (a + 1 + x)) (a + 1 + x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have := Finset.mem_range.1 hj
        rw [hg]
        congr 2 <;> omega
      rw [e4] at e3
      linarith
    rw [e2, add_zero]
/-- Terms are moved inwards. -/
theorem cf_dv (G : FR) (a b : ℕ) : cf (dvR G) a b =
    -(1 / 2) * ∑ c ∈ Finset.range (min a b + 1), (cf G (a + b + 1 - c) c - cf G c (a + b + 1 - c)) := by
  rw [dvR, cf_mkF]
  congr 1
  exact dv_sum (fun a b => cf G a b - cf G b a) (fun a b => by ring) a b

theorem anti1 (φ : ℕ → ℝ≥0∞) : ∑' (a : ℕ) (j : ℕ), φ (a + j) = ∑' n : ℕ, (n + 1 : ℕ) * φ n := by
  have e1 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * φ n = ∑' p : Finset.HasAntidiagonal.antidiagonal n, φ (p.1.1 + p.1.2) := fun n => by
    rw [Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n) fun p => φ (p.1 + p.2),
      Finset.sum_congr rfl fun p hp => by rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hp], Finset.sum_const,
      Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  rw [tsum_congr e1, ← ENNReal.tsum_prod (f := fun a j => φ (a + j)),
    ← ENNReal.tsum_sigma (f := fun (n : ℕ) (p : Finset.HasAntidiagonal.antidiagonal n) => φ (p.1.1 + p.1.2))]
  exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq fun p : ℕ × ℕ => φ (p.1 + p.2)).symm

theorem W2_in {q' Z' : ℝ} (h1 : 1 ≤ q') (h3 : 0 < Z') (h5 : q' ≤ Z' ^ 2) (a b c : ℕ) (hc : c ≤ min a b) :
    W2 q' Z' a b ≤ 1 / Z' * W2 q' Z' (a + b + 1 - c) c := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hc
  have e : W2 q' Z' (a + b + 1 - c) c = q' ^ c * (Z' ^ 2) ^ m * Z' ^ ((a - b) + (b - a)) * Z' := by
    unfold W2
    rw [min_eq_right (show c ≤ a + b + 1 - c by omega), show a + b + 1 - c - c + (c - (a + b + 1 - c)) = 2 * m + ((a - b) + (b - a)) + 1 by omega,
      pow_succ, pow_add, pow_mul]; ring
  have e2 : 1 / Z' * (q' ^ c * (Z' ^ 2) ^ m * Z' ^ ((a - b) + (b - a)) * Z') = q' ^ c * (Z' ^ 2) ^ m * Z' ^ ((a - b) + (b - a)) := by
    field_simp
  rw [e, e2, W2, hm, pow_add]
  gcongr

theorem Op_dv {q Z q' Z' : ℝ} (h1 : 1 ≤ q') (h2 : q' < q) (h3 : 0 < Z') (h4 : Z' < Z) (h5 : q' ≤ Z' ^ 2) : Op q Z q' Z' dv := by
  obtain ⟨K, k0, hK⟩ := W2_gain h1 h2 h3 h4
  have hq : 0 ≤ q' := by linarith
  refine ⟨(1 / Z' * (K + K)).toNNReal, fun f => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : FR, G = f.1 := ⟨_, rfl⟩
  show Nf q' Z' (dvR f.1) ≤ ENNReal.ofReal (1 / Z' * (K + K)) * Nf q Z f.1
  rw [← hG]
  let g : ℕ → ℕ → ℝ≥0∞ := fun x c => ENNReal.ofReal ((|cf G x c| + |cf G c x|) * W2 q' Z' x c)
  have hW := W2_nn hq h3.le
  have s1 : ∀ x : ℕ × ℕ, ENNReal.ofReal (|cf (dvR G) x.1 x.2| * W2 q' Z' x.1 x.2) ≤
      ENNReal.ofReal (1 / Z') * ∑' c : ℕ, if c ≤ x.2 then g (x.1 + x.2 + 1 - c) c else 0 := by
    rintro ⟨a, b⟩
    simp only
    have e1 : |cf (dvR G) a b| * W2 q' Z' a b ≤ 1 / Z' * ∑ c ∈ Finset.range (min a b + 1),
        (|cf G (a + b + 1 - c) c| + |cf G c (a + b + 1 - c)|) * W2 q' Z' (a + b + 1 - c) c := by
      rw [cf_dv, abs_mul, Finset.mul_sum]
      have e2 : |(-(1 / 2) : ℝ)| ≤ 1 := by rw [abs_neg, abs_of_pos] <;> norm_num
      calc _ ≤ 1 * (∑ c ∈ Finset.range (min a b + 1), (|cf G (a + b + 1 - c) c| + |cf G c (a + b + 1 - c)|)) * W2 q' Z' a b := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul e2 ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => abs_sub _ _))
              (abs_nonneg _) zero_le_one) (hW a b)
        _ = ∑ c ∈ Finset.range (min a b + 1), (|cf G (a + b + 1 - c) c| + |cf G c (a + b + 1 - c)|) * W2 q' Z' a b := by
            rw [one_mul, Finset.sum_mul]
        _ ≤ _ := Finset.sum_le_sum fun c hc => by
            have := W2_in h1 h3 h5 a b c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))
            calc _ ≤ (|cf G (a + b + 1 - c) c| + |cf G c (a + b + 1 - c)|) * (1 / Z' * W2 q' Z' (a + b + 1 - c) c) :=
                  mul_le_mul_of_nonneg_left this (by positivity)
              _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal e1).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg (by positivity) (hW _ _)]
    refine mul_le_mul' le_rfl (le_trans (Finset.sum_le_sum fun c hc => ?_) (ENNReal.sum_le_tsum (Finset.range (min a b + 1))))
    have : c ≤ b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)).trans (min_le_right _ _)
    rw [ite_eq_left this]
  have s2 : ∀ a c : ℕ, ∑' b : ℕ, (if c ≤ b then g (a + b + 1 - c) c else 0) = ∑' j : ℕ, g (a + j + 1) c := fun a c => by
    have hi : Function.Injective fun j : ℕ => j + c := fun x y h => by simpa using h
    rw [← hi.tsum_eq]
    · refine tsum_congr fun j => ?_
      rw [ite_eq_left (Nat.le_add_left _ _), show a + (j + c) + 1 - c = a + j + 1 by omega]
    · intro b hb
      have : c ≤ b := by by_contra h; simp [h] at hb
      exact ⟨b - c, by simp only; omega⟩
  have s3 : ∀ n c : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * g (n + 1) c ≤
      ENNReal.ofReal K * ENNReal.ofReal (|cf G (n + 1) c| * W2 q Z (n + 1) c) + ENNReal.ofReal K * ENNReal.ofReal (|cf G c (n + 1)| * W2 q Z c (n + 1)) := by
    intro n c
    have hW' := W2_nn (show 0 ≤ q by linarith) (show 0 ≤ Z by linarith)
    rw [← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_mul k0, ← ENNReal.ofReal_add (mul_nonneg k0 (mul_nonneg (abs_nonneg _) (hW' _ _)))
      (mul_nonneg k0 (mul_nonneg (abs_nonneg _) (hW' _ _))), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), W2_symm q Z c (n + 1)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((n + 1 : ℕ) : ℝ) * ((|cf G (n + 1) c| + |cf G c (n + 1)|) * W2 q' Z' (n + 1) c)
        = (|cf G (n + 1) c| + |cf G c (n + 1)|) * ((n + 1 : ℕ) * W2 q' Z' (n + 1) c) := by ring
      _ ≤ (|cf G (n + 1) c| + |cf G c (n + 1)|) * (K * W2 q Z (n + 1) c) :=
          mul_le_mul_of_nonneg_left (hK _ _ _ ((le_max_left _ _).trans (Nat.le_succ _))) (by positivity)
      _ = _ := by ring
  have t1 : ∑' (c : ℕ) (n : ℕ), ENNReal.ofReal (|cf G (n + 1) c| * W2 q Z (n + 1) c) ≤ Nf q Z G := by
    rw [Nf, ← ENNReal.tsum_prod (f := fun c n => ENNReal.ofReal (|cf G (n + 1) c| * W2 q Z (n + 1) c))]
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun x : ℕ × ℕ => (x.2 + 1, x.1))
      (fun x y h => by simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.2 h.1) (fun x : ℕ × ℕ => ENNReal.ofReal (|cf G x.1 x.2| * W2 q Z x.1 x.2))
  have t2 : ∑' (c : ℕ) (n : ℕ), ENNReal.ofReal (|cf G c (n + 1)| * W2 q Z c (n + 1)) ≤ Nf q Z G := by
    rw [Nf, ← ENNReal.tsum_prod (f := fun c n => ENNReal.ofReal (|cf G c (n + 1)| * W2 q Z c (n + 1)))]
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun x : ℕ × ℕ => (x.1, x.2 + 1))
      (fun x y h => by simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2) (fun x : ℕ × ℕ => ENNReal.ofReal (|cf G x.1 x.2| * W2 q Z x.1 x.2))
  calc Nf q' Z' (dvR G) ≤ ∑' x : ℕ × ℕ, ENNReal.ofReal (1 / Z') * ∑' c : ℕ, (if c ≤ x.2 then g (x.1 + x.2 + 1 - c) c else 0) := ENNReal.tsum_le_tsum s1
    _ = ENNReal.ofReal (1 / Z') * ∑' (c : ℕ) (a : ℕ) (j : ℕ), g (a + j + 1) c := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
        congr 1
        refine tsum_congr fun c => ?_
        rw [ENNReal.tsum_prod']
        exact tsum_congr fun a => s2 a c
    _ = ENNReal.ofReal (1 / Z') * ∑' (c : ℕ) (n : ℕ), (n + 1 : ℕ) * g (n + 1) c := by
        congr 1; exact tsum_congr fun c => anti1 fun n => g (n + 1) c
    _ ≤ ENNReal.ofReal (1 / Z') * (ENNReal.ofReal K * Nf q Z G + ENNReal.ofReal K * Nf q Z G) := by
        refine mul_le_mul' le_rfl ((ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum fun n => s3 n c).trans ?_)
        simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left]
        exact add_le_add (mul_le_mul' le_rfl t1) (mul_le_mul' le_rfl t2)
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add k0 k0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end RealEv

/-- Derivatives cost a little bit of the radii. -/
theorem Nq_ops {q Z q' Z' : ℝ} (h1 : 1 ≤ q') (h2 : q' < q) (h3 : 0 < Z') (h4 : Z' < Z) (h5 : q' ≤ Z' ^ 2) : ∃ C : ℝ≥0, ∀ (ν : ℝ), 0 ≤ ν →
    ∀ F, (∀ D : Fld →ₗ[ℝ] Fld, D = V ∨ D = Vb ∨ D = Dz ∨ D = Dn ∨ D = dv ∨ D = dY ∨ D = ra ∨ (∃ n : ℕ, n ≤ 5 ∧ D = La n) →
      Nq q' Z' ν (mc D F) ≤ C * Nq q Z ν F) := by
  have hq0 : 0 ≤ q' := by linarith
  -- radii in between
  obtain ⟨Z1, z1, z2⟩ := exists_between h4
  have hZ1 : 0 < Z1 := h3.trans z1
  have h6 : q' < min q (Z1 ^ 2) := lt_min h2 (h5.trans_lt (by nlinarith))
  obtain ⟨q1, y1, y2⟩ := exists_between h6
  have hq1 : 1 ≤ q1 := h1.trans y1.le
  have w1 : q1 < q := y2.trans_le (min_le_left _ _)
  have w2 : q1 ≤ Z1 ^ 2 := (y2.trans_le (min_le_right _ _)).le
  have oV := Op_V h1 h2 h3 h4
  have oD := Op_D h1 h2 h3 h4
  have o1 := Op_D hq1 w1 hZ1 z2
  have o2 := Op_D h1 y1 h3 z1
  have odv := Op_dv h1 h2 h3 h4 h5
  have odv2 := Op_dv h1 y1 h3 z1 h5
  have oY : Op q Z q' Z' dY := by
    have := odv2.comp (Op.add (by linarith) hZ1.le o1.1 (Op.smul (-1) o1.2))
    have e : dv ∘ₗ (Dz + (-1 : ℝ) • Dn) = dY := LinearMap.ext fun f => by simp [dY, sub_eq_add_neg]
    rwa [e] at this
  have oL : ∀ n : ℕ, Op q Z q' Z' (La n) := fun n => by
    have := Op.add hq0 h3.le (Op.smul 4 (o2.1.comp o1.2)) (Op.smul (2 * ((n:ℝ) - 2)) oY)
    exact this
  have ora : Op q Z q' Z' ra := Op.add hq0 h3.le oV.1 oV.2
  obtain ⟨c1, d1⟩ := oV.1.nq
  obtain ⟨c2, d2⟩ := oV.2.nq
  obtain ⟨c3, d3⟩ := oD.1.nq
  obtain ⟨c4, d4⟩ := oD.2.nq
  obtain ⟨c5, d5⟩ := odv.nq
  obtain ⟨c6, d6⟩ := oY.nq
  obtain ⟨c7, d7⟩ := ora.nq
  choose c8 d8 using fun n => (oL n).nq
  have hS : ∀ n ≤ 5, c8 n ≤ ∑ n ∈ Finset.range 6, c8 n := fun n hn =>
    Finset.single_le_sum (f := c8) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  refine ⟨c1 + c2 + c3 + c4 + c5 + c6 + c7 + ∑ n ∈ Finset.range 6, c8 n, fun ν hν F D hD => ?_⟩
  have up : ∀ {c c' : ℝ≥0}, c ≤ c' → Nq q' Z' ν (mc D F) ≤ c * Nq q Z ν F → Nq q' Z' ν (mc D F) ≤ c' * Nq q Z ν F := fun h h' =>
    h'.trans (mul_le_mul' (by exact_mod_cast h) le_rfl)
  have n1 := c1.coe_nonneg; have n2 := c2.coe_nonneg; have n3 := c3.coe_nonneg; have n4 := c4.coe_nonneg; have n5 := c5.coe_nonneg; have n6 := c6.coe_nonneg; have n7 := c7.coe_nonneg
  have n8 := (∑ n ∈ Finset.range 6, c8 n).coe_nonneg
  have cast_le : ∀ {c c' : ℝ≥0}, (c : ℝ) ≤ c' → c ≤ c' := fun h => h
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨n, hn, rfl⟩
  · exact up (cast_le (by push_cast; push_cast at n8; linarith)) (d1 ν hν F)
  · exact up (cast_le (by push_cast; push_cast at n8; linarith)) (d2 ν hν F)
  · exact up (cast_le (by push_cast; push_cast at n8; linarith)) (d3 ν hν F)
  · exact up (cast_le (by push_cast; push_cast at n8; linarith)) (d4 ν hν F)
  · exact up (cast_le (by push_cast; push_cast at n8; linarith)) (d5 ν hν F)
  · exact up (cast_le (by push_cast; push_cast at n8; linarith)) (d6 ν hν F)
  · exact up (cast_le (by push_cast; push_cast at n8; linarith)) (d7 ν hν F)
  · exact up ((hS n hn).trans le_add_self) (d8 n ν hν F)

namespace RealEv

/-! ### Families that are bounded uniformly in the number `K` of terms -/

def Bd (q Z ν : ℝ) (f : ℕ → Mu Fld) : Prop := ∃ C : ℝ≥0, ∀ K, Nq q Z ν (f K) ≤ C
def BP (q Z ν : ℝ) (P : ℕ → (Mu Fld)[X]) : Prop := (∃ d, ∀ K, (P K).natDegree ≤ d) ∧ ∀ n, Bd q Z ν fun K => (P K).coeff n

section bdd

variable {q Z ν : ℝ} (h : Ra q Z ν)
include h

theorem Nq_zero : Nq q Z ν 0 = 0 := by have := (Nq_alg h).2.2.1 0; simpa using this
theorem Nq_one : Nq q Z ν 1 = 1 := by have := (Nq_alg h).2.2.1 1; simpa using this
theorem Nq_smul_le (c : ℝ) (F : Mu Fld) : Nq q Z ν (c • F) ≤ ENNReal.ofReal |c| * Nq q Z ν F := by
  rw [Algebra.smul_def, ← (Nq_alg h).2.2.1]; exact (Nq_alg h).1 _ _
theorem Nq_neg_le (F : Mu Fld) : Nq q Z ν (-F) ≤ Nq q Z ν F := by
  have := Nq_smul_le h (-1) F; simpa using this
theorem Nq_pow_le (F : Mu Fld) (n : ℕ) : Nq q Z ν (F ^ n) ≤ Nq q Z ν F ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Nq_one h]
  | succ n ih => rw [pow_succ, pow_succ]; exact ((Nq_alg h).1 _ _).trans (mul_le_mul' ih le_rfl)
theorem Nq_sum_le {ι : Type*} (s : Finset ι) (f : ι → Mu Fld) : Nq q Z ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Nq q Z ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nq_zero h]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact ((Nq_alg h).2.1 _ _).trans (add_le_add le_rfl ih)

omit h in
theorem Bd.const {F : Mu Fld} (hF : Nq q Z ν F < ⊤) : Bd q Z ν fun _ => F := ⟨(Nq q Z ν F).toNNReal, fun _ => (ENNReal.coe_toNNReal hF.ne).ge⟩
theorem Bd.mul {f g : ℕ → Mu Fld} : Bd q Z ν f → Bd q Z ν g → Bd q Z ν fun K => f K * g K := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  exact ⟨C * D, fun K => ((Nq_alg h).1 _ _).trans (by push_cast; exact mul_le_mul' (hC K) (hD K))⟩
theorem Bd.add {f g : ℕ → Mu Fld} : Bd q Z ν f → Bd q Z ν g → Bd q Z ν fun K => f K + g K := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  exact ⟨C + D, fun K => ((Nq_alg h).2.1 _ _).trans (by push_cast; exact add_le_add (hC K) (hD K))⟩
theorem Bd.neg {f : ℕ → Mu Fld} : Bd q Z ν f → Bd q Z ν fun K => -f K := fun ⟨C, hC⟩ => ⟨C, fun K => (Nq_neg_le h _).trans (hC K)⟩
theorem Bd.sub {f g : ℕ → Mu Fld} (hf : Bd q Z ν f) (hg : Bd q Z ν g) : Bd q Z ν fun K => f K - g K := by
  simp only [sub_eq_add_neg]; exact Bd.add h hf (Bd.neg h hg)
theorem Bd.alg (c : ℝ) : Bd q Z ν fun _ => algebraMap ℝ (Mu Fld) c := Bd.const (by rw [(Nq_alg h).2.2.1]; exact ENNReal.ofReal_lt_top)
theorem Bd.one : Bd q Z ν fun _ => 1 := by have := Bd.alg h 1; simpa using this
theorem Bd.zero : Bd q Z ν fun _ => 0 := by have := Bd.alg h 0; simpa using this
theorem Bd.num (n : ℕ) [n.AtLeastTwo] : Bd q Z ν fun _ => (OfNat.ofNat n : Mu Fld) := by
  have := Bd.alg h (OfNat.ofNat n); simp only [map_ofNat] at this; exact this
theorem Bd.pow {f : ℕ → Mu Fld} (hf : Bd q Z ν f) (n : ℕ) : Bd q Z ν fun K => f K ^ n := by
  induction n with
  | zero => simpa using Bd.one h
  | succ n ih => simp only [pow_succ]; exact Bd.mul h ih hf
theorem Bd.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → Mu Fld} (hf : ∀ i ∈ s, Bd q Z ν (f i)) : Bd q Z ν fun K => ∑ i ∈ s, f i K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.zero h
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Bd.add h (hf a (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem Bd.tE {f : ℕ → Mu Fld} : Bd q Z ν f → Bd q Z ν fun K => tE K (f K) := by
  rintro ⟨C, hC⟩
  refine ⟨Real.toNNReal (Real.exp C), fun K => ?_⟩
  unfold ExA.tE
  refine (Nq_sum_le h _ _).trans ?_
  have h1 : ∀ k ∈ Finset.range K, Nq q Z ν ((1 / (k + 3).factorial : ℝ) • f K ^ k) ≤ ENNReal.ofReal ((C:ℝ) ^ k / k.factorial) := fun k _ => by
    refine (Nq_smul_le h _ _).trans ((mul_le_mul' le_rfl ((Nq_pow_le h _ _).trans (pow_le_pow_left' (hC K) k))).trans ?_)
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [NNReal.coe_pow, one_div_mul_eq_div]
    gcongr
    omega
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  exact ENNReal.ofReal_le_ofReal (Real.sum_le_exp_of_nonneg C.2 K)
theorem Bd.tI {F : Mu Fld} (hF : Nq q Z ν F ≤ 1 / 2) : Bd q Z ν fun K => tI K F := by
  refine ⟨2, fun K => ?_⟩
  unfold ExA.tI
  refine (Nq_sum_le h _ _).trans ?_
  have h1 : ∀ k ∈ Finset.range K, Nq q Z ν ((-F) ^ k) ≤ (1 / 2 : ℝ≥0∞) ^ k := fun k _ =>
    (Nq_pow_le h _ _).trans (pow_le_pow_left' ((Nq_neg_le h _).trans hF) k)
  refine (Finset.sum_le_sum h1).trans ((ENNReal.sum_le_tsum _).trans ?_)
  rw [ENNReal.tsum_geometric]; simp

theorem BP.C {f : ℕ → Mu Fld} (hf : Bd q Z ν f) : BP q Z ν fun K => C (f K) :=
  ⟨⟨0, fun K => (natDegree_C _).le⟩, fun n => by
    simp only [coeff_C]
    split_ifs
    · exact hf
    · exact Bd.zero h⟩
theorem BP.X : BP q Z ν fun _ => X := ⟨⟨1, fun _ => natDegree_X_le⟩, fun n => by
    simp only [coeff_X]
    split_ifs
    · exact Bd.one h
    · exact Bd.zero h⟩
theorem BP.add {f g : ℕ → (Mu Fld)[X]} : BP q Z ν f → BP q Z ν g → BP q Z ν fun K => f K + g K := by
  rintro ⟨⟨a, ha⟩, h1⟩ ⟨⟨b, hb⟩, h2⟩
  exact ⟨⟨max a b, fun K => (natDegree_add_le _ _).trans (max_le_max (ha K) (hb K))⟩, fun n => by
    simp only [coeff_add]; exact Bd.add h (h1 n) (h2 n)⟩
theorem BP.mul {f g : ℕ → (Mu Fld)[X]} : BP q Z ν f → BP q Z ν g → BP q Z ν fun K => f K * g K := by
  rintro ⟨⟨a, ha⟩, h1⟩ ⟨⟨b, hb⟩, h2⟩
  exact ⟨⟨a + b, fun K => natDegree_mul_le.trans (add_le_add (ha K) (hb K))⟩, fun n => by
    simp only [coeff_mul]; exact Bd.sum h _ fun p _ => Bd.mul h (h1 p.1) (h2 p.2)⟩
theorem BP.neg {f : ℕ → (Mu Fld)[X]} : BP q Z ν f → BP q Z ν fun K => -f K := by
  rintro ⟨⟨a, ha⟩, h1⟩
  exact ⟨⟨a, fun K => (natDegree_neg _).trans_le (ha K)⟩, fun n => by simp only [coeff_neg]; exact Bd.neg h (h1 n)⟩
theorem BP.sub {f g : ℕ → (Mu Fld)[X]} (hf : BP q Z ν f) (hg : BP q Z ν g) : BP q Z ν fun K => f K - g K := by
  have h1 := BP.add h hf (BP.neg h hg)
  have e : (fun K => f K + -g K) = fun K => f K - g K := funext fun K => by ring
  rwa [e] at h1
theorem BP.one : BP q Z ν fun _ => 1 := by have := BP.C h (Bd.one h); simpa using this
theorem BP.num (n : ℕ) [n.AtLeastTwo] : BP q Z ν fun _ => (OfNat.ofNat n : (Mu Fld)[X]) := by
  have := BP.C h (Bd.num h n); simp only [map_ofNat] at this; exact this
theorem BP.pow {f : ℕ → (Mu Fld)[X]} (hf : BP q Z ν f) (n : ℕ) : BP q Z ν fun K => f K ^ n := by
  induction n with
  | zero => simpa using BP.one h
  | succ n ih => simp only [pow_succ]; exact BP.mul h ih hf
theorem BP.smul {f : ℕ → (Mu Fld)[X]} (c : ℝ) (hf : BP q Z ν f) : BP q Z ν fun K => c • f K := by
  have := BP.mul h (BP.C h (Bd.alg h c)) hf
  refine cast (congrArg _ (funext fun K => ?_)) this
  rw [Algebra.smul_def]; rfl
theorem BP.eval {f : ℕ → (Mu Fld)[X]} {e : ℕ → Mu Fld} (hf : BP q Z ν f) (he : Bd q Z ν e) : Bd q Z ν fun K => (f K).eval (e K) := by
  obtain ⟨⟨d, hd⟩, h1⟩ := hf
  have e1 : ∀ K, (f K).eval (e K) = ∑ i ∈ Finset.range (d + 1), (f K).coeff i * e K ^ i := fun K =>
    eval_eq_sum_range' (Nat.lt_succ_of_le (hd K)) _
  simp only [e1]
  exact Bd.sum h _ fun i _ => Bd.mul h (h1 i) (Bd.pow h he i)
theorem BP.dval {f : ℕ → (Mu Fld)[X]} {e : Mu Fld} (k : ℕ) (hf : BP q Z ν f) (he : Nq q Z ν e < ⊤) :
    Bd q Z ν fun K => dval k (f K) e := by
  obtain ⟨⟨d, hd⟩, h1⟩ := hf
  have e1 : ∀ (k n : ℕ) (P : (Mu Fld)[X]), (divX^[k] P).coeff n = P.coeff (n + k) := fun k => by
    induction k with
    | zero => intro n P; rfl
    | succ k ih => intro n P; rw [Function.iterate_succ_apply, ih, coeff_divX]; congr 1
  refine BP.eval h (f := fun K => divX^[k] (f K)) ⟨⟨d, fun K => natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_⟩, fun n => ?_⟩ (Bd.const he)
  · rw [e1]; exact coeff_eq_zero_of_natDegree_lt ((hd K).trans_lt (by omega))
  · simp only [e1]; exact h1 _
theorem BP.xp {f : ℕ → (Mu Fld)[X]} {g : ℕ → Mu Fld} (hf : BP q Z ν f) (hg : Bd q Z ν g) : BP q Z ν fun K => xp (f K) (g K) := by
  unfold ExA.xp
  exact BP.add h (BP.add h (BP.add h (BP.one h) hf) (BP.smul h _ (BP.pow h hf 2))) (BP.mul h (BP.C h hg) (BP.pow h hf 3))

end bdd

macro "bdt" h:ident : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible apply Bd.mul $h | with_reducible apply Bd.add $h | with_reducible apply Bd.sub $h | with_reducible apply Bd.neg $h
  | with_reducible apply Bd.pow $h | with_reducible exact Bd.alg $h _ | with_reducible exact Bd.one $h | with_reducible exact Bd.num $h _
  | with_reducible apply Bd.tE $h | with_reducible apply BP.xp $h
  | with_reducible apply BP.mul $h | with_reducible apply BP.add $h | with_reducible apply BP.sub $h | with_reducible apply BP.neg $h
  | with_reducible apply BP.pow $h | with_reducible apply BP.smul $h | with_reducible exact BP.X $h | with_reducible exact BP.one $h
  | with_reducible exact BP.num $h _ | with_reducible apply BP.C $h)

theorem vec5 {q Z ν : ℝ} {a b c d e : ℕ → Mu Fld} (h1 : Bd q Z ν a) (h2 : Bd q Z ν b) (h3 : Bd q Z ν c) (h4 : Bd q Z ν d) (h5 : Bd q Z ν e)
    (i : Fin 5) : Bd q Z ν fun K => (![a K, b K, c K, d K, e K] : Fin 5 → Mu Fld) i := by
  fin_cases i <;> assumption
theorem vec7' {q Z ν : ℝ} {a b c d e f g : ℕ → Mu Fld} (h1 : Bd q Z ν a) (h2 : Bd q Z ν b) (h3 : Bd q Z ν c) (h4 : Bd q Z ν d)
    (h5 : Bd q Z ν e) (h6 : Bd q Z ν f) (h7 : Bd q Z ν g)
    (i : Fin 7) : Bd q Z ν fun K => (![a K, b K, c K, d K, e K, f K, g K] : Fin 7 → Mu Fld) i := by
  fin_cases i <;> assumption

/-- The interior rows are bounded uniformly in `K`. -/
theorem ia_bd {q Z ν : ℝ} (h : Ra q Z ν) (x : IA (Mu Fld)) (he : Nq q Z ν x.e < ⊤) (hcs : Nq q Z ν x.cs < ⊤)
    (hA : x.All fun F => Nq q Z ν F < ⊤) (hU0 : Nq q Z ν x.LU0 < ⊤) (hU1 : Nq q Z ν x.LU1 < ⊤) (hu : Nq q Z ν x.Lu < ⊤)
    (hb : Nq q Z ν x.Lb < ⊤) (hk : Nq q Z ν x.Lk < ⊤) (ha : Nq q Z ν x.La < ⊤) (hc : Nq q Z ν x.Lc < ⊤)
    (hI : Nq q Z ν (x.e ^ 2 * x.bh) ≤ 1 / 2) (i : Fin 5) : Bd q Z ν fun K => x.rows K i := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
    a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35⟩ := hA
  have he' := he
  have tI := Bd.tI h hI
  replace he := Bd.const he
  replace hcs := Bd.const hcs
  replace hU0 := Bd.const hU0
  replace hU1 := Bd.const hU1
  replace hu := Bd.const hu
  replace hb := Bd.const hb
  replace hk := Bd.const hk
  replace ha := Bd.const ha
  replace hc := Bd.const hc
  replace a1 := Bd.const a1
  replace a2 := Bd.const a2
  replace a3 := Bd.const a3
  replace a4 := Bd.const a4
  replace a5 := Bd.const a5
  replace a6 := Bd.const a6
  replace a7 := Bd.const a7
  replace a8 := Bd.const a8
  replace a9 := Bd.const a9
  replace a10 := Bd.const a10
  replace a11 := Bd.const a11
  replace a12 := Bd.const a12
  replace a13 := Bd.const a13
  replace a14 := Bd.const a14
  replace a15 := Bd.const a15
  replace a16 := Bd.const a16
  replace a17 := Bd.const a17
  replace a18 := Bd.const a18
  replace a19 := Bd.const a19
  replace a20 := Bd.const a20
  replace a21 := Bd.const a21
  replace a22 := Bd.const a22
  replace a23 := Bd.const a23
  replace a24 := Bd.const a24
  replace a25 := Bd.const a25
  replace a26 := Bd.const a26
  replace a27 := Bd.const a27
  replace a28 := Bd.const a28
  replace a29 := Bd.const a29
  replace a30 := Bd.const a30
  replace a31 := Bd.const a31
  replace a32 := Bd.const a32
  replace a33 := Bd.const a33
  replace a34 := Bd.const a34
  replace a35 := Bd.const a35
  have up : BP q Z ν fun _ => x.up := by unfold IA.up; bdt h
  have upv : Bd q Z ν fun _ => x.upv := by unfold IA.upv; bdt h
  have sg : BP q Z ν fun _ => (IA.sg : (Mu Fld)[X]) := by unfold IA.sg; bdt h
  have q0 : BP q Z ν fun K => x.q0 K := by unfold IA.q0; bdt h
  have qq : BP q Z ν fun K => x.q K := by unfold IA.q; bdt h
  have I1 : BP q Z ν fun K => x.I1 K := by unfold IA.I1; bdt h
  have Fi : BP q Z ν fun K => x.Fi K := by unfold IA.Fi; bdt h
  have F : BP q Z ν fun K => x.F K := by unfold IA.F; bdt h
  have k2 : BP q Z ν fun K => x.k2 K := by unfold IA.k2; bdt h
  have D : BP q Z ν fun _ => x.D := by unfold IA.D; bdt h
  have Di : BP q Z ν fun K => x.Di K := by unfold IA.Di; bdt h
  have A1 : BP q Z ν fun K => x.A1 K := by unfold IA.A1; bdt h
  have A2 : BP q Z ν fun K => x.A2 K := by unfold IA.A2; bdt h
  have St : BP q Z ν fun K => x.St K := by unfold IA.St; bdt h
  have P5 : BP q Z ν fun K => x.P5 K := by unfold IA.P5; bdt h
  have P4 : BP q Z ν fun K => x.P4 K := by unfold IA.P4; bdt h
  have P3 : BP q Z ν fun K => x.P3 K := by unfold IA.P3; bdt h
  have P2 : BP q Z ν fun K => x.P2 K := by unfold IA.P2; bdt h
  have P1 : BP q Z ν fun K => x.P1 K := by unfold IA.P1; bdt h
  have h1 := BP.dval h 0 P1 he'
  have h2 := BP.dval h 0 P2 he'
  have h3 := BP.dval h 2 P3 he'
  have h4 := BP.dval h 2 P4 he'
  have h5 := BP.dval h 3 P5 he'
  delta IA.rows
  exact vec5 h1 h2 h3 h4 h5 i

end RealEv

namespace RealEv

/-- All entries. -/
def IAf (p : Mu Fld → Prop) (x : IA (Mu Fld)) : Prop :=
  p x.e ∧ p x.cs ∧ x.All p ∧ p x.LU0 ∧ p x.LU1 ∧ p x.Lu ∧ p x.Lb ∧ p x.Lk ∧ p x.La ∧ p x.Lc
def BAf (p : Mu Fld → Prop) (x : BA (Mu Fld)) : Prop := p x.e ∧ p x.cs ∧ x.All p

theorem ia_lift (S : Subalgebra ℝ (Mu Fld)) (x : IA (Mu Fld)) (hx : IAf (· ∈ S) x) : ∃ x' : IA S, x'.map S.val = x := by
  obtain ⟨b1, b2, ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
    a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35⟩, b3, b4, b5, b6, b7, b8, b9⟩ := hx
  exact ⟨⟨⟨_, b1⟩, ⟨_, b2⟩, ⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, a4⟩, ⟨_, a5⟩, ⟨_, a6⟩, ⟨_, a7⟩, ⟨_, a8⟩, ⟨_, a9⟩, ⟨_, a10⟩, ⟨_, a11⟩, ⟨_, a12⟩,
    ⟨_, a13⟩, ⟨_, a14⟩, ⟨_, a15⟩, ⟨_, a16⟩, ⟨_, a17⟩, ⟨_, a18⟩, ⟨_, a19⟩, ⟨_, a20⟩, ⟨_, a21⟩, ⟨_, a22⟩, ⟨_, a23⟩, ⟨_, a24⟩, ⟨_, a25⟩, ⟨_, a26⟩,
    ⟨_, a27⟩, ⟨_, a28⟩, ⟨_, a29⟩, ⟨_, a30⟩, ⟨_, a31⟩, ⟨_, a32⟩, ⟨_, a33⟩, ⟨_, a34⟩, ⟨_, a35⟩, ⟨_, b3⟩, ⟨_, b4⟩, ⟨_, b5⟩, ⟨_, b6⟩, ⟨_, b7⟩,
    ⟨_, b8⟩, ⟨_, b9⟩⟩, rfl⟩
theorem ba_lift (S : Subalgebra ℝ (Mu Fld)) (x : BA (Mu Fld)) (hx : BAf (· ∈ S) x) : ∃ x' : BA S, x'.map S.val = x := by
  obtain ⟨b1, b2, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hx
  exact ⟨⟨⟨_, b1⟩, ⟨_, b2⟩, ⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, a4⟩, ⟨_, a5⟩, ⟨_, a6⟩, ⟨_, a7⟩, ⟨_, a8⟩, ⟨_, a9⟩, ⟨_, a10⟩, ⟨_, a11⟩, ⟨_, a12⟩,
    ⟨_, a13⟩, ⟨_, a14⟩, ⟨_, a15⟩, ⟨_, a16⟩⟩, rfl⟩
theorem ia_mm {A B D : Type} (f : A → B) (g : B → D) (x : IA A) : (x.map f).map g = x.map (g ∘ f) := rfl
theorem ba_mm {A B D : Type} (f : A → B) (g : B → D) (x : BA A) : (x.map f).map g = x.map (g ∘ f) := rfl

theorem ba_gen (S : Subalgebra ℝ (Mu Fld)) (c : Mu Fld → ℂ) (Φ : S →ₐ[ℝ] ℂ) (hΦ : ∀ F, Φ F = c F.1) (x : BA S) (ep : S) (K : ℕ) (i : Fin 7) :
    ((x.map S.val).map c).rows K (c ep.1) i = c ((x.map S.val).rows K ep.1 i) := by
  have e : c ∘ S.val = Φ := funext fun F => (hΦ F).symm
  have e1 := BA.rows_map Φ K x ep i
  have e2 := BA.rows_map S.val K x ep i
  have e3 : S.val ep = ep.1 := rfl
  have e4 : S.val (x.rows K ep i) = (x.rows K ep i).1 := rfl
  rw [e3, e4] at e2
  rw [ba_mm, e, ← hΦ ep, e2, ← hΦ]
  exact e1

section

variable {q Z ν : ℝ} (h : Ra q Z ν) {μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) {z n : ℂ} (hz : ‖z‖ ≤ Z) (hn : ‖n‖ ≤ Z) (hzn : ‖z * n‖ ≤ q)
include h h0 hμ hz hn hzn

/-- The rows commute with evaluation. -/
theorem ia_ce (x : IA (Mu Fld)) (hx : IAf (· ∈ SA h) x) (K : ℕ) (i : Fin 5) : (x.map (ce μ z n)).rows K i = ce μ z n (x.rows K i) := by
  obtain ⟨Φ, hΦ⟩ := (ce_hom h h0 hμ hz hn hzn).1
  obtain ⟨x', rfl⟩ := ia_lift _ x hx
  have e : ce μ z n ∘ (SA h).val = Φ := funext fun F => (hΦ F).symm
  have e1 := IA.rows_map Φ K x' i
  have e2 := IA.rows_map (SA h).val K x' i
  rw [ia_mm, e]
  refine e1.trans ((hΦ _).trans ?_)
  exact congrArg (ce μ z n) e2.symm
theorem ba_ce (x : BA (Mu Fld)) (hx : BAf (· ∈ SA h) x) {ep : Mu Fld} (hep : ep ∈ SA h) (K : ℕ) (i : Fin 7) :
    (x.map (ce μ z n)).rows K (ce μ z n ep) i = ce μ z n (x.rows K ep i) := by
  obtain ⟨Φ, hΦ⟩ := (ce_hom h h0 hμ hz hn hzn).1
  obtain ⟨x', hx'⟩ := ba_lift _ x hx
  have := ba_gen (SA h) (ce μ z n) Φ hΦ x' ⟨ep, hep⟩ K i
  rw [hx'] at this
  exact this

end

/-- A bounded family whose low orders contribute nothing tends to zero. -/
theorem tends {q Z ν : ℝ} (h : Ra q Z ν) {μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ < ν) {z n : ℂ} (hz : ‖z‖ ≤ Z) (hn : ‖n‖ ≤ Z) (hzn : ‖z * n‖ ≤ q)
    (f : ℕ → Mu Fld) (hf : Bd q Z ν f)
    (hv : ∀ K, ∀ k < K, ∑' x : ℕ × ℕ, (cf (PowerSeries.coeff k (f K)).1 x.1 x.2 : ℂ) * (z ^ x.1 * n ^ x.2) = 0) :
    Tendsto (fun K => ce μ z n (f K)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hf
  have hr : 0 ≤ μ / ν := div_nonneg h0 h.ν0.le
  have hr1 : μ / ν < 1 := (div_lt_one h.ν0).2 hμ
  refine squeeze_zero_norm (a := fun K => (μ / ν) ^ K * C) (fun K => ?_) ?_
  · have h1 := ((ce_hom h h0 hμ.le hz hn hzn).2 (f K) ((hC K).trans_lt ENNReal.coe_lt_top)).2 K (hv K)
    have h2 := h1.trans (mul_le_mul' le_rfl (hC K))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (pow_nonneg hr K), ← ofReal_norm] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hr K) C.2)).1 h2
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const (C:ℝ)
    rwa [zero_mul] at this

theorem K0_alg (c : ℝ) : (K0 (algebraMap ℝ Fld c) : Mu Fld) = algebraMap ℝ (Mu Fld) c := (PowerSeries.algebraMap_apply ..).symm
theorem mu_mem {q Z ν : ℝ} (h : Ra q Z ν) : mu ∈ SA h := by
  show Nq q Z ν mu < ⊤
  rw [(Nq_alg h).2.2.2]; exact ENNReal.ofReal_lt_top
theorem epr_mem {q Z ν : ℝ} (h : Ra q Z ν) : epr ∈ SA h := by
  unfold epr
  rw [K0_alg, K0_alg]
  exact sub_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (mu_mem h) 2))
theorem eps_mem {q Z ν : ℝ} (h : Ra q Z ν) : eps ∈ SA h := mul_mem (pow_mem (mu_mem h) 2) (epr_mem h)
theorem csM_mem {q Z ν : ℝ} (h : Ra q Z ν) : csM ∈ SA h := sub_mem (one_mem _) (pow_mem (mu_mem h) 2)

end RealEv

/-- **Truncated rows tend to zero**, for `μ < ν`. `B₀` bounds the entries; the arguments of the geometric series are at most `1/2`. -/
theorem int_van {t q Z ν : ℝ} (h : Ra q Z ν) (w : St) (hw : ∀ n, w.Sol t n) (B0 : ℝ≥0)
    (hB : (w.ia t).All (fun F => Nq q Z ν F ≤ B0) ∧ Nq q Z ν (w.ia t).LU0 ≤ B0 ∧ Nq q Z ν (w.ia t).LU1 ≤ B0 ∧ Nq q Z ν (w.ia t).Lu ≤ B0 ∧
      Nq q Z ν (w.ia t).Lb ≤ B0 ∧ Nq q Z ν (w.ia t).Lk ≤ B0 ∧ Nq q Z ν (w.ia t).La ≤ B0 ∧ Nq q Z ν (w.ia t).Lc ≤ B0)
    (hI : Nq q Z ν (eps ^ 2 * w.bb) ≤ 1 / 2) {μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ < ν) {z n : ℂ} (hz : ‖z‖ ≤ Z) (hn : ‖n‖ ≤ Z) (hzn : ‖z * n‖ ≤ q)
    (i : Fin 5) : Tendsto (fun K => ((w.ia t).map (ce μ z n)).rows K i) atTop (𝓝 0) := by
  have key : ∀ x : IA (Mu Fld), x.e = eps → x.cs = csM → x.All (fun F => Nq q Z ν F ≤ B0) → Nq q Z ν x.LU0 ≤ B0 → Nq q Z ν x.LU1 ≤ B0 →
      Nq q Z ν x.Lu ≤ B0 → Nq q Z ν x.Lb ≤ B0 → Nq q Z ν x.Lk ≤ B0 → Nq q Z ν x.La ≤ B0 → Nq q Z ν x.Lc ≤ B0 →
      Nq q Z ν (x.e ^ 2 * x.bh) ≤ 1 / 2 → (∀ K, ∀ k < K, PowerSeries.coeff k (x.rows K i) = 0) →
      Tendsto (fun K => (x.map (ce μ z n)).rows K i) atTop (𝓝 0) := by
    intro x e1 e2 hA b1 b2 b3 b4 b5 b6 b7 hI' hs
    have fin : ∀ F, Nq q Z ν F ≤ B0 → Nq q Z ν F < ⊤ := fun F hF => hF.trans_lt ENNReal.coe_lt_top
    have hA' : x.All fun F => Nq q Z ν F < ⊤ := by
      obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩,
        a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35⟩ := hA
      exact ⟨⟨fin _ a1, fin _ a2, fin _ a3, fin _ a4, fin _ a5, fin _ a6, fin _ a7, fin _ a8, fin _ a9, fin _ a10, fin _ a11, fin _ a12, fin _ a13,
        fin _ a14, fin _ a15⟩, fin _ a16, fin _ a17, fin _ a18, fin _ a19, fin _ a20, fin _ a21, fin _ a22, fin _ a23, fin _ a24, fin _ a25,
        fin _ a26, fin _ a27, fin _ a28, fin _ a29, fin _ a30, fin _ a31, fin _ a32, fin _ a33, fin _ a34, fin _ a35⟩
    have he : Nq q Z ν x.e < ⊤ := by rw [e1]; exact eps_mem h
    have hc : Nq q Z ν x.cs < ⊤ := by rw [e2]; exact csM_mem h
    have hx : IAf (· ∈ SA h) x := ⟨he, hc, hA', fin _ b1, fin _ b2, fin _ b3, fin _ b4, fin _ b5, fin _ b6, fin _ b7⟩
    have hb := ia_bd h x he hc hA' (fin _ b1) (fin _ b2) (fin _ b3) (fin _ b4) (fin _ b5) (fin _ b6) (fin _ b7) hI' i
    refine (tends h h0 hμ hz hn hzn _ hb fun K k hk => ?_).congr fun K => (ia_ce h h0 hμ.le hz hn hzn x hx K i).symm
    rw [hs K k hk]; simp [cf]
  exact key (w.ia t) rfl rfl hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1 hB.2.2.2.2.2.1 hB.2.2.2.2.2.2.1 hB.2.2.2.2.2.2.2 hI
    fun K k hk => (hw K).int K le_rfl k hk i

namespace RealEv

/-- `(d, a) ↦ (a, a + d)` or `(a - d, a)`. -/
def eS : ℤ × ℕ ≃ ℕ × ℕ where
  toFun x := (x.2 + (-x.1).toNat, x.2 + x.1.toNat)
  invFun y := ((y.2 : ℤ) - y.1, min y.1 y.2)
  left_inv := by rintro ⟨d, a⟩; ext <;> simp <;> omega
  right_inv := by rintro ⟨a, b⟩; ext <;> simp <;> omega
theorem rS_eq (F : FR) (d : ℤ) : rS F d = ∑' a : ℕ, cf F (eS (d, a)).1 (eS (d, a)).2 := by
  refine tsum_congr fun a => ?_
  split_ifs with hd
  · have : (-d).toNat = 0 := by omega
    simp [eS, this]
  · have : d.toNat = 0 := by omega
    simp [eS, this]
theorem Fld_sm (F : Fld) : Summable fun x : ℕ × ℕ => |cf F.1 x.1 x.2| := by
  have := F.2.2 1; simpa using this
/-- The value on the unit circle. -/
theorem ev_S (F : Fld) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑' x : ℕ × ℕ, (cf F.1 x.1 x.2 : ℂ) * (z ^ x.1 * z⁻¹ ^ x.2) = ∑' d : ℤ, (rS F.1 d : ℂ) * z ^ (-d) := by
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have hs : Summable fun x : ℕ × ℕ => (cf F.1 x.1 x.2 : ℂ) * (z ^ x.1 * z⁻¹ ^ x.2) := by
    refine Summable.of_norm_bounded (Fld_sm F) fun x => le_of_eq ?_
    simp [hz]
  have hs' : Summable fun y : ℤ × ℕ => (cf F.1 (eS y).1 (eS y).2 : ℂ) * (z ^ (eS y).1 * z⁻¹ ^ (eS y).2) := eS.summable_iff.2 hs
  rw [← eS.tsum_eq, hs'.tsum_prod]
  refine tsum_congr fun d => ?_
  rw [rS_eq, Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun a => ?_
  congr 1
  simp only [eS, Equiv.coe_fn_mk]
  rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ z0]
  congr 1; push_cast; omega

theorem ba_bd {q Z ν : ℝ} (h : Ra q Z ν) (x : BA (Mu Fld)) (he : Nq q Z ν x.e < ⊤) (hcs : Nq q Z ν x.cs < ⊤)
    (hA : x.All fun F => Nq q Z ν F < ⊤) {ep : Mu Fld} (hep : Nq q Z ν ep < ⊤)
    (hI : Nq q Z ν (x.e ^ 2 * (algebraMap ℝ (Mu Fld) (1 / 2) + x.bh)) ≤ 1 / 2) (i : Fin 7) : Bd q Z ν fun K => x.rows K ep i := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hA
  have he' := he
  have tI := Bd.tI h hI
  replace he := Bd.const he
  replace hcs := Bd.const hcs
  replace hep := Bd.const hep
  replace a1 := Bd.const a1
  replace a2 := Bd.const a2
  replace a3 := Bd.const a3
  replace a4 := Bd.const a4
  replace a5 := Bd.const a5
  replace a6 := Bd.const a6
  replace a7 := Bd.const a7
  replace a8 := Bd.const a8
  replace a9 := Bd.const a9
  replace a10 := Bd.const a10
  replace a11 := Bd.const a11
  replace a12 := Bd.const a12
  replace a13 := Bd.const a13
  replace a14 := Bd.const a14
  replace a15 := Bd.const a15
  replace a16 := Bd.const a16
  have hf : ∀ c, BP q Z ν fun _ => (BA.hf c : (Mu Fld)[X]) := fun c => by unfold BA.hf; bdt h
  have hf2 := hf (1 / 2)
  have hf4 := hf (1 / 4)
  have p1 : BP q Z ν fun _ => x.p1 := by unfold BA.p1; bdt h
  have p2 : BP q Z ν fun _ => x.p2 := by unfold BA.p2; bdt h
  have q1 : BP q Z ν fun _ => x.q1 := by unfold BA.q1; bdt h
  have q2 : BP q Z ν fun _ => x.q2 := by unfold BA.q2; bdt h
  have ro : BP q Z ν fun _ => x.ro := by unfold BA.ro; bdt h
  have Psq : BP q Z ν fun _ => x.Psq := by unfold BA.Psq; bdt h
  have yQ2 : BP q Z ν fun _ => x.yQ2 := by unfold BA.yQ2; bdt h
  have Q : BP q Z ν fun _ => x.Q := by unfold BA.Q; bdt h
  have VQ : BP q Z ν fun _ => x.VQ := by unfold BA.VQ; bdt h
  have hfκ := hf (Spin.j ^ 2 - 1)
  have hfj2 := hf (Spin.j ^ 2)
  have hfj := hf Spin.j
  have t : BP q Z ν fun _ => x.t := by unfold BA.t; bdt h
  have E : BP q Z ν fun _ => x.E := by unfold BA.E; bdt h
  have Z' : BP q Z ν fun _ => x.Z := by unfold BA.Z; bdt h
  have VP : BP q Z ν fun _ => x.VP := by unfold BA.VP; bdt h
  have Vy : BP q Z ν fun _ => x.Vy := by unfold BA.Vy; bdt h
  have S1 : BP q Z ν fun _ => x.S1 := by unfold BA.S1; bdt h
  have N : BP q Z ν fun _ => x.N := by unfold BA.N; bdt h
  have D : BP q Z ν fun _ => x.D := by unfold BA.D; bdt h
  have VN : BP q Z ν fun _ => x.VN := by unfold BA.VN; bdt h
  have VD : BP q Z ν fun _ => x.VD := by unfold BA.VD; bdt h
  have N2 : BP q Z ν fun _ => x.N2 := by unfold BA.N2; bdt h
  have sg : BP q Z ν fun _ => (IA.sg : (Mu Fld)[X]) := by unfold IA.sg; bdt h
  have Fs : BP q Z ν fun K => x.Fs K := by unfold BA.Fs; bdt h
  have Fsi : BP q Z ν fun K => x.Fsi K := by unfold BA.Fsi; bdt h
  have y : Bd q Z ν fun _ => x.y := by unfold BA.y; bdt h
  have r0 : BP q Z ν fun _ => x.rowr := by unfold BA.rowr; bdt h
  have r1 : BP q Z ν fun _ => x.rowα := by unfold BA.rowα; bdt h
  have r2 : BP q Z ν fun _ => x.rowVα := by unfold BA.rowVα; bdt h
  have r3 : BP q Z ν fun K => x.rowF K := by unfold BA.rowF; bdt h
  have r4 : BP q Z ν fun K => x.rowVF K := by unfold BA.rowVF; bdt h
  have r5 : BP q Z ν fun K => x.rowκ K := by unfold BA.rowκ; bdt h
  have r6 : BP q Z ν fun K => x.rowp K := by unfold BA.rowp; bdt h
  have m1 : BP q Z ν fun K => xp (-2 * X ^ 2 * (BA.hf (1 / 2) + C x.ka)) (tE K (-2 * x.e ^ 2 * (algebraMap ℝ (Mu Fld) (1 / 2) + x.ka))) := by
    bdt h
  have mr : Bd q Z ν fun K => x.mRi K := by
    unfold BA.mRi
    have h1 := BP.eval h Fs he
    have h2 := BP.eval h m1 he
    bdt h
  have h0 := BP.dval h 0 r0 he'
  have h1 := BP.dval h 0 r1 he'
  have h2 := BP.dval h 0 r2 he'
  have h3 := BP.dval h 3 r3 he'
  have h4 := BP.dval h 3 r4 he'
  have h5 := BP.dval h 2 r5 he'
  have h6' := BP.dval h 3 r6 he'
  have h6 : Bd q Z ν fun K => ep * dval 3 (x.rowp K) x.e - x.y * x.Xx ^ 2 * x.mRi K := by bdt h
  delta BA.rows
  exact vec7' h0 h1 h2 h3 h4 h5 h6 i

end RealEv

/-- The same on `S`: `|ζ| = 1`, `η = ζ⁻¹`. -/
theorem bdy_van {t q Z ν : ℝ} (h : Ra q Z ν) (hZ : 1 ≤ Z) (w : St) (hw : ∀ n, w.Sol t n) (B0 : ℝ≥0)
    (hB : w.ba.All (fun F => Nq q Z ν F ≤ B0)) (hI : Nq q Z ν (eps ^ 2 * (cF (1 / 2) + w.bhh)) ≤ 1 / 2) {μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ < ν)
    {z : ℂ} (hz : ‖z‖ = 1) (i : Fin 7) :
    Tendsto (fun K => (w.ba.map (ce μ z z⁻¹)).rows K (ce μ z z⁻¹ epr) i) atTop (𝓝 0) := by
  have hz1 : ‖z‖ ≤ Z := hz.trans_le hZ
  have hn1 : ‖z⁻¹‖ ≤ Z := by rw [norm_inv, hz, inv_one]; exact hZ
  have hzn : ‖z * z⁻¹‖ ≤ q := by rw [norm_mul, norm_inv, hz, inv_one, one_mul]; exact h.q1
  have key : ∀ x : BA (Mu Fld), x.e = eps → x.cs = csM → x.All (fun F => Nq q Z ν F ≤ B0) →
      Nq q Z ν (x.e ^ 2 * (algebraMap ℝ (Mu Fld) (1 / 2) + x.bh)) ≤ 1 / 2 → (∀ K, ∀ k < K, VS (PowerSeries.coeff k (x.rows K epr i))) →
      Tendsto (fun K => (x.map (ce μ z z⁻¹)).rows K (ce μ z z⁻¹ epr) i) atTop (𝓝 0) := by
    intro x e1 e2 hA hI' hs
    have fin : ∀ F, Nq q Z ν F ≤ B0 → Nq q Z ν F < ⊤ := fun F hF => hF.trans_lt ENNReal.coe_lt_top
    have hA' : x.All fun F => Nq q Z ν F < ⊤ := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hA
      exact ⟨fin _ a1, fin _ a2, fin _ a3, fin _ a4, fin _ a5, fin _ a6, fin _ a7, fin _ a8, fin _ a9, fin _ a10, fin _ a11, fin _ a12, fin _ a13,
        fin _ a14, fin _ a15, fin _ a16⟩
    have he : Nq q Z ν x.e < ⊤ := by rw [e1]; exact eps_mem h
    have hc : Nq q Z ν x.cs < ⊤ := by rw [e2]; exact csM_mem h
    have hb := ba_bd h x he hc hA' (epr_mem h) hI' i
    refine (tends h h0 hμ hz1 hn1 hzn _ hb fun K k hk => ?_).congr fun K => (ba_ce h h0 hμ.le hz1 hn1 hzn x ⟨he, hc, hA'⟩ (epr_mem h) K i).symm
    rw [ev_S _ hz]
    simp only [hs K k hk _, Complex.ofReal_zero, zero_mul, tsum_zero]
  refine key w.ba rfl rfl hB ?_ fun K k hk => (hw K).bdy K le_rfl k hk i
  rw [← K0_alg]; exact hI

namespace RealEv

/-! ### Restriction to `S` as a homomorphism -/

def W1 : Wgt ℤ ℝ where
  n _ a := |a|
  c _ := 1
  C _ := 1
  c_pos _ := zero_lt_one
  lo _ a := by rw [one_mul, Real.norm_eq_abs]
  hi _ a := by rw [one_mul, Real.norm_eq_abs]
  add _ a b := abs_add_le a b
  smul _ r a := by rw [smul_eq_mul, abs_mul]
  mul _ _ a b := (abs_mul a b).le
def phS : Fld →ₐ[ℝ] LA W1 := evF (LA.sgl (-1) 1) (LA.sgl 1 1)
theorem sgl_pow (i : ℤ) (n : ℕ) : (LA.sgl i 1 : LA W1) ^ n = LA.sgl (n * i) 1 := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ n ih => rw [pow_succ, ih, LA.sgl_mul, mul_one]; congr 1; push_cast; ring
def coL (d : ℤ) : LA W1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun := fun f => f.co d, map_add' := fun f g => rfl, map_smul' := fun c f => rfl } 1 fun f => by
    rw [one_mul, LA.norm_def]
    exact f.sm.le_tsum d fun j _ => abs_nonneg _
theorem phS_co (F : Fld) (d : ℤ) : (phS F).co d = rS F.1 d := by
  have h1 := ((evR_laws (B := LA W1) (LA.sgl (-1) 1) (LA.sgl 1 1)).2.2.2 F.1 F.2).of_norm
  have h2 : (phS F).co d = coL d (∑' q : ℕ × ℕ, cf F.1 q.1 q.2 • ((LA.sgl (-1) 1 : LA W1) ^ q.1 * LA.sgl 1 1 ^ q.2)) := rfl
  rw [h2, (coL d).map_tsum h1]
  have h3 : ∀ q : ℕ × ℕ, coL d (cf F.1 q.1 q.2 • ((LA.sgl (-1) 1 : LA W1) ^ q.1 * LA.sgl 1 1 ^ q.2)) =
      if d = (q.2 : ℤ) - q.1 then cf F.1 q.1 q.2 else 0 := fun q => by
    rw [sgl_pow, sgl_pow, LA.sgl_mul, map_smul, smul_eq_mul, show (q.1 : ℤ) * -1 + q.2 * 1 = (q.2 : ℤ) - q.1 by ring, show (1:ℝ) * 1 = 1 by norm_num]
    have h4 : coL d (LA.sgl ((q.2 : ℤ) - q.1) 1) = if d = (q.2 : ℤ) - q.1 then (1:ℝ) else 0 := by
      show (LA.sgl ((q.2 : ℤ) - q.1) (1:ℝ) : LA W1).co d = _
      simp only [LA.sgl]
      split_ifs <;> rfl
    rw [h4]; split_ifs <;> simp
  rw [tsum_congr h3, rS_eq]
  have hi : Function.Injective fun a : ℕ => eS (d, a) := fun a b h => (Prod.mk.inj (eS.injective h)).2
  rw [← hi.tsum_eq]
  · refine tsum_congr fun a => ?_
    rw [ite_eq_left]
    simp only [eS, Equiv.coe_fn_mk]; push_cast; omega
  · rintro ⟨a, b⟩ hq
    have h4 : d = (b : ℤ) - a := by
      by_contra h; simp [h] at hq
    refine ⟨min a b, ?_⟩
    simp only [eS, Equiv.coe_fn_mk, Prod.mk.injEq]; omega
theorem VS_iff (F : Fld) : VS F ↔ phS F = 0 :=
  ⟨fun h => LA.ext' fun d => (phS_co F d).trans (h d), fun h d => by rw [← phS_co, h]; rfl⟩
theorem phS_eq {F G : Fld} (h : ∀ d, rS F.1 d = rS G.1 d) : phS F = phS G := LA.ext' fun d => by rw [phS_co, phS_co, h]
/-- The same for series in `μ`. -/
def pS : Mu Fld →ₐ[ℝ] Mu (LA W1) := PowerSeries.mapAlgHom phS
theorem pS_co (F : Mu Fld) (k : ℕ) : PowerSeries.coeff k (pS F) = phS (PowerSeries.coeff k F) := PowerSeries.coeff_map _ _ _
theorem VS_of_eq {F G : Mu Fld} (h : pS F = pS G) (k : ℕ) (hG : VS (PowerSeries.coeff k G)) : VS (PowerSeries.coeff k F) := by
  rw [VS_iff, ← pS_co, h, pS_co]; exact (VS_iff _).1 hG

/-! ### Representatives without mixed terms -/

def nrR (F : FR) : FR := mkF fun a b => if a = 0 then rS F b else if b = 0 then rS F (-(a:ℤ)) else 0
theorem rS_far {F : FR} {m : ℕ} (hm : ∀ a b, a + 2 * m < b ∨ b + 2 * m < a → cf F a b = 0) (d : ℤ) (hd : 2 * m < d.natAbs) : rS F d = 0 := by
  rw [rS_eq]
  refine (tsum_congr fun a => hm _ _ ?_).trans tsum_zero
  simp only [eS, Equiv.coe_fn_mk]; omega
theorem nr_fin {F : FR} (hF : FinE F) : FinE (nrR F) := by
  obtain ⟨⟨m, hm⟩, -⟩ := hF
  have h0 : ∀ a b, 2 * m < a ∨ 2 * m < b → cf (nrR F) a b = 0 := fun a b h => by
    rw [nrR, cf_mkF]
    split_ifs with h1 h2
    · exact rS_far hm _ (by omega)
    · exact rS_far hm _ (by omega)
    · rfl
  refine ⟨⟨m, fun a b h => ?_⟩, fun Z => ?_⟩
  · by_cases h1 : 2 * m < a ∨ 2 * m < b
    · exact h0 a b h1
    · omega
  · refine summable_of_ne_finset_zero (s := Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1)) fun x hx => ?_
    rw [h0 x.1 x.2, abs_zero, zero_mul]
    simp only [Finset.mem_product, Finset.mem_range] at hx; omega
def nr (F : Fld) : Fld := ⟨nrR F.1, nr_fin F.2⟩
theorem nr_z (F : Fld) (d : ℤ) : cf (nr F).1 (eS (d, 0)).1 (eS (d, 0)).2 = rS F.1 d := by
  have e : eS (d, 0) = ((-d).toNat, d.toNat) := by simp [eS]
  rw [e]
  show cf (nrR F.1) (-d).toNat d.toNat = _
  rw [nrR, cf_mkF]
  rcases le_or_gt 0 d with h | h
  · rw [ite_eq_left (by omega), Int.toNat_of_nonneg h]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Int.toNat_of_nonneg (by omega), neg_neg]
theorem nr_s (F : Fld) (d : ℤ) (a : ℕ) (ha : a ≠ 0) : cf (nr F).1 (eS (d, a)).1 (eS (d, a)).2 = 0 := by
  have e : eS (d, a) = (a + (-d).toNat, a + d.toNat) := rfl
  rw [e]
  show cf (nrR F.1) (a + (-d).toNat) (a + d.toNat) = 0
  rw [nrR, cf_mkF, ite_eq_right (by omega), ite_eq_right (by omega)]
theorem nr_rS (F : Fld) (d : ℤ) : rS (nr F).1 d = rS F.1 d := by
  rw [rS_eq, tsum_eq_single 0 fun a ha => nr_s F d a ha, nr_z]
theorem Sym_rS {F : Fld} (h : Sym F) : (∀ d, rS F.1 d = rS F.1 (-d)) ∧ ∀ d, Odd d → rS F.1 d = 0 := by
  constructor
  · intro d
    rw [rS_eq, rS_eq]
    refine tsum_congr fun a => ?_
    rw [h.1]; simp only [eS, Equiv.coe_fn_mk, neg_neg]
  · intro d hd
    rw [rS_eq]
    refine (tsum_congr fun a => h.2 _ _ ?_).trans tsum_zero
    simp only [eS, Equiv.coe_fn_mk]
    rw [Int.odd_iff] at hd; rw [Nat.odd_iff]; omega
theorem nr_sym {F : Fld} (h : Sym F) : Sym (nr F) := by
  obtain ⟨h1, h2⟩ := Sym_rS h
  constructor
  · intro a b
    show cf (nrR F.1) a b = cf (nrR F.1) b a
    rw [nrR, cf_mkF, cf_mkF]
    split_ifs with h3 h4 h4
    · rw [h3, h4]
    · rw [h1]
    · rw [h1, neg_neg]
    · rfl
  · intro a b hab
    show cf (nrR F.1) a b = 0
    rw [nrR, cf_mkF]
    rw [Nat.odd_iff] at hab
    split_ifs with h3 h4
    · exact h2 _ (by rw [Int.odd_iff]; omega)
    · exact h2 _ (by rw [Int.odd_iff]; omega)
    · rfl
theorem nr_pS (F : Mu Fld) : pS (mc nr F) = pS F := PowerSeries.ext fun k => by
  rw [pS_co, pS_co, coeff_mc]; exact phS_eq (nr_rS _)
theorem nr_Nq (F : Mu Fld) (q Z ν : ℝ) : Nq q Z ν (mc nr F) = ∑' x : ℕ × ℤ, ENNReal.ofReal (ν ^ x.1 * |rS (PowerSeries.coeff x.1 F).1 x.2| * Z ^ x.2.natAbs) := by
  rw [Nq_eq, ENNReal.tsum_prod', ENNReal.tsum_prod']
  refine tsum_congr fun k => ?_
  rw [← eS.tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun d => ?_
  rw [tsum_eq_single 0]
  · have e : cc (mc nr F) (k, eS (d, 0)) = rS (PowerSeries.coeff k F).1 d := by
      simp only [cc, coeff_mc]; exact nr_z _ _
    rw [e]
    congr 1
    have e1 : min (eS (d, 0)).1 (eS (d, 0)).2 = 0 := by simp only [eS, Equiv.coe_fn_mk]; omega
    have e2 : (eS (d, 0)).1 - (eS (d, 0)).2 + ((eS (d, 0)).2 - (eS (d, 0)).1) = d.natAbs := by simp only [eS, Equiv.coe_fn_mk]; omega
    simp only [wt, e1, e2, pow_zero, one_mul]; ring
  · intro a ha
    have e : cc (mc nr F) (k, eS (d, a)) = 0 := by
      simp only [cc, coeff_mc]; exact nr_s _ _ _ ha
    rw [e, abs_zero, zero_mul, ENNReal.ofReal_zero]

end RealEv

/-- `X` and `rr` occur only through their values on `S`; choose representatives with small norm. -/
theorem normal_rep (t : ℝ) (w : St) (hw : ∀ n, w.Sol t n) : ∃ X' r' : Mu Fld, (∀ n, St.Sol t { w with Xs := X', rr := r' } n) ∧
    (∀ k d, rS (PowerSeries.coeff k X').1 d = rS (PowerSeries.coeff k w.Xs).1 d ∧ rS (PowerSeries.coeff k r').1 d = rS (PowerSeries.coeff k w.rr).1 d) ∧
    (∀ k a b, 0 < a → 0 < b → cf (PowerSeries.coeff k X').1 a b = 0 ∧ cf (PowerSeries.coeff k r').1 a b = 0) ∧
    ∀ q Z ν : ℝ, 1 ≤ q → 0 < Z → 0 ≤ ν → Nq q Z ν X' ≤ ∑' x : ℕ × ℤ, ENNReal.ofReal (ν ^ x.1 * |rS (PowerSeries.coeff x.1 w.Xs).1 x.2| * Z ^ x.2.natAbs) ∧
      Nq q Z ν r' ≤ ∑' x : ℕ × ℤ, ENNReal.ofReal (ν ^ x.1 * |rS (PowerSeries.coeff x.1 w.rr).1 x.2| * Z ^ x.2.natAbs) := by
  have mix : ∀ (F : Fld) (a b : ℕ), 0 < a → 0 < b → cf (nr F).1 a b = 0 := fun F a b ha hb => by
    show cf (nrR F.1) a b = 0
    rw [nrR, cf_mkF, ite_eq_right ha.ne', ite_eq_right hb.ne']
  refine ⟨mc nr w.Xs, mc nr w.rr, fun n => ?_, fun k d => ?_, fun k a b ha hb => ?_, fun q Z ν _ _ _ => ⟨(nr_Nq _ _ _ _).le, (nr_Nq _ _ _ _).le⟩⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hw n
    refine ⟨⟨fun k hk => ?_, h2, h3⟩, h4, fun K hK k hk i => ?_, fun k hk => ?_⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1 k hk
      refine ⟨a1, a2, a3, a4, a5, ?_, ?_⟩
      · show Sym (PowerSeries.coeff k (mc nr w.Xs))
        rw [coeff_mc]; exact nr_sym a6
      · show Sym (PowerSeries.coeff k (mc nr w.rr))
        rw [coeff_mc]; exact nr_sym a7
    · refine VS_of_eq ?_ k (h5 K hK k hk i)
      have key : (St.ba { w with Xs := mc nr w.Xs, rr := mc nr w.rr }).map pS = w.ba.map pS := by
        simp only [BA.map, St.ba, nr_pS]; rfl
      rw [← BA.rows_map pS, ← BA.rows_map pS, key]
    · refine VS_of_eq ?_ k (h6 k hk)
      show pS (mc V w.ch - cF (1 / 2) * mu * mc nr w.Xs) = _
      rw [map_sub, map_sub, map_mul, map_mul _ _ w.Xs, nr_pS]
  · rw [coeff_mc, coeff_mc]; exact ⟨nr_rS _ _, nr_rS _ _⟩
  · rw [coeff_mc, coeff_mc]; exact ⟨mix _ _ _ ha hb, mix _ _ _ ha hb⟩

/-- `ζ = z + i ϖ`. -/
def zt (p : Pt) : ℂ := ⟨p.2, Real.sqrt p.1⟩

namespace RealEv

open private modes_sum modes_one modes_Em from KerrSource.Analysis.Harmonics

/-- **Termwise derivatives.** -/
theorem ce_deriv {q Z ν r μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) (hr : 0 < r) (hq : r ^ 2 ≤ q) (hZ : r ≤ Z) {F : Mu Fld} (hF : Nq q Z ν F < ⊤)
    {p : ℂ × ℂ} (h1 : ‖p.1‖ < r) (h2 : ‖p.2‖ < r) :
    HasFDerivAt (𝕜 := ℂ) (fun x : ℂ × ℂ => ce μ x.1 x.2 F)
      (ce μ p.1 p.2 (mc Dz F) • ContinuousLinearMap.fst ℂ ℂ ℂ + ce μ p.1 p.2 (mc Dn F) • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  have hν : 0 ≤ ν := h0.trans hμ
  have hq0 : 0 ≤ q := (sq_nonneg r).trans hq
  have hZ0 : 0 ≤ Z := hr.le.trans hZ
  let A : I3 → ℂ := fun x => ((μ ^ x.1 * cc F x : ℝ) : ℂ)
  have hA : Summable fun x : I3 => ‖A x‖ * r ^ (x.2.1 + x.2.2) := by
    rw [Nq_eq] at hF
    refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_) (ENNReal.summable_toReal hF.ne)
    rw [ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (wt_nn hq0 hZ0 hν x))]
    simp only [A, wt]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
    have e : r ^ (x.2.1 + x.2.2) = (r ^ 2) ^ min x.2.1 x.2.2 * r ^ ((x.2.1 - x.2.2) + (x.2.2 - x.2.1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [e]
    have a1 : (r ^ 2) ^ min x.2.1 x.2.2 ≤ q ^ min x.2.1 x.2.2 := pow_le_pow_left₀ (sq_nonneg r) hq _
    have a2 : r ^ ((x.2.1 - x.2.2) + (x.2.2 - x.2.1)) ≤ Z ^ ((x.2.1 - x.2.2) + (x.2.2 - x.2.1)) := pow_le_pow_left₀ hr.le hZ _
    have a3 : μ ^ x.1 ≤ ν ^ x.1 := pow_le_pow_left₀ h0 hμ _
    calc μ ^ x.1 * |cc F x| * ((r ^ 2) ^ min x.2.1 x.2.2 * r ^ ((x.2.1 - x.2.2) + (x.2.2 - x.2.1)))
        ≤ ν ^ x.1 * |cc F x| * (q ^ min x.2.1 x.2.2 * Z ^ ((x.2.1 - x.2.2) + (x.2.2 - x.2.1))) := by gcongr
      _ = _ := by ring
  obtain ⟨c', b1, b2⟩ := exists_between (max_lt h1 h2)
  have hc0 : 0 < c' := ((norm_nonneg _).trans (le_max_left _ _)).trans_lt b1
  have hd : 0 < r - c' := by linarith
  have hbox : ∀ x ∈ Metric.ball (0 : ℂ × ℂ) c', ‖x.1‖ ≤ c' ∧ ‖x.2‖ ≤ c' := fun x hx => by
    rw [mem_ball_zero_iff] at hx
    exact ⟨(norm_fst_le x).trans hx.le, (norm_snd_le x).trans hx.le⟩
  have hp' : p ∈ Metric.ball (0 : ℂ × ℂ) c' := by rw [mem_ball_zero_iff, Prod.norm_def]; exact b1
  have mle : ∀ x ∈ Metric.ball (0 : ℂ × ℂ) c', ∀ i j : ℕ, ‖x.1 ^ i * x.2 ^ j‖ ≤ c' ^ (i + j) := fun x hx i j => by
    rw [norm_mul, norm_pow, norm_pow, pow_add]
    have := hbox x hx
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) this.1 _) (pow_le_pow_left₀ (norm_nonneg _) this.2 _) (by positivity) (by positivity)
  let f1 : I3 → ℂ × ℂ → ℂ := fun q x => A q * (q.2.1 * (x.1 ^ (q.2.1 - 1) * x.2 ^ q.2.2))
  let f2 : I3 → ℂ × ℂ → ℂ := fun q x => A q * (q.2.2 * (x.1 ^ q.2.1 * x.2 ^ (q.2.2 - 1)))
  have c1 : ∀ q, ∀ x ∈ Metric.ball (0 : ℂ × ℂ) c', ‖f1 q x‖ ≤ ‖A q‖ * r ^ (q.2.1 + q.2.2) / (r - c') := by
    intro q x hx
    rw [norm_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (mle x hx _ _) (by positivity)).trans (ExB.Ev_pow_pred hc0 b2 _ _)
  have c2 : ∀ q, ∀ x ∈ Metric.ball (0 : ℂ × ℂ) c', ‖f2 q x‖ ≤ ‖A q‖ * r ^ (q.2.1 + q.2.2) / (r - c') := by
    intro q x hx
    rw [norm_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (mle x hx _ _) (by positivity)).trans ?_
    rw [add_comm q.2.1, add_comm q.2.1]
    exact ExB.Ev_pow_pred hc0 b2 _ _
  have hu := hA.div_const (r - c')
  have s1 : Summable fun q => f1 q p := Summable.of_norm_bounded hu fun q => c1 q p hp'
  have s2 : Summable fun q => f2 q p := Summable.of_norm_bounded hu fun q => c2 q p hp'
  have e1 : ∑' q, f1 q p = ce μ p.1 p.2 (mc Dz F) := by
    have hi : Function.Injective fun q : I3 => (q.1, q.2.1 + 1, q.2.2) := fun p q hpq => by
      simp only [Prod.mk.injEq, add_left_inj] at hpq
      exact Prod.ext hpq.1 (Prod.ext hpq.2.1 hpq.2.2)
    rw [ce_eq, ← hi.tsum_eq]
    · refine tsum_congr fun q => ?_
      have : cc (mc Dz F) q = (q.2.1 + 1) * cc F (q.1, q.2.1 + 1, q.2.2) := by
        simp only [cc, coeff_mc]; show cf (DzR _) _ _ = _; rw [DzR, cf_mkF]
      simp only [f1, A, mo, this, Nat.add_sub_cancel]
      push_cast; ring
    · rintro ⟨k, i, j⟩ hq
      cases i with
      | zero => simp [f1] at hq
      | succ i => exact ⟨(k, i, j), rfl⟩
  have e2 : ∑' q, f2 q p = ce μ p.1 p.2 (mc Dn F) := by
    have hi : Function.Injective fun q : I3 => (q.1, q.2.1, q.2.2 + 1) := fun p q hpq => by
      simp only [Prod.mk.injEq, add_left_inj] at hpq
      exact Prod.ext hpq.1 (Prod.ext hpq.2.1 hpq.2.2)
    rw [ce_eq, ← hi.tsum_eq]
    · refine tsum_congr fun q => ?_
      have : cc (mc Dn F) q = (q.2.2 + 1) * cc F (q.1, q.2.1, q.2.2 + 1) := by
        simp only [cc, coeff_mc]; show cf (DnR _) _ _ = _; rw [DnR, cf_mkF]
      simp only [f2, A, mo, this, Nat.add_sub_cancel]
      push_cast; ring
    · rintro ⟨k, i, j⟩ hq
      cases j with
      | zero => simp [f2] at hq
      | succ j => exact ⟨(k, i, j), rfl⟩
  have e0 : (fun x : ℂ × ℂ => ce μ x.1 x.2 F) = fun x => ∑' q, A q * (x.1 ^ q.2.1 * x.2 ^ q.2.2) := by
    funext x; rfl
  have s0 : Summable fun q => A q * (p.1 ^ q.2.1 * p.2 ^ q.2.2) := by
    refine Summable.of_norm_bounded hA fun q => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((mle p hp' _ _).trans (pow_le_pow_left₀ hc0.le b2.le _)) (norm_nonneg _)
  have key := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (f := fun q (x : ℂ × ℂ) => A q * (x.1 ^ q.2.1 * x.2 ^ q.2.2))
    (f' := fun q x => f1 q x • ContinuousLinearMap.fst ℂ ℂ ℂ + f2 q x • ContinuousLinearMap.snd ℂ ℂ ℂ)
    (hu.add hu) Metric.isOpen_ball (convex_ball (0 : ℂ × ℂ) c').isPreconnected
    (fun q x _ => ?_) (fun q x hx => ?_) hp' s0 hp'
  · rw [Summable.tsum_add (s1.smul_const _) (s2.smul_const _), s1.tsum_smul_const, s2.tsum_smul_const, e1, e2] at key
    rw [e0]; exact key
  · have h1 : HasFDerivAt (fun x : ℂ × ℂ => x.1 ^ q.2.1) ((q.2.1 * x.1 ^ (q.2.1 - 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ) x :=
      (hasDerivAt_pow q.2.1 x.1).comp_hasFDerivAt x hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : ℂ × ℂ => x.2 ^ q.2.2) ((q.2.2 * x.2 ^ (q.2.2 - 1)) • ContinuousLinearMap.snd ℂ ℂ ℂ) x :=
      (hasDerivAt_pow q.2.2 x.2).comp_hasFDerivAt x hasFDerivAt_snd
    refine ((h1.mul h2).const_mul (A q)).congr_fderiv ?_
    simp only [f1, f2]
    module
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans (c1 q x hx)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans (c2 q x hx)

/-- The value at the point `p`. -/
def EE (μ : ℝ) (G : Mu Fld) (p : Pt) : ℂ := ce μ (zt p) (starRingEnd ℂ (zt p)) G

theorem zt_eq (p : Pt) : zt p = p.2 + Complex.I * Real.sqrt p.1 := by
  apply Complex.ext <;> simp [zt]
theorem ztc_eq (p : Pt) : starRingEnd ℂ (zt p) = p.2 - Complex.I * Real.sqrt p.1 := by
  apply Complex.ext <;> simp [zt]
theorem zt_norm {p : Pt} (hp : 0 ≤ p.1) : ‖zt p‖ ^ 2 = p.1 + p.2 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [zt]; rw [Real.mul_self_sqrt hp]; ring
theorem zt_lt {p : Pt} (hp : 0 ≤ p.1) (h : p.1 + p.2 ^ 2 < 3 / 2) : ‖zt p‖ < 3 / 2 := by
  have := zt_norm hp
  nlinarith [norm_nonneg (zt p)]
theorem ztc_lt {p : Pt} (hp : 0 ≤ p.1) (h : p.1 + p.2 ^ 2 < 3 / 2) : ‖starRingEnd ℂ (zt p)‖ < 3 / 2 := by
  rw [RCLike.norm_conj]; exact zt_lt hp h

section

variable {q Z ν μ : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ ν) (hq : 9 / 4 ≤ q) (hZ : 3 / 2 ≤ Z) {G : Mu Fld} (hG : Nq q Z ν G < ⊤)
  {p : Pt} (hp : 0 ≤ p.1) (h : p.1 + p.2 ^ 2 < 3 / 2)
include h0 hμ hq hZ hG hp h

theorem EE_fd : HasFDerivAt (𝕜 := ℂ) (fun x : ℂ × ℂ => ce μ x.1 x.2 G)
    (EE μ (mc Dz G) p • ContinuousLinearMap.fst ℂ ℂ ℂ + EE μ (mc Dn G) p • ContinuousLinearMap.snd ℂ ℂ ℂ) (zt p, starRingEnd ℂ (zt p)) := by
  have hr : (3 / 2 : ℝ) ^ 2 ≤ q := by linarith
  have k1 : ‖((zt p, starRingEnd ℂ (zt p)) : ℂ × ℂ).1‖ < 3 / 2 := zt_lt hp h
  have k2 : ‖((zt p, starRingEnd ℂ (zt p)) : ℂ × ℂ).2‖ < 3 / 2 := ztc_lt hp h
  have := ce_deriv (F := G) (p := (zt p, starRingEnd ℂ (zt p))) h0 hμ (by norm_num) hr hZ hG k1 k2
  simpa only [EE] using this
/-- `∂_z = D_ζ + D_η`. -/
theorem EE_dz : HasDerivAt (fun t => EE μ G (p.1, t)) (EE μ (mc Dz G) p + EE μ (mc Dn G) p) p.2 := by
  have a : HasDerivAt (fun t : ℝ => ((t : ℂ) + Complex.I * Real.sqrt p.1, (t : ℂ) - Complex.I * Real.sqrt p.1)) ((1 : ℂ), (1 : ℂ)) p.2 :=
    ((Complex.ofRealCLM.hasDerivAt (x := p.2)).add_const _).prodMk ((Complex.ofRealCLM.hasDerivAt (x := p.2)).sub_const _)
  have b := EE_fd h0 hμ hq hZ hG hp h
  rw [ztc_eq, zt_eq] at b
  have c := (b.restrictScalars ℝ).comp_hasDerivAt p.2 a
  refine (c.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp
  · simp only [EE, ztc_eq, Function.comp]; simp only [zt_eq]
/-- `2 ϖ ∂_y = i (D_ζ - D_η)`. -/
theorem EE_dy (hp' : 0 < p.1) :
    HasDerivAt (fun t => EE μ G (t, p.2)) (Complex.I / (2 * Real.sqrt p.1) * (EE μ (mc Dz G) p - EE μ (mc Dn G) p)) p.1 := by
  have s : HasDerivAt (fun t : ℝ => ((Real.sqrt t : ℝ) : ℂ)) ((1 / (2 * Real.sqrt p.1) : ℝ) : ℂ) p.1 := (Real.hasDerivAt_sqrt hp'.ne').ofReal_comp
  have a : HasDerivAt (fun t : ℝ => ((p.2 : ℂ) + Complex.I * Real.sqrt t, (p.2 : ℂ) - Complex.I * Real.sqrt t))
      (Complex.I * ((1 / (2 * Real.sqrt p.1) : ℝ) : ℂ), -(Complex.I * ((1 / (2 * Real.sqrt p.1) : ℝ) : ℂ))) p.1 :=
    ((s.const_mul Complex.I).const_add _).prodMk ((s.const_mul Complex.I).const_sub _)
  have b := EE_fd h0 hμ hq hZ hG hp h
  rw [ztc_eq, zt_eq] at b
  have c := (b.restrictScalars ℝ).comp_hasDerivAt p.1 a
  refine (c.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  · simp; ring
  · simp only [EE, ztc_eq, Function.comp]; simp only [zt_eq]
/-- Continuity up to the axis. -/
theorem EE_ct : ContinuousAt (fun t => EE μ G (t, p.2)) p.1 := by
  have b := (EE_fd h0 hμ hq hZ hG hp h).continuousAt
  have a : ContinuousAt (fun t : ℝ => (zt (t, p.2), starRingEnd ℂ (zt (t, p.2)))) p.1 := by
    simp only [ztc_eq]; simp only [zt_eq]
    fun_prop
  exact ContinuousAt.comp (f := fun t : ℝ => (zt (t, p.2), starRingEnd ℂ (zt (t, p.2)))) (g := fun x : ℂ × ℂ => ce μ x.1 x.2 G) b a

end

end RealEv

namespace RealEv

open private modes_sum modes_one modes_Em from KerrSource.Analysis.Harmonics

theorem cf_ze (F : FR) (a b : ℕ) : cf (zeR * F) a b = if a = 0 then 0 else cf F (a - 1) b := by
  have : zeR = PowerSeries.C PowerSeries.X := by
    refine FR.ext fun a b => ?_
    rw [zeR, cf_mkF, cf, PowerSeries.coeff_C]
    by_cases hb : b = 0 <;> simp [hb, PowerSeries.coeff_X]
  rw [this, cf, PowerSeries.coeff_C_mul]
  cases a with
  | zero => simp
  | succ a => rw [PowerSeries.coeff_succ_X_mul]; simp [cf]
theorem cf_et (F : FR) (a b : ℕ) : cf (etR * F) a b = if b = 0 then 0 else cf F a (b - 1) := by
  have : etR = PowerSeries.X := by
    refine FR.ext fun a b => ?_
    rw [etR, cf_mkF, cf, PowerSeries.coeff_X]
    by_cases hb : b = 1 <;> simp [hb, PowerSeries.coeff_one]
  rw [this, cf]
  cases b with
  | zero => simp
  | succ b => rw [PowerSeries.coeff_succ_X_mul]; simp [cf]
/-- `(η - ζ) dv G = G` for antisymmetric `G`. -/
theorem dv_mul (G : FR) (hG : ∀ a b, cf G a b = -cf G b a) : (etR - zeR) * dvR G = G := by
  refine FR.ext fun a b => ?_
  rw [sub_mul, cf_sub, cf_et, cf_ze]
  have hd : cf G a a = 0 := by have := hG a a; linarith
  rcases a with _ | a <;> rcases b with _ | b
  · simp [hd]
  · simp only [cf_dv]
    have := hG 0 (b + 1)
    simp; linarith
  · simp only [cf_dv]
    have := hG 0 (a + 1)
    simp; linarith
  · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, cf_dv]
    rw [show a + 1 + b + 1 = a + (b + 1) + 1 by ring]
    rcases lt_trichotomy a b with h | h | h
    · rw [min_eq_left (show a + 1 ≤ b by omega), min_eq_left (show a ≤ b + 1 by omega), Finset.sum_range_succ _ (a + 1),
        show a + (b + 1) + 1 - (a + 1) = b + 1 by omega, hG (b + 1) (a + 1)]
      ring
    · subst h
      rw [min_eq_right (show a ≤ a + 1 by omega), min_eq_left (show a ≤ a + 1 by omega), hd]; ring
    · rw [min_eq_right (show b ≤ a + 1 by omega), min_eq_right (show b + 1 ≤ a by omega), Finset.sum_range_succ _ (b + 1),
        show a + (b + 1) + 1 - (b + 1) = a + 1 by omega, hG (b + 1) (a + 1)]
      ring

theorem mc_V (F : Mu Fld) : mc V F = K0 ze * mc Dz F := by
  refine PowerSeries.ext fun k => Subtype.ext (FR.ext fun a b => ?_)
  rw [K0, PowerSeries.coeff_C_mul, coeff_mc, coeff_mc, Subalgebra.coe_mul]
  show cf (VR _) a b = cf (zeR * DzR _) a b
  rw [cf_ze, VR, cf_mkF]
  rcases a with _ | a
  · simp
  · simp [DzR]
theorem mc_dY (F : Mu Fld) (hs : ∀ k, Sym (PowerSeries.coeff k F)) : (K0 et + (-1 : ℝ) • K0 ze) * mc dY F = mc Dz F + (-1 : ℝ) • mc Dn F := by
  refine PowerSeries.ext fun k => Subtype.ext ?_
  have e : (K0 et + (-1 : ℝ) • K0 ze : Mu Fld) = K0 (et - ze) := by
    rw [K0, K0, K0, map_sub, neg_smul, one_smul]; ring
  rw [e, K0, PowerSeries.coeff_C_mul, coeff_mc, map_add, PowerSeries.coeff_smul, coeff_mc, coeff_mc, neg_smul, one_smul, ← sub_eq_add_neg]
  refine dv_mul _ fun a b => ?_
  show cf (DzR _ - DnR _) a b = -cf (DzR _ - DnR _) b a
  rw [cf_sub, cf_sub, DzR, DnR, cf_mkF, cf_mkF, cf_mkF, cf_mkF, (hs k).1 (a + 1) b, (hs k).1 a (b + 1)]
  ring
theorem mc_comm (F : Mu Fld) : mc Dz (mc Dn F) = mc Dn (mc Dz F) := by
  refine PowerSeries.ext fun k => Subtype.ext (FR.ext fun a b => ?_)
  simp only [coeff_mc]
  show cf (DzR (DnR _)) a b = cf (DnR (DzR _)) a b
  simp only [DzR, DnR, cf_mkF]; ring
theorem mc_La (n : ℕ) (F : Mu Fld) : mc (La n) F = (4 : ℝ) • mc Dz (mc Dn F) + (2 * ((n:ℝ) - 2)) • mc dY F := by
  refine PowerSeries.ext fun k => ?_
  simp [La]

theorem ce_smul (μ : ℝ) (z n : ℂ) (c : ℝ) (F : Mu Fld) : ce μ z n (c • F) = c * ce μ z n F := by
  rw [ce_eq, ce_eq, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have : cc (c • F) x = c * cc F x := by simp only [cc, PowerSeries.coeff_smul]; exact cf_smul _ _ _ _
  rw [this]; push_cast; ring
theorem ce_conj (μ : ℝ) (z n : ℂ) (F : Mu Fld) : starRingEnd ℂ (ce μ z n F) = ce μ (starRingEnd ℂ z) (starRingEnd ℂ n) F := by
  rw [ce_eq, ce_eq, Complex.conj_tsum]
  refine tsum_congr fun x => ?_
  simp [mo]
/-- Exchange of `ζ` and `η`. -/
def sw : I3 ≃ I3 := (Equiv.refl ℕ).prodCongr (Equiv.prodComm ℕ ℕ)
theorem ce_swap (μ : ℝ) (z n : ℂ) (F G : Mu Fld) (h : ∀ k a b, cc F (k, a, b) = cc G (k, b, a)) : ce μ z n F = ce μ n z G := by
  rw [ce_eq, ce_eq, ← sw.tsum_eq]
  refine tsum_congr fun ⟨k, a, b⟩ => ?_
  show (cc F (k, b, a) : ℂ) * mo μ z n (k, b, a) = cc G (k, a, b) * mo μ n z (k, a, b)
  rw [h]; simp only [mo]; ring
theorem EE_conj (μ : ℝ) (F : Mu Fld) (hs : ∀ k, Sym (PowerSeries.coeff k F)) (p : Pt) :
    starRingEnd ℂ (EE μ (mc Dz F) p) = EE μ (mc Dn F) p := by
  rw [EE, ce_conj, Complex.conj_conj]
  refine ce_swap _ _ _ _ _ fun k a b => ?_
  simp only [cc, coeff_mc]
  show cf (DzR _) a b = cf (DnR _) b a
  rw [DzR, DnR, cf_mkF, cf_mkF, (hs k).1]

theorem Nq_mono {q Z q' Z' ν : ℝ} (h1 : 0 ≤ q') (h2 : q' ≤ q) (h3 : 0 ≤ Z') (h4 : Z' ≤ Z) (hν : 0 ≤ ν) (F : Mu Fld) :
    Nq q' Z' ν F ≤ Nq q Z ν F := by
  rw [Nq_eq, Nq_eq]
  refine ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  unfold wt
  have hq := h1.trans h2
  gcongr
theorem Nq_K0 {q Z ν : ℝ} (hq : 0 ≤ q) (hZ : 0 ≤ Z) (hν : 0 ≤ ν) (f : Fld) : Nq q Z ν (K0 f) < ⊤ := by
  have hw := wt_nn hq hZ hν
  rw [Nq_eq]
  have hs : Summable fun x : I3 => |cc (K0 f) x| * wt q Z ν x := by
    have h1 := f.2.2 (max q (max Z 1))
    have hM : 1 ≤ max q (max Z 1) := (le_max_right _ _).trans (le_max_right _ _)
    refine (Function.Injective.summable_iff (g := fun y : ℕ × ℕ => ((0, y) : I3)) (fun a b h => (Prod.mk.inj h).2) ?_).1 ?_
    · rintro ⟨k, y⟩ hy
      have : k ≠ 0 := by rintro rfl; exact hy ⟨y, rfl⟩
      simp [cc_K0, this]
    · refine Summable.of_nonneg_of_le (fun y => mul_nonneg (abs_nonneg _) (hw _)) (fun y => ?_) h1
      simp only [Function.comp, cc_K0, wt, if_true, pow_zero, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc q ^ min y.1 y.2 * Z ^ (y.1 - y.2 + (y.2 - y.1))
          ≤ max q (max Z 1) ^ min y.1 y.2 * max q (max Z 1) ^ (y.1 - y.2 + (y.2 - y.1)) := by
            gcongr
            · exact le_max_left _ _
            · exact (le_max_left _ _).trans (le_max_right _ _)
        _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hM (by omega)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (abs_nonneg _) (hw x)) hs]
  exact ENNReal.ofReal_lt_top
theorem ce_K0 (μ : ℝ) (z n : ℂ) : ce μ z n (K0 ze) = z ∧ ce μ z n (K0 et) = n := by
  constructor
  · rw [ce_eq, tsum_eq_single (0, 1, 0)]
    · simp [cc_K0, mo, ze, zeR]
    · rintro ⟨k, a, b⟩ hx
      have : cc (K0 ze) (k, a, b) = 0 := by
        rw [cc_K0]
        show (if k = 0 then cf zeR a b else 0) = 0
        rw [zeR, cf_mkF]
        split_ifs with h1 h2
        · exact absurd (by rw [h1, h2.1, h2.2]) hx
        · rfl
        · rfl
      rw [this]; simp
  · rw [ce_eq, tsum_eq_single (0, 0, 1)]
    · simp [cc_K0, mo, et, etR]
    · rintro ⟨k, a, b⟩ hx
      have : cc (K0 et) (k, a, b) = 0 := by
        rw [cc_K0]
        show (if k = 0 then cf etR a b else 0) = 0
        rw [etR, cf_mkF]
        split_ifs with h1 h2
        · exact absurd (by rw [h1, h2.1, h2.2]) hx
        · rfl
        · rfl
      rw [this]; simp

/-- The array. -/
theorem arr_exists {ν μ : ℝ} (F : Mu Fld) (hs : ∀ k, Sym (PowerSeries.coeff k F)) (hF : Nq 4 3 ν F < ⊤) (h0 : 0 ≤ μ) (hμ : μ ≤ ν) :
    ∃ a : ExB.Arr, ExB.WS (3 / 2) a ∧ ExB.wn (3 / 2) a ≤ 2 * (Nq 4 3 ν F).toReal ∧
      ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 < 3 / 2 → (ExB.ev a p : ℂ) = EE μ F p := by
  have hν := h0.trans hμ
  have hw := wt_nn (q := 4) (Z := 3) (ν := ν) (by norm_num) (by norm_num) hν
  have hsq : (Real.sqrt (3 / 2) + 3 / 2) ^ 2 ≤ 9 := by
    have h1 : Real.sqrt (3 / 2) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    nlinarith [Real.sqrt_nonneg (3 / 2)]
  let m : I3 → ℕ := fun x => ((x.2.1 - x.2.2) + (x.2.2 - x.2.1)) / 2
  let j : I3 → ℕ := fun x => min x.2.1 x.2.2
  choose A a1 a2 a3 using fun x : I3 => modes_one (c := 3 / 2) (Z := 9) (by norm_num) hsq (m x) (j x)
  let g : I3 → ℝ := fun x => 1 / 2 * (μ ^ x.1 * cc F x) * (if m x = 0 then 2 else 1)
  have hodd : ∀ x : I3, Odd (x.2.1 + x.2.2) → cc F x = 0 := fun x hx => (hs x.1).2 _ _ hx
  have hle : ∀ x : I3, |g x| * (2 * (9 ^ m x * (3 / 2 + (3 / 2 : ℝ) ^ 2) ^ j x)) ≤ 2 * (|cc F x| * wt 4 3 ν x) := fun x => by
    rcases Nat.even_or_odd (x.2.1 + x.2.2) with hx | hx
    · have e1 : (9 : ℝ) ^ m x = 3 ^ ((x.2.1 - x.2.2) + (x.2.2 - x.2.1)) := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul]
        congr 1
        rw [Nat.even_iff] at hx
        simp only [m]; omega
      have e2 : |g x| ≤ μ ^ x.1 * |cc F x| := by
        have h1 : |g x| = 1 / 2 * (μ ^ x.1 * |cc F x|) * (if m x = 0 then 2 else 1) := by
          simp only [g]
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
          split_ifs <;> norm_num
        have h2 : 0 ≤ μ ^ x.1 * |cc F x| := by positivity
        rw [h1]; split_ifs <;> linarith
      have e3 : (3 / 2 + (3 / 2 : ℝ) ^ 2) ^ j x ≤ 4 ^ j x := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have e4 : μ ^ x.1 ≤ ν ^ x.1 := pow_le_pow_left₀ h0 hμ _
      rw [e1]
      calc |g x| * (2 * (3 ^ ((x.2.1 - x.2.2) + (x.2.2 - x.2.1)) * (3 / 2 + (3 / 2 : ℝ) ^ 2) ^ j x))
          ≤ (ν ^ x.1 * |cc F x|) * (2 * (3 ^ ((x.2.1 - x.2.2) + (x.2.2 - x.2.1)) * 4 ^ j x)) := by
            refine mul_le_mul (e2.trans (mul_le_mul_of_nonneg_right e4 (abs_nonneg _))) ?_ (by positivity) (by positivity)
            gcongr
        _ = _ := by simp only [wt, j]; ring
    · have : g x = 0 := by simp only [g, hodd x hx]; ring
      rw [this, abs_zero, zero_mul]
      exact mul_nonneg zero_le_two (mul_nonneg (abs_nonneg _) (hw x))
  have hF' := hF
  rw [Nq_eq] at hF'
  have hsm : Summable fun x : I3 => |cc F x| * wt 4 3 ν x :=
    (ENNReal.summable_toReal hF'.ne).congr fun x => ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (hw x))
  have hS := (hsm.mul_left 2)
  have hS' : Summable fun x : I3 => |g x| * (2 * (9 ^ m x * (3 / 2 + (3 / 2 : ℝ) ^ 2) ^ j x)) :=
    Summable.of_nonneg_of_le (fun x => by positivity) hle hS
  obtain ⟨a, b1, b2, b3⟩ := modes_sum (c := 3 / 2) (by norm_num) g _ A a1 a2 hS'
  refine ⟨a, b1, b2.trans ?_, fun p hp h => ?_⟩
  · refine (hS'.tsum_le_tsum hle hS).trans_eq ?_
    rw [tsum_mul_left, Nq_eq, ENNReal.tsum_toReal_eq fun x => ENNReal.ofReal_ne_top]
    congr 1
    exact tsum_congr fun x => (ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (hw x))).symm
  · have hz := (zt_lt hp h).le
    have hn := (ztc_lt hp h).le
    have hzn : ‖zt p * starRingEnd ℂ (zt p)‖ ≤ 4 := by
      rw [norm_mul]; nlinarith [norm_nonneg (zt p), norm_nonneg (starRingEnd ℂ (zt p))]
    have sm := (ce_sm (F := F) (by norm_num) h0 hμ (hz.trans (by norm_num)) (hn.trans (by norm_num)) hzn hF).of_norm
    rw [b3 p (abs_le.2 ⟨by linarith, by nlinarith [sq_nonneg p.2]⟩) (abs_le.2 ⟨by nlinarith, by nlinarith⟩), Complex.ofReal_tsum, EE, ce_eq]
    have sm' : Summable fun x => (cc F (sw x) : ℂ) * mo μ (zt p) (starRingEnd ℂ (zt p)) (sw x) :=
      (sw.summable_iff (f := fun x => (cc F x : ℂ) * mo μ (zt p) (starRingEnd ℂ (zt p)) x)).2 sm
    have e1 : ∑' x, (cc F x : ℂ) * mo μ (zt p) (starRingEnd ℂ (zt p)) x =
        ∑' x, 1 / 2 * ((cc F x : ℂ) * mo μ (zt p) (starRingEnd ℂ (zt p)) x + (cc F (sw x) : ℂ) * mo μ (zt p) (starRingEnd ℂ (zt p)) (sw x)) := by
      rw [tsum_mul_left, sm.tsum_add sm', sw.tsum_eq fun x => (cc F x : ℂ) * mo μ (zt p) (starRingEnd ℂ (zt p)) x]; ring
    rw [e1]
    refine tsum_congr fun x => ?_
    rw [a3]
    have e2 : cc F (sw x) = cc F x := (hs x.1).1 _ _
    rw [e2]
    rcases Nat.even_or_odd (x.2.1 + x.2.2) with hx | hx
    · have hw : (Complex.I * Real.sqrt p.1) ^ 2 = -(p.1 : ℂ) := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hp]; ring
      have e3 := modes_Em hw (m x)
      rw [← zt_eq, ← ztc_eq] at e3
      have e4 : (ExB.rho p : ℂ) = zt p * starRingEnd ℂ (zt p) := by
        rw [ztc_eq, zt_eq, ExB.rho]; push_cast
        linear_combination hw
      have e5 : mo μ (zt p) (starRingEnd ℂ (zt p)) x + mo μ (zt p) (starRingEnd ℂ (zt p)) (sw x) =
          μ ^ x.1 * ((zt p * starRingEnd ℂ (zt p)) ^ j x * ((if m x = 0 then 2 else 1) * (ExB.Em (m x) p : ℂ))) := by
        rw [e3]
        generalize zt p = u
        generalize starRingEnd ℂ u = v
        obtain ⟨k, a, b⟩ := x
        rw [Nat.even_iff] at hx
        show (μ : ℂ) ^ k * (u ^ a * v ^ b) + (μ : ℂ) ^ k * (u ^ b * v ^ a) = _
        simp only [m, j] at *
        rcases le_total a b with hab | hab
        · obtain ⟨d, rfl⟩ : ∃ d, b = a + 2 * d := ⟨(b - a) / 2, by omega⟩
          rw [min_eq_left hab, show (a - (a + 2 * d) + (a + 2 * d - a)) / 2 = d by omega]; ring
        · obtain ⟨d, rfl⟩ : ∃ d, a = b + 2 * d := ⟨(a - b) / 2, by omega⟩
          rw [min_eq_right hab, show (b + 2 * d - b + (b - (b + 2 * d))) / 2 = d by omega]; ring
      rw [← mul_add, e5, ← e4]
      simp only [g]
      split_ifs <;> push_cast <;> ring
    · rw [hodd x hx]
      have : g x = 0 := by simp only [g, hodd x hx]; ring
      rw [this]; simp

theorem dy_line {f : Pt → ℝ} {p : Pt} (hf : DifferentiableAt ℝ f p) : HasDerivAt (fun t => f (t, p.2)) (dy f p) p.1 := by
  have a : HasDerivAt (fun t : ℝ => ((t, p.2) : Pt)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact hf.hasFDerivAt.comp_hasDerivAt p.1 a
theorem dz_line {f : Pt → ℝ} {p : Pt} (hf : DifferentiableAt ℝ f p) : HasDerivAt (fun t => f (p.1, t)) (dz f p) p.2 := by
  have a : HasDerivAt (fun t : ℝ => ((p.1, t) : Pt)) ((0 : ℝ), (1 : ℝ)) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  exact hf.hasFDerivAt.comp_hasDerivAt p.2 a

end RealEv

/-- **Back to `y, z`.** Values and derivatives of a symmetric field. `3/2 + 9/4 = 3.75 < 4` for `ρ`,
`(√(3/2) + 3/2)² = 7.43 < 9` for `ζ² + η²`. Smaller radii than those of `Bds`, because `κ_h` contains derivatives of `hz`, `hn`. -/
theorem arr_of {q Z ν : ℝ} (hq : 4 ≤ q) (hZ : 3 ≤ Z) (F : Mu Fld) (hs : ∀ k, Sym (PowerSeries.coeff k F)) (hF : Nq q Z ν F < ⊤) {μ : ℝ} (h0 : 0 ≤ μ)
    (hμ : μ ≤ ν) : ∃ a : ExB.Arr, ExB.WS (3 / 2) a ∧ ExB.wn (3 / 2) a ≤ 2 * (Nq q Z ν F).toReal ∧
      ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 ≤ 1 → let e := ce μ (zt p) (starRingEnd ℂ (zt p))
        (ExB.ev a p : ℂ) = e F ∧ (dy (ExB.ev a) p : ℂ) = e (mc dY F) ∧ (dz (ExB.ev a) p : ℂ) = e (mc Dz F) + e (mc Dn F) ∧
        (rad (ExB.ev a) p : ℂ) = 2 * (e (mc V F)).re ∧ ∀ n : ℕ, (Lap n (ExB.ev a) p : ℂ) = e (mc (La n) F) := by
  have hν := h0.trans hμ
  have hF1 := Nq_mono (by norm_num : (0:ℝ) ≤ 4) hq (by norm_num : (0:ℝ) ≤ 3) hZ hν F
  have hF4 : Nq 4 3 ν F < ⊤ := hF1.trans_lt hF
  obtain ⟨a, a1, a2, a3⟩ := arr_exists F hs hF4 h0 hμ
  refine ⟨a, a1, a2.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hF.ne hF1) zero_le_two), ?_⟩
  obtain ⟨C, hC⟩ := Nq_ops (q := 4) (Z := 3) (q' := 3) (Z' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have fin : ∀ D : Fld →ₗ[ℝ] Fld, D = V ∨ D = Vb ∨ D = Dz ∨ D = Dn ∨ D = dv ∨ D = dY ∨ D = ra ∨ (∃ n : ℕ, n ≤ 5 ∧ D = La n) →
      Nq 3 2 ν (mc D F) < ⊤ := fun D hD => (hC ν hν F D hD).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hF4)
  have f1 := fin Dz (by simp)
  have f2 := fin Dn (by simp)
  have f3 := fin dY (by simp)
  obtain ⟨C', hC'⟩ := Nq_ops (q := 3) (Z := 2) (q' := 5 / 2) (Z' := 17 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have f4 : Nq (5 / 2) (17 / 10) ν (mc Dz (mc Dn F)) < ⊤ := (hC' ν hν _ Dz (by simp)).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top f2)
  have hbox : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 < 3 / 2 → p ∈ ExB.box (3 / 2) := fun p h1 h2 =>
    ⟨abs_lt.2 ⟨by linarith, by nlinarith [sq_nonneg p.2]⟩, abs_lt.2 ⟨by nlinarith, by nlinarith⟩⟩
  have dfa : ∀ b, ExB.Ev_loc (3 / 2) b → ∀ p ∈ ExB.box (3 / 2), DifferentiableAt ℝ (ExB.ev b) p ∧ dy (ExB.ev b) p = ExB.ev (ExB.Dy b) p ∧
      dz (ExB.ev b) p = ExB.ev (ExB.Dz b) p := fun b hb p hp => by
    have h := ExB.Ev_loc_fderiv hb hp
    exact ⟨h.differentiableAt, by simp [dy, h.fderiv], by simp [dz, h.fderiv]⟩
  have l0 := ExB.Ev_loc_of a1
  have ly := (ExB.Ev_loc_D l0).1
  have lz := (ExB.Ev_loc_D l0).2
  have dyy : ∀ p ∈ ExB.box (3 / 2), dy (dy (ExB.ev a)) p = ExB.ev (ExB.Dy (ExB.Dy a)) p := fun p hp => by
    have h : dy (ExB.ev a) =ᶠ[𝓝 p] ExB.ev (ExB.Dy a) := eventually_of_mem ((ExB.Ev_isOpen_box _).mem_nhds hp) fun x hx => (dfa a l0 x hx).2.1
    rw [dy, h.fderiv_eq]; exact (dfa _ ly p hp).2.1
  have dzz : ∀ p ∈ ExB.box (3 / 2), dz (dz (ExB.ev a)) p = ExB.ev (ExB.Dz (ExB.Dz a)) p := fun p hp => by
    have h : dz (ExB.ev a) =ᶠ[𝓝 p] ExB.ev (ExB.Dz a) := eventually_of_mem ((ExB.Ev_isOpen_box _).mem_nhds hp) fun x hx => (dfa a l0 x hx).2.2
    rw [dz, h.fderiv_eq]; exact (dfa _ lz p hp).2.2
  -- neighbourhoods on the two lines
  have nz : ∀ p : Pt, p.1 + p.2 ^ 2 < 3 / 2 → ∀ᶠ t in 𝓝 p.2, p.1 + t ^ 2 < 3 / 2 := fun p hp =>
    (show ContinuousAt (fun t : ℝ => p.1 + t ^ 2) p.2 by fun_prop).eventually_lt_const hp
  have ny : ∀ p : Pt, p.1 + p.2 ^ 2 < 3 / 2 → ∀ᶠ t in 𝓝 p.1, t + p.2 ^ 2 < 3 / 2 := fun p hp =>
    (show ContinuousAt (fun t : ℝ => t + p.2 ^ 2) p.1 by fun_prop).eventually_lt_const hp
  -- from functions to derivatives
  have linez : ∀ (b : ExB.Arr) (f : Pt → ℂ), ExB.Ev_loc (3 / 2) b → (∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 < 3 / 2 → (ExB.ev b p : ℂ) = f p) →
      ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 < 3 / 2 → ∀ d : ℂ, HasDerivAt (fun t => f (p.1, t)) d p.2 → (ExB.ev (ExB.Dz b) p : ℂ) = d := by
    intro b f hb hf p h1 h2 d hd
    have h3 := dfa b hb p (hbox p h1 h2)
    have h4 := (dz_line h3.1).ofReal_comp
    rw [h3.2.2] at h4
    exact h4.unique (hd.congr_of_eventuallyEq ((nz p h2).mono fun t ht => hf (p.1, t) h1 ht))
  have liney : ∀ (b : ExB.Arr) (f : Pt → ℂ), ExB.Ev_loc (3 / 2) b → (∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 3 / 2 → (ExB.ev b p : ℂ) = f p) →
      ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 3 / 2 → ∀ d : ℂ, HasDerivAt (fun t => f (t, p.2)) d p.1 → (ExB.ev (ExB.Dy b) p : ℂ) = d := by
    intro b f hb hf p h1 h2 d hd
    have h3 := dfa b hb p (hbox p h1.le h2)
    have h4 := (dy_line h3.1).ofReal_comp
    rw [h3.2.1] at h4
    exact h4.unique (hd.congr_of_eventuallyEq (((ny p h2).and (lt_mem_nhds h1)).mono fun t ht => hf (t, p.2) ht.2 ht.1))
  -- limits on the axis
  have axis : ∀ (f g : ℝ → ℂ) (z : ℝ), 0 + z ^ 2 < 3 / 2 → ContinuousAt f 0 → ContinuousAt g 0 →
      (∀ t : ℝ, 0 < t → t + z ^ 2 < 3 / 2 → f t = g t) → f 0 = g 0 := by
    intro f g z hz hf hg h
    have h1 : f =ᶠ[𝓝[>] 0] g := by
      filter_upwards [(ny (0, z) hz).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h2 h3 using h t h3 h2
    exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' h1.symm)
  have cta : ∀ b, ExB.Ev_loc (3 / 2) b → ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 < 3 / 2 → ContinuousAt (fun t : ℝ => (ExB.ev b (t, p.2) : ℂ)) p.1 :=
    fun b hb p h1 h2 => by
      have h3 := (dfa b hb p (hbox p h1 h2)).1.continuousAt
      have h4 : ContinuousAt (fun t : ℝ => ((t, p.2) : Pt)) p.1 := by fun_prop
      exact Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.comp (f := fun t : ℝ => ((t, p.2) : Pt)) h3 h4)
  -- first order
  have zE : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 < 3 / 2 → (ExB.ev (ExB.Dz a) p : ℂ) = EE μ (mc Dz F) p + EE μ (mc Dn F) p := fun p h1 h2 =>
    linez a (EE μ F) l0 a3 p h1 h2 _ (EE_dz h0 hμ (by norm_num) (by norm_num) hF4 h1 h2)
  have yE : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 3 / 2 →
      (ExB.ev (ExB.Dy a) p : ℂ) = Complex.I / (2 * Real.sqrt p.1) * (EE μ (mc Dz F) p - EE μ (mc Dn F) p) := fun p h1 h2 =>
    liney a (EE μ F) l0 (fun p h1 => a3 p h1.le) p h1 h2 _ (EE_dy h0 hμ (by norm_num) (by norm_num) hF4 h1.le h2 h1)
  have key : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 < 3 / 2 → ‖zt p‖ ≤ 2 ∧ ‖starRingEnd ℂ (zt p)‖ ≤ 2 ∧ ‖zt p * starRingEnd ℂ (zt p)‖ ≤ 3 := fun p h1 h2 => by
    have b1 := zt_lt h1 h2
    have b2 := ztc_lt h1 h2
    refine ⟨by linarith, by linarith, ?_⟩
    rw [norm_mul]; nlinarith [norm_nonneg (zt p), norm_nonneg (starRingEnd ℂ (zt p))]
  have ad : ∀ (G H : Mu Fld) (x y : ℝ) (p : Pt), 0 ≤ p.1 → p.1 + p.2 ^ 2 < 3 / 2 → Nq (5 / 2) (17 / 10) ν G < ⊤ → Nq (5 / 2) (17 / 10) ν H < ⊤ →
      EE μ (x • G + y • H) p = x * EE μ G p + y * EE μ H p := by
    intro G H x y p h1 h2 hG hH
    have b1 := zt_lt h1 h2
    have b2 := ztc_lt h1 h2
    have fs : ∀ (x : ℝ) (G : Mu Fld), Nq (5 / 2) (17 / 10) ν G < ⊤ → Nq (5 / 2) (17 / 10) ν (x • G) < ⊤ := fun x G hG => by
      have e : Nq (5 / 2) (17 / 10) ν (x • G) = ENNReal.ofReal |x| * Nq (5 / 2) (17 / 10) ν G := by
        rw [Nq_eq, Nq_eq, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        have : cc (x • G) y = x * cc G y := by simp only [cc, PowerSeries.coeff_smul]; exact cf_smul _ _ _ _
        rw [this, abs_mul, mul_assoc, ENNReal.ofReal_mul (abs_nonneg _)]
      rw [e]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG
    rw [EE, ce_add (q := 5 / 2) (Z := 17 / 10) (ν := ν) (by norm_num) h0 hμ (by linarith) (by linarith)
      (by rw [norm_mul]; nlinarith [norm_nonneg (zt p), norm_nonneg (starRingEnd ℂ (zt p))]) (fs _ _ hG) (fs _ _ hH), ce_smul, ce_smul]
    rfl
  have mn : ∀ G, Nq 3 2 ν G < ⊤ → Nq (5 / 2) (17 / 10) ν G < ⊤ := fun G hG =>
    (Nq_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num) hν G).trans_lt hG
  have YE' : ∀ p : Pt, 0 < p.1 → p.1 + p.2 ^ 2 < 3 / 2 → (ExB.ev (ExB.Dy a) p : ℂ) = EE μ (mc dY F) p := by
    intro p h1 h2
    obtain ⟨k1, k2, k3⟩ := key p h1.le h2
    have e1 := congrArg (fun G => EE μ G p) (mc_dY F hs)
    have g1 : Nq 3 2 ν (K0 et + (-1 : ℝ) • K0 ze) < ⊤ := by
      have : (K0 et + (-1 : ℝ) • K0 ze : Mu Fld) = K0 (et - ze) := by rw [K0, K0, K0, map_sub, neg_smul, one_smul]; ring
      rw [this]; exact Nq_K0 (by norm_num) (by norm_num) hν _
    have e2 : EE μ (mc Dz F + (-1 : ℝ) • mc Dn F) p = EE μ (mc Dz F) p - EE μ (mc Dn F) p := by
      have := ad (mc Dz F) (mc Dn F) 1 (-1) p h1.le h2 (mn _ f1) (mn _ f2)
      rw [one_smul] at this; rw [this]; push_cast; ring
    have e3 : EE μ (K0 et + (-1 : ℝ) • K0 ze) p = starRingEnd ℂ (zt p) - zt p := by
      have := ad (K0 et) (K0 ze) 1 (-1) p h1.le h2 (Nq_K0 (by norm_num) (by norm_num) hν _) (Nq_K0 (by norm_num) (by norm_num) hν _)
      rw [one_smul] at this; rw [this, EE, EE, (ce_K0 _ _ _).1, (ce_K0 _ _ _).2]; push_cast; ring
    have e4 : EE μ ((K0 et + (-1 : ℝ) • K0 ze) * mc dY F) p = EE μ (K0 et + (-1 : ℝ) • K0 ze) p * EE μ (mc dY F) p :=
      ce_mul (by norm_num) h0 hμ k1 k2 k3 g1 f3
    rw [e4, e3, e2] at e1
    rw [yE p h1 h2, ← e1, ztc_eq, zt_eq]
    have hs0 : (Real.sqrt p.1 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h1).ne'
    field_simp
    linear_combination (-(2 * (Real.sqrt p.1 : ℂ)) * EE μ (mc dY F) p) * Complex.I_sq
  have YE : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 < 3 / 2 → (ExB.ev (ExB.Dy a) p : ℂ) = EE μ (mc dY F) p := by
    intro p h1 h2
    rcases h1.lt_or_eq with h | h
    · exact YE' p h h2
    · obtain ⟨y, z⟩ := p
      simp only at h; subst h
      exact axis (fun t => (ExB.ev (ExB.Dy a) (t, z) : ℂ)) (fun t => EE μ (mc dY F) (t, z)) z h2 (cta _ ly (0, z) le_rfl h2)
        (EE_ct h0 hμ (by norm_num) (by norm_num) f3 (p := (0, z)) le_rfl h2) fun t ht1 ht2 => YE' (t, z) ht1 ht2
  -- second order
  have lap : ∀ (n : ℕ) (p : Pt), 0 ≤ p.1 → p.1 + p.2 ^ 2 < 3 / 2 → (Lap n (ExB.ev a) p : ℂ) = ExB.ev (ExB.Dz (ExB.Dz a)) p +
      4 * p.1 * ExB.ev (ExB.Dy (ExB.Dy a)) p + 2 * (n - 1) * ExB.ev (ExB.Dy a) p := fun n p h1 h2 => by
    have hb := hbox p h1 h2
    rw [Lap, dzz p hb, dyy p hb, (dfa a l0 p hb).2.1]; push_cast; ring
  have LE' : ∀ (n : ℕ) (p : Pt), 0 < p.1 → p.1 + p.2 ^ 2 < 3 / 2 → (Lap n (ExB.ev a) p : ℂ) = EE μ (mc (La n) F) p := by
    intro n p h1 h2
    have g1 := linez _ (fun p => EE μ (mc Dz F) p + EE μ (mc Dn F) p) lz zE p h1.le h2 _
      ((EE_dz h0 hμ (by norm_num) (by norm_num) f1 h1.le h2).add (EE_dz h0 hμ (by norm_num) (by norm_num) f2 h1.le h2))
    have hs0 : (Real.sqrt p.1 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h1).ne'
    have hs2 : (Real.sqrt p.1 : ℂ) ^ 2 = p.1 := by exact_mod_cast Real.sq_sqrt h1.le
    have s : HasDerivAt (fun t : ℝ => ((Real.sqrt t : ℝ) : ℂ)) ((1 / (2 * Real.sqrt p.1) : ℝ) : ℂ) p.1 := (Real.hasDerivAt_sqrt h1.ne').ofReal_comp
    have s' : HasDerivAt (fun t : ℝ => Complex.I / (2 * (Real.sqrt t : ℂ))) (-(Complex.I / (4 * (Real.sqrt p.1 : ℂ) ^ 3))) p.1 := by
      refine ((hasDerivAt_const p.1 Complex.I).div (s.const_mul (2 : ℂ)) (mul_ne_zero two_ne_zero hs0)).congr_deriv ?_
      push_cast; field_simp; ring
    have g2 := liney _ (fun p => Complex.I / (2 * Real.sqrt p.1) * (EE μ (mc Dz F) p - EE μ (mc Dn F) p)) ly yE p h1 h2 _
      (s'.mul ((EE_dy h0 hμ (by norm_num) (by norm_num) f1 h1.le h2 h1).sub (EE_dy h0 hμ (by norm_num) (by norm_num) f2 h1.le h2 h1)))
    rw [lap n p h1.le h2, g1, g2, mc_La, ad _ _ _ _ p h1.le h2 f4 (mn _ f3), ← YE' p h1 h2, yE p h1 h2, ← mc_comm]
    generalize EE μ (mc Dz F) p = A
    generalize EE μ (mc Dn F) p = B
    generalize EE μ (mc Dz (mc Dz F)) p = A1
    generalize EE μ (mc Dz (mc Dn F)) p = A2
    generalize EE μ (mc Dn (mc Dn F)) p = A3
    rw [← hs2]
    generalize (Real.sqrt p.1 : ℂ) = r at hs0
    push_cast
    field_simp
    linear_combination (4 * r * (A1 - 2 * A2 + A3)) * Complex.I_sq
  intro p hp h
  have h2 : p.1 + p.2 ^ 2 < 3 / 2 := by linarith
  have hb := hbox p hp h2
  intro e
  refine ⟨a3 p hp h2, ?_, ?_, ?_, fun n => ?_⟩
  · rw [(dfa a l0 p hb).2.1]; exact YE p hp h2
  · rw [(dfa a l0 p hb).2.2]; exact zE p hp h2
  · obtain ⟨k1, k2, k3⟩ := key p hp h2
    have e1 : e (mc V F) = zt p * EE μ (mc Dz F) p := by
      show ce μ (zt p) (starRingEnd ℂ (zt p)) (mc V F) = _
      rw [mc_V, ce_mul (by norm_num) h0 hμ k1 k2 k3 (Nq_K0 (by norm_num) (by norm_num) hν _) f1, (ce_K0 _ _ _).1]; rfl
    have e2 : (2 * ((e (mc V F)).re : ℂ)) = zt p * EE μ (mc Dz F) p + starRingEnd ℂ (zt p) * EE μ (mc Dn F) p := by
      rw [← EE_conj μ F hs p, ← map_mul, e1, Complex.add_conj]; push_cast; ring
    have e3 : (2 * p.1 * ExB.ev (ExB.Dy a) p : ℂ) = Complex.I * Real.sqrt p.1 * (EE μ (mc Dz F) p - EE μ (mc Dn F) p) := by
      rcases hp.lt_or_eq with h1 | h1
      · have hs0 : (Real.sqrt p.1 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h1).ne'
        have hs2 : (Real.sqrt p.1 : ℂ) ^ 2 = p.1 := by exact_mod_cast Real.sq_sqrt h1.le
        rw [yE p h1 h2, ← hs2]; field_simp
      · rw [← h1]; simp
    rw [e2, rad, (dfa a l0 p hb).2.1, (dfa a l0 p hb).2.2]
    push_cast
    rw [e3, zE p hp h2, ztc_eq, zt_eq]; ring
  · show _ = EE μ (mc (La n) F) p
    rcases hp.lt_or_eq with h1 | h1
    · exact LE' n p h1 h2
    · obtain ⟨y, z⟩ := p
      simp only at h1; subst h1
      have c1 : ContinuousAt (fun t : ℝ => (Lap n (ExB.ev a) (t, z) : ℂ)) 0 := by
        have d1 := cta _ (ExB.Ev_loc_D lz).2 (0, z) le_rfl h2
        have d2 := cta _ (ExB.Ev_loc_D ly).1 (0, z) le_rfl h2
        have d3 := cta _ ly (0, z) le_rfl h2
        have d4 : ContinuousAt (fun t : ℝ => (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
        simp only [Lap]
        have d5 : ContinuousAt (fun t : ℝ => ((ExB.ev (ExB.Dz (ExB.Dz a)) (t, z) : ℂ) + 4 * t * ExB.ev (ExB.Dy (ExB.Dy a)) (t, z) +
            2 * (n - 1) * ExB.ev (ExB.Dy a) (t, z))) 0 := (d1.add ((d4.const_mul 4).mul d2)).add (d3.const_mul _)
        refine d5.congr ?_
        have o : ∀ᶠ t : ℝ in 𝓝 0, ((t, z) : Pt) ∈ ExB.box (3 / 2) :=
          (show ContinuousAt (fun t : ℝ => ((t, z) : Pt)) 0 by fun_prop).eventually ((ExB.Ev_isOpen_box _).mem_nhds hb)
        filter_upwards [o] with t ht
        rw [dzz _ ht, dyy _ ht, (dfa a l0 _ ht).2.1]; push_cast; ring
      have c2 : ContinuousAt (fun t : ℝ => EE μ (mc (La n) F) (t, z)) 0 := by
        have d1 := EE_ct h0 hμ (by norm_num) (by norm_num) f4 (p := (0, z)) le_rfl h2
        have d2 := EE_ct h0 hμ (by norm_num) (by norm_num) f3 (p := (0, z)) le_rfl h2
        have d3 : ContinuousAt (fun t : ℝ => EE μ (mc Dz (mc Dn F)) (|t|, z)) 0 :=
          ContinuousAt.comp (f := fun t : ℝ => |t|) (g := fun t => EE μ (mc Dz (mc Dn F)) (t, z)) (by simpa using d1) continuous_abs.continuousAt
        have d4 : ContinuousAt (fun t : ℝ => EE μ (mc dY F) (|t|, z)) 0 :=
          ContinuousAt.comp (f := fun t : ℝ => |t|) (g := fun t => EE μ (mc dY F) (t, z)) (by simpa using d2) continuous_abs.continuousAt
        have e1 : ∀ t : ℝ, EE μ (mc (La n) F) (t, z) = EE μ (mc (La n) F) (max t 0, z) := fun t => by
          have : Real.sqrt (max t 0) = Real.sqrt t := by
            rcases le_total 0 t with h | h
            · rw [max_eq_left h]
            · rw [max_eq_right h, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos h]
          simp only [EE, zt, this]
        have m0 : ContinuousAt (fun t : ℝ => max t 0) 0 := by fun_prop
        have d5 : ContinuousAt (fun t : ℝ => ((4 : ℝ) : ℂ) * EE μ (mc Dz (mc Dn F)) (max t 0, z) + ((2 * ((n:ℝ) - 2) : ℝ) : ℂ) * EE μ (mc dY F) (max t 0, z)) 0 :=
          ((ContinuousAt.comp (f := fun t : ℝ => max t 0) (g := fun t => EE μ (mc Dz (mc Dn F)) (t, z)) (by simpa using d1) m0).const_mul _).add
            ((ContinuousAt.comp (f := fun t : ℝ => max t 0) (g := fun t => EE μ (mc dY F) (t, z)) (by simpa using d2) m0).const_mul _)
        refine d5.congr ?_
        filter_upwards [ny (0, z) h2] with t ht
        rw [e1, mc_La, ad _ _ _ _ (max t 0, z) (le_max_right _ _) ?_ f4 (mn _ f3)]
        rcases le_total 0 t with h | h
        · simpa [max_eq_left h] using ht
        · simpa [max_eq_right h] using h2
      exact axis _ _ z h2 c1 c2 fun t ht1 ht2 => LE' n (t, z) ht1 ht2

/-- The value of a law at `μ`. -/
def le_ (μ : ℝ) (E : Mu ℝ[X]) (x : ℝ) : ℝ := ∑' k : ℕ, μ ^ k * (PowerSeries.coeff k E).eval x
/-- `Σ_k ν^k Σ_n r^n |E_{k,n}|`. -/
def Nl (r ν : ℝ) (E : Mu ℝ[X]) : ℝ≥0∞ := ∑' x : ℕ × ℕ, ENNReal.ofReal (ν ^ x.1 * r ^ x.2 * |(PowerSeries.coeff x.1 E).coeff x.2|)

namespace RealEv

/-- The norm sees only finitely many orders at a time. -/
theorem Nq_approx {q Z ν : ℝ} {F : Mu Fld} {B : ℝ≥0∞}
    (h : ∀ K : ℕ, ∃ G : Mu Fld, (∀ k < K, PowerSeries.coeff k F = PowerSeries.coeff k G) ∧ Nq q Z ν G ≤ B) : Nq q Z ν F ≤ B := by
  rw [Nq_eq, ENNReal.tsum_prod']
  refine ENNReal.tsum_le_of_sum_range_le fun K => ?_
  obtain ⟨G, h1, h2⟩ := h K
  refine le_trans ?_ h2
  rw [Nq_eq, ENNReal.tsum_prod']
  refine le_trans (Finset.sum_le_sum fun k hk => le_of_eq ?_) (ENNReal.sum_le_tsum (Finset.range K))
  refine tsum_congr fun x => ?_
  simp only [cc, h1 k (Finset.mem_range.1 hk)]

/-- The norm of one order of a law. -/
def Ln (r : ℝ) (p : ℝ[X]) : ℝ≥0∞ := ∑' n : ℕ, ENNReal.ofReal (r ^ n * |p.coeff n|)
theorem Nl_eq {r ν : ℝ} (hν : 0 ≤ ν) (E : Mu ℝ[X]) : Nl r ν E = ∑' k : ℕ, ENNReal.ofReal (ν ^ k) * Ln r (PowerSeries.coeff k E) := by
  rw [Nl, ENNReal.tsum_prod']
  refine tsum_congr fun k => ?_
  rw [Ln, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hν k), mul_assoc]
theorem Nq_aeval {q Z ν r : ℝ} (h : Ra q Z ν) (hr : 0 ≤ r) {s : Mu Fld} (hs : Nq q Z ν s ≤ ENNReal.ofReal r) (p : ℝ[X]) :
    Nq q Z ν (aeval s p) ≤ Ln r p := by
  rw [aeval_eq_sum_range]
  refine (Nq_sum_le h _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) (ENNReal.sum_le_tsum _))
  refine (Nq_smul_le h _ _).trans ((mul_le_mul' le_rfl ((Nq_pow_le h _ _).trans (pow_le_pow_left' hs n))).trans_eq ?_)
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
theorem abs_eval_le {r x : ℝ} (hx : |x| ≤ r) (p : ℝ[X]) : ENNReal.ofReal |p.eval x| ≤ Ln r p := by
  have hr : 0 ≤ r := (abs_nonneg x).trans hx
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range (p.natDegree + 1)))
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity, eval_eq_sum_range]
  refine ENNReal.ofReal_le_ofReal ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_))
  rw [abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx n) (abs_nonneg _)

/-- `Σ_{i<K} μ^i E_i(s)`. -/
def pc (E : Mu ℝ[X]) (s : Mu Fld) (K : ℕ) : Mu Fld := ∑ i ∈ Finset.range K, mu ^ i * aeval s (PowerSeries.coeff i E)
theorem coeff_pc (E : Mu ℝ[X]) (s : Mu Fld) (K k : ℕ) (hk : k < K) : PowerSeries.coeff k (cpl E s) = PowerSeries.coeff k (pc E s K) := by
  rw [cpl, PowerSeries.coeff_mk, pc, map_sum]
  have e : ∀ i ∈ Finset.range K, PowerSeries.coeff k (mu ^ i * aeval s (PowerSeries.coeff i E)) =
      if i ≤ k then PowerSeries.coeff (k - i) (aeval s (PowerSeries.coeff i E)) else 0 := fun i _ => by
    rw [mu, PowerSeries.coeff_X_pow_mul']
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_range, Finset.mem_filter]; omega
theorem Nq_mu_pow {q Z ν : ℝ} (h : Ra q Z ν) (i : ℕ) (G : Mu Fld) : Nq q Z ν (mu ^ i * G) ≤ ENNReal.ofReal (ν ^ i) * Nq q Z ν G := by
  refine ((Nq_alg h).1 _ _).trans (mul_le_mul' ((Nq_pow_le h _ _).trans_eq ?_) le_rfl)
  rw [(Nq_alg h).2.2.2, ENNReal.ofReal_pow h.ν0.le]
/-- The remainder is a tail of the norm of the law. -/
theorem Nq_tail {q Z ν r : ℝ} (h : Ra q Z ν) (hr : 0 ≤ r) (E : Mu ℝ[X]) {s : Mu Fld} (hs : Nq q Z ν s ≤ ENNReal.ofReal r) (K : ℕ) :
    Nq q Z ν (cpl E s - pc E s K) ≤ ∑' i : ℕ, ENNReal.ofReal (ν ^ (i + K)) * Ln r (PowerSeries.coeff (i + K) E) := by
  refine Nq_approx fun M => ⟨∑ i ∈ Finset.range M, mu ^ (i + K) * aeval s (PowerSeries.coeff (i + K) E), fun k hk => ?_, ?_⟩
  · have e : pc E s (K + M) = pc E s K + ∑ i ∈ Finset.range M, mu ^ (i + K) * aeval s (PowerSeries.coeff (i + K) E) := by
      rw [pc, pc, Finset.sum_range_add]
      congr 1; exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
    rw [map_sub, coeff_pc E s (K + M) k (by omega), e, map_add, add_sub_cancel_left]
  · refine (Nq_sum_le h _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (ENNReal.sum_le_tsum (Finset.range M)))
    exact (Nq_mu_pow h _ _).trans (mul_le_mul' le_rfl (Nq_aeval h hr hs _))
theorem ce_mu (μ : ℝ) (z n : ℂ) : ce μ z n mu = μ := by
  rw [ce_eq, tsum_eq_single (1, 0, 0)]
  · simp [cc_mu, mo]
  · intro x hx; simp [cc_mu, hx]

end RealEv

/-- The laws. -/
theorem ce_cpl {q Z ν r : ℝ} (h : Ra q Z ν) (hr : 0 < r) (E : Mu ℝ[X]) (hE : Nl r ν E < ⊤) (s : Mu Fld)
    (hs : Nq q Z ν s ≤ ENNReal.ofReal r) : Nq q Z ν (cpl E s) ≤ Nl r ν E ∧
    ∀ {μ : ℝ}, 0 ≤ μ → μ ≤ ν → ∀ {z n : ℂ}, ‖z‖ ≤ Z → ‖n‖ ≤ Z → ‖z * n‖ ≤ q → ∀ x : ℝ, (x : ℂ) = ce μ z n s → ce μ z n (cpl E s) = le_ μ E x := by
  have hN : Nq q Z ν (cpl E s) ≤ Nl r ν E := by
    have := Nq_tail h hr.le E hs 0
    simp only [pc, Finset.range_zero, Finset.sum_empty, sub_zero, add_zero] at this
    rwa [Nl_eq h.ν0.le]
  refine ⟨hN, fun {μ} h0 hμ {z n} hz hn hzn x hx => ?_⟩
  obtain ⟨Φ, hΦ⟩ := (ce_hom h h0 hμ hz hn hzn).1
  have hc : cpl E s ∈ SA h := hN.trans_lt hE
  have hs' : s ∈ SA h := hs.trans_lt ENNReal.ofReal_lt_top
  have hm : mu ∈ SA h := by
    show Nq q Z ν mu < ⊤
    rw [(Nq_alg h).2.2.2]; exact ENNReal.ofReal_lt_top
  have ha : ∀ p : ℝ[X], (aeval (⟨s, hs'⟩ : SA h) p).1 = aeval s p := fun p => by
    have := Polynomial.aeval_algHom_apply (SA h).val (⟨s, hs'⟩ : SA h) p
    exact this.symm
  -- the finite sums
  have hp : ∀ K, ∃ hK : pc E s K ∈ SA h, ce μ z n (pc E s K) = ((∑ i ∈ Finset.range K, μ ^ i * (PowerSeries.coeff i E).eval x : ℝ) : ℂ) := fun K => by
    have e : pc E s K = (∑ i ∈ Finset.range K, (⟨mu, hm⟩ : SA h) ^ i * aeval (⟨s, hs'⟩ : SA h) (PowerSeries.coeff i E) : SA h).1 := by
      rw [AddSubmonoidClass.coe_finsetSum, pc]
      exact Finset.sum_congr rfl fun i _ => by rw [← ha]; rfl
    refine ⟨by rw [e]; exact Subtype.property _, ?_⟩
    rw [e, ← hΦ, map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : Φ ⟨mu, hm⟩ = μ := (hΦ _).trans (ce_mu μ z n)
    have e2 : Φ ⟨s, hs'⟩ = x := (hΦ _).trans hx.symm
    rw [map_mul, map_pow, e1, ← Polynomial.aeval_algHom_apply, e2]
    have e3 : aeval (x : ℂ) (PowerSeries.coeff i E) = (((PowerSeries.coeff i E).eval x : ℝ) : ℂ) := by
      rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]
    rw [e3]; push_cast; ring
  -- convergence
  have hE' := hE.ne
  rw [Nl_eq h.ν0.le] at hE'
  have t1 : Tendsto (fun K => ce μ z n (cpl E s - pc E s K)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ hE') (fun _ => zero_le) fun K => ?_
    exact (ce_le h0 hμ hz hn hzn _).trans (Nq_tail h hr.le E hs K)
  have t2 : ∀ K, ce μ z n (cpl E s) - ce μ z n (cpl E s - pc E s K) = ((∑ i ∈ Finset.range K, μ ^ i * (PowerSeries.coeff i E).eval x : ℝ) : ℂ) := fun K => by
    obtain ⟨hK, e⟩ := hp K
    have := ce_add (by linarith [h.q1]) h0 hμ hz hn hzn (F := cpl E s - pc E s K) (G := pc E s K) (sub_mem hc hK) hK
    rw [sub_add_cancel] at this
    rw [this, e]; ring
  have t3 : Tendsto (fun K => ((∑ i ∈ Finset.range K, μ ^ i * (PowerSeries.coeff i E).eval x : ℝ) : ℂ)) atTop (𝓝 (ce μ z n (cpl E s))) := by
    have := tendsto_const_nhds (x := ce μ z n (cpl E s)).sub t1
    simp only [t2, sub_zero] at this; exact this
  have hx' : |x| ≤ r := by
    have h1 := (ce_le h0 hμ hz hn hzn s).trans hs
    rw [← hx, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hr.le).1 h1
  have sm : Summable fun i : ℕ => μ ^ i * (PowerSeries.coeff i E).eval x := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hE') fun i => ?_
    have h1 : ENNReal.ofReal ‖μ ^ i * (PowerSeries.coeff i E).eval x‖ ≤ ENNReal.ofReal (ν ^ i) * Ln r (PowerSeries.coeff i E) := by
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg h0 i), Real.norm_eq_abs, ENNReal.ofReal_mul (pow_nonneg h0 i)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h0 hμ i)) (abs_eval_le hx' _)
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.ne_top_of_tsum_ne_top hE' i)).1 h1
  have t4 := (Complex.continuous_ofReal.tendsto _).comp sm.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique t3 t4

namespace RealEv

/-- One coefficient is a harmonic polynomial in `ζ²` (or `η²`). -/
theorem cf_zpow (n a b : ℕ) : cf (zeR ^ n) a b = if a = n ∧ b = 0 then 1 else 0 := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap ℝ FR), cf_const]
  | succ n ih =>
    rw [pow_succ', cf_ze, ih]
    rcases a with _ | a <;> simp
theorem cf_epow (n a b : ℕ) : cf (etR ^ n) a b = if a = 0 ∧ b = n then 1 else 0 := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap ℝ FR), cf_const]
  | succ n ih =>
    rw [pow_succ', cf_et, ih]
    rcases b with _ | b <;> simp
theorem cf_aev (F : Fld) (p : ℝ[X]) (a b : ℕ) : cf (aeval F p).1 a b = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * cf (F.1 ^ i) a b := by
  rw [aeval_eq_sum_range, AddSubmonoidClass.coe_finsetSum, cf_sum]
  exact Finset.sum_congr rfl fun i _ => cf_smul _ _ _ _
theorem cf_hz (p : ℝ[X]) (a b : ℕ) : cf (aeval (ze ^ 2) p).1 a b = if Even a ∧ b = 0 then p.coeff (a / 2) else 0 := by
  have e : ∀ i, cf (((ze ^ 2 : Fld).1) ^ i) a b = if a = 2 * i ∧ b = 0 then 1 else 0 := fun i => by
    show cf ((zeR ^ 2) ^ i) a b = _
    rw [← pow_mul, cf_zpow]
  simp only [cf_aev, e]
  split_ifs with h
  · obtain ⟨⟨c, hc⟩, hb⟩ := h
    rw [Finset.sum_eq_single c]
    · rw [ite_eq_left ⟨by omega, hb⟩, mul_one]; congr 1; omega
    · intro i _ hi; rw [ite_eq_right (by omega), mul_zero]
    · intro hc'
      rw [coeff_eq_zero_of_natDegree_lt (by simpa using hc'), zero_mul]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right fun h' => h ⟨⟨i, by omega⟩, h'.2⟩, mul_zero]
theorem cf_hn (p : ℝ[X]) (a b : ℕ) : cf (aeval (et ^ 2) p).1 a b = if a = 0 ∧ Even b then p.coeff (b / 2) else 0 := by
  have e : ∀ i, cf (((et ^ 2 : Fld).1) ^ i) a b = if a = 0 ∧ b = 2 * i then 1 else 0 := fun i => by
    show cf ((etR ^ 2) ^ i) a b = _
    rw [← pow_mul, cf_epow]
  simp only [cf_aev, e]
  split_ifs with h
  · obtain ⟨hb, ⟨c, hc⟩⟩ := h
    rw [Finset.sum_eq_single c]
    · rw [ite_eq_left ⟨hb, by omega⟩, mul_one]; congr 1; omega
    · intro i _ hi; rw [ite_eq_right (by omega), mul_zero]
    · intro hc'
      rw [coeff_eq_zero_of_natDegree_lt (by simpa using hc'), zero_mul]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [ite_eq_right fun h' => h ⟨h'.1, ⟨i, by omega⟩⟩, mul_zero]
theorem Nq_abs {q Z ν : ℝ} (hq : 0 ≤ q) (hZ : 0 ≤ Z) (hν : 0 ≤ ν) {F G : Mu Fld} (h : ∀ x, |cc F x| ≤ |cc G x|) : Nq q Z ν F ≤ Nq q Z ν G := by
  rw [Nq_eq, Nq_eq]
  exact ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h x) (wt_nn hq hZ hν x))
/-- The harmonic part is controlled by the sum of its two halves. -/
theorem Nq_h {q Z ν : ℝ} (hq : 0 ≤ q) (hZ : 0 ≤ Z) (hν : 0 ≤ ν) (w : St) : Nq q Z ν w.hz ≤ Nq q Z ν w.Fh ∧ Nq q Z ν w.hn ≤ Nq q Z ν w.Fh := by
  have e : ∀ x : I3, cc w.hz x = (if Even x.2.1 ∧ x.2.2 = 0 then (PowerSeries.coeff x.1 w.hh).coeff (x.2.1 / 2) else 0) ∧
      cc w.hn x = if x.2.1 = 0 ∧ Even x.2.2 then (PowerSeries.coeff x.1 w.hh).coeff (x.2.2 / 2) else 0 := fun x => by
    simp only [cc, St.hz, St.hn, coeff_mc]; exact ⟨cf_hz _ _ _, cf_hn _ _ _⟩
  constructor <;> refine Nq_abs hq hZ hν fun x => ?_ <;> rw [St.Fh, cc_add, (e x).1, (e x).2] <;> obtain ⟨k, a, b⟩ := x <;> simp only
  · by_cases h1 : Even a ∧ b = 0 <;> by_cases h2 : a = 0 ∧ Even b
    · obtain ⟨-, rfl⟩ := h1; obtain ⟨rfl, -⟩ := h2
      simp only [Even.zero, and_self, if_true, ← two_mul, abs_mul, abs_two]; linarith [abs_nonneg ((PowerSeries.coeff k w.hh).coeff (0 / 2))]
    · rw [ite_eq_right h2, add_zero]
    · rw [ite_eq_right h1, abs_zero]; exact abs_nonneg _
    · rw [ite_eq_right h1, abs_zero]; exact abs_nonneg _
  · by_cases h1 : Even a ∧ b = 0 <;> by_cases h2 : a = 0 ∧ Even b
    · obtain ⟨-, rfl⟩ := h1; obtain ⟨rfl, -⟩ := h2
      simp only [Even.zero, and_self, if_true, ← two_mul, abs_mul, abs_two]; linarith [abs_nonneg ((PowerSeries.coeff k w.hh).coeff (0 / 2))]
    · rw [ite_eq_right h2, abs_zero]; exact abs_nonneg _
    · rw [ite_eq_right h1, zero_add]
    · rw [ite_eq_right h2, abs_zero]; exact abs_nonneg _
theorem Nq_yF {q Z ν : ℝ} (h : Ra q Z ν) : Nq q Z ν (K0 yF) ≤ ENNReal.ofReal (Z ^ 2) := by
  have hz : Nq q Z ν (K0 ze) = ENNReal.ofReal Z := by
    rw [Nq_eq, tsum_eq_single (0, 1, 0)]
    · simp [cc_K0, ze, zeR, wt]
    · rintro ⟨k, a, b⟩ hx
      have : cc (K0 ze) (k, a, b) = 0 := by
        rw [cc_K0]
        show (if k = 0 then cf zeR a b else 0) = 0
        rw [zeR, cf_mkF]
        split_ifs with h1 h2
        · exact absurd (by rw [h1, h2.1, h2.2]) hx
        · rfl
        · rfl
      rw [this]; simp
  have hn : Nq q Z ν (K0 et) = ENNReal.ofReal Z := by
    rw [Nq_eq, tsum_eq_single (0, 0, 1)]
    · simp [cc_K0, et, etR, wt]
    · rintro ⟨k, a, b⟩ hx
      have : cc (K0 et) (k, a, b) = 0 := by
        rw [cc_K0]
        show (if k = 0 then cf etR a b else 0) = 0
        rw [etR, cf_mkF]
        split_ifs with h1 h2
        · exact absurd (by rw [h1, h2.1, h2.2]) hx
        · rfl
        · rfl
      rw [this]; simp
  have e : (K0 yF : Mu Fld) = (-1 / 4 : ℝ) • (K0 ze + -K0 et) ^ 2 := by
    refine PowerSeries.ext fun k => ?_
    rw [← sub_eq_add_neg, K0, K0, K0, ← map_sub, ← map_pow, PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs
    · rfl
    · rw [smul_zero]
  have e1 : Nq q Z ν (K0 ze + -K0 et) ≤ ENNReal.ofReal (2 * Z) := by
    refine ((Nq_alg h).2.1 _ _).trans ((add_le_add hz.le ((Nq_neg_le h _).trans hn.le)).trans_eq ?_)
    rw [← ENNReal.ofReal_add h.Z0.le h.Z0.le, two_mul]
  rw [e]
  refine (Nq_smul_le h _ _).trans ((mul_le_mul' le_rfl ((Nq_pow_le h _ 2).trans (pow_le_pow_left' e1 2))).trans_eq ?_)
  rw [← ENNReal.ofReal_pow (by linarith [h.Z0]), ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [show |(-1 / 4 : ℝ)| = 1 / 4 by rw [abs_of_neg] <;> norm_num]; ring
/-- The leading term of `χ` has only the mode 0. -/
theorem Nq_ch0 {t : ℝ} (b : Base t) (Z ν : ℝ) : Nq 6 Z ν (K0 b.ch) = ENNReal.ofReal (∑' a : ℕ, |cf b.ch.1 a a| * 6 ^ a) := by
  have hi : Function.Injective fun a : ℕ => ((0, a, a) : I3) := fun x y h => (Prod.mk.inj (Prod.mk.inj h).2).1
  have hs : Summable fun a : ℕ => |cf b.ch.1 a a| * 6 ^ a := by
    have h1 := (b.ch.2.2 3).comp_injective (i := fun a : ℕ => (a, a)) fun x y h => (Prod.mk.inj h).1
    refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_) h1
    simp only [Function.comp]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← two_mul, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) a
  rw [Nq_eq, ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) hs, ← hi.tsum_eq]
  · refine tsum_congr fun a => ?_
    simp [cc_K0, wt]
  · rintro ⟨k, a, c⟩ hx
    by_contra hn
    refine hx ?_
    have : cc (K0 b.ch) (k, a, c) = 0 := by
      rw [cc_K0]
      split_ifs with h1
      · simp only at h1
        refine b.ch_rad a c fun h2 => hn ⟨a, ?_⟩
        simp only [h1, h2]
      · rfl
    simp only [this, abs_zero, zero_mul, ENNReal.ofReal_zero]

end RealEv

/-- The bounds of the family, for `N → ∞`. The limit of the core norms. -/
theorem sums_of_sz (fx : Fx) (w : St) (ho : w.Over fx.b) (R : Rd fx) (ϖ ν : ℝ) (h1 : 0 < ϖ) (h2 : ϖ ≤ 1) (h3 : 0 < ν) (h4 : ν ≤ 1) (u : Pth R)
    (r0 : ℝ≥0) (hr : r0 ≤ 1) (hb : ∀ N (h5 : 0 < N), Par.sz ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ u w ≤ r0) (hw : ∀ n, w.Sol fx.t n) :
    ∃ B0 : ℝ≥0, Nq 6 R.Z ν w.ch ≤ B0 ∧ Nq 6 R.Z ν w.al ≤ B0 ∧ Nq 6 R.Z ν w.bs ≤ B0 ∧ Nq 6 R.Z ν w.ks ≤ B0 ∧ Nq 6 R.Z ν w.vs ≤ B0 ∧
      Nq 6 R.Z ν w.hz ≤ B0 ∧ Nq 6 R.Z ν w.hn ≤ B0 ∧ Nl (fx.Λ * R.Ro ^ 2) ν w.E ≤ r0 ∧ Nl (fx.Λ * R.Ro ^ 2) ν w.be ≤ r0 ∧
      Nq 6 R.Z ν w.s ≤ ENNReal.ofReal (fx.Λ * R.Ro ^ 2 / 2) := by
  have hZ := R.Zge
  have ra : Ra 6 R.Z ν := ⟨by norm_num, by nlinarith, by linarith, h3, h4⟩
  have hZ0 : 0 ≤ R.Z := by linarith
  let p : ∀ N, 0 < N → Par fx := fun N h5 => ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩
  -- the core norm for all `N`
  have core : ∀ F : Mu Fld, (∀ N (h5 : 0 < N), (p N h5).K F ≤ r0) → Nq 6 R.Z ν F ≤ r0 := by
    intro F hF
    rw [Nq_eq, ENNReal.tsum_prod']
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rcases Nat.eq_zero_or_pos N with rfl | h5
    · simp
    · refine le_trans (le_of_eq ?_) (((p N h5).co_le_K F).1.trans (hF N h5))
      rw [co_norm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg h3.le k)]
      congr 1
      simp only [cc, wt]
      show _ = ν ^ k * (_ * 6 ^ min x.1 x.2 * R.Z ^ _)
      ring
  have law : ∀ (a : ℕ) (E : Mu ℝ[X]), (∀ N (h5 : 0 < N), (p N h5).lN a E ≤ r0) → 0 ≤ fx.Λ → Nl (fx.Λ * R.Ro ^ 2) ν E ≤ r0 := by
    intro a E hE hΛ
    have hr0 : 0 ≤ fx.Λ * R.Ro ^ 2 := by positivity
    rw [Nl, ENNReal.tsum_prod']
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rcases Nat.eq_zero_or_pos N with rfl | h5
    · simp
    · refine le_trans ?_ (hE N h5)
      rw [← (Summable.tsum_finsetSum fun k _ => ENNReal.summable), Par.lN]
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by have := h3.le; positivity]
      refine ENNReal.ofReal_le_ofReal ?_
      show _ ≤ (fx.Λ * R.Ro ^ 2) ^ n * pw a n * (1 + n * ϖ) ^ 2 * ∑ k ∈ Finset.range N, ν ^ k * |(PowerSeries.coeff k E).coeff n|
      have b1 : 1 ≤ pw a n := (pw_laws a).1 n
      have b2 : (1:ℝ) ≤ (1 + n * ϖ) ^ 2 := one_le_pow₀ (by have := h1.le; have : (0:ℝ) ≤ n * ϖ := by positivity
                                                           linarith)
      have b3 : 0 ≤ ∑ k ∈ Finset.range N, ν ^ k * |(PowerSeries.coeff k E).coeff n| := Finset.sum_nonneg fun k _ => by have := h3.le; positivity
      have b4 : 0 ≤ (fx.Λ * R.Ro ^ 2) ^ n := pow_nonneg hr0 n
      calc ∑ k ∈ Finset.range N, ν ^ k * (fx.Λ * R.Ro ^ 2) ^ n * |(PowerSeries.coeff k E).coeff n|
          = (fx.Λ * R.Ro ^ 2) ^ n * ∑ k ∈ Finset.range N, ν ^ k * |(PowerSeries.coeff k E).coeff n| := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (fx.Λ * R.Ro ^ 2) ^ n * pw a n * (1 + n * ϖ) ^ 2 * _ := by
            refine mul_le_mul_of_nonneg_right ?_ b3
            rw [mul_assoc]
            exact le_mul_of_one_le_right b4 (one_le_mul_of_one_le_of_one_le b1 b2)
  -- the parts of the size
  have parts : ∀ N (h5 : 0 < N), (p N h5).lN 2 w.E ≤ r0 ∧ (p N h5).lN 0 w.be ≤ r0 ∧ (p N h5).K (w.dch fx) ≤ r0 ∧ (p N h5).K (w.dal fx) ≤ r0 ∧
      (p N h5).K w.bs ≤ r0 ∧ (p N h5).K w.ks ≤ r0 ∧ (p N h5).K (w.dvs fx) ≤ r0 ∧ (p N h5).K (w.dFh fx) ≤ r0 := by
    intro N h5
    have h := hb N h5
    have k3 : ∀ F, (p N h5).K F ≤ (p N h5).sz3 u F := fun F => le_add_self.trans le_self_add
    have kk : ∀ F, (p N h5).K F ≤ (p N h5).szk u F := fun F => le_add_self.trans le_self_add
    have kc : ∀ F, (p N h5).K F ≤ (p N h5).szc u F := fun F => le_add_self
    have g1 := (le_self_add.trans le_self_add).trans h
    have g2 := (le_add_self.trans le_self_add).trans h
    refine ⟨(le_self_add.trans (le_self_add.trans le_self_add)).trans g1, (le_add_self.trans (le_self_add.trans le_self_add)).trans g1,
      ((kc _).trans (le_add_self.trans le_self_add)).trans g1, ((k3 _).trans le_add_self).trans g1,
      ((k3 _).trans (le_self_add.trans (le_self_add.trans le_self_add))).trans g2, ((kk _).trans (le_add_self.trans (le_self_add.trans le_self_add))).trans g2,
      ((k3 _).trans (le_add_self.trans le_self_add)).trans g2, ((k3 _).trans le_add_self).trans g2⟩
  have cch := core _ fun N h5 => (parts N h5).2.2.1
  have cal := core _ fun N h5 => (parts N h5).2.2.2.1
  have cbs := core _ fun N h5 => (parts N h5).2.2.2.2.1
  have cks := core _ fun N h5 => (parts N h5).2.2.2.2.2.1
  have cvs := core _ fun N h5 => (parts N h5).2.2.2.2.2.2.1
  have cFh := core _ fun N h5 => (parts N h5).2.2.2.2.2.2.2
  -- the explicit solution
  have k0 : ∀ f : Fld, Nq 6 R.Z ν (K0 f) < ⊤ := fun f => Nq_K0 (by norm_num) hZ0 h3.le f
  have hFh0 : Nq 6 R.Z ν fx.b.st.Fh < ⊤ := by
    have e : ∀ F : Fld, mc (aeval F) (K0 (C fx.b.h1 + C fx.b.h3 * X)) = K0 (aeval F (C fx.b.h1 + C fx.b.h3 * X)) := fun F =>
      PowerSeries.ext fun k => by
        rw [coeff_mc, K0, K0, PowerSeries.coeff_C, PowerSeries.coeff_C]; split_ifs <;> simp
    have e1 : fx.b.st.Fh = K0 (aeval (ze ^ 2) (C fx.b.h1 + C fx.b.h3 * X)) + K0 (aeval (et ^ 2) (C fx.b.h1 + C fx.b.h3 * X)) := by
      rw [← e, ← e]; rfl
    rw [e1]
    exact ((Nq_alg ra).2.1 _ _).trans_lt (ENNReal.add_lt_top.2 ⟨k0 _, k0 _⟩)
  have sp : ∀ (F G : Mu Fld), Nq 6 R.Z ν F ≤ Nq 6 R.Z ν (F - G) + Nq 6 R.Z ν G := fun F G => by
    have := (Nq_alg ra).2.1 (F - G) G; rwa [sub_add_cancel] at this
  have bch : Nq 6 R.Z ν w.ch ≤ r0 + Nq 6 R.Z ν (K0 fx.b.ch) := (sp _ _).trans (add_le_add cch le_rfl)
  have bal : Nq 6 R.Z ν w.al ≤ r0 + Nq 6 R.Z ν (K0 fx.b.al) := (sp _ _).trans (add_le_add cal le_rfl)
  have bvs : Nq 6 R.Z ν w.vs ≤ r0 + Nq 6 R.Z ν (K0 fx.b.v) := (sp _ _).trans (add_le_add cvs le_rfl)
  have bFh : Nq 6 R.Z ν w.Fh ≤ r0 + Nq 6 R.Z ν fx.b.st.Fh := (sp _ _).trans (add_le_add cFh le_rfl)
  have bh := Nq_h (q := 6) (by norm_num) hZ0 h3.le w
  -- the constant `Λ`
  have hS : 0 ≤ ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a := tsum_nonneg fun a => by positivity
  have hθ := fx.θlaw
  have hΛ' : fx.θ ^ 2 * (1 + ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a) ≤ fx.Λ / 2 := by
    refine hθ.trans_eq ?_
    simp only [Fx.Λ, Fx.A]; ring
  have hΛ : 0 ≤ fx.Λ := by
    have : 0 ≤ fx.θ ^ 2 * (1 + ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a) := by positivity
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0∞, B = r0 + Nq 6 R.Z ν (K0 fx.b.ch) + Nq 6 R.Z ν (K0 fx.b.al) + Nq 6 R.Z ν (K0 fx.b.v) + Nq 6 R.Z ν fx.b.st.Fh := ⟨_, rfl⟩
  have hBt : B ≠ ⊤ := by
    rw [hB]
    exact (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, k0 _⟩, k0 _⟩, k0 _⟩, hFh0⟩).ne
  have b0 : (r0 : ℝ≥0∞) ≤ B := by rw [hB]; exact ((le_self_add.trans le_self_add).trans le_self_add).trans le_self_add
  have b1 : r0 + Nq 6 R.Z ν (K0 fx.b.ch) ≤ B := by rw [hB]; exact (le_self_add.trans le_self_add).trans le_self_add
  have b2 : r0 + Nq 6 R.Z ν (K0 fx.b.al) ≤ B := by
    rw [hB]; exact ((add_le_add le_self_add le_rfl).trans le_self_add).trans le_self_add
  have b3 : r0 + Nq 6 R.Z ν (K0 fx.b.v) ≤ B := by
    rw [hB]; exact (add_le_add (le_self_add.trans le_self_add) le_rfl).trans le_self_add
  have b4 : r0 + Nq 6 R.Z ν fx.b.st.Fh ≤ B := by
    rw [hB]; exact add_le_add ((le_self_add.trans le_self_add).trans le_self_add) le_rfl
  refine ⟨B.toNNReal, ?_⟩
  rw [ENNReal.coe_toNNReal hBt]
  refine ⟨bch.trans b1, bal.trans b2, cbs.trans b0, cks.trans b0, bvs.trans b3, bh.1.trans (bFh.trans b4), bh.2.trans (bFh.trans b4),
    law 2 _ (fun N h5 => (parts N h5).1) hΛ, law 0 _ (fun N h5 => (parts N h5).2.1) hΛ, ?_⟩
  have s1 : Nq 6 R.Z ν w.ch ≤ ENNReal.ofReal (1 + ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a) := by
    rw [ENNReal.ofReal_add zero_le_one hS, ENNReal.ofReal_one, ← Nq_ch0 fx.b R.Z ν]
    exact bch.trans (add_le_add (by exact_mod_cast hr) le_rfl)
  refine ((Nq_alg ra).1 _ _).trans ((mul_le_mul' (Nq_yF ra) s1).trans ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc R.Z ^ 2 * (1 + ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a)
      = fx.θ ^ 2 * (1 + ∑' a : ℕ, |cf fx.b.ch.1 a a| * 6 ^ a) * R.Ro ^ 2 := by simp only [Rd.Z]; ring
    _ ≤ fx.Λ / 2 * R.Ro ^ 2 := mul_le_mul_of_nonneg_right hΛ' (sq_nonneg _)
    _ = _ := by ring

end

end ExA

end KerrPerfectFluid
