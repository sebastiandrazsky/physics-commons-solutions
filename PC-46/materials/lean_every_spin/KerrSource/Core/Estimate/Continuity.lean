import KerrSource.Core.Equation.Errors
import KerrSource.Core.Algebra.Homs
import KerrSource.Analysis.Profile

/-! # Dependence of the size on `ν`, and the continuity argument -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

def Par.wν' (p : Par fx) (ν : I01) : Par fx := { p with ν := ν, νnn := ν.2.1, νle := ν.2.2 }

namespace Scale

theorem ph_nu (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (ν : I01) (a : ℕ) (ha : a ≤ 3) :
    ((p.wν' ν).ph u a ha F : p.PA a ha) = Homs.dg 1 1 (ν:ℝ) ((p.wν' 1).ph u a ha F : p.PA a ha) := by
  have h := Homs.dg_evP p.N p.ϖ 1 (LA.sgl 0 Par.xf) (LA.sgl 1 1) (LA.sgl (-1) 1) (fun k => p.toPA a ha (u.l k)) (fun k => p.toPA a ha (u.g k))
    (fun k => p.toPA a ha (u.gi k)) 1 (ν:ℝ) (by norm_num) (abs_le.2 ⟨by linarith [ν.2.1], ν.2.2⟩) F
  rw [one_mul, mul_one] at h
  exact h.symm
theorem at_nu (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (ν : I01) (a : ℕ) (ha : a ≤ 5) (x : ℝ) :
    ((p.wν' ν).at_ u a ha x F : p.PT a) = Homs.dg 1 1 (ν:ℝ) ((p.wν' 1).at_ u a ha x F : p.PT a) := by
  have h := Homs.dg_evP p.N p.ϖ 1 (algebraMap ℝ _ x) (LA.sgl 1 1) (LA.sgl (-1) 1) (fun k => p.toPT a ha (u.l k)) (fun k => p.toPT a ha (u.g k))
    (fun k => p.toPT a ha (u.gi k)) 1 (ν:ℝ) (by norm_num) (abs_le.2 ⟨by linarith [ν.2.1], ν.2.2⟩) F
  rw [one_mul, mul_one] at h
  exact h.symm
theorem co_nu (p : Par fx) (F : Mu Fld) (ν : I01) : ((p.wν' ν).co F : p.CO) = Homs.dg 1 1 (ν:ℝ) ((p.wν' 1).co F : p.CO) := by
  symm
  refine Homs.hom_evN (Homs.dg 1 1 (ν:ℝ) : p.CO →ₐ[ℝ] p.CO) 1 (fun f : p.CO => by
    rw [one_mul]; exact Homs.dg_norm (by norm_num) (by norm_num) (abs_le.2 ⟨by linarith [ν.2.1], ν.2.2⟩) f) _ _ _ _ _ _ p.N _ _
    (Homs.dg_cst _ _ _ _) (Homs.dg_cst _ _ _ _) ?_ F
  show Homs.dg 1 1 (ν:ℝ) (Tr.km p.N ((1 : I01) : ℝ) : p.CO) = Tr.km p.N (ν:ℝ)
  rw [Homs.dg_km, show ((1 : I01) : ℝ) = 1 from rfl, mul_one]

end Scale

/-- Every `μ` comes with one `ν`. -/
theorem h_scale (p : Par fx) (u : Pth p.toRd) (F : Mu Fld) (ν : I01) : (∀ q j, (p.wν' ν).h u F q j = (ν:ℝ) ^ q.2.2 • (p.wν' 1).h u F q j) ∧
    (∀ q, ((p.wν' ν).co F).co q = (ν:ℝ) ^ q.2.2 • ((p.wν' 1).co F).co q) ∧
    ∀ a ha q, ((p.wν' ν).bd u a ha F).co q = (ν:ℝ) ^ q.2.2 • ((p.wν' 1).bd u a ha F).co q := by
  have e : ∀ q : Ix, (1:ℝ) ^ q.1 * 1 ^ q.2.1 * (ν:ℝ) ^ q.2.2 = (ν:ℝ) ^ q.2.2 := fun q => by simp
  refine ⟨fun q j => ?_, fun q => ?_, fun a ha q => ?_⟩
  · have h := congrArg (fun f : p.PA 3 le_rfl => (f.co q).co j) (Scale.ph_nu p u F ν 3 le_rfl)
    simp only [Homs.dg_co, e] at h
    exact h
  · have h := congrArg (fun f : p.CO => f.co q) (Scale.co_nu p F ν)
    simp only [Homs.dg_co, e] at h
    exact h
  · have h := congrArg (fun f : p.PT a => f.co q) (Scale.at_nu p u F ν a ha 1)
    simp only [Homs.dg_co, e] at h
    exact h

namespace Scale

theorem Lpos (fx : Fx) : 0 < fx.Λ := by
  have ha : 0 < Analytic.Amp fx.t := by
    have := Real.sqrt_pos.2 fx.ht.1
    unfold Analytic.Amp Analytic.lam; positivity
  obtain ⟨_, _, _, hG, _⟩ := Analytic.profile_facts' fx.ht
  have hM : 0 < Analytic.M fx.t fx.ρs := mul_pos (pow_pos fx.hs.1 2) (hG _ ⟨fx.hs.1.le, fx.hs.2⟩)
  exact div_pos (mul_pos ha hM) (by norm_num)
/-- A finite sum of powers of `ν`, starting at the power 1. -/
def PL (N : ℕ) (f : I01 → ℝ≥0∞) : Prop :=
  ∃ a : ℕ → ℝ≥0, a 0 = 0 ∧ ∀ ν : I01, f ν = ∑ k ∈ Finset.range N, ((Real.toNNReal ν ^ k * a k : ℝ≥0) : ℝ≥0∞)
theorem PL.add {N : ℕ} {f g : I01 → ℝ≥0∞} (hf : PL N f) (hg : PL N g) : PL N fun ν => f ν + g ν := by
  obtain ⟨a, a0, ha⟩ := hf
  obtain ⟨b, b0, hb⟩ := hg
  refine ⟨fun k => a k + b k, by show a 0 + b 0 = 0; rw [a0, b0, add_zero], fun ν => ?_⟩
  show f ν + g ν = _
  rw [ha, hb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by push_cast; ring
theorem pw_nn (ν : I01) (k : ℕ) : ENNReal.ofReal ((ν:ℝ) ^ k) = ((Real.toNNReal ν ^ k : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.ofReal_pow ν.2.1]; push_cast; rfl
/-- A family of terms, each with one power of `ν`. -/
theorem PL.tsum {ι : Type} {N : ℕ} (f : I01 → ℝ≥0∞) (d : ι → ℕ) (g : ι → ℝ≥0∞) (h0 : ∀ x, d x = 0 → g x = 0) (hN : ∀ x, N ≤ d x → g x = 0)
    (hf : ∀ ν : I01, f ν = ∑' x, ENNReal.ofReal ((ν:ℝ) ^ d x) * g x) (hfin : ∑' x, g x < ⊤) : PL N f := by
  have fin : ∀ k, (∑' x, if d x = k then g x else 0) ≠ ⊤ := fun k =>
    ((ENNReal.tsum_le_tsum fun x => by split_ifs <;> simp).trans_lt hfin).ne
  refine ⟨fun k => (∑' x, if d x = k then g x else 0).toNNReal, ?_, fun ν => ?_⟩
  · show (∑' x, if d x = 0 then g x else 0).toNNReal = 0
    rw [show (∑' x, if d x = 0 then g x else 0) = 0 from ENNReal.tsum_eq_zero.2 fun x => by
      split_ifs with h
      · exact h0 x h
      · rfl]; rfl
  · have e : ∀ x, ENNReal.ofReal ((ν:ℝ) ^ d x) * g x = ∑ k ∈ Finset.range N, ENNReal.ofReal ((ν:ℝ) ^ k) * if d x = k then g x else 0 := fun x => by
      by_cases h : d x < N
      · rw [Finset.sum_eq_single_of_mem (d x) (Finset.mem_range.2 h) fun k _ hk => by rw [ite_eq_right (Ne.symm hk), mul_zero], ite_eq_left rfl]
      · rw [hN x (not_lt.1 h), mul_zero]; symm
        exact Finset.sum_eq_zero fun k _ => by split_ifs <;> simp
    rw [hf, tsum_congr e, Summable.tsum_finsetSum fun k _ => ENNReal.summable]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.tsum_mul_left, pw_nn, ENNReal.coe_mul, ENNReal.coe_toNNReal (fin k)]

theorem pull (ν : I01) (k : ℕ) {c x : ℝ} : ENNReal.ofReal (c * ((ν:ℝ) ^ k * x)) = ENNReal.ofReal ((ν:ℝ) ^ k) * ENNReal.ofReal (c * x) := by
  rw [← ENNReal.ofReal_mul (pow_nonneg ν.2.1 _)]; congr 1; ring
theorem pl_nm {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] (f : I01 → Tr N E) (h : ∀ ν q, (f ν).co q = (ν:ℝ) ^ q.2.2 • (f 1).co q)
    (h0 : ∀ q : Ix, q.2.2 = 0 → (f 1).co q = 0) : PL N fun ν => ‖f ν‖ₑ := by
  have e3 : ∀ ν, ‖f ν‖ₑ = ∑' q, ‖(f ν).co q‖ₑ := fun ν => by
    rw [← ofReal_norm_eq_enorm, show ‖f ν‖ = ∑ q ∈ liveS N, ‖(f ν).co q‖ from rfl, ENNReal.ofReal_sum_of_nonneg fun q _ => norm_nonneg _,
      tsum_eq_sum (s := liveS N)]
    · exact Finset.sum_congr rfl fun q _ => ofReal_norm_eq_enorm _
    · intro q hq
      have hl : ¬ live N q := fun hl => hq (by
        obtain ⟨h1, h2⟩ := hl
        simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega, h2⟩, h1, h2⟩)
      rw [(f ν).van q hl, enorm_zero]
  refine PL.tsum _ (fun q : Ix => q.2.2) (fun q => ‖(f 1).co q‖ₑ) (fun q hq => by rw [h0 q hq, enorm_zero])
    (fun q hq => by rw [(f 1).van q fun h => absurd h.2 (not_lt.2 hq), enorm_zero]) (fun ν => ?_) (by rw [← e3]; exact enorm_lt_top)
  rw [e3]
  refine tsum_congr fun q => ?_
  rw [h, enorm_smul, ← ofReal_norm_eq_enorm ((ν:ℝ) ^ q.2.2), Real.norm_of_nonneg (pow_nonneg ν.2.1 _)]
theorem mcV {F : Mu Fld} (hF : PowerSeries.coeff 0 F = 0) : PowerSeries.coeff 0 (mc V F) = 0 := by rw [coeff_mc, hF, map_zero]
theorem mcVb {F : Mu Fld} (hF : PowerSeries.coeff 0 F = 0) : PowerSeries.coeff 0 (mc Vb F) = 0 := by rw [coeff_mc, hF, map_zero]

section

variable (p : Par fx) (u : Pth p.toRd)

theorem ev0 {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] (z n : B) (N : ℕ) (m : B) (hm : m ^ N = 0) (h : m = 0) (F : Mu Fld)
    (hF : PowerSeries.coeff 0 F = 0) : evN (evF z n) N m hm F = 0 := by
  rw [evN_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [hF, map_zero, mul_zero]
  · rw [h, zero_pow hk.ne', zero_mul]
theorem km0 {N : ℕ} {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] : (Tr.km N ((0 : I01) : ℝ) : Tr N E) = 0 := by
  refine Tr.ext' fun q _ => ?_
  simp [Tr.km, Tr.sgl]
theorem sc0 {q : Ix} (hq : q.2.2 = 0) : ((0 : I01) : ℝ) ^ q.2.2 = 1 := by rw [hq, pow_zero]

variable {F : Mu Fld} (hF : PowerSeries.coeff 0 F = 0)
include u hF

theorem h0 (q : Ix) (j : ℤ) (hq : q.2.2 = 0) : (p.wν' 1).h u F q j = 0 := by
  have h1 := (h_scale p u F 0).1 q j
  rw [sc0 hq, one_smul] at h1
  rw [← h1]
  have : (p.wν' 0).ph u 3 le_rfl F = 0 := ev0 _ _ _ _ _ km0 F hF
  show (((p.wν' 0).ph u 3 le_rfl F).co q).co j = 0
  rw [this]; rfl
theorem co0 (q : Ix) (hq : q.2.2 = 0) : ((p.wν' 1).co F).co q = 0 := by
  have h1 := (h_scale p u F 0).2.1 q
  rw [sc0 hq, one_smul] at h1
  rw [← h1, show (p.wν' 0).co F = 0 from ev0 _ _ _ _ _ km0 F hF]; rfl
theorem bd0 (a : ℕ) (ha : a ≤ 5) (q : Ix) (hq : q.2.2 = 0) : ((p.wν' 1).bd u a ha F).co q = 0 := by
  have h1 := (h_scale p u F 0).2.2 a ha q
  rw [sc0 hq, one_smul] at h1
  rw [← h1, show (p.wν' 0).bd u a ha F = 0 from ev0 _ _ _ _ _ km0 F hF]; rfl
omit hF in
theorem hvan (ν : I01) (q : Ix) (j : ℤ) (hq : p.N ≤ q.2.2) : (p.wν' ν).h u F q j = 0 := by
  show (((p.wν' ν).ph u 3 le_rfl F).co q).co j = 0
  rw [((p.wν' ν).ph u 3 le_rfl F).van q fun h => absurd h.2 (not_lt.2 hq)]; rfl
theorem pl_sN (a : ℕ) (ha : a ≤ 3) : PL p.N fun ν => (p.wν' ν).sN a ((p.wν' ν).h u F) := by
  refine PL.tsum _ (fun q : Ix => q.2.2) (fun q => ∑' j : ℤ, ENNReal.ofReal (om p.Ro p.ri j * pw a j * ‖(p.wν' 1).h u F q j‖))
    (fun q hq => ENNReal.tsum_eq_zero.2 fun j => by rw [h0 p u hF q j hq]; simp)
    (fun q hq => ENNReal.tsum_eq_zero.2 fun j => by rw [hvan p u 1 q j hq]; simp) (fun ν => ?_)
    (((p.wν' 1).sN_mono ha _).trans_lt (finite (p.wν' 1) u F 0 0).1)
  refine tsum_congr fun q => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [(h_scale p u F ν).1 q j, norm_smul, Real.norm_of_nonneg (pow_nonneg ν.2.1 _), pull]; rfl
theorem pl_iN (a : ℕ) (ha : a ≤ 3) : PL p.N fun ν => (p.wν' ν).iN a ((p.wν' ν).h u F) := by
  have i0 : intA 0 = 0 := by simp [intA]
  refine PL.tsum _ (fun q : Ix => q.2.2) (fun q => ∑' j : ℤ, ENNReal.ofReal (om p.Ro p.ri j * pw a j * intA ((p.wν' 1).h u F q j)))
    (fun q hq => ENNReal.tsum_eq_zero.2 fun j => by rw [h0 p u hF q j hq, i0]; simp)
    (fun q hq => ENNReal.tsum_eq_zero.2 fun j => by rw [hvan p u 1 q j hq, i0]; simp) (fun ν => ?_)
    (((p.wν' 1).iN_mono ha _).trans_lt (finite (p.wν' 1) u F 0 0).2.1)
  refine tsum_congr fun q => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [(h_scale p u F ν).1 q j, intA_laws.2.2.1, abs_of_nonneg (pow_nonneg ν.2.1 _), pull]; rfl
theorem pl_co : PL p.N fun ν => ‖(p.wν' ν).co F‖ₑ :=
  let f : I01 → p.CO := fun ν => (p.wν' ν).co F
  pl_nm f (fun ν q => (h_scale p u F ν).2.1 q) (co0 p u hF)
theorem pl_bd (a : ℕ) (ha : a ≤ 5) : PL p.N fun ν => ‖(p.wν' ν).bd u a ha F‖ₑ :=
  let f : I01 → p.PT a := fun ν => (p.wν' ν).bd u a ha F
  pl_nm f (fun ν q => (h_scale p u F ν).2.2 a ha q) (bd0 p u hF a ha)
theorem pl_K : PL p.N fun ν => (p.wν' ν).K F := ((pl_co p u hF).add (pl_co p u (mcV hF))).add (pl_co p u (mcVb hF))
theorem pl_szF (a : ℕ) (ha : a ≤ 3) : PL p.N fun ν => (p.wν' ν).szF u a F :=
  (((pl_sN p u hF a ha).add (pl_sN p u (mcV hF) a ha)).add (pl_iN p u (mcVb hF) a ha)).add (pl_K p u hF)
theorem pl_sz3 : PL p.N fun ν => (p.wν' ν).sz3 u F := (pl_szF p u hF 3 le_rfl).add (pl_sN p u (mcVb hF) 1 (by norm_num))
theorem pl_szk : PL p.N fun ν => (p.wν' ν).szk u F := (pl_szF p u hF 1 (by norm_num)).add (pl_iN p u hF 3 le_rfl)
theorem pl_szc : PL p.N fun ν => (p.wν' ν).szc u F :=
  (((pl_sN p u hF 3 le_rfl).add (pl_sN p u (mcV hF) 1 (by norm_num))).add (pl_sN p u (mcVb hF) 1 (by norm_num))).add (pl_K p u hF)
omit hF in
theorem pl_lN (a : ℕ) {E : Mu ℝ[X]} (hE : PowerSeries.coeff 0 E = 0) : PL p.N fun ν => (p.wν' ν).lN a E := by
  have w0 : ∀ n : ℕ, 0 ≤ (fx.Λ * p.Ro ^ 2) ^ n * pw a n * (1 + n * p.ϖ) ^ 2 := fun n => by
    have h1 := zero_le_one.trans ((pw_laws a).1 n)
    have h2 := (Lpos fx).le
    have h3 := p.ϖpos.le
    positivity
  let g : ℕ → ℕ → ℝ≥0∞ := fun k n => ENNReal.ofReal ((fx.Λ * p.Ro ^ 2) ^ n * pw a n * (1 + n * p.ϖ) ^ 2 * |(PowerSeries.coeff k E).coeff n|)
  have e : ∀ ν : I01, (p.wν' ν).lN a E = ∑ k ∈ Finset.range p.N, ENNReal.ofReal ((ν:ℝ) ^ k) * ∑' n, g k n := fun ν => by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun k _ => ENNReal.summable]
    refine tsum_congr fun n => ?_
    show ENNReal.ofReal ((fx.Λ * p.Ro ^ 2) ^ n * pw a n * (1 + n * p.ϖ) ^ 2 * ∑ k ∈ Finset.range p.N, (ν:ℝ) ^ k * |(PowerSeries.coeff k E).coeff n|) = _
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (w0 n) (mul_nonneg (pow_nonneg ν.2.1 _) (abs_nonneg _))]
    exact Finset.sum_congr rfl fun k _ => pull ν k
  have fin : ∀ k ∈ Finset.range p.N, ∑' n, g k n ≠ ⊤ := fun k hk => by
    have h1 := (finite (p.wν' 1) u 0 E a).2.2.2
    rw [e 1] at h1
    have h2 := (Finset.single_le_sum (f := fun k => ENNReal.ofReal (((1 : I01):ℝ) ^ k) * ∑' n, g k n) (fun _ _ => zero_le) hk).trans_lt h1
    simp only [show ((1 : I01) : ℝ) = 1 from rfl, one_pow, ENNReal.ofReal_one, one_mul] at h2
    exact h2.ne
  refine ⟨fun k => (∑' n, g k n).toNNReal, ?_, fun ν => ?_⟩
  · show (∑' n, g 0 n).toNNReal = 0
    rw [show ∑' n, g 0 n = 0 from ENNReal.tsum_eq_zero.2 fun n => by simp [g, hE]]; rfl
  · show (p.wν' ν).lN a E = _
    rw [e]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [pw_nn, ENNReal.coe_mul, ENNReal.coe_toNNReal (fin k hk)]

end

end Scale

/-- A finite sum of powers. -/
theorem sz_poly (p : Par fx) (u : Pth p.toRd) (w : St) (hw : w.Sol fx.t p.N) (ho : w.Over fx.b) :
    ∃ a b : ℕ → ℝ≥0, a 0 = 0 ∧ (∀ ν : I01, (p.wν' ν).sz u w = ∑ k ∈ Finset.range p.N, ((Real.toNNReal ν ^ k * a k : ℝ≥0) : ℝ≥0∞)) ∧
      (b 0 : ℝ≥0∞) = ‖u.l 0‖ₑ + ‖u.g 0‖ₑ + ‖u.gi 0‖ₑ ∧
      ∀ ν : I01, (p.wν' ν).pN u = ∑ k ∈ Finset.range p.N, ((Real.toNNReal ν ^ k * b k : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := ho
  have c1 : PowerSeries.coeff 0 (w.dch fx) = 0 := by unfold St.dch; rw [map_sub, o1]; simp
  have c2 : PowerSeries.coeff 0 (w.dal fx) = 0 := by unfold St.dal; rw [map_sub, o2]; simp
  have c3 : PowerSeries.coeff 0 (w.dvs fx) = 0 := by unfold St.dvs; rw [map_sub, o5]; simp
  have c4 : PowerSeries.coeff 0 (w.dFh fx) = 0 := by
    have : PowerSeries.coeff 0 fx.b.st.hh = PowerSeries.coeff 0 w.hh := by rw [o8]; simp [Base.st]
    unfold St.dFh St.Fh St.hz St.hn; simp only [map_sub, map_add, coeff_mc, this, sub_self]
  have c5 : PowerSeries.coeff 0 (w.dX fx) = 0 := by unfold St.dX cF; rw [map_sub, o6]; simp
  have c6 : PowerSeries.coeff 0 (w.drr fx) = 0 := by unfold St.drr; rw [map_sub, o7, sub_self]
  have c7 : PowerSeries.coeff 0 (w.dth fx) = 0 := by unfold St.dth cF cM; rw [map_sub, coeff_mc, o11]; simp
  obtain ⟨a, a0, ha⟩ := (((((Scale.pl_lN p u 2 o9).add (Scale.pl_lN p u 0 o10)).add (Scale.pl_szc p u c1)).add (Scale.pl_sz3 p u c2)).add
    ((((Scale.pl_sz3 p u o3).add (Scale.pl_szk p u o4)).add (Scale.pl_sz3 p u c3)).add (Scale.pl_sz3 p u c4))).add
    (((Scale.pl_bd p u c5 1 (by norm_num)).add (Scale.pl_bd p u c6 3 (by norm_num))).add (Scale.pl_co p u c7))
  refine ⟨a, fun k => ‖u.l k‖₊ + ‖u.g k‖₊ + ‖u.gi k‖₊, a0, ha, rfl, fun ν => ?_⟩
  refine Finset.sum_congr rfl fun k _ => ?_
  show ENNReal.ofReal ((ν:ℝ) ^ k) * _ = _
  rw [Scale.pw_nn, ENNReal.coe_mul]; rfl

theorem poly_cont (N : ℕ) (a : ℕ → ℝ≥0) : Continuous fun ν : I01 => ∑ k ∈ Finset.range N, ((Real.toNNReal ν ^ k * a k : ℝ≥0) : ℝ≥0∞) := by
  refine continuous_finsetSum _ fun k _ => ENNReal.continuous_coe.comp ?_
  exact ((continuous_real_toNNReal.comp continuous_subtype_val).pow k).mul continuous_const
theorem poly_zero (N : ℕ) (hN : 0 < N) (a : ℕ → ℝ≥0) :
    ∑ k ∈ Finset.range N, ((Real.toNNReal ((0 : I01) : ℝ) ^ k * a k : ℝ≥0) : ℝ≥0∞) = a 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; exact absurd (Finset.mem_range.2 hN) h

theorem size_cont' (p : Par fx) (u : Pth p.toRd) (w : St) (hw : w.Sol fx.t p.N) (ho : w.Over fx.b) :
    Continuous (fun ν : I01 => (p.wν' ν).sz u w) ∧ Continuous (fun ν : I01 => (p.wν' ν).pN u) ∧ (p.wν' 0).sz u w = 0 ∧
      (p.wν' 0).pN u = ‖u.l 0‖ₑ + ‖u.g 0‖ₑ + ‖u.gi 0‖ₑ := by
  obtain ⟨a, b, a0, ha, b0, hb⟩ := sz_poly p u w hw ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ha]; exact poly_cont _ _
  · simp only [hb]; exact poly_cont _ _
  · rw [ha, poly_zero _ p.Npos, a0]; rfl
  · rw [hb, poly_zero _ p.Npos, b0]

/-- Continuity argument on `[0, ν₀]`. -/
theorem boot' {f g : I01 → ℝ≥0∞} (hf : Continuous f) (hg : Continuous g) {r δ ν0 : ℝ≥0} (hr : 0 < r) (hδ : 0 < δ)
    (f0 : f 0 ≤ r / 2) (g0 : g 0 ≤ δ / 2)
    (step : ∀ ν : I01, (ν : ℝ) ≤ ν0 → f ν ≤ r → g ν ≤ δ → f ν ≤ r / 2 ∧ g ν ≤ δ / 2) :
    ∀ ν : I01, (ν : ℝ) ≤ ν0 → f ν ≤ r ∧ g ν ≤ δ := by
  have half : ∀ {x : ℝ≥0}, 0 < x → (x : ℝ≥0∞) / 2 < x := fun h =>
    ENNReal.half_lt_self (by exact_mod_cast h.ne') ENNReal.coe_ne_top
  let O : Set I01 := {ν | f ν < r ∧ g ν < δ}
  have oO : IsOpen O := (isOpen_lt hf continuous_const).inter (isOpen_lt hg continuous_const)
  intro ν hν
  have conn : IsPreconnected (Set.Icc (0 : I01) ν) := isPreconnected_Icc
  have hsub : Set.Icc (0 : I01) ν ⊆ O := by
    have h0 : (0 : I01) ∈ Set.Icc (0 : I01) ν ∩ O := ⟨⟨le_rfl, ν.2.1⟩, f0.trans_lt (half hr), g0.trans_lt (half hδ)⟩
    refine conn.subset_of_closure_inter_subset oO ⟨0, h0⟩ ?_
    rintro x ⟨hx, hx2⟩
    have cl : f x ≤ r ∧ g x ≤ δ :=
      closure_minimal (s := O) (t := {y | f y ≤ r} ∩ {y | g y ≤ δ}) (fun y hy => And.intro (le_of_lt hy.1) (le_of_lt hy.2))
        ((isClosed_le hf continuous_const).inter (isClosed_le hg continuous_const)) hx
    have := step x (le_trans (by exact_mod_cast hx2.2) hν) cl.1 cl.2
    exact ⟨this.1.trans_lt (half hr), this.2.trans_lt (half hδ)⟩
  exact ⟨(hsub ⟨ν.2.1, le_rfl⟩).1.le, (hsub ⟨ν.2.1, le_rfl⟩).2.le⟩

end

end ExA

end KerrPerfectFluid
