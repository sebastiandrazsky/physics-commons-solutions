import KerrSource.Core.Setup.NormLemmas

/-! # The norm of the core, symmetry, and the small coupling between the modes -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

/-- Boundary values of a field, orders `< N`, with the weight of the core. -/
def Par.bC (p : Par fx) (F : Mu Fld) : ℝ≥0∞ := ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) *
  ∑' d : ℤ, ENNReal.ofReal ((1 + |(d:ℝ)|) * |rS (PowerSeries.coeff k F).1 d| * p.Z ^ d.natAbs)
/-- Symmetric in all orders `< N`. -/
def SymN (N : ℕ) (F : Mu Fld) : Prop := ∀ k < N, Sym (PowerSeries.coeff k F)

/-- Symmetric and even on `S`. For fields like `V_{b_*}`, that are symmetric only there. -/
def SymS (N : ℕ) (F : Mu Fld) : Prop := ∀ k < N, (∀ d, rS (PowerSeries.coeff k F).1 d = rS (PowerSeries.coeff k F).1 (-d)) ∧
    ∀ d, Odd d → rS (PowerSeries.coeff k F).1 d = 0

namespace Core

/-! ### Restriction to `S` -/

theorem rS_nat (F : FR) (n : ℕ) : rS F n = ∑' a : ℕ, cf F a (a + n) := by
  unfold rS; exact tsum_congr fun a => by rw [if_pos (by omega), Int.toNat_natCast]
theorem rS_neg (F : FR) (n : ℕ) : rS F (-(n:ℤ)) = ∑' a : ℕ, cf F (a + n) a := by
  unfold rS; refine tsum_congr fun a => ?_
  split_ifs with h
  · have h0 : n = 0 := by omega
    subst h0; rfl
  · rw [neg_neg, Int.toNat_natCast]
theorem rS_sym {F : FR} (h : ∀ a b, cf F a b = cf F b a) (d : ℤ) : rS F d = rS F (-d) := by
  have hn : ∀ n : ℕ, rS F n = rS F (-(n:ℤ)) := fun n => by
    rw [rS_nat, rS_neg]; exact tsum_congr fun a => h _ _
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · exact hn n
  · rw [neg_neg]; exact (hn n).symm
theorem rS_odd {F : FR} (h : ∀ a b, Odd (a + b) → cf F a b = 0) (d : ℤ) (hd : Odd d) : rS F d = 0 := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · have hn : Odd n := by exact_mod_cast hd
    rw [rS_nat]; exact (tsum_congr fun a => h _ _ (by obtain ⟨k, rfl⟩ := hn; exact ⟨a + k, by ring⟩)).trans tsum_zero
  · have hn : Odd n := by have h1 := hd.neg; rw [neg_neg] at h1; exact_mod_cast h1
    rw [rS_neg]; exact (tsum_congr fun a => h _ _ (by obtain ⟨k, rfl⟩ := hn; exact ⟨a + k, by ring⟩)).trans tsum_zero
theorem V_odd {F : FR} (h : ∀ a b, Odd (a + b) → cf F a b = 0) : ∀ a b, Odd (a + b) → cf (VR F) a b = 0 := fun a b hab => by
  rw [VR, cf_mkF, h a b hab, mul_zero]
theorem V_S (F : Fld) (hs : ∀ a b, cf F.1 a b = cf F.1 b a) (h0 : VS F) (d : ℤ) : rS (VR F.1) d = rS (VR F.1) (-d) := by
  have hf := (FinE_ops.2.2 F.1 F.2).1
  have hn : ∀ n : ℕ, rS (VR F.1) n = rS (VR F.1) (-(n:ℤ)) := fun n => by
    have h1 := Fields.rS_sum hf n
    have h2 := Fields.rS_sum F.2 n
    simp only [Int.natCast_nonneg, if_true, Int.toNat_natCast] at h1 h2
    have h3 : ∑' a : ℕ, cf F.1 a (a + n) = 0 := by rw [← rS_nat]; exact h0 n
    rw [rS_nat, rS_neg]
    calc _ = ∑' a : ℕ, cf (VR F.1) a (a + n) + ∑' a : ℕ, (n:ℝ) * cf F.1 a (a + n) := by rw [tsum_mul_left, h3, mul_zero, add_zero]
      _ = _ := by
        rw [← h1.tsum_add (h2.mul_left _)]
        refine tsum_congr fun a => ?_
        simp only [VR, cf_mkF]; rw [hs (a + n) a]; push_cast; ring
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · exact hn n
  · rw [neg_neg]; exact (hn n).symm

/-! ### The norm -/

section

variable {G E : Type} [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E]

/-- Coefficient functionals. -/
def cL [CompleteSpace E] (W : Wgt G E) (j : G) : LA W →L[ℝ] E :=
  LinearMap.mkContinuous { toFun := fun f => f.co j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } (W.c j)⁻¹ fun f => by
    have h2 := (W.lo j (f.co j)).trans (f.sm.le_tsum j fun i _ => W.nonneg i _)
    rw [inv_mul_eq_div, le_div_iff₀ (W.c_pos j), mul_comm]; exact h2
theorem mem_live {N : ℕ} {q : Ix} (h : live N q) : q ∈ liveS N := by
  have h' := h
  obtain ⟨h1, h2⟩ := h'
  simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega, h2⟩, h⟩
def cT (N : ℕ) (E : Type) [NormedCommRing E] [NormedAlgebra ℝ E] (q : Ix) : Tr N E →L[ℝ] E :=
  LinearMap.mkContinuous { toFun := fun f => f.co q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul]
    by_cases hq : live N q
    · exact Finset.single_le_sum (f := fun q => ‖f.co q‖) (fun _ _ => norm_nonneg _) (mem_live hq)
    · show ‖f.co q‖ ≤ _
      rw [f.van q hq, norm_zero]; exact norm_nonneg _
theorem cL_apply [CompleteSpace E] (W : Wgt G E) (j : G) (f : LA W) : cL W j f = f.co j := rfl
theorem cT_apply (N : ℕ) (q : Ix) (f : Tr N E) : cT N E q f = f.co q := rfl
theorem sgl_co [CompleteSpace E] [DecidableEq G] {W : Wgt G E} (i j : G) (c : E) : (LA.sgl i c : LA W).co j = if j = i then c else 0 := by
  unfold LA.sgl; dsimp only; split_ifs <;> rfl
theorem sgl_pow [CompleteSpace E] {W : Wgt G E} (i : G) (k : ℕ) : (LA.sgl i 1 : LA W) ^ k = LA.sgl (k • i) 1 := by
  induction k with
  | zero => rw [pow_zero, zero_smul]; rfl
  | succ k ih => rw [pow_succ, ih, LA.sgl_mul, one_mul, succ_nsmul]
theorem cst_mul (N : ℕ) (a b : E) : (Tr.cst N a * Tr.cst N b : Tr N E) = Tr.cst N (a * b) := Tr.sgl_mul _ _ _ _
theorem cst_pow (N : ℕ) (a : E) (k : ℕ) : (Tr.cst N a : Tr N E) ^ k = Tr.cst N (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, ih, cst_mul, pow_succ]
theorem km_pw (N : ℕ) (ν : ℝ) (k : ℕ) : (Tr.km N ν : Tr N E) ^ k = Tr.sgl (0, 0, k) (algebraMap ℝ E (ν ^ k)) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, map_one]; rfl
  | succ k ih => rw [pow_succ, ih, Tr.km, Tr.sgl_mul, ← map_mul, ← pow_succ]; rfl

end

variable (p : Par fx)

def io (q : ℕ × ℕ) : ℤ × ℤ := (q.1, q.2)
theorem io_inj : Function.Injective io := fun a b h => by
  have h1 := Prod.mk.inj h
  exact Prod.ext (Int.ofNat_injective h1.1) (Int.ofNat_injective h1.2)
abbrev Wc : Wgt (ℤ × ℤ) ℝ := Wco 6 p.Z (by norm_num) (by have := p.Zge; nlinarith) (by have := p.Zge; linarith)

theorem Wc_io (q : ℕ × ℕ) (c : ℝ) : (Wc p).n (io q) c = |c| * 6 ^ min q.1 q.2 * p.Z ^ ((q.1 - q.2) + (q.2 - q.1)) := by
  show 6 ^ (min (q.1:ℤ) (q.2:ℤ)) * p.Z ^ |(q.1:ℤ) - (q.2:ℤ)| * |c| = _
  have h1 : min (q.1:ℤ) (q.2:ℤ) = ((min q.1 q.2 : ℕ) : ℤ) := by omega
  have h2 : |(q.1:ℤ) - (q.2:ℤ)| = (((q.1 - q.2) + (q.2 - q.1) : ℕ) : ℤ) := by rw [abs_eq_max_neg]; omega
  rw [h1, h2, zpow_natCast, zpow_natCast]; ring
def gc (F : FR) (j : ℤ × ℤ) : ℝ := if 0 ≤ j.1 ∧ 0 ≤ j.2 then cf F j.1.toNat j.2.toNat else 0
theorem gc_io (F : FR) (q : ℕ × ℕ) : gc F (io q) = cf F q.1 q.2 := by
  rw [gc, if_pos ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩]; rfl
theorem gc_out (F : FR) (j : ℤ × ℤ) (h : j ∉ Set.range io) : gc F j = 0 := if_neg fun h' => h
  ⟨(j.1.toNat, j.2.toNat), Prod.ext (Int.toNat_of_nonneg h'.1) (Int.toNat_of_nonneg h'.2)⟩
/-- A field as an element of the algebra of the core. -/
def Gt (F : Fld) : LA (Wc p) := ⟨gc F.1, by
  rw [← io_inj.summable_iff fun j hj => by rw [gc_out _ _ hj, (Wc p).zero]]
  refine Summable.of_nonneg_of_le (fun q => (Wc p).nonneg _ _) (fun q => ?_) (F.2.2 p.Z)
  show (Wc p).n (io q) (gc F.1 (io q)) ≤ _
  have hZ := p.Zge
  rw [gc_io, Wc_io, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc (6:ℝ) ^ min q.1 q.2 * p.Z ^ ((q.1 - q.2) + (q.2 - q.1)) ≤ p.Z ^ min q.1 q.2 * p.Z ^ ((q.1 - q.2) + (q.2 - q.1)) := by gcongr
    _ = p.Z ^ (min q.1 q.2 + ((q.1 - q.2) + (q.2 - q.1))) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)⟩
theorem Gt_norm (F : Fld) : ‖Gt p F‖ₑ = ∑' q : ℕ × ℕ, ENNReal.ofReal (|cf F.1 q.1 q.2| * 6 ^ min q.1 q.2 * p.Z ^ ((q.1 - q.2) + (q.2 - q.1))) := by
  rw [← ofReal_norm_eq_enorm, LA.norm_def, ENNReal.ofReal_tsum_of_nonneg (fun j => (Wc p).nonneg j _) (Gt p F).sm,
    ← io_inj.tsum_eq]
  · exact tsum_congr fun q => by rw [show (Gt p F).co (io q) = cf F.1 q.1 q.2 from gc_io _ _, Wc_io]
  · intro j hj
    by_contra h
    exact hj (by show ENNReal.ofReal ((Wc p).n j (gc F.1 j)) = 0; rw [gc_out _ _ h, (Wc p).zero, ENNReal.ofReal_zero])
theorem evF_co (F : Fld) : evF (Tr.cst p.N (LA.sgl (1, 0) 1) : p.CO) (Tr.cst p.N (LA.sgl (0, 1) 1)) F = Tr.cst p.N (Gt p F) := by
  have hm : ∀ q : ℕ × ℕ, (Tr.cst p.N (LA.sgl (1, 0) 1) : p.CO) ^ q.1 * (Tr.cst p.N (LA.sgl (0, 1) 1)) ^ q.2 = Tr.cst p.N (LA.sgl (io q) 1) := fun q => by
    rw [cst_pow, cst_pow, cst_mul, sgl_pow, sgl_pow, LA.sgl_mul, one_mul]
    congr 2
    exact Prod.ext (by simp [io]) (by simp [io])
  have hs := ((evR_laws (Tr.cst p.N (LA.sgl (1, 0) 1) : p.CO) (Tr.cst p.N (LA.sgl (0, 1) 1))).2.2.2 F.1 F.2).of_norm
  refine Tr.ext' fun q hq => LA.ext' fun j => ?_
  show ((cL (Wc p) j).comp (cT p.N _ q)) (∑' r : ℕ × ℕ, _) = _
  rw [((cL (Wc p) j).comp (cT p.N _ q)).map_tsum hs]
  simp only [hm, map_smul, ContinuousLinearMap.comp_apply, cT_apply, cL_apply]
  show ∑' r : ℕ × ℕ, cf F.1 r.1 r.2 • LA.co (if q = (0, 0, 0) ∧ live p.N q then LA.sgl (io r) 1 else 0) j =
    LA.co (if q = (0, 0, 0) ∧ live p.N q then Gt p F else 0) j
  by_cases h : q = (0, 0, 0) ∧ live p.N q
  · simp only [if_pos h]
    simp only [sgl_co]
    show _ = gc F.1 j
    by_cases hj : j ∈ Set.range io
    · obtain ⟨r, rfl⟩ := hj
      rw [tsum_eq_single r fun r' hr' => by rw [if_neg fun h => hr' (io_inj h).symm, smul_zero], if_pos rfl, gc_io]; simp
    · rw [gc_out _ _ hj]
      refine (tsum_congr fun r => ?_).trans tsum_zero
      rw [if_neg fun h => hj ⟨r, h.symm⟩, smul_zero]
  · simp only [if_neg h, LA.co_zero, smul_zero, tsum_zero]
theorem co_co (F : Mu Fld) (q : Ix) : (p.co F).co q = if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < p.N then p.ν ^ q.2.2 • Gt p (PowerSeries.coeff q.2.2 F) else 0 := by
  have h1 : p.co F = ∑ k ∈ Finset.range p.N, Tr.sgl (0, 0, k) (p.ν ^ k • Gt p (PowerSeries.coeff k F)) := by
    unfold Par.co
    rw [evN_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evF_co, km_pw, Tr.cst, Tr.sgl_mul, ← Algebra.smul_def]; rfl
  rw [h1, ← cT_apply, map_sum]
  show ∑ k ∈ Finset.range p.N, (if q = (0, 0, k) ∧ live p.N q then p.ν ^ k • Gt p (PowerSeries.coeff k F) else 0) = _
  obtain ⟨a, b, c⟩ := q
  dsimp only
  split_ifs with h
  · obtain ⟨rfl, rfl, h3⟩ := h
    rw [Finset.sum_eq_single c]
    · exact if_pos ⟨rfl, by norm_num, h3⟩
    · intro k _ hk; exact if_neg fun h => hk (Prod.mk.inj (Prod.mk.inj h.1).2).2.symm
    · intro h; exact absurd (Finset.mem_range.2 h3) h
  · refine Finset.sum_eq_zero fun k hk => if_neg ?_
    rintro ⟨h4, h5⟩
    simp only [Prod.mk.injEq] at h4
    exact h ⟨h4.1, h4.2.1, h5.2⟩

end Core

theorem symS_of_sym {N : ℕ} {F : Mu Fld} (h : SymN N F) : SymS N F := fun k hk =>
  ⟨Core.rS_sym (h k hk).1, Core.rS_odd (h k hk).2⟩
/-- If `F = 0` on `S` then `V_F = V̄_F` there. -/
theorem symS_V {N : ℕ} {F : Mu Fld} (h : SymN N F) (h0 : ∀ k < N, VS (PowerSeries.coeff k F)) : SymS N (mc V F) := fun k hk => by
  rw [coeff_mc]
  exact ⟨Core.V_S _ (h k hk).1 (h0 k hk), Core.rS_odd (Core.V_odd (h k hk).2)⟩
/-- The norm of the core, written out. -/
theorem co_norm (p : Par fx) (F : Mu Fld) : ‖p.co F‖ₑ = ∑ k ∈ Finset.range p.N, ENNReal.ofReal (p.ν ^ k) *
    ∑' q : ℕ × ℕ, ENNReal.ofReal (|cf (PowerSeries.coeff k F).1 q.1 q.2| * 6 ^ min q.1 q.2 * p.Z ^ ((q.1 - q.2) + (q.2 - q.1))) := by
  have hN : ∀ k ∈ Finset.range p.N, ‖(p.co F).co (0, 0, k)‖ₑ = ENNReal.ofReal (p.ν ^ k) * ‖Core.Gt p (PowerSeries.coeff k F)‖ₑ := fun k hk => by
    rw [Core.co_co, if_pos ⟨rfl, rfl, Finset.mem_range.1 hk⟩, enorm_smul, Real.enorm_eq_ofReal (pow_nonneg p.νnn _)]
  have e2 : ‖p.co F‖ₑ = ∑ q ∈ liveS p.N, ‖(p.co F).co q‖ₑ := by
    rw [← ofReal_norm_eq_enorm, show ‖p.co F‖ = ∑ q ∈ liveS p.N, ‖(p.co F).co q‖ from rfl, ENNReal.ofReal_sum_of_nonneg fun q _ => norm_nonneg _]
    exact Finset.sum_congr rfl fun q _ => ofReal_norm_eq_enorm _
  rw [e2, ← Finset.sum_subset (s₁ := (Finset.range p.N).image fun k => ((0, 0, k) : Ix))]
  · rw [Finset.sum_image fun a _ b _ h => (Prod.mk.inj (Prod.mk.inj h).2).2]
    exact Finset.sum_congr rfl fun k hk => by rw [hN k hk, Core.Gt_norm]
  · intro q hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
    exact Core.mem_live ⟨by norm_num, Finset.mem_range.1 hk⟩
  · intro q _ hq
    rw [Core.co_co, if_neg, enorm_zero]
    rintro ⟨h1, h2, h3⟩
    exact hq (Finset.mem_image.2 ⟨q.2.2, Finset.mem_range.2 h3, Prod.ext h1.symm (Prod.ext h2.symm rfl)⟩)

namespace Core

/-! ### The operator `PP` on symmetric fields -/

theorem anti_sum (n : ℕ) (f : ℕ → ℝ) (h : ∀ j < n, f (n - 1 - j) = -f j) : ∑ j ∈ Finset.range n, f j = 0 := by
  have h1 := Finset.sum_range_reflect f n
  have h2 : ∑ j ∈ Finset.range n, f (n - 1 - j) = -∑ j ∈ Finset.range n, f j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.1 hj)
  linarith
/-- Closed formula: only harmonics higher than the one that is computed. -/
theorem PP_sym {G : FR} (hs : ∀ a b, cf G a b = cf G b a) (a d : ℕ) :
    cf (PPR G) a (a + d) = -∑ i ∈ Finset.range (a + 1), ((d:ℝ) + 2 * i + 2) * cf G (a + d + 2 + i) (a - i) := by
  set g : ℕ → ℝ := fun j => cf G (a + 1 + j) (a + d + 1 - j) with hg
  have h1 : cf (dvR (DzR G - DnR G)) a (a + d) =
      -∑ i ∈ Finset.range (a + d + 1), (((a:ℝ) + 2 + i) * g (i + 1) - ((a:ℝ) + d + 1 - i) * g i) := by
    rw [dvR, cf_mkF, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ a + d := by rw [Finset.mem_range] at hi; omega
    simp only [Fields.cf_sub, DzR, DnR, cf_mkF, hg]
    rw [hs (a + d - i + 1) (a + 1 + i), hs (a + d - i) (a + 1 + i + 1), show a + 1 + (i + 1) = a + 1 + i + 1 by ring,
      show a + d + 1 - (i + 1) = a + d - i by omega, show a + d + 1 - i = a + d - i + 1 by omega]
    push_cast [Nat.cast_sub hi']
    ring
  have h2 : ∑ i ∈ Finset.range (a + d + 1), ((a:ℝ) + 2 + i) * g (i + 1) =
      ∑ j ∈ Finset.range (a + d + 2), ((a:ℝ) + 1 + j) * g j - (a + 1) * g 0 := by
    rw [Finset.sum_range_succ' _ (a + d + 1)]
    push_cast
    rw [add_zero, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i ∈ Finset.range (a + d + 1), ((a:ℝ) + d + 1 - i) * g i = ∑ j ∈ Finset.range (a + d + 2), ((a:ℝ) + d + 1 - j) * g j := by
    rw [Finset.sum_range_succ _ (a + d + 1)]
    push_cast; ring
  have h4 : ∑ j ∈ Finset.range (a + d + 2), (2 * (j:ℝ) - d) * g j = ∑ i ∈ Finset.range (a + 1), ((d:ℝ) + 2 * i + 2) * cf G (a + d + 2 + i) (a - i) := by
    rw [show a + d + 2 = (d + 1) + (a + 1) by ring, Finset.sum_range_add, anti_sum, zero_add]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ a := by rw [Finset.mem_range] at hi; omega
      simp only [hg]
      rw [show a + 1 + (d + 1 + i) = a + d + 2 + i by ring, show a + d + 1 - (d + 1 + i) = a - i by omega]
      push_cast; ring
    · intro j hj
      simp only [hg]
      rw [show d + 1 - 1 - j = d - j by omega, hs (a + 1 + (d - j)), show a + d + 1 - (d - j) = a + 1 + j by omega,
        show a + 1 + (d - j) = a + d + 1 - j by omega, Nat.cast_sub (show j ≤ d by omega)]
      ring
  rw [PPR, cf_mkF, if_pos (by omega), h1, Finset.sum_sub_distrib, h2, h3, ← h4]
  have h5 : cf G (a + 1) (a + d + 1) = g 0 := rfl
  have h6 : ∑ j ∈ Finset.range (a + d + 2), (2 * (j:ℝ) - d) * g j = ∑ j ∈ Finset.range (a + d + 2), ((a:ℝ) + 1 + j) * g j -
      ∑ j ∈ Finset.range (a + d + 2), ((a:ℝ) + d + 1 - j) * g j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h5, h6]; ring

/-- One term of the norm of the core. -/
def nt (Z : ℝ) (F : FR) (q : ℕ × ℕ) : ℝ := |cf F q.1 q.2| * 6 ^ min q.1 q.2 * Z ^ ((q.1 - q.2) + (q.2 - q.1))
theorem nt_nn {Z : ℝ} (hZ : 6 ≤ Z) (F : FR) (q : ℕ × ℕ) : 0 ≤ nt Z F q := by unfold nt; positivity
theorem PP_term {Z : ℝ} (hZ : 6 ≤ Z) {G : FR} (hs : ∀ a b, cf G a b = cf G b a) (a d : ℕ) : nt Z (PPR G) (a, a + d) ≤
    ∑ i ∈ Finset.range (a + 1), (1 / Z * (1 / 2) ^ i) * (nt Z (VR G) (a + d + 2 + i, a - i) + nt Z (VbR G) (a + d + 2 + i, a - i)) := by
  have hZ0 : 0 < Z := by linarith
  unfold nt
  rw [PP_sym hs, abs_neg, mul_assoc]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨c, rfl⟩ : ∃ c, a = c + i := ⟨a - i, by rw [Finset.mem_range] at hi; omega⟩
  dsimp only
  simp only [VR, VbR, cf_mkF]
  rw [show c + i - i = c by omega, show min (c + i) (c + i + d) = c + i by omega, show min (c + i + d + 2 + i) c = c by omega,
    show c + i - (c + i + d) + (c + i + d - (c + i)) = d by omega, show c + i + d + 2 + i - c + (c - (c + i + d + 2 + i)) = d + 2 * i + 2 by omega]
  rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, abs_of_nonneg (by positivity : (0:ℝ) ≤ d + 2 * i + 2)]
  set x := |cf G (c + i + d + 2 + i) c|
  have hx : 0 ≤ x := abs_nonneg _
  have h1 : (6:ℝ) ^ (c + i) * Z ^ d ≤ (1 / Z * (1 / 2) ^ i) * (6 ^ c * Z ^ (d + 2 * i + 2)) := by
    have h2 : (12:ℝ) ^ i ≤ (Z ^ 2) ^ i := pow_le_pow_left₀ (by norm_num) (by nlinarith) i
    have h3 : (6:ℝ) ^ i = 12 ^ i * (1 / 2) ^ i := by rw [← mul_pow]; norm_num
    calc (6:ℝ) ^ (c + i) * Z ^ d = 6 ^ c * Z ^ d * (1 / 2) ^ i * 12 ^ i := by rw [pow_add, h3]; ring
      _ ≤ 6 ^ c * Z ^ d * (1 / 2) ^ i * (Z ^ 2) ^ i := by gcongr
      _ ≤ 6 ^ c * Z ^ d * (1 / 2) ^ i * (Z ^ 2) ^ i * Z := le_mul_of_one_le_right (by positivity) (by linarith)
      _ = _ := by rw [pow_add, pow_add, pow_mul]; field_simp
  have h4 : ((d:ℝ) + 2 * i + 2) * x ≤ (((c + i + d + 2 + i : ℕ) : ℝ) * x + (c:ℝ) * x) := by
    rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ hx
    push_cast; have hc : (0:ℝ) ≤ c := Nat.cast_nonneg c; linarith
  calc _ ≤ (((c + i + d + 2 + i : ℕ) : ℝ) * x + (c:ℝ) * x) * ((1 / Z * (1 / 2) ^ i) * (6 ^ c * Z ^ (d + 2 * i + 2))) :=
        mul_le_mul h4 h1 (by positivity) (by positivity)
    _ = _ := by ring
/-- Reindexing of the terms with `i ≤ a`. -/
theorem shift_le (T : ℕ × ℕ → ℝ≥0∞) (i : ℕ) : ∑' q : ℕ × ℕ, (if i ≤ q.1 then T (q.2 + 2 + i, q.1 - i) else 0) ≤ ∑' q, T q := by
  have hg : Function.Injective fun q : ℕ × ℕ => ((q.1 + i, q.2) : ℕ × ℕ) := fun a b h => by
    have h1 := Prod.mk.inj h
    exact Prod.ext (Nat.add_right_cancel h1.1) h1.2
  have hk : Function.Injective fun q : ℕ × ℕ => ((q.2 + 2 + i, q.1) : ℕ × ℕ) := fun a b h => by
    have h1 := Prod.mk.inj h
    exact Prod.ext h1.2 (by have := h1.1; omega)
  rw [← hg.tsum_eq]
  · refine le_trans (ENNReal.tsum_le_tsum fun q => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hk T)
    dsimp only
    rw [if_pos (by omega), show q.1 + i - i = q.1 by omega]
  · intro q hq
    by_cases h : i ≤ q.1
    · exact ⟨(q.1 - i, q.2), Prod.ext (by dsimp only; omega) rfl⟩
    · exact absurd (if_neg h) hq
theorem PP_one {Z : ℝ} (hZ : 6 ≤ Z) {G : FR} (hs : ∀ a b, cf G a b = cf G b a) : ∑' q, ENNReal.ofReal (nt Z (PPR G) q) ≤
    ENNReal.ofReal (2 / Z) * (∑' q, ENNReal.ofReal (nt Z (VR G) q) + ∑' q, ENNReal.ofReal (nt Z (VbR G) q)) := by
  have hZ0 : 0 < Z := by linarith
  set T : ℕ × ℕ → ℝ≥0∞ := fun q => ENNReal.ofReal (nt Z (VR G) q) + ENNReal.ofReal (nt Z (VbR G) q) with hT
  have hc : ∑' i : ℕ, ENNReal.ofReal (1 / Z * (1 / 2) ^ i) = ENNReal.ofReal (2 / Z) := by
    have h1 : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (h1.mul_left _), tsum_mul_left, tsum_geometric_two]
    congr 1; ring
  have h1 : ∀ q : ℕ × ℕ, ENNReal.ofReal (nt Z (PPR G) q) ≤
      ∑' i : ℕ, ENNReal.ofReal (1 / Z * (1 / 2) ^ i) * (if i ≤ q.1 then T (q.2 + 2 + i, q.1 - i) else 0) := by
    rintro ⟨a, b⟩
    by_cases hab : a ≤ b
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      refine (ENNReal.ofReal_le_ofReal (PP_term hZ hs a d)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (by positivity) (add_nonneg (nt_nn hZ _ _) (nt_nn hZ _ _))]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) (ENNReal.sum_le_tsum (Finset.range (a + 1)))
      rw [Finset.mem_range] at hi
      dsimp only
      rw [if_pos (by omega), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (nt_nn hZ _ _) (nt_nn hZ _ _)]
    · rw [show nt Z (PPR G) (a, b) = 0 by simp only [nt, PPR, cf_mkF]; rw [if_neg hab]; simp, ENNReal.ofReal_zero]
      exact zero_le
  calc _ ≤ ∑' q : ℕ × ℕ, ∑' i : ℕ, ENNReal.ofReal (1 / Z * (1 / 2) ^ i) * (if i ≤ q.1 then T (q.2 + 2 + i, q.1 - i) else 0) :=
        ENNReal.tsum_le_tsum h1
    _ = ∑' i : ℕ, ENNReal.ofReal (1 / Z * (1 / 2) ^ i) * ∑' q : ℕ × ℕ, (if i ≤ q.1 then T (q.2 + 2 + i, q.1 - i) else 0) := by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun i => ENNReal.tsum_mul_left
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (1 / Z * (1 / 2) ^ i) * ∑' q, T q := ENNReal.tsum_le_tsum fun i => mul_le_mul_right (shift_le T i) _
    _ = _ := by rw [ENNReal.tsum_mul_right, hc, ENNReal.tsum_add]

end Core

/-- The coupling between the modes is small. -/
theorem core_PP (fx : Fx) : ∃ C : ℝ≥0, ∀ p : Par fx, ∀ F, SymN p.N F →
    ‖p.co (mc PP F)‖ₑ ≤ C * ENNReal.ofReal p.Ro⁻¹ * p.K F := by
  have hθ := fx.θpos
  refine ⟨Real.toNNReal (2 / fx.θ), fun p F hF => ?_⟩
  have h1 : ‖p.co (mc PP F)‖ₑ ≤ ENNReal.ofReal (2 / p.Z) * (‖p.co (mc V F)‖ₑ + ‖p.co (mc Vb F)‖ₑ) := by
    rw [co_norm, co_norm, co_norm, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [coeff_mc]
    rw [← mul_add, mul_left_comm]
    gcongr
    exact Core.PP_one p.Zge (hF k (Finset.mem_range.1 hk)).1
  have h2 : ENNReal.ofReal (2 / p.Z) = (Real.toNNReal (2 / fx.θ) : ℝ≥0∞) * ENNReal.ofReal p.Ro⁻¹ := by
    show _ = ENNReal.ofReal (2 / fx.θ) * _
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; unfold Rd.Z; rw [div_mul_eq_div_div, div_eq_mul_inv (2 / fx.θ)]
  rw [← h2]
  refine h1.trans ?_
  gcongr
  unfold Par.K
  rw [add_assoc]; exact le_add_self

end

end ExA

end KerrPerfectFluid
