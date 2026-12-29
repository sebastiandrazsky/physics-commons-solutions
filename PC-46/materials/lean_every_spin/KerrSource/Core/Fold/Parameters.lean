import KerrSource.Core.Fold.Jets

/-! # Tools for the adapted path: `ς∂_ς`, change of the parameters -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace FoldT

/-! ## A derivation along a homomorphism -/

section der

variable {B B' : Type} [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] [NormedCommRing B'] [NormedAlgebra ℝ B'] [CompleteSpace B']

theorem der_pow (ι : B →ₐ[ℝ] B') (D : B →ₗ[ℝ] B') (hm : ∀ a b, D (a * b) = D a * ι b + ι a * D b) (z : B) (A : B') (hz : D z = A * ι z) (a : ℕ) :
    D (z ^ a) = (a:ℝ) • (A * ι z ^ a) := by
  have h1 : D 1 = 0 := by have h := hm 1 1; rw [mul_one, map_one ι, mul_one, one_mul] at h; exact left_eq_add.1 h
  induction a with
  | zero => rw [pow_zero, h1]; simp
  | succ a ih => rw [pow_succ, hm, ih, hz, map_pow]; push_cast; rw [Algebra.smul_def, Algebra.smul_def, map_add, map_one]; ring

theorem der_ev (ι : B →ₐ[ℝ] B') (K : ℝ) (hι : ∀ b, ‖ι b‖ ≤ K * ‖b‖) (D : B →ₗ[ℝ] B') (K' : ℝ) (hD : ∀ b, ‖D b‖ ≤ K' * ‖b‖)
    (hm : ∀ a b, D (a * b) = D a * ι b + ι a * D b) (z n : B) (A C : B') (hz : D z = A * ι z) (hn : D n = C * ι n) (F : Fld) :
    D (evF z n F) = A * evF (ι z) (ι n) (V F) + C * evF (ι z) (ι n) (Vb F) := by
  have h1 := (D.mkContinuous K' hD).hasSum (ev_hasSum z n F)
  refine h1.unique ((((ev_hasSum (ι z) (ι n) (V F)).mul_left A).add ((ev_hasSum (ι z) (ι n) (Vb F)).mul_left C)).congr_fun fun q => ?_)
  obtain ⟨a, b⟩ := q
  have e1 : cf (V F).1 a b = a * cf F.1 a b := by show cf (VR F.1) a b = _; rw [VR, cf_mkF]
  have e2 : cf (Vb F).1 a b = b * cf F.1 a b := by show cf (VbR F.1) a b = _; rw [VbR, cf_mkF]
  show D (cf F.1 a b • (z ^ a * n ^ b)) = A * (cf (V F).1 a b • (ι z ^ a * ι n ^ b)) + C * (cf (Vb F).1 a b • (ι z ^ a * ι n ^ b))
  rw [map_smul, hm, der_pow ι D hm z A hz, der_pow ι D hm n C hn, e1, e2, map_pow, map_pow]
  simp only [Algebra.smul_def, map_mul]; ring

theorem der_evN (ι : B →ₐ[ℝ] B') (K : ℝ) (hι : ∀ b, ‖ι b‖ ≤ K * ‖b‖) (D : B →ₗ[ℝ] B') (K' : ℝ) (hD : ∀ b, ‖D b‖ ≤ K' * ‖b‖)
    (hm : ∀ a b, D (a * b) = D a * ι b + ι a * D b) (z n : B) (A C : B') (hz : D z = A * ι z) (hn : D n = C * ι n)
    (N : ℕ) (m : B) (h0 : m ^ N = 0) (m' : B') (h0' : m' ^ N = 0) (e : ι m = m') (e' : D m = 0) (F : Mu Fld) :
    D (evN (evF z n) N m h0 F) = A * evN (evF (ι z) (ι n)) N m' h0' (mc V F) + C * evN (evF (ι z) (ι n)) N m' h0' (mc Vb F) := by
  rw [evN_apply, evN_apply, evN_apply, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hm, der_pow ι D hm m 0 (by rw [e', zero_mul]), der_ev ι K hι D K' hD hm z n A C hz hn, map_pow, e, coeff_mc, coeff_mc]
  simp only [zero_mul, smul_zero]; ring

end der

/-! ## `δ = ς∂_ς` -/

section del

variable {fx : Fx} (p : Par fx) (u : Pth p.toRd)

theorem del_bd (R : Rd fx) (j : ℤ) (x : ℝ) : (Wpt R.Ro R.ri R.ri_pos R.ri_le 3).n j (j * x) ≤ (Wpt R.Ro R.ri R.ri_pos R.ri_le 5).n j x := by
  show om R.Ro R.ri j * pw 3 j * |(j:ℝ) * x| ≤ om R.Ro R.ri j * pw 5 j * |x|
  have h1 := ((om_laws R.ri_pos R.ri_le).1 j).le
  have h2 : pw 5 j = pw 3 j * (1 + |(j:ℝ)|) := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 1 + |(j:ℝ)| by positivity)
    unfold pw; rw [show (5:ℕ) = 3 + 2 from rfl, pow_add, h]
  have h3 : 0 ≤ pw 3 j := zero_le_one.trans ((pw_laws 3).1 j)
  rw [h2, abs_mul]
  have h4 : 0 ≤ om R.Ro R.ri j * pw 3 j * |x| := by positivity
  nlinarith

theorem sgl_co {G E : Type} [AddCommGroup G] [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E] [DecidableEq G] {W : Wgt G E} (i : G) (c : E) (j : G) :
    (LA.sgl i c : LA W).co j = if j = i then c else 0 := by
  unfold LA.sgl; simp only; congr

def dLA (R : Rd fx) (f : R.LP) : LA (Wpt R.Ro R.ri R.ri_pos R.ri_le 3) :=
  ⟨fun j => (j:ℝ) * f.co j, Summable.of_nonneg_of_le (fun j => Wgt.nonneg _ _ _) (fun j => del_bd R j _) f.sm⟩
theorem dLA_norm (R : Rd fx) (f : R.LP) : ‖dLA R f‖ ≤ ‖f‖ := by
  rw [LA.norm_def, LA.norm_def]
  exact Summable.tsum_le_tsum (fun j => del_bd R j _) (dLA R f).sm f.sm

theorem dLA_mul (f g : p.LP) : dLA p.toRd (f * g) = dLA p.toRd f * p.toPT 3 (by norm_num) g + p.toPT 3 (by norm_num) f * dLA p.toRd g := by
  refine LA.ext' fun j => ?_
  have s1 := (LA.conv (dLA p.toRd f) (p.toPT 3 (by norm_num) g)).1 j
  have s2 := (LA.conv (p.toPT 3 (by norm_num) f) (dLA p.toRd g)).1 j
  rw [LA.co_add, LA.co_mul, LA.co_mul, ← s1.tsum_add s2]
  show (j:ℝ) * (f * g).co j = _
  rw [LA.co_mul, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [toPT_co, toPT_co]
  show (j:ℝ) * (f.co i * g.co (j - i)) = (i:ℝ) * f.co i * g.co (j - i) + f.co i * (((j - i : ℤ) : ℝ) * g.co (j - i))
  push_cast; ring

/-- `δ` on the truncated algebra, without `κ`. -/
def dT : Tr p.N p.LP →ₗ[ℝ] p.PT 3 where
  toFun f := ⟨fun q => if K00 p.N q then dLA p.toRd (f.co q) else 0, fun q hq => if_neg fun h' => hq h'.live⟩
  map_add' f g := Tr.ext' fun q _ => by
    show (if K00 p.N q then dLA p.toRd (f.co q + g.co q) else 0) = (if K00 p.N q then dLA p.toRd (f.co q) else 0) + (if K00 p.N q then dLA p.toRd (g.co q) else 0)
    split_ifs
    · exact LA.ext' fun j => mul_add _ _ _
    · rw [add_zero]
  map_smul' r f := Tr.ext' fun q _ => by
    show (if K00 p.N q then dLA p.toRd (r • f.co q) else 0) = r • (if K00 p.N q then dLA p.toRd (f.co q) else 0)
    split_ifs
    · exact LA.ext' fun j => by
        show (j:ℝ) * (r * (f.co q).co j) = r * ((j:ℝ) * (f.co q).co j); ring
    · rw [smul_zero]
theorem dT_co (f : Tr p.N p.LP) (q : Ix) : (dT p f).co q = if K00 p.N q then dLA p.toRd (f.co q) else 0 := rfl
theorem dT_norm (f : Tr p.N p.LP) : ‖dT p f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [dT_co]; split_ifs
  · exact dLA_norm _ _
  · rw [norm_zero]; exact norm_nonneg _

/-- Weight 5 to weight 3. -/
def io : Tr p.N p.LP →ₐ[ℝ] p.PT 3 := pr (p.toPT 3 (by norm_num)) 1 le_rfl
theorem io_norm (f : Tr p.N p.LP) : ‖io p f‖ ≤ 1 * ‖f‖ :=
  pr_norm _ _ _ (by simp) 1 zero_le_one (fun a => by rw [one_mul]; exact toPT_norm p 3 _ a) f
theorem io_co (f : Tr p.N p.LP) (q : Ix) : (io p f).co q = if K00 p.N q then p.toPT 3 (by norm_num) (f.co q) else 0 := by
  unfold io; rw [pr_co]; simp

theorem dT_mul (f g : Tr p.N p.LP) : dT p (f * g) = dT p f * io p g + io p f * dT p g := by
  refine Tr.ext' fun q hq => ?_
  obtain ⟨i, j, k⟩ := q
  rw [Tr.co_add, Tr.co_mul _ _ _ hq, Tr.co_mul _ _ _ hq, dT_co, ← Finset.sum_add_distrib]
  simp only [dT_co, io_co]
  have za : dLA p.toRd 0 = 0 := LA.ext' fun j => mul_zero _
  by_cases h1 : K00 p.N (i, j, k)
  · rw [if_pos h1, Tr.co_mul _ _ _ hq]
    have hs : ∀ s : Finset (Ix × Ix), dLA p.toRd (∑ q ∈ s, f.co q.1 * g.co q.2) = ∑ q ∈ s, dLA p.toRd (f.co q.1 * g.co q.2) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, za]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; exact LA.ext' fun j => mul_add _ _ _
    rw [hs]
    refine Finset.sum_congr rfl fun r hr => ?_
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hr
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := r
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h1
    simp only at e1 e2 e3
    rw [if_pos (show K00 p.N (a1, a2, a3) from ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩),
      if_pos (show K00 p.N (a1, a2, a3) from ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩),
      if_pos (show K00 p.N (b1, b2, b3) from ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩),
      if_pos (show K00 p.N (b1, b2, b3) from ⟨by simp only; omega, by simp only; omega, by simp only; omega⟩), dLA_mul]
  · rw [if_neg h1]
    symm
    refine Finset.sum_eq_zero fun r hr => ?_
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hr
    obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := r
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h2
    by_cases ha : K00 p.N (a1, a2, a3)
    · have hb : ¬ K00 p.N (b1, b2, b3) := fun hb => h1 ⟨by
        have := ha.1; have := hb.1; simp only at *; omega, by have := ha.2.1; have := hb.2.1; simp only at *; omega, hq.2⟩
      rw [if_neg hb, if_neg hb, mul_zero, mul_zero, add_zero]
    · rw [if_neg ha, if_neg ha, zero_mul, zero_mul, add_zero]

theorem io_ser (c : ℕ → p.LP) : io p (Tr.ser p.N fun k => p.ν ^ k • p.toPT 5 le_rfl (c k)) = Tr.ser p.N fun k => p.ν ^ k • p.toPT 3 (by norm_num) (c k) := by
  refine Tr.ext' fun q _ => ?_
  rw [io_co]
  show (if K00 p.N q then p.toPT 3 (by norm_num) (if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < p.N then _ else _) else 0) = if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < p.N then _ else _
  unfold K00
  split_ifs
  · rw [map_smul]; congr 1; exact LA.ext' fun j => by rw [toPT_co, toPT_co, toPT_co]
  · rfl
theorem io_cst (i : ℤ) (c : ℝ) : io p (Tr.cst p.N (LA.sgl i c)) = Tr.cst p.N (LA.sgl i c) := by
  refine Tr.ext' fun q hq => ?_
  rw [io_co]
  show (if K00 p.N q then p.toPT 3 (by norm_num) (if q = (0, 0, 0) ∧ live p.N q then LA.sgl i c else 0) else 0) = if q = (0, 0, 0) ∧ live p.N q then LA.sgl i c else 0
  by_cases h : q = (0, 0, 0)
  · subst h
    rw [if_pos ⟨rfl, rfl, hq.2⟩, if_pos ⟨rfl, hq⟩, if_pos ⟨rfl, hq⟩]
    exact LA.ext' fun j => by rw [toPT_co]; rfl
  · rw [if_neg (show ¬ (q = (0, 0, 0) ∧ live p.N q) from fun h' => h h'.1), if_neg (show ¬ (q = (0, 0, 0) ∧ live p.N q) from fun h' => h h'.1),
      map_zero, ite_self]
theorem io_km : io p (Tr.km p.N p.ν) = Tr.km p.N p.ν := by
  refine Tr.ext' fun q hq => ?_
  rw [io_co]
  show (if K00 p.N q then p.toPT 3 (by norm_num) (if q = (0, 0, 1) ∧ live p.N q then algebraMap ℝ _ p.ν else 0) else 0) = if q = (0, 0, 1) ∧ live p.N q then algebraMap ℝ _ p.ν else 0
  by_cases h : q = (0, 0, 1)
  · subst h
    rw [if_pos ⟨rfl, rfl, hq.2⟩, if_pos ⟨rfl, hq⟩, if_pos ⟨rfl, hq⟩, AlgHom.commutes]
  · rw [if_neg (show ¬ (q = (0, 0, 1) ∧ live p.N q) from fun h' => h h'.1), if_neg (show ¬ (q = (0, 0, 1) ∧ live p.N q) from fun h' => h h'.1),
      map_zero, ite_self]
theorem dT_cst (i : ℤ) : dT p (Tr.cst p.N (LA.sgl i 1)) = (i:ℝ) • Tr.cst p.N (LA.sgl i 1) := by
  refine Tr.ext' fun q hq => ?_
  rw [dT_co, Tr.co_smul]
  show (if K00 p.N q then dLA p.toRd (if q = (0, 0, 0) ∧ live p.N q then LA.sgl i 1 else 0) else 0) = (i:ℝ) • if q = (0, 0, 0) ∧ live p.N q then LA.sgl i 1 else 0
  by_cases h : q = (0, 0, 0)
  · subst h
    rw [if_pos ⟨rfl, rfl, hq.2⟩, if_pos ⟨rfl, hq⟩, if_pos ⟨rfl, hq⟩]
    refine LA.ext' fun j => ?_
    show (j:ℝ) * (LA.sgl i 1 : p.LP).co j = (i:ℝ) * (LA.sgl i 1 : LA (Wpt p.Ro p.ri p.ri_pos p.ri_le 3)).co j
    rw [sgl_co, sgl_co]
    split_ifs with h'
    · rw [h']
    · simp
  · rw [if_neg (show ¬ (q = (0, 0, 0) ∧ live p.N q) from fun h' => h h'.1), if_neg (show ¬ (q = (0, 0, 0) ∧ live p.N q) from fun h' => h h'.1),
      smul_zero, show dLA p.toRd 0 = 0 from LA.ext' fun j => mul_zero _, ite_self]
theorem dT_one : dT p 1 = 0 := by
  have h := dT_cst p 0
  rw [Int.cast_zero, zero_smul] at h; exact h
theorem dT_km : dT p (Tr.km p.N p.ν) = 0 := by
  refine Tr.ext' fun q hq => ?_
  rw [dT_co]
  show (if K00 p.N q then dLA p.toRd (if q = (0, 0, 1) ∧ live p.N q then algebraMap ℝ _ p.ν else 0) else 0) = 0
  have za : dLA p.toRd 0 = 0 := LA.ext' fun j => mul_zero _
  split_ifs
  · rw [Algebra.algebraMap_eq_smul_one]
    refine LA.ext' fun j => ?_
    show (j:ℝ) * (p.ν * (LA.sgl 0 1 : p.LP).co j) = 0
    rw [sgl_co]
    split_ifs with h'
    · rw [h']; simp
    · simp
  · exact za
  · rfl

/-- `δℓ`, `δg`, `ω = δg/(1+g)`. -/
def dL : p.PT 3 := dT p (Lk p u 5 le_rfl)
def dG : p.PT 3 := dT p (Gk p u 5 le_rfl)
def ow : p.PT 3 := dG p u * (1 + Ik p u 3 (by norm_num))

/-- **`ς∂_ς` of a value.** -/
theorem EK_der (x : ℝ) (ri : p.PT 3) (hr : rk p u 3 (by norm_num) x * ri = 1) (F : Mu Fld) :
    dT p (EK p u 5 le_rfl x F) = -(1 + ow p u) * EK p u 3 (by norm_num) x (mc V F)
      + (1 + ow p u + (x * (1 - x)) • (dL p u * ri)) * EK p u 3 (by norm_num) x (mc Vb F) := by
  have sm : ∀ (r : ℝ) (y : p.PT 3), r • y = algebraMap ℝ (p.PT 3) r * y := fun r y => Algebra.smul_def r y
  have i1 : io p (Lk p u 5 le_rfl) = Lk p u 3 (by norm_num) := io_ser p _
  have i2 : io p (Gk p u 5 le_rfl) = Gk p u 3 (by norm_num) := io_ser p _
  have i3 : io p (Ik p u 5 le_rfl) = Ik p u 3 (by norm_num) := io_ser p _
  have i4 : io p (sg p 5) = sg p 3 := io_cst p _ _
  have i5 : io p (si p 5) = si p 3 := io_cst p _ _
  have i6 : io p (rk p u 5 le_rfl x) = rk p u 3 (by norm_num) x := by rw [rk, map_add, map_smul, i1, AlgHom.commutes]; rfl
  have i7 : io p (Zk p u 5 le_rfl) = Zk p u 3 (by norm_num) := by rw [Zk, map_mul, map_add, map_one, i3, i5]; rfl
  have i8 : io p (Nk p u 5 le_rfl x) = Nk p u 3 (by norm_num) x := by rw [Nk, map_mul, map_mul, map_add, map_one, i6, i2, i4]; rfl
  have d4 : dT p (sg p 5) = sg p 3 := by have h := dT_cst p 1; rw [Int.cast_one, one_smul] at h; exact h
  have d5 : dT p (si p 5) = -si p 3 := by have h := dT_cst p (-1); rw [Int.cast_neg, Int.cast_one, neg_smul, one_smul] at h; exact h
  have g3 := GI p u 3 (by norm_num)
  have d3 : dT p (Ik p u 5 le_rfl) = -(ow p u * (1 + Ik p u 3 (by norm_num))) := by
    have h := congrArg (dT p) (GI p u 5 le_rfl)
    rw [dT_mul, dT_one, map_add, map_add, dT_one, map_add, map_one (io p), map_add, i2, i3, dT_one, zero_add, zero_add] at h
    rw [show dT p (Gk p u 5 le_rfl) = dG p u from rfl] at h
    unfold ow
    linear_combination (1 + Ik p u 3 (by norm_num)) * h - dT p (Ik p u 5 le_rfl) * g3
  have d6 : dT p (rk p u 5 le_rfl x) = (x * (1 - x)) • dL p u := by
    rw [rk, map_add, map_smul, Algebra.algebraMap_eq_smul_one, map_smul, dT_one, sm x, mul_zero, zero_add]; rfl
  have d7 : dT p (Zk p u 5 le_rfl) = -(1 + ow p u) * io p (Zk p u 5 le_rfl) := by
    rw [i7, Zk, dT_mul, d5, map_add, map_one (io p), i3, i5, map_add, dT_one, d3, Zk]; ring
  have d8 : dT p (Nk p u 5 le_rfl x) = (1 + ow p u + (x * (1 - x)) • (dL p u * ri)) * io p (Nk p u 5 le_rfl x) := by
    rw [i8, Nk, dT_mul, dT_mul, d6, d4, map_mul, map_add, map_one (io p), i2, i4, i6, map_add, dT_one, Nk, sm, sm,
      show dT p (Gk p u 5 le_rfl) = dG p u from rfl, ow]
    linear_combination (-(algebraMap ℝ (p.PT 3) (x * (1 - x)) * dL p u * sg p 3 * (1 + Gk p u 3 (by norm_num)))) * hr
      - (rk p u 3 (by norm_num) x * sg p 3 * dG p u) * g3
  have h := der_evN (io p) 1 (io_norm p) (dT p) 1 (dT_norm p) (dT_mul p) (Zk p u 5 le_rfl) (Nk p u 5 le_rfl x) _ _ d7 d8 p.N (Tr.km p.N p.ν)
    (Tr.km_pow _ _) (Tr.km p.N p.ν) (Tr.km_pow _ _) (io_km p) (dT_km p) F
  rw [i7, i8] at h
  exact h

end del

end FoldT

end

end ExA

end KerrPerfectFluid
