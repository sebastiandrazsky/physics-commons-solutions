import KerrSource.Core.Setup.NormLemmas

/-! # The equations along the path, exact, with their errors written out -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

variable {fx : Fx}

namespace PathODE

/-! ### Derivations given on the coefficients

`R j c d`: `d` is the derivative of the coefficient `c` of `ς^j`. Two examples: `d/dx` and `ς ∂_ς`. -/

structure IsDer (R : ℤ → CI → CI → Prop) : Prop where
  zero : ∀ j, R j 0 0
  add : ∀ {j c d c' d'}, R j c d → R j c' d' → R j (c + c') (d + d')
  smul : ∀ {j c d} (r : ℝ), R j c d → R j (r • c) (r • d)
  mul : ∀ {i j c d c' d'}, R i c d → R j c' d' → R (i + j) (c * c') (d * c' + c * d')
  closed : ∀ j, IsClosed {p : CI × CI | R j p.1 p.2}
  one : R 0 1 0

section gen

variable {R : ℤ → CI → CI → Prop} {N : ℕ} {W : Wgt ℤ CI}

theorem IsDer.sum (h : IsDer R) {ι : Type} (s : Finset ι) {j : ℤ} {c d : ι → CI} (H : ∀ i ∈ s, R j (c i) (d i)) :
    R j (∑ i ∈ s, c i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero j
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact h.add (H a (Finset.mem_insert_self _ _)) (ih fun i hi => H i (Finset.mem_insert_of_mem hi))
theorem IsDer.hasSum (h : IsDer R) {ι : Type} {j : ℤ} {c d : ι → CI} {c' d' : CI} (hc : HasSum c c') (hd : HasSum d d')
    (H : ∀ i, R j (c i) (d i)) : R j c' d' := by
  have h1 := hc.prodMk hd
  refine (h.closed j).mem_of_tendsto h1 (Filter.Eventually.of_forall fun s => ?_)
  show R j (∑ i ∈ s, (c i, d i)).1 (∑ i ∈ s, (c i, d i)).2
  rw [Prod.fst_sum, Prod.snd_sum]
  exact h.sum s fun i _ => H i

section smul

variable (r s : ℝ) (f g : Tr N (LA W))

theorem t0 : (0:ℝ) • f = 0 := zero_smul ℝ f
theorem t1 : (1:ℝ) • f = f := one_smul ℝ f
theorem tz : r • (0 : Tr N (LA W)) = 0 := Tr.ext' fun _ _ => smul_zero r
theorem tn : (-1:ℝ) • f = -f := neg_one_smul ℝ f
theorem tl : (r • f) * g = r • (f * g) := Tr.smul_mul r f g
theorem tr : f * (r • g) = r • (f * g) := Tr.mul_smul_ r f g
theorem ta : (r + s) • f = r • f + s • f := add_smul r s f
theorem ts : r • (s • f) = (r * s) • f := smul_smul r s f
theorem td : r • (f + g) = r • f + r • g := smul_add r f g

end smul

/-- `g` is the derivative of `f`. -/
def DR (R : ℤ → CI → CI → Prop) (f g : Tr N (LA W)) : Prop := ∀ q j, R j ((f.co q).co j) ((g.co q).co j)

theorem DR.zero (h : IsDer R) : DR R (0 : Tr N (LA W)) 0 := fun _ j => h.zero j
theorem DR.add (h : IsDer R) {f g f' g' : Tr N (LA W)} (H : DR R f g) (H' : DR R f' g') : DR R (f + f') (g + g') :=
  fun q j => h.add (H q j) (H' q j)
theorem DR.smul (h : IsDer R) {f g : Tr N (LA W)} (r : ℝ) (H : DR R f g) : DR R (r • f) (r • g) := fun q j => h.smul r (H q j)
theorem DR.neg (h : IsDer R) {f g : Tr N (LA W)} (H : DR R f g) : DR R (-f) (-g) := by
  have := H.smul h (-1); rwa [tn, tn] at this
theorem DR.sub (h : IsDer R) {f g f' g' : Tr N (LA W)} (H : DR R f g) (H' : DR R f' g') : DR R (f - f') (g - g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact H.add h (H'.neg h)
theorem DR.sum (h : IsDer R) {ι : Type} (s : Finset ι) {f g : ι → Tr N (LA W)} (H : ∀ i ∈ s, DR R (f i) (g i)) :
    DR R (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DR.zero h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (H a (Finset.mem_insert_self _ _)).add h (ih fun i hi => H i (Finset.mem_insert_of_mem hi))

theorem la_mul (h : IsDer R) {f g f' g' : LA W} (H : ∀ j, R j (f.co j) (g.co j)) (H' : ∀ j, R j (f'.co j) (g'.co j)) (j : ℤ) :
    R j ((f * f').co j) ((g * f' + f * g').co j) := by
  rw [LA.co_add, LA.co_mul, LA.co_mul, LA.co_mul]
  refine h.hasSum ((LA.conv f f').1 j).hasSum (((LA.conv g f').1 j).hasSum.add ((LA.conv f g').1 j).hasSum) fun i => ?_
  have := h.mul (H i) (H' (j - i))
  rwa [add_sub_cancel] at this

theorem la_co_sum {ι : Type} (s : Finset ι) (f : ι → LA W) (j : ℤ) : (∑ i ∈ s, f i).co j = ∑ i ∈ s, (f i).co j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, LA.co_add, ih]

theorem DR.mul (h : IsDer R) {f g f' g' : Tr N (LA W)} (H : DR R f g) (H' : DR R f' g') : DR R (f * f') (g * f' + f * g') := by
  intro q j
  by_cases hq : live N q
  · rw [Tr.co_add, Tr.co_mul _ _ _ hq, Tr.co_mul _ _ _ hq, Tr.co_mul _ _ _ hq, ← Finset.sum_add_distrib, la_co_sum, la_co_sum]
    exact h.sum _ fun p _ => la_mul h (H p.1) (H' p.2) j
  · rw [(f * f').van q hq, (g * f' + f * g').van q hq]; exact h.zero j

/-- A coefficient is a continuous function of the element. -/
def cfL (q : Ix) (j : ℤ) : Tr N (LA W) →L[ℝ] CI :=
  LinearMap.mkContinuous { toFun := fun f => (f.co q).co j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } (W.c j)⁻¹ fun f => by
    show ‖(f.co q).co j‖ ≤ _
    have h1 : ‖f.co q‖ ≤ ‖f‖ := by
      by_cases hq : live N q
      · have hm : q ∈ liveS N := by
          obtain ⟨h1, h2⟩ := hq
          simp only [liveS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega, h2⟩, h1, h2⟩
        exact Finset.single_le_sum (f := fun q => ‖f.co q‖) (fun _ _ => norm_nonneg _) hm
      · rw [f.van q hq, norm_zero]; exact norm_nonneg _
    have h2 : W.n j ((f.co q).co j) ≤ ‖f.co q‖ := (f.co q).sm.le_tsum j fun i _ => W.nonneg i _
    rw [inv_mul_eq_div, le_div_iff₀ (W.c_pos j), mul_comm]
    exact (W.lo j _).trans (h2.trans h1)

theorem DR.hasSum (h : IsDer R) {ι : Type} {f g : ι → Tr N (LA W)} {f' g' : Tr N (LA W)} (hf : HasSum f f') (hg : HasSum g g')
    (H : ∀ i, DR R (f i) (g i)) : DR R f' g' := fun q j =>
  h.hasSum ((cfL q j).hasSum hf) ((cfL q j).hasSum hg) fun i => H i q j

theorem dr_sgl (h : IsDer R) {i : Ix} {c d : LA W} (H : ∀ j, R j (c.co j) (d.co j)) : DR R (Tr.sgl i c : Tr N (LA W)) (Tr.sgl i d) := by
  intro q j
  show R j ((if q = i ∧ live N q then c else 0 : LA W).co j) ((if q = i ∧ live N q then d else 0 : LA W).co j)
  split
  · exact H j
  · exact h.zero j
theorem dr_ser (h : IsDer R) {c d : ℕ → LA W} (H : ∀ k j, R j ((c k).co j) ((d k).co j)) : DR R (Tr.ser N c) (Tr.ser N d) := by
  intro q j
  show R j ((if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N then c q.2.2 else 0 : LA W).co j) ((if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < N then d q.2.2 else 0 : LA W).co j)
  split
  · exact H _ j
  · exact h.zero j
theorem la_co_sgl (i j : ℤ) (c : CI) : (LA.sgl i c : LA W).co j = if j = i then c else 0 := by
  by_cases e : j = i <;> simp [LA.sgl, e]
theorem la_sgl (h : IsDer R) {i : ℤ} {c d : CI} (H : R i c d) (j : ℤ) : R j ((LA.sgl i c : LA W).co j) ((LA.sgl i d : LA W).co j) := by
  rw [la_co_sgl, la_co_sgl]
  split
  · next e => rw [e]; exact H
  · exact h.zero j
theorem sgl_zero (i : Ix) : (Tr.sgl i 0 : Tr N (LA W)) = 0 := Tr.ext' fun _ _ => ite_self _
theorem la_sgl_zero (i : ℤ) : (LA.sgl i 0 : LA W) = 0 := LA.ext' fun _ => ite_self _
theorem ser_zero : (Tr.ser N (fun _ => 0) : Tr N (LA W)) = 0 := Tr.ext' fun _ _ => ite_self _
theorem DR.one (h : IsDer R) : DR R (1 : Tr N (LA W)) 0 := by
  have := dr_sgl (N := N) (W := W) (i := (0, 0, 0)) h (la_sgl h h.one)
  rwa [la_sgl_zero, sgl_zero] at this
/-- `ϖ κ₁`, `ϖ κ₂`, `ν μ` are constants. -/
theorem dr_k (h : IsDer R) (i : Ix) (r : ℝ) : DR R (Tr.sgl i (algebraMap ℝ (LA W) r) : Tr N (LA W)) 0 := by
  have := dr_sgl (N := N) (W := W) (i := i) (c := algebraMap ℝ (LA W) r) (d := 0) h fun j => by
    rw [Algebra.algebraMap_eq_smul_one]
    have := h.smul r (la_sgl (W := W) h h.one j)
    rw [la_sgl_zero, LA.co_zero, smul_zero] at this
    exact this
  rwa [sgl_zero] at this
theorem DR.mul0 (h : IsDer R) {f f' : Tr N (LA W)} (H : DR R f 0) (H' : DR R f' 0) : DR R (f * f') 0 := by
  have := H.mul h H'
  rwa [zero_mul, mul_zero, add_zero] at this
theorem DR.one_add (h : IsDer R) {f g : Tr N (LA W)} (H : DR R f g) : DR R (1 + f) g := by
  have := (DR.one h).add h H
  rwa [zero_add] at this

theorem DR.pow (h : IsDer R) {f g : Tr N (LA W)} (H : DR R f g) (n : ℕ) :
    DR R (f ^ n) ((n:ℝ) • (f ^ (n - 1) * g)) := by
  induction n with
  | zero => rw [Nat.cast_zero, t0, pow_zero]; exact DR.one h
  | succ n ih =>
    have := ih.mul h H
    rw [pow_succ]
    convert this using 1
    rcases n with _ | n
    · rw [Nat.cast_zero, t0, zero_mul, zero_add, zero_add, Nat.cast_one, t1, Nat.sub_self]
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, tl, pow_succ]
      push_cast
      rw [ta _ 1, t1]
      congr 2
      ring

variable [CompleteSpace (Tr N (LA W))]

theorem evR_hasSum (z n : Tr N (LA W)) (F : Fld) : HasSum (fun q : ℕ × ℕ => cf F.1 q.1 q.2 • (z ^ q.1 * n ^ q.2)) (evF z n F) :=
  ((evR_laws z n).2.2.2 F F.2).of_norm.hasSum

theorem hasSum_Dz (z n : Tr N (LA W)) (F : Fld) :
    HasSum (fun q : ℕ × ℕ => cf F.1 q.1 q.2 • ((q.1:ℝ) • (z ^ (q.1 - 1) * n ^ q.2))) (evF z n (Dz F)) := by
  have h := evR_hasSum z n (Dz F)
  refine (Function.Injective.hasSum_iff (g := fun q : ℕ × ℕ => (q.1 + 1, q.2))
    (fun p q hpq => by simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at hpq; exact Prod.ext hpq.1 hpq.2) fun q hq => ?_).1 ?_
  · rcases q with ⟨_ | a, b⟩
    · show _ • (((0:ℕ):ℝ) • _) = _
      rw [Nat.cast_zero, t0, tz]
    · exact absurd ⟨(a, b), rfl⟩ hq
  · convert h using 2 with q
    show cf F.1 (q.1 + 1) q.2 • (((q.1 + 1 : ℕ) : ℝ) • (z ^ (q.1 + 1 - 1) * n ^ q.2)) = cf (DzR F.1) q.1 q.2 • _
    unfold DzR
    rw [cf_mkF, Nat.add_sub_cancel, ts]; push_cast; congr 1; ring

theorem hasSum_Dn (z n : Tr N (LA W)) (F : Fld) :
    HasSum (fun q : ℕ × ℕ => cf F.1 q.1 q.2 • ((q.2:ℝ) • (z ^ q.1 * n ^ (q.2 - 1)))) (evF z n (Dn F)) := by
  have h := evR_hasSum z n (Dn F)
  refine (Function.Injective.hasSum_iff (g := fun q : ℕ × ℕ => (q.1, q.2 + 1))
    (fun p q hpq => by simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at hpq; exact Prod.ext hpq.1 hpq.2) fun q hq => ?_).1 ?_
  · rcases q with ⟨a, _ | b⟩
    · show _ • (((0:ℕ):ℝ) • _) = _
      rw [Nat.cast_zero, t0, tz]
    · exact absurd ⟨(a, b), rfl⟩ hq
  · convert h using 2 with q
    show cf F.1 q.1 (q.2 + 1) • (((q.2 + 1 : ℕ) : ℝ) • (z ^ q.1 * n ^ (q.2 + 1 - 1))) = cf (DnR F.1) q.1 q.2 • _
    unfold DnR
    rw [cf_mkF, Nat.add_sub_cancel, ts]; push_cast; congr 1; ring

/-- The chain rule for one field. -/
theorem chain1 (h : IsDer R) {z n dz dn : Tr N (LA W)} (hz : DR R z dz) (hn : DR R n dn) (F : Fld) :
    DR R (evF z n F) (evF z n (Dz F) * dz + evF z n (Dn F) * dn) := by
  refine DR.hasSum h (evR_hasSum z n F) (((hasSum_Dz z n F).mul_right dz).add ((hasSum_Dn z n F).mul_right dn)) fun q => ?_
  have := ((DR.pow h hz q.1).mul h (DR.pow h hn q.2)).smul h (cf F.1 q.1 q.2)
  convert this using 1
  rw [td, tl, tl, tl, tl, tl, tr]
  congr 3 <;> ring

/-- The chain rule. -/
theorem chain (h : IsDer R) {z n dz dn m : Tr N (LA W)} (hz : DR R z dz) (hn : DR R n dn)
    (hm : DR R m 0) (hmN : m ^ N = 0) (F : Mu Fld) :
    DR R (evN (evF z n) N m hmN F) (evN (evF z n) N m hmN (mc Dz F) * dz + evN (evF z n) N m hmN (mc Dn F) * dn) := by
  rw [evN_apply, evN_apply, evN_apply, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine DR.sum h _ fun k _ => ?_
  have := (DR.pow h hm k).mul h (chain1 h hz hn (PowerSeries.coeff k F))
  rw [coeff_mc, coeff_mc]
  convert this using 1
  rw [mul_zero, tz, zero_mul, zero_add]; ring

/-! ### `z^a n^b` against the operators -/

theorem ev_V (z n : Tr N (LA W)) (F : Fld) : evF z n (V F) = z * evF z n (Dz F) := by
  refine (evR_hasSum z n (V F)).unique ?_
  convert (hasSum_Dz z n F).mul_left z using 2 with q
  show cf (VR F.1) q.1 q.2 • _ = _
  unfold VR
  rw [cf_mkF, tr, tr]
  rcases q with ⟨_ | a, b⟩
  · show (((0:ℕ):ℝ) * _) • _ = _ • ((0:ℕ):ℝ) • _
    rw [Nat.cast_zero, zero_mul, t0, t0, tz]
  · rw [ts, mul_comm (cf F.1 _ _)]; congr 1
    show z ^ (a + 1) * n ^ b = z * (z ^ (a + 1 - 1) * n ^ b)
    rw [Nat.add_sub_cancel]; ring
theorem ev_Vb (z n : Tr N (LA W)) (F : Fld) : evF z n (Vb F) = n * evF z n (Dn F) := by
  refine (evR_hasSum z n (Vb F)).unique ?_
  convert (hasSum_Dn z n F).mul_left n using 2 with q
  show cf (VbR F.1) q.1 q.2 • _ = _
  unfold VbR
  rw [cf_mkF, tr, tr]
  rcases q with ⟨a, _ | b⟩
  · show (((0:ℕ):ℝ) * _) • _ = _ • ((0:ℕ):ℝ) • _
    rw [Nat.cast_zero, zero_mul, t0, t0, tz]
  · rw [ts, mul_comm (cf F.1 _ _)]; congr 1
    show z ^ a * n ^ (b + 1) = n * (z ^ a * n ^ (b + 1 - 1))
    rw [Nat.add_sub_cancel]; ring
theorem ev_ze (z n : Tr N (LA W)) : evF z n ze = z := by
  refine (evR_hasSum z n ze).unique ?_
  have e : ∀ q : ℕ × ℕ, cf ze.1 q.1 q.2 = if q.1 = 1 ∧ q.2 = 0 then 1 else 0 := fun q => by
    show cf zeR _ _ = _
    unfold zeR; rw [cf_mkF]
  convert hasSum_single (f := fun q : ℕ × ℕ => cf ze.1 q.1 q.2 • (z ^ q.1 * n ^ q.2)) (1, 0) (fun q hq => ?_) using 1
  · rw [e, ite_eq_left ⟨rfl, rfl⟩, t1, pow_one, pow_zero, mul_one]
  · rw [e, ite_eq_right (fun h => hq (Prod.ext h.1 h.2)), t0]
theorem ev_et (z n : Tr N (LA W)) : evF z n et = n := by
  refine (evR_hasSum z n et).unique ?_
  have e : ∀ q : ℕ × ℕ, cf et.1 q.1 q.2 = if q.1 = 0 ∧ q.2 = 1 then 1 else 0 := fun q => by
    show cf etR _ _ = _
    unfold etR; rw [cf_mkF]
  convert hasSum_single (f := fun q : ℕ × ℕ => cf et.1 q.1 q.2 • (z ^ q.1 * n ^ q.2)) (0, 1) (fun q hq => ?_) using 1
  · rw [e, ite_eq_left ⟨rfl, rfl⟩, t1, pow_one, pow_zero, one_mul]
  · rw [e, ite_eq_right (fun h => hq (Prod.ext h.1 h.2)), t0]

end gen

end PathODE

/-- `ς ∂_ς` of a coefficient of the path costs one weight. -/
theorem dl_sm {R : Rd fx} (f : R.LP) (a : ℕ) (ha : a ≤ 3) :
    Summable fun j => (Wpa R.Ro R.ri R.ri_pos R.ri_le a ha).n j (ContinuousMap.const I01 ((j:ℝ) * f.co j)) := by
  refine Summable.of_nonneg_of_le (fun j => Wgt.nonneg _ _ _) (fun j => ?_) (f.sm.mul_left 3)
  show om R.Ro R.ri j * (2 * ‖ContinuousMap.const I01 ((j:ℝ) * f.co j)‖ + pw a j * intA (ContinuousMap.const I01 ((j:ℝ) * f.co j))) ≤
    3 * (om R.Ro R.ri j * pw 5 j * |f.co j|)
  have h1 : ‖ContinuousMap.const I01 ((j:ℝ) * f.co j)‖ ≤ |(j:ℝ)| * |f.co j| :=
    (ContinuousMap.norm_le _ (by positivity)).2 fun x => by rw [ContinuousMap.const_apply, Real.norm_eq_abs, abs_mul]
  have h2 := (intA_laws.1 (ContinuousMap.const I01 ((j:ℝ) * f.co j)))
  have h3 := (om_laws R.ri_pos R.ri_le).1 j
  have h4 : 1 ≤ Real.sqrt (1 + |(j:ℝ)|) := by rw [Real.one_le_sqrt]; linarith [abs_nonneg (j:ℝ)]
  have h5 : pw a j ≤ pw 3 j := pow_le_pow_right₀ h4 ha
  have h6 : pw 5 j = (1 + |(j:ℝ)|) * pw 3 j := by
    unfold pw; rw [show 5 = 2 + 3 by rfl, pow_add, Real.sq_sqrt (by positivity)]
  have h7 : 1 ≤ pw 3 j := one_le_pow₀ h4
  have h8 : 1 ≤ pw a j := one_le_pow₀ h4
  obtain ⟨T, hT⟩ : ∃ T, T = |(j:ℝ)| * |f.co j| := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have h9 : T ≤ (1 + |(j:ℝ)|) * |f.co j| := by rw [hT]; nlinarith [abs_nonneg (f.co j)]
  have h10 : 2 * ‖ContinuousMap.const I01 ((j:ℝ) * f.co j)‖ + pw a j * intA (ContinuousMap.const I01 ((j:ℝ) * f.co j)) ≤ 3 * pw 3 j * T := by
    rw [← hT] at h1
    have a1 := mul_le_mul_of_nonneg_left (h2.2.trans h1) (zero_le_one.trans h8)
    have a2 := mul_le_mul_of_nonneg_right h5 hT0
    have a3 := mul_le_mul_of_nonneg_right h7 hT0
    linarith
  have h11 : 3 * pw 3 j * T ≤ 3 * pw 3 j * ((1 + |(j:ℝ)|) * |f.co j|) := mul_le_mul_of_nonneg_left h9 (by linarith)
  calc _ ≤ om R.Ro R.ri j * (3 * pw 3 j * ((1 + |(j:ℝ)|) * |f.co j|)) := mul_le_mul_of_nonneg_left (h10.trans h11) h3.le
    _ = _ := by rw [h6]; ring
def dl {R : Rd fx} (f : R.LP) (a : ℕ) (ha : a ≤ 3) : LA (Wpa R.Ro R.ri R.ri_pos R.ri_le a ha) := ⟨_, dl_sm f a ha⟩

namespace Par

variable (p : Par fx) (u : Pth p.toRd)

/-- A function of `x` as an element of the algebra. -/
def fn (a : ℕ) (ha : a ≤ 3) (f : CI) : p.PA a ha := Tr.cst p.N (LA.sgl 0 f)
/-- `ℓ + ϖ κ₁`, `ς∂_ς ℓ`, `(ς∂_ς g)(1 + gi)`, and the inverse of `1 + (1-x)(ℓ + ϖ κ₁)`. -/
def lt (a : ℕ) (ha : a ≤ 3) : p.PA a ha := Tr.ser p.N (fun k => p.ν ^ k • p.toPA a ha (u.l k)) + Tr.k1 p.N p.ϖ
def dlt (a : ℕ) (ha : a ≤ 3) : p.PA a ha := Tr.ser p.N fun k => p.ν ^ k • dl (u.l k) a ha
def og (a : ℕ) (ha : a ≤ 3) : p.PA a ha :=
  Tr.ser p.N (fun k => p.ν ^ k • dl (u.g k) a ha) * (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA a ha (u.gi k))
def di (a : ℕ) (ha : a ≤ 3) : p.PA a ha := Ring.inverse (1 + p.fn a ha (1 - xf) * p.lt u a ha)
/-- `r' = 1 + (1-2x)(ℓ + ϖ κ₁)`. -/
def rd (a : ℕ) (ha : a ≤ 3) : p.PA a ha := 1 + p.fn a ha (1 - (2:ℝ) • xf) * p.lt u a ha
/-- The errors of the two equations. -/
def err1 (a : ℕ) (ha : a ≤ 3) (n : ℕ) (F : Mu Fld) : p.PA a ha :=
  (1 / 4 : ℝ) • (p.fn a ha (1 - (2:ℝ) • xf) * p.lt u a ha * p.ph u a ha (mc po (mc (La n) F)))
  + (((n:ℝ) - 2) / 2) • (p.lt u a ha * p.di u a ha * p.ph u a ha (mc V (mc po F)))
  - (((n:ℝ) - 2) / 2) • (p.rd u a ha * p.ph u a ha (mc PP F))
def err2 (a : ℕ) (ha : a ≤ 3) (F : Mu Fld) : p.PA a ha :=
  p.og u a ha * p.ph u a ha (mc V F)
  - ((p.fn a ha xf * p.lt u a ha + p.fn a ha (1 - xf) * p.dlt u a ha) * p.di u a ha + p.og u a ha) * p.ph u a ha (mc Vb F)
/-- A coefficient as a function on `ℝ`. -/
def fr (c : CI) (x : ℝ) : ℝ := c (projIcc 0 1 zero_le_one x)

end Par

namespace PathODE

/-! ### The two derivations -/

theorem fr_cont (c : CI) : Continuous (Par.fr c) := c.continuous.comp continuous_projIcc
theorem fr_le (c : CI) (x : ℝ) : |Par.fr c x| ≤ ‖c‖ := c.norm_coe_le_norm _

/-- `d/dx`, integrated. -/
def Rx (_ : ℤ) (c d : CI) : Prop := ∀ x ∈ Icc (0:ℝ) 1, Par.fr c x - Par.fr c 0 = ∫ t in (0:ℝ)..x, Par.fr d t

theorem Rx.deriv {j : ℤ} {c d : CI} (h : Rx j c d) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (Par.fr c) (Par.fr d x) x := by
  have h1 := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x) ((fr_cont d).intervalIntegrable _ _)
    ((fr_cont d).stronglyMeasurableAtFilter _ _) (fr_cont d).continuousAt
  refine (h1.const_add (Par.fr c 0)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  have := h y hy; linarith
theorem Rx.of {j : ℤ} {c d : CI} (h : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (Par.fr c) (Par.fr d x) x) : Rx j c d := fun x hx =>
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (fr_cont c).continuousOn
    (fun y hy => h y ⟨hy.1, hy.2.trans_le hx.2⟩) ((fr_cont d).intervalIntegrable _ _)).symm

def intL (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : CI →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun := fun d => ∫ t in (0:ℝ)..x, Par.fr d t
                           map_add' := fun c d => intervalIntegral.integral_add ((fr_cont c).intervalIntegrable _ _) ((fr_cont d).intervalIntegrable _ _)
                           map_smul' := fun r c => intervalIntegral.integral_const_mul r _ } 1 fun d => by
    show ‖∫ t in (0:ℝ)..x, Par.fr d t‖ ≤ _
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := Par.fr d) (C := ‖d‖) fun t _ => fr_le d t
    rw [sub_zero, abs_of_nonneg hx.1] at this
    nlinarith [norm_nonneg d, hx.2]

theorem fr_cl (x : ℝ) : Continuous fun c : CI => Par.fr c x := continuous_eval_const _

theorem Rx_der : IsDer Rx where
  zero j := Rx.of fun _ _ => hasDerivAt_const _ _
  add h h' := Rx.of fun x hx => (h.deriv hx).add (h'.deriv hx)
  smul r h := Rx.of fun x hx => (h.deriv hx).const_mul r
  mul h h' := Rx.of (j := 0) fun x hx => (h.deriv hx).mul (h'.deriv hx)
  closed j := by
    have : {p : CI × CI | Rx j p.1 p.2} = ⋂ (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1), {p : CI × CI | Par.fr p.1 x - Par.fr p.1 0 = intL x hx p.2} := by
      ext p; simp only [mem_iInter, mem_ofPred_eq]; rfl
    rw [this]
    exact isClosed_iInter fun x => isClosed_iInter fun hx =>
      isClosed_eq (((fr_cl x).comp continuous_fst).sub ((fr_cl 0).comp continuous_fst)) ((intL x hx).continuous.comp continuous_snd)
  one := Rx.of fun _ _ => hasDerivAt_const _ _

/-- `ς ∂_ς`. -/
def Rs (j : ℤ) (c d : CI) : Prop := d = (j:ℝ) • c
theorem Rs_der : IsDer Rs where
  zero j := (smul_zero _).symm
  add := by rintro j c d c' d' h h'; unfold Rs at *; rw [h, h', smul_add]
  smul := by rintro j c d r h; unfold Rs at *; rw [h, smul_comm]
  mul := by rintro i j c d c' d' h h'; unfold Rs at *; rw [h, h', smul_mul_assoc, mul_smul_comm, ← add_smul]; push_cast; rfl
  closed j := isClosed_eq continuous_snd ((continuous_const_smul (j:ℝ)).comp continuous_fst)
  one := by unfold Rs; simp

theorem DRs.unique {N : ℕ} {W : Wgt ℤ CI} {f g g' : Tr N (LA W)} (h : DR Rs f g) (h' : DR Rs f g') : g = g' :=
  Tr.ext' fun q _ => LA.ext' fun j => (h q j).trans (h' q j).symm

/-! ### Elements on the path -/

section elts

variable (p : Par fx) (u : Pth p.toRd)

abbrev PB := p.PA 3 le_rfl
/-- A series of coefficients of the path, and its derivative `ς∂_ς`. -/
def sr (c : ℕ → p.LP) : PB p := Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (c k)
def dsr (c : ℕ → p.LP) : PB p := Tr.ser p.N fun k => p.ν ^ k • dl (c k) 3 le_rfl
def sg : PB p := Tr.cst p.N (LA.sgl 1 1)
def sgi : PB p := Tr.cst p.N (LA.sgl (-1) 1)
def K2 : PB p := Tr.k2 p.N p.ϖ
def X : PB p := p.fn 3 le_rfl Par.xf
/-- `ςγ`. -/
def B : PB p := sg p * (1 + K2 p) * (1 + sr p u.g)
def zz : PB p := Tr.zP p.N p.ϖ (LA.sgl (-1) 1) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.gi k)
def nn : PB p := Tr.nP p.N p.ϖ (LA.sgl 0 Par.xf) (LA.sgl 1 1) (fun k => p.ν ^ k • p.toPA 3 le_rfl (u.l k)) fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)

theorem toPA_co (c : p.LP) (j : ℤ) : (p.toPA 3 le_rfl c).co j = algebraMap ℝ CI (c.co j) :=
  (LA.map_laws (Algebra.ofId ℝ CI) 3 (p.toPA_le 3 le_rfl)).choose_spec.1 c j

theorem fn_add (f g : CI) : p.fn 3 le_rfl (f + g) = p.fn 3 le_rfl f + p.fn 3 le_rfl g := by
  refine Tr.ext' fun q _ => LA.ext' fun j => ?_
  rw [Tr.co_add, LA.co_add]
  show (if q = (0, 0, 0) ∧ live p.N q then LA.sgl 0 (f + g) else 0 : LA _).co j = (if q = (0, 0, 0) ∧ live p.N q then LA.sgl 0 f else 0 : LA _).co j
    + (if q = (0, 0, 0) ∧ live p.N q then LA.sgl 0 g else 0 : LA _).co j
  split
  · rw [la_co_sgl, la_co_sgl, la_co_sgl]; split <;> simp
  · simp
theorem fn_mul (f g : CI) : p.fn 3 le_rfl f * p.fn 3 le_rfl g = p.fn 3 le_rfl (f * g) := by
  unfold Par.fn Tr.cst
  rw [Tr.sgl_mul, LA.sgl_mul]; rfl
theorem fn_one : p.fn 3 le_rfl 1 = 1 := rfl
theorem fn_1 : p.fn 3 le_rfl (1 - Par.xf) = 1 - X p := by
  rw [eq_sub_iff_add_eq, X, ← fn_add, sub_add_cancel, fn_one]
theorem fn_2 : p.fn 3 le_rfl (1 - (2:ℝ) • Par.xf) = 1 - 2 * X p := by
  rw [eq_sub_iff_add_eq, two_mul, X, ← fn_add, ← fn_add, two_smul, sub_add_cancel, fn_one]

theorem fn_co (f : CI) (g : PB p) (q : Ix) (j : ℤ) : ((p.fn 3 le_rfl f * g).co q).co j = f * (g.co q).co j := by
  by_cases hq : live p.N q
  · rw [Tr.co_mul _ _ _ hq, Finset.sum_eq_single ((0, 0, 0), q)]
    · have e : (p.fn 3 le_rfl f).co (0, 0, 0) = LA.sgl 0 f := by
        show (if _ then _ else _) = _
        rw [ite_eq_left ⟨rfl, by norm_num, lt_of_le_of_lt (Nat.zero_le _) hq.2⟩]
      show (((p.fn 3 le_rfl f).co (0, 0, 0)) * g.co q).co j = _
      rw [e, LA.co_mul, tsum_eq_single 0 (fun i hi => by rw [la_co_sgl, ite_eq_right hi, zero_mul]), la_co_sgl, ite_eq_left rfl, sub_zero]
    · rintro ⟨a, b⟩ hab hne
      have e : (p.fn 3 le_rfl f).co a = 0 := by
        show (if _ then _ else _) = _
        rw [ite_eq_right]
        rintro ⟨h, -⟩
        subst h
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
        have h2 : b = q := by rw [← this]; exact (zero_add b).symm
        exact hne (by rw [h2])
      show ((p.fn 3 le_rfl f).co a) * g.co b = 0
      rw [e, zero_mul]
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add q)) h
  · rw [(p.fn 3 le_rfl f * g).van q hq, g.van q hq, LA.co_zero, mul_zero]

theorem og_eq : p.og u 3 le_rfl = dsr p u.g * (1 + sr p u.gi) := rfl
theorem rd_eq : p.rd u 3 le_rfl = 1 + (1 - 2 * X p) * p.lt u 3 le_rfl := by unfold Par.rd; rw [fn_2]
theorem zz_eq : zz p u = sgi p * (1 - K2 p + K2 p ^ 2) * (1 + sr p u.gi) := rfl
theorem nn_eq : nn p u = X p * (1 + (1 - X p) * p.lt u 3 le_rfl) * B p u := by
  have e : (Tr.cst p.N (LA.sgl 0 Par.xf * (1 - LA.sgl 0 Par.xf)) : PB p) = X p * (1 - X p) := by
    rw [← fn_1, X, fn_mul]
    unfold Par.fn
    congr 1
    rw [mul_sub, mul_one, LA.sgl_mul, mul_sub, mul_one, add_zero]
    refine LA.ext' fun j => ?_
    rw [sub_eq_add_neg, LA.co_add, LA.co_neg, la_co_sgl, la_co_sgl, la_co_sgl]
    split <;> simp [sub_eq_add_neg]
  have e2 : nn p u = (X p + Tr.cst p.N (LA.sgl 0 Par.xf * (1 - LA.sgl 0 Par.xf)) * p.lt u 3 le_rfl) * sg p * (1 + K2 p) * (1 + sr p u.g) := rfl
  rw [e2, e, B]; ring
theorem ph_eq (F : Mu Fld) : p.ph u 3 le_rfl F = evN (evF (zz p u) (nn p u)) p.N (Tr.km p.N p.ν) (Tr.km_pow _ _) F := rfl

theorem ph_V (F : Mu Fld) : p.ph u 3 le_rfl (mc V F) = zz p u * p.ph u 3 le_rfl (mc Dz F) := by
  rw [ph_eq, ph_eq, evN_apply, evN_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mc, coeff_mc, ev_V]; ring
theorem ph_Vb (F : Mu Fld) : p.ph u 3 le_rfl (mc Vb F) = nn p u * p.ph u 3 le_rfl (mc Dn F) := by
  rw [ph_eq, ph_eq, evN_apply, evN_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mc, coeff_mc, ev_Vb]; ring
theorem ph_rh (F : Mu Fld) (G : Fld → Fld) (H : Fld → Fld) (h : ∀ f, rhF * G f = H f) :
    p.ph u 3 le_rfl (mc H F) = zz p u * nn p u * p.ph u 3 le_rfl (mc G F) := by
  rw [ph_eq, ph_eq, evN_apply, evN_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_mc, coeff_mc, ← h, map_mul, rhF, map_mul, ev_ze, ev_et]; ring

theorem sg_sgi : sg p * sgi p = 1 := by
  unfold sg sgi Tr.cst
  rw [Tr.sgl_mul, LA.sgl_mul, mul_one]; rfl
theorem K2_cube : K2 p ^ 3 = 0 := by
  have : K2 p ^ 3 = Tr.sgl (0, 3, 0) (algebraMap ℝ _ p.ϖ * algebraMap ℝ _ p.ϖ * algebraMap ℝ _ p.ϖ) := by
    rw [pow_succ, pow_two]
    unfold K2 Tr.k2
    rw [Tr.sgl_mul, Tr.sgl_mul]; rfl
  rw [this]
  refine Tr.ext' fun q hq => ?_
  show (if _ then _ else _) = _
  rw [ite_eq_right]; rfl
  rintro ⟨rfl, h⟩
  exact absurd h.1 (by norm_num)
theorem K2_inv : (1 + K2 p) * (1 - K2 p + K2 p ^ 2) = 1 := by linear_combination K2_cube p

theorem ser_mul (c d : ℕ → LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) : (Tr.ser p.N c * Tr.ser p.N d : PB p) =
    Tr.ser p.N fun n => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, c q.1 * d q.2 := by
  have hs : ∀ (c : ℕ → LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)) (q : Ix), (Tr.ser p.N c : PB p).co q = if q.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2 < p.N then c q.2.2 else 0 := fun _ _ => rfl
  refine Tr.ext' fun q hq => ?_
  rw [Tr.co_mul _ _ _ hq, hs]
  obtain ⟨a, b, n⟩ := q
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl, hq.2⟩]
    refine Finset.sum_nbij' (fun x => (x.1.2.2, x.2.2.2)) (fun r => ((0, 0, r.1), (0, 0, r.2))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ h
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at this
      exact Finset.HasAntidiagonal.mem_antidiagonal.2 this.2.2
    · rintro ⟨r, s⟩ h
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
      exact Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp only [Prod.mk_add_mk, add_zero]; rw [this])
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ h
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at this
      obtain ⟨h1, h2, -⟩ := this
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h1
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h2
      rfl
    · rintro ⟨r, s⟩ h; rfl
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ h
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
      simp only [Prod.mk_add_mk, Prod.mk.injEq] at this
      obtain ⟨h1, h2, h3⟩ := this
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h1
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h2
      have h4 : n < p.N := hq.2
      have hc : c < p.N := by omega
      have hc' : c' < p.N := by omega
      rw [hs, hs, ite_eq_left ⟨rfl, rfl, hc⟩, ite_eq_left ⟨rfl, rfl, hc'⟩]
  · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]
    refine Finset.sum_eq_zero ?_
    rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ h2
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 h2
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at this
    rw [hs, hs]
    by_cases h5 : a = 0 ∧ b = 0
    · rw [ite_eq_right (c := a' = 0 ∧ _) (fun h6 => h ⟨by have h7 : a' = 0 := h6.1; omega, by have h7 : b' = 0 := h6.2.1; omega⟩), mul_zero]
    · rw [ite_eq_right (fun h6 => h5 ⟨h6.1, h6.2.1⟩), zero_mul]

theorem G_inv : (1 + sr p u.g) * (1 + sr p u.gi) = 1 := by
  have h : sr p u.g + sr p u.gi + sr p u.g * sr p u.gi = 0 := by
    unfold sr
    rw [ser_mul]
    refine Tr.ext' fun q _ => ?_
    rw [Tr.co_add, Tr.co_add]
    show (if _ then _ else _) + (if _ then _ else _) + (if _ then _ else _) = (0 : LA _)
    split
    · have := congrArg (fun x => p.ν ^ q.2.2 • p.toPA 3 le_rfl x) (u.inv q.2.2)
      simp only [map_add, map_zero, map_sum, map_mul, smul_zero] at this
      rw [← this, smul_add, smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, pow_add, smul_mul_smul_comm]
    · simp
  linear_combination h

theorem zz_B : zz p u * B p u = 1 := by
  rw [zz_eq, B]
  linear_combination (1 + K2 p) * (1 - K2 p + K2 p ^ 2) * ((1 + sr p u.g) * (1 + sr p u.gi)) * sg_sgi p
    + ((1 + sr p u.g) * (1 + sr p u.gi)) * K2_inv p + G_inv p u

end elts

/-! ### `d/dx` along the path -/

section dx

variable (p : Par fx) (u : Pth p.toRd)

theorem dx_const (r : ℝ) (j : ℤ) : Rx j (algebraMap ℝ CI r) 0 := Rx.of fun x _ => hasDerivAt_const x r
theorem dx_sr (c : ℕ → p.LP) : DR Rx (sr p c) 0 := by
  have := dr_ser (N := p.N) (R := Rx) (c := fun k => p.ν ^ k • p.toPA 3 le_rfl (c k)) (d := fun _ => 0) Rx_der fun k j => by
    have := Rx_der.smul (p.ν ^ k) (dx_const ((c k).co j) j)
    rw [smul_zero] at this
    rw [LA.co_smul, toPA_co]; exact this
  rwa [ser_zero] at this
theorem dx_sgl (i : ℤ) : DR Rx (Tr.cst p.N (LA.sgl i 1) : PB p) 0 := by
  have := dr_sgl (N := p.N) (i := (0, 0, 0)) Rx_der (la_sgl (W := Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl) (i := i) Rx_der (c := 1) (d := 0)
    (Rx.of fun x _ => hasDerivAt_const x _))
  rwa [la_sgl_zero, sgl_zero] at this
theorem dx_X : DR Rx (X p) 1 := by
  refine dr_sgl Rx_der (la_sgl Rx_der (Rx.of fun x hx => ?_))
  refine ((hasDerivAt_id x).congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  show ((projIcc 0 1 zero_le_one y : I01) : ℝ) = y
  rw [projIcc_of_mem _ hy]
theorem dx_K2 : DR Rx (K2 p) 0 := dr_k Rx_der _ _
theorem dx_B : DR Rx (B p u) 0 := ((dx_sgl p 1).mul0 Rx_der ((dx_K2 p).one_add Rx_der)).mul0 Rx_der ((dx_sr p u.g).one_add Rx_der)
theorem dx_lt : DR Rx (p.lt u 3 le_rfl) 0 := by
  have := (dx_sr p u.l).add Rx_der (dr_k (N := p.N) (W := Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl) Rx_der (1, 0, 0) p.ϖ)
  rwa [add_zero] at this
theorem dx_zz : DR Rx (zz p u) 0 := by
  have h1 := ((DR.one Rx_der).sub Rx_der (dx_K2 p)).add Rx_der (DR.pow Rx_der (dx_K2 p) 2)
  rw [mul_zero, tz, add_zero, sub_zero] at h1
  exact ((dx_sgl p (-1)).mul0 Rx_der h1).mul0 Rx_der ((dx_sr p u.gi).one_add Rx_der)
theorem dx_nn : DR Rx (nn p u) (p.rd u 3 le_rfl * B p u) := by
  have h1 := ((dx_X p).mul Rx_der ((((DR.one Rx_der).sub Rx_der (dx_X p)).mul Rx_der (dx_lt p u)).one_add Rx_der)).mul Rx_der (dx_B p u)
  rw [nn_eq, rd_eq]
  convert h1 using 1
  ring
theorem dx_ph (F : Mu Fld) : DR Rx (p.ph u 3 le_rfl F) (p.rd u 3 le_rfl * B p u * p.ph u 3 le_rfl (mc Dn F)) := by
  have := chain Rx_der (dx_zz p u) (dx_nn p u) (dr_k (N := p.N) (W := Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl) Rx_der (0, 0, 1) p.ν) (Tr.km_pow _ _) F
  rw [mul_zero, zero_add, mul_comm] at this
  exact this

end dx

/-! ### `ς∂_ς` along the path -/

section ds

variable (p : Par fx) (u : Pth p.toRd)

theorem ds_sr (c : ℕ → p.LP) : DR Rs (sr p c) (dsr p c) := dr_ser Rs_der fun k j => by
  rw [LA.co_smul, LA.co_smul, toPA_co]
  refine Rs_der.smul (p.ν ^ k) ?_
  show ContinuousMap.const I01 ((j:ℝ) * (c k).co j) = (j:ℝ) • algebraMap ℝ CI ((c k).co j)
  ext x; rfl
theorem ds_sg : DR Rs (sg p) (sg p) := dr_sgl Rs_der (la_sgl Rs_der (by unfold Rs; simp))
theorem ds_sgi : DR Rs (sgi p) (-sgi p) := by
  have := dr_sgl (N := p.N) (i := (0, 0, 0)) Rs_der (la_sgl (W := Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl) (i := -1) Rs_der (c := 1) (d := -1) (by unfold Rs; simp))
  have e : (Tr.sgl (0, 0, 0) (LA.sgl (-1) (-1)) : PB p) = -sgi p := by
    refine Tr.ext' fun q _ => LA.ext' fun j => ?_
    show (if q = (0,0,0) ∧ live p.N q then LA.sgl (-1) (-1) else 0 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)).co j
      = -((if q = (0,0,0) ∧ live p.N q then LA.sgl (-1) 1 else 0 : LA (Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl)).co j)
    split
    · rw [la_co_sgl, la_co_sgl]; split <;> simp
    · simp
  rw [e] at this
  exact this
theorem ds_fn (f : CI) : DR Rs (p.fn 3 le_rfl f) 0 := by
  have := dr_sgl (N := p.N) (i := (0, 0, 0)) Rs_der (la_sgl (W := Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl) (i := 0) Rs_der (c := f) (d := 0) (by unfold Rs; simp))
  rwa [la_sgl_zero, sgl_zero] at this
theorem ds_K2 : DR Rs (K2 p) 0 := dr_k Rs_der _ _
theorem ds_lt : DR Rs (p.lt u 3 le_rfl) (p.dlt u 3 le_rfl) := by
  have := (ds_sr p u.l).add Rs_der (dr_k (N := p.N) (W := Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl) Rs_der (1, 0, 0) p.ϖ)
  rwa [add_zero] at this
theorem ds_gi : dsr p u.gi = -((1 + sr p u.gi) * p.og u 3 le_rfl) := by
  have h1 := ((ds_sr p u.g).one_add Rs_der).mul Rs_der ((ds_sr p u.gi).one_add Rs_der)
  rw [G_inv] at h1
  have h2 := DRs.unique h1 (DR.one Rs_der)
  rw [og_eq]
  linear_combination (1 + sr p u.gi) * h2 - dsr p u.gi * G_inv p u
theorem ds_g : dsr p u.g = p.og u 3 le_rfl * (1 + sr p u.g) := by
  rw [og_eq]; linear_combination -dsr p u.g * G_inv p u
theorem ds_zz : DR Rs (zz p u) (-(1 + p.og u 3 le_rfl) * zz p u) := by
  have h1 := ((DR.one Rs_der).sub Rs_der (ds_K2 p)).add Rs_der (DR.pow Rs_der (ds_K2 p) 2)
  rw [mul_zero, tz, add_zero, sub_zero] at h1
  have h2 := ((ds_sgi p).mul Rs_der h1).mul Rs_der ((ds_sr p u.gi).one_add Rs_der)
  rw [ds_gi] at h2
  rw [zz_eq]
  convert h2 using 1
  ring
theorem di_mul (hu : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)) :
    p.di u 3 le_rfl * (1 + (1 - X p) * p.lt u 3 le_rfl) = 1 := by
  rw [← fn_1]; exact Ring.inverse_mul_cancel _ hu
theorem ds_nn (hu : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)) :
    DR Rs (nn p u) ((1 + p.og u 3 le_rfl + (1 - X p) * p.dlt u 3 le_rfl * p.di u 3 le_rfl) * nn p u) := by
  have hX : DR Rs (X p) 0 := ds_fn p _
  have h1 := (hX.mul Rs_der ((((DR.one Rs_der).sub Rs_der hX).mul Rs_der (ds_lt p u)).one_add Rs_der)).mul Rs_der
    (((ds_sg p).mul Rs_der ((ds_K2 p).one_add Rs_der)).mul Rs_der ((ds_sr p u.g).one_add Rs_der))
  rw [ds_g] at h1
  have e : B p u = sg p * (1 + K2 p) * (1 + sr p u.g) := rfl
  rw [nn_eq]
  rw [← e] at h1
  convert h1 using 1
  rw [e]
  linear_combination (1 - X p) * p.dlt u 3 le_rfl * X p * (sg p * (1 + K2 p) * (1 + sr p u.g)) * di_mul p u hu
theorem ds_ph (hu : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)) (F : Mu Fld) :
    DR Rs (p.ph u 3 le_rfl F) (-((1 + p.og u 3 le_rfl) * p.ph u 3 le_rfl (mc V F))
      + (1 + p.og u 3 le_rfl + (1 - X p) * p.dlt u 3 le_rfl * p.di u 3 le_rfl) * p.ph u 3 le_rfl (mc Vb F)) := by
  have : DR Rs (p.ph u 3 le_rfl F) (p.ph u 3 le_rfl (mc Dz F) * (-(1 + p.og u 3 le_rfl) * zz p u) + p.ph u 3 le_rfl (mc Dn F) *
      ((1 + p.og u 3 le_rfl + (1 - X p) * p.dlt u 3 le_rfl * p.di u 3 le_rfl) * nn p u)) := chain Rs_der (ds_zz p u) (ds_nn p u hu) (dr_k (N := p.N) (W := Wpa p.Ro p.ri p.ri_pos p.ri_le 3 le_rfl) Rs_der (0, 0, 1) p.ν) (Tr.km_pow _ _) F
  convert this using 1
  rw [ph_V, ph_Vb]
  ring

end ds

/-! ### Values -/

theorem fr_fn (p : Par fx) (f : CI) (g : PB p) (q : Ix) (j : ℤ) (x : ℝ) :
    Par.fr (p.raw (p.fn 3 le_rfl f * g) q j) x = Par.fr f x * Par.fr (p.raw g q j) x := by
  unfold Par.raw
  rw [fn_co]; rfl
theorem fr_xf {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : Par.fr Par.xf x = x := by
  show ((projIcc 0 1 zero_le_one x : I01) : ℝ) = x
  rw [projIcc_of_mem _ hx]

/-! ### Coefficients of the operators -/

theorem ze_mul (G : FR) (a b : ℕ) : cf (zeR * G) (a + 1) b = cf G a b := by
  have e : zeR = PowerSeries.C PowerSeries.X := FR.ext fun a b => by
    unfold zeR; rw [cf_mkF]; unfold cf
    rw [PowerSeries.coeff_C]
    split_ifs <;> simp_all [PowerSeries.coeff_X]
  unfold cf
  rw [e, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
theorem ze_mul0 (G : FR) (b : ℕ) : cf (zeR * G) 0 b = 0 := by
  have e : zeR = PowerSeries.C PowerSeries.X := FR.ext fun a b => by
    unfold zeR; rw [cf_mkF]; unfold cf
    rw [PowerSeries.coeff_C]
    split_ifs <;> simp_all [PowerSeries.coeff_X]
  unfold cf
  rw [e, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul]
theorem et_eq : etR = PowerSeries.X := FR.ext fun a b => by
  unfold etR; rw [cf_mkF]; unfold cf
  rw [PowerSeries.coeff_X]
  split_ifs <;> simp_all [PowerSeries.coeff_one]
theorem et_mul (G : FR) (a b : ℕ) : cf (etR * G) a (b + 1) = cf G a b := by
  unfold cf; rw [et_eq, PowerSeries.coeff_succ_X_mul]
theorem et_mul0 (G : FR) (a : ℕ) : cf (etR * G) a 0 = 0 := by
  unfold cf; rw [et_eq, PowerSeries.coeff_zero_X_mul, map_zero]
theorem Dn_V (F : Fld) : Dn (V F) = V (Dn F) := Subtype.ext (FR.ext fun a b => by
  show cf (DnR (VR F.1)) a b = cf (VR (DnR F.1)) a b
  unfold DnR VR; simp only [cf_mkF]; ring)

end PathODE

namespace Par

variable (p : Par fx) (u : Pth p.toRd)

/-- Along the path only `η = r ς γ` moves. -/
theorem h_deriv (F : Mu Fld) (q : Ix) (j : ℤ) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fr (p.h u F q j)) (fr (p.raw (p.rd u 3 le_rfl * Tr.cst p.N (LA.sgl 1 1) * (1 + Tr.k2 p.N p.ϖ) *
      (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)) * p.ph u 3 le_rfl (mc Dn F)) q j) x) x := by
  have h := PathODE.Rx.deriv (PathODE.dx_ph p u F q j) hx
  have e : p.rd u 3 le_rfl * PathODE.B p u * p.ph u 3 le_rfl (mc Dn F) = p.rd u 3 le_rfl * Tr.cst p.N (LA.sgl 1 1) * (1 + Tr.k2 p.N p.ϖ) *
      (1 + Tr.ser p.N fun k => p.ν ^ k • p.toPA 3 le_rfl (u.g k)) * p.ph u 3 le_rfl (mc Dn F) := by
    unfold PathODE.B PathODE.sg PathODE.K2 PathODE.sr; ring
  rw [e] at h
  exact h

/-- `ς ∂_ς` of a field along the path; `δ`: `1 + (1-x)(ℓ+ϖκ₁)` is assumed invertible. -/
theorem h_dsig (F : Mu Fld) (hu : IsUnit (1 + p.fn 3 le_rfl (1 - xf) * p.lt u 3 le_rfl)) (q : Ix) (j : ℤ) :
    (j:ℝ) • p.h u F q j = p.raw (-((1 + p.og u 3 le_rfl) * p.ph u 3 le_rfl (mc V F))
      + (1 + p.og u 3 le_rfl + p.fn 3 le_rfl (1 - xf) * p.dlt u 3 le_rfl * p.di u 3 le_rfl) * p.ph u 3 le_rfl (mc Vb F)) q j := by
  have h := PathODE.ds_ph p u hu F q j
  rw [← PathODE.fn_1] at h
  exact h.symm

/-- The formal identities behind the equations along the path: on the part with `b ≥ a`. -/
theorem po_ops (n : ℕ) (F : Fld) : po (La n F) = (4:ℝ) • Dz (Dn (po F)) + (2 * ((n:ℝ) - 2)) • po (dY F) ∧
    rhF * (po (dY F) - PP F) = V (po F) ∧ V (po F) = po (V F) ∧ Vb (po F) = po (Vb F) := by
  refine ⟨Subtype.ext (FR.ext fun a b => ?_), Subtype.ext (FR.ext fun a b => ?_), Subtype.ext (FR.ext fun a b => ?_), Subtype.ext (FR.ext fun a b => ?_)⟩
  · rw [show La n F = (4:ℝ) • Dz (Dn F) + (2 * ((n:ℝ) - 2)) • dY F from rfl, map_add, map_smul, map_smul]
    show cf ((4:ℝ) • poR (DzR (DnR F.1)) + (2 * ((n:ℝ) - 2)) • poR (dY F).1) a b = cf ((4:ℝ) • DzR (DnR (poR F.1)) + (2 * ((n:ℝ) - 2)) • poR (dY F).1) a b
    rw [cf_add, cf_add, cf_smul, cf_smul, cf_smul]
    congr 2
    unfold poR DzR DnR
    simp only [cf_mkF, Nat.add_le_add_iff_right]
    split <;> simp
  · show cf (zeR * etR * (poR (dY F).1 - PPR F.1)) a b = cf (VR (poR F.1)) a b
    have e : ∀ a b, cf (poR (dY F).1 - PPR F.1) a b = if a ≤ b then (a + 1) * cf F.1 (a + 1) (b + 1) else 0 := fun a b => by
      rw [show poR (dY F).1 - PPR F.1 = poR (dY F).1 + (-1:ℝ) • PPR F.1 by rw [neg_one_smul, sub_eq_add_neg], cf_add, cf_smul]
      unfold poR PPR
      rw [cf_mkF, cf_mkF]
      split
      · show cf (dvR (DzR F.1 - DnR F.1)) a b + _ = _
        ring
      · ring
    unfold VR poR
    simp only [cf_mkF]
    rw [mul_assoc]
    rcases a with _ | a
    · rw [PathODE.ze_mul0]; simp
    rw [PathODE.ze_mul]
    rcases b with _ | b
    · rw [PathODE.et_mul0]; simp
    rw [PathODE.et_mul]
    have := e a b
    unfold poR at this
    rw [this]
    simp only [Nat.add_le_add_iff_right]
    split <;> push_cast <;> ring
  · show cf (VR (poR F.1)) a b = cf (poR (VR F.1)) a b
    unfold VR poR; simp only [cf_mkF]; split <;> simp
  · show cf (VbR (poR F.1)) a b = cf (poR (VbR F.1)) a b
    unfold VbR poR; simp only [cf_mkF]; split <;> simp

end Par

namespace PathODE

theorem sm_def (p : Par fx) (r : ℝ) (f : PB p) : r • f = algebraMap ℝ (PB p) r * f := Algebra.smul_def r f

section odes

variable (p : Par fx) (u : Pth p.toRd)

/-- `𝖯F^≥ + EE F`, the `y`-derivative without `𝖯`. -/
theorem v_eq (F : Mu Fld) : p.ph u 3 le_rfl (mc V (mc po F)) =
    zz p u * nn p u * (p.ph u 3 le_rfl (mc po (mc dY F)) - p.ph u 3 le_rfl (mc PP F)) := by
  have h := ph_rh p u F (fun f => po (dY f) - PP f) (fun f => V (po f)) fun f => (Par.po_ops 2 f).2.1
  have e1 : mc (fun f => V (po f)) F = mc V (mc po F) := by ext k : 1; simp only [coeff_mc]
  have e2 : mc (fun f => po (dY f) - PP f) F = mc po (mc dY F) - mc PP F := by ext k : 1; simp only [coeff_mc, map_sub]
  rw [e1, e2, map_sub] at h
  exact h
theorem s_eq (n : ℕ) (F : Mu Fld) : p.ph u 3 le_rfl (mc po (mc (La n) F)) =
    (4:ℝ) • p.ph u 3 le_rfl (mc Dz (mc Dn (mc po F))) + (2 * ((n:ℝ) - 2)) • p.ph u 3 le_rfl (mc po (mc dY F)) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext k : 1
  rw [map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul]
  simp only [coeff_mc]
  exact (Par.po_ops n _).1
theorem dnv_eq (F : Mu Fld) : p.ph u 3 le_rfl (mc Dn (mc V (mc po F))) = zz p u * p.ph u 3 le_rfl (mc Dz (mc Dn (mc po F))) := by
  rw [← ph_V]
  congr 1
  ext k : 1
  simp only [coeff_mc]
  exact Dn_V _

theorem id_V (n : ℕ) (F : Mu Fld) (hu : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)) :
    X p * (p.rd u 3 le_rfl * B p u * p.ph u 3 le_rfl (mc Dn (mc V (mc po F)))) =
      X p * ((1 / 4 : ℝ) • p.ph u 3 le_rfl (mc po (mc (La n) F)) + p.err1 u 3 le_rfl n F)
        - (((n:ℝ) - 2) / 2) • p.ph u 3 le_rfl (mc V (mc po F)) := by
  have hzB := zz_B p u
  have hdi := di_mul p u hu
  have ha : algebraMap ℝ (PB p) (1 / 4) * algebraMap ℝ (PB p) 4 = 1 := by rw [← map_mul, ← map_one (algebraMap ℝ (PB p))]; norm_num
  have hb : algebraMap ℝ (PB p) (2 * ((n:ℝ) - 2)) = algebraMap ℝ (PB p) 4 * algebraMap ℝ (PB p) (((n:ℝ) - 2) / 2) := by rw [← map_mul]; congr 1; ring
  unfold Par.err1
  rw [fn_2, dnv_eq, s_eq, v_eq, rd_eq, nn_eq]
  simp only [sm_def]
  rw [hb]
  generalize algebraMap ℝ (PB p) (1 / 4) = α at *
  generalize algebraMap ℝ (PB p) (((n:ℝ) - 2) / 2) = β at *
  generalize algebraMap ℝ (PB p) 4 = κ at *
  generalize p.ph u 3 le_rfl (mc Dz (mc Dn (mc po F))) = G' at *
  generalize p.ph u 3 le_rfl (mc po (mc dY F)) = W at *
  generalize p.ph u 3 le_rfl (mc PP F) = Q at *
  generalize p.di u 3 le_rfl = d at *
  generalize p.lt u 3 le_rfl = L at *
  generalize zz p u = z at *
  generalize B p u = b at *
  generalize X p = x at *
  linear_combination (x * (1 + (1 - 2 * x) * L) * G' - β * (x * L * d - 1) * x * (1 + (1 - x) * L) * (W - Q)) * hzB
    - x * (1 + (1 - 2 * x) * L) * (G' + β * W) * ha - β * x * L * x * (W - Q) * hdi

theorem id_F (F : Mu Fld) (hu : IsUnit (1 + p.fn 3 le_rfl (1 - Par.xf) * p.lt u 3 le_rfl)) :
    X p * (p.rd u 3 le_rfl * B p u * p.ph u 3 le_rfl (mc Dn F)) =
      p.ph u 3 le_rfl (mc V F) + p.err2 u 3 le_rfl F + (-((1 + p.og u 3 le_rfl) * p.ph u 3 le_rfl (mc V F))
      + (1 + p.og u 3 le_rfl + (1 - X p) * p.dlt u 3 le_rfl * p.di u 3 le_rfl) * p.ph u 3 le_rfl (mc Vb F)) := by
  have hdi := di_mul p u hu
  unfold Par.err2
  rw [fn_1, ph_Vb, rd_eq, nn_eq, show p.fn 3 le_rfl Par.xf = X p from rfl]
  linear_combination X p * p.lt u 3 le_rfl * X p * B p u * p.ph u 3 le_rfl (mc Dn F) * hdi

end odes

end PathODE

namespace Par

variable (p : Par fx) (u : Pth p.toRd)

/-- `v' = ¼ S - (ν/x) v + err₁` for `v = V_F`, `S = Lap_n F` (parts with `b ≥ a`), `ν = (n-2)/2`. -/
theorem ode_V (n : ℕ) (F : Mu Fld) (hu : IsUnit (1 + p.fn 3 le_rfl (1 - xf) * p.lt u 3 le_rfl)) (q : Ix) (j : ℤ) (x : ℝ)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fr (p.h u (mc V (mc po F)) q j)) (1 / 4 * fr (p.h u (mc po (mc (La n) F)) q j) x
      - ((n:ℝ) - 2) / 2 / x * fr (p.h u (mc V (mc po F)) q j) x + fr (p.raw (p.err1 u 3 le_rfl n F) q j) x) x ∧
    fr (p.h u (mc V (mc po F)) q j) 0 = 0 := by
  constructor
  · have h := PathODE.Rx.deriv (PathODE.dx_ph p u (mc V (mc po F)) q j) hx
    refine h.congr_deriv ?_
    change fr (p.raw (p.rd u 3 le_rfl * PathODE.B p u * p.ph u 3 le_rfl (mc Dn (mc V (mc po F)))) q j) x = _
    have e := congrArg (fun f => fr (p.raw f q j) x) (PathODE.id_V p u n F hu)
    rw [PathODE.X, PathODE.fr_fn, raw_sub, raw_smul] at e
    change _ = fr (p.raw (_ * _) q j) x - ((n:ℝ) - 2) / 2 * fr (p.h u (mc V (mc po F)) q j) x at e
    rw [PathODE.fr_fn, PathODE.fr_xf ⟨hx.1.le, hx.2.le⟩] at e
    change x * _ = x * (1 / 4 * fr (p.h u (mc po (mc (La n) F)) q j) x + fr (p.raw (p.err1 u 3 le_rfl n F) q j) x) - _ at e
    have hx0 := hx.1.ne'
    field_simp
    field_simp at e
    linarith
  · have e : p.ph u 3 le_rfl (mc V (mc po F)) = p.fn 3 le_rfl xf * ((1 + (1 - PathODE.X p) * p.lt u 3 le_rfl) * PathODE.B p u * PathODE.zz p u *
        (p.ph u 3 le_rfl (mc po (mc dY F)) - p.ph u 3 le_rfl (mc PP F))) := by
      rw [PathODE.v_eq, PathODE.nn_eq, PathODE.X]; ring
    unfold h
    rw [e, PathODE.fr_fn, PathODE.fr_xf (by norm_num), zero_mul]

/-- `x f' - j f = V_F + err₂`. -/
theorem ode_F (F : Mu Fld) (hu : IsUnit (1 + p.fn 3 le_rfl (1 - xf) * p.lt u 3 le_rfl)) (q : Ix) (j : ℤ) (x : ℝ)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fr (p.h u F q j)) ((fr (p.h u (mc V F) q j) x + fr (p.raw (p.err2 u 3 le_rfl F) q j) x
      + j * fr (p.h u F q j) x) / x) x := by
  have h := PathODE.Rx.deriv (PathODE.dx_ph p u F q j) hx
  refine h.congr_deriv ?_
  change fr (p.raw (p.rd u 3 le_rfl * PathODE.B p u * p.ph u 3 le_rfl (mc Dn F)) q j) x = _
  have e := congrArg (fun f => fr (p.raw f q j) x) (PathODE.id_F p u F hu)
  rw [PathODE.X, PathODE.fr_fn, PathODE.fr_xf ⟨hx.1.le, hx.2.le⟩, raw_add, raw_add, ← PathODE.X, ← PathODE.fn_1] at e
  have e2 := p.h_dsig u F hu q j
  change x * _ = fr (p.h u (mc V F) q j) x + fr (p.raw (p.err2 u 3 le_rfl F) q j) x + fr (p.raw _ q j) x at e
  rw [← e2] at e
  change x * _ = _ + _ + j * fr (p.h u F q j) x at e
  rw [eq_div_iff hx.1.ne', mul_comm]
  exact e

end Par

end

end ExA

end KerrPerfectFluid
