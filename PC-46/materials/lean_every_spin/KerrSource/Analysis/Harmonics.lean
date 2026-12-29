import KerrSource.Analysis.Conformal

/-! # The harmonics `E_m = ζ^{2m} + ζ̄^{2m}` as polynomials in `(y, z)`, and the operators `Lap_n` on them -/

open scoped ContDiff Topology

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace ExB

/-- `E_0 = 1`, `E_m = 2 Re (z + i ϖ)^{2m}`. -/
def Em (m : ℕ) (p : Pt) : ℝ :=
  (if m = 0 then 1 else 2) * ∑ l ∈ Finset.range (m + 1), ((2 * m).choose (2 * l) : ℝ) * (-p.1) ^ l * p.2 ^ (2 * m - 2 * l)

def rho (p : Pt) : ℝ := p.1 + p.2 ^ 2

/-! ### Powers of `z ± w`, `w² = -y` -/

private theorem modes_sum_split {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 1), f k =
      ∑ l ∈ Finset.range (m + 1), f (2 * l) + ∑ l ∈ Finset.range m, f (2 * l + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun l => f (2 * l)) (m + 1), Finset.sum_range_succ (fun l => f (2 * l + 1)) m,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    ring

private theorem modes_bin {R : Type*} [CommRing R] (m : ℕ) (z w : R) :
    (z + w) ^ (2 * m) + (z - w) ^ (2 * m) =
      2 * ∑ l ∈ Finset.range (m + 1), ((2 * m).choose (2 * l) : R) * (w ^ 2) ^ l * z ^ (2 * m - 2 * l) := by
  rw [show z + w = w + z by ring, show z - w = -w + z by ring, add_pow, add_pow, modes_sum_split, modes_sum_split,
    Finset.mul_sum]
  have h1 : ∀ l, (-w) ^ (2 * l) = w ^ (2 * l) := fun l => by rw [pow_mul, pow_mul, neg_sq]
  have h2 : ∑ l ∈ Finset.range m, (-w) ^ (2 * l + 1) * z ^ (2 * m - (2 * l + 1)) * ((2 * m).choose (2 * l + 1) : R) =
      -∑ l ∈ Finset.range m, w ^ (2 * l + 1) * z ^ (2 * m - (2 * l + 1)) * ((2 * m).choose (2 * l + 1) : R) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [pow_succ, h1, pow_succ]; ring
  have h3 : ∀ s t u : R, s + t + (u + -t) = s + u := fun s t u => by ring
  rw [h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [h1, pow_mul]; ring

private theorem modes_Em {p : Pt} {w : ℂ} (hw : w ^ 2 = -(p.1 : ℂ)) (m : ℕ) :
    (if m = 0 then 2 else 1) * (Em m p : ℂ) = ((p.2 + w) ^ 2) ^ m + ((p.2 - w) ^ 2) ^ m := by
  rw [← pow_mul, ← pow_mul, modes_bin, hw, Em]
  push_cast
  split_ifs <;> simp

/-! ### Arrays of modes -/

private theorem modes_fin {c : ℝ} (hc : 0 ≤ c) {ι : Type*} (s : Finset ι) (t : ι → ℝ) (i : ι → ℕ × ℕ) :
    ∃ a : Arr, WS c a ∧ wn c a ≤ ∑ x ∈ s, |t x| * c ^ ((i x).1 + (i x).2) ∧
      ∀ p : Pt, HasSum (fun q => a q * (p.1 ^ q.1 * p.2 ^ q.2)) (∑ x ∈ s, t x * (p.1 ^ (i x).1 * p.2 ^ (i x).2)) := by
  classical
  have key : ∀ (u : ι → ℝ) (f : ℕ × ℕ → ℝ),
      HasSum (fun q => ∑ x ∈ s, (if q = i x then u x else 0) * f q) (∑ x ∈ s, u x * f (i x)) := fun u f =>
    hasSum_sum fun x _ => by
      have h := hasSum_single (f := fun q => (if q = i x then u x else 0) * f q) (i x) fun q hq => by simp [hq]
      simpa using h
  have hle : ∀ q : ℕ × ℕ, |∑ x ∈ s, if q = i x then t x else 0| * c ^ (q.1 + q.2) ≤
      ∑ x ∈ s, (if q = i x then |t x| else 0) * c ^ (q.1 + q.2) := fun q => by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_))
      (pow_nonneg hc _)
    split_ifs <;> simp
  have h1 := key (fun x => |t x|) fun q => c ^ (q.1 + q.2)
  have hW : WS c fun q => ∑ x ∈ s, if q = i x then t x else 0 :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (abs_nonneg _) (pow_nonneg hc _)) hle h1.summable
  refine ⟨_, hW, ?_, fun p => ?_⟩
  · exact (Summable.tsum_le_tsum hle hW h1.summable).trans h1.tsum_eq.le
  · simpa only [Finset.sum_mul] using key t fun q => p.1 ^ q.1 * p.2 ^ q.2

private theorem modes_one {c Z : ℝ} (hc : 1 ≤ c) (hZ : (Real.sqrt c + c) ^ 2 ≤ Z) (m j : ℕ) :
    ∃ a : Arr, WS c a ∧ wn c a ≤ 2 * (Z ^ m * (c + c ^ 2) ^ j) ∧ ∀ p : Pt, ev a p = rho p ^ j * Em m p := by
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨a, h1, h2, h3⟩ := modes_fin hc0 (Finset.range (j + 1) ×ˢ Finset.range (m + 1))
    (fun x => (j.choose x.1 : ℝ) * ((if m = 0 then 1 else 2) * (((2 * m).choose (2 * x.2) : ℝ) * (-1) ^ x.2)))
    (fun x => (x.1 + x.2, 2 * (j - x.1) + (2 * m - 2 * x.2)))
  refine ⟨a, h1, h2.trans ?_, fun p => (h3 p).tsum_eq.trans ?_⟩
  · have e1 : ∑ l ∈ Finset.range (m + 1), ((2 * m).choose (2 * l) : ℝ) * c ^ l * c ^ (2 * m - 2 * l) ≤ Z ^ m := by
      have h4 := modes_bin m c (Real.sqrt c)
      rw [Real.sq_sqrt hc0] at h4
      have h5 : Real.sqrt c ≤ c := Real.sqrt_le_iff.2 ⟨hc0, by nlinarith⟩
      have h6 : (c - Real.sqrt c) ^ (2 * m) ≤ (c + Real.sqrt c) ^ (2 * m) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.sqrt_nonneg c]) _
      have h7 : (c + Real.sqrt c) ^ (2 * m) ≤ Z ^ m := by
        rw [pow_mul, add_comm]; exact pow_le_pow_left₀ (sq_nonneg _) hZ _
      linarith
    have e2 : ∑ x ∈ Finset.range (j + 1) ×ˢ Finset.range (m + 1),
        |(j.choose x.1 : ℝ) * ((if m = 0 then 1 else 2) * (((2 * m).choose (2 * x.2) : ℝ) * (-1) ^ x.2))| *
          c ^ (x.1 + x.2 + (2 * (j - x.1) + (2 * m - 2 * x.2))) =
        (c + c ^ 2) ^ j * ((if m = 0 then 1 else 2) *
          ∑ l ∈ Finset.range (m + 1), ((2 * m).choose (2 * l) : ℝ) * c ^ l * c ^ (2 * m - 2 * l)) := by
      rw [add_pow, Finset.mul_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun x _ => ?_
      have : |(if m = 0 then 1 else 2 : ℝ)| = if m = 0 then 1 else 2 := by split_ifs <;> simp
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, Nat.abs_cast, this, ← pow_mul]
      ring
    have e3 : (if m = 0 then 1 else 2 : ℝ) ≤ 2 := by split_ifs <;> norm_num
    have e4 : 0 ≤ ∑ l ∈ Finset.range (m + 1), ((2 * m).choose (2 * l) : ℝ) * c ^ l * c ^ (2 * m - 2 * l) :=
      Finset.sum_nonneg fun l _ => by positivity
    refine e2.le.trans ?_
    calc _ ≤ (c + c ^ 2) ^ j * (2 * Z ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul e3 e1 e4 zero_le_two) (by positivity)
      _ = _ := by ring
  · rw [rho, Em, add_pow, Finset.mul_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only
    rw [neg_pow p.1, ← pow_mul]
    ring

private theorem modes_sum {ι : Type*} {c : ℝ} (hc : 1 ≤ c) (g N : ι → ℝ) (A : ι → Arr) (h1 : ∀ q, WS c (A q))
    (h2 : ∀ q, wn c (A q) ≤ N q) (hg : Summable fun q => |g q| * N q) :
    ∃ a : Arr, WS c a ∧ wn c a ≤ ∑' q, |g q| * N q ∧
      ∀ p : Pt, |p.1| ≤ c → |p.2| ≤ c → ev a p = ∑' q, g q * ev (A q) p := by
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨B, hBd⟩ : ∃ B : ι → ℕ × ℕ → ℝ, ∀ q x, B q x = |g q| * (|A q x| * c ^ (x.1 + x.2)) := ⟨_, fun _ _ => rfl⟩
  have hB0 : ∀ q x, 0 ≤ B q x := fun q x => by
    rw [hBd]; exact mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (pow_nonneg hc0 _))
  have hBt : ∀ q, ∑' x, B q x = |g q| * wn c (A q) := fun q => by
    rw [wn, ← tsum_mul_left]; exact tsum_congr fun x => hBd q x
  have hle : ∀ q, |g q| * wn c (A q) ≤ |g q| * N q := fun q => mul_le_mul_of_nonneg_left (h2 q) (abs_nonneg _)
  have hw0 : ∀ a : Arr, 0 ≤ wn c a := fun a => tsum_nonneg fun q => mul_nonneg (abs_nonneg _) (pow_nonneg hc0 _)
  have hs : Summable fun q => |g q| * wn c (A q) :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (abs_nonneg _) (hw0 _)) hle hg
  have hB : Summable (Function.uncurry B) := by
    refine (summable_prod_of_nonneg fun x => hB0 x.1 x.2).2 ⟨fun q => ?_, ?_⟩
    · simp only [hBd]
      exact (h1 q).mul_left _
    · simpa only [Function.uncurry_apply_pair, hBt] using hs
  have hBx : ∀ x, Summable fun q => B q x := fun x => hB.prod_symm.prod_factor x
  have hBs : Summable fun x => ∑' q, B q x := hB.prod_symm.prod
  have hb : ∀ x q, |g q * A q x| * c ^ (x.1 + x.2) = B q x := fun x q => by rw [abs_mul, hBd]; ring
  have hA : ∀ x, Summable fun q => g q * A q x := fun x =>
    Summable.of_norm_bounded (hBx x) fun q => by
      rw [← hb, Real.norm_eq_abs]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hc)
  have hax : ∀ x : ℕ × ℕ, |∑' q, g q * A q x| * c ^ (x.1 + x.2) ≤ ∑' q, B q x := fun x => by
    have h := norm_tsum_le_tsum_norm (hA x).norm
    simp only [Real.norm_eq_abs] at h
    refine (mul_le_mul_of_nonneg_right h (pow_nonneg hc0 _)).trans_eq ?_
    rw [← tsum_mul_right]
    exact tsum_congr fun q => hb x q
  have hW : WS c fun x => ∑' q, g q * A q x :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (pow_nonneg hc0 _)) hax hBs
  refine ⟨_, hW, ?_, fun p p1 p2 => ?_⟩
  · have e1 : wn c (fun x => ∑' q, g q * A q x) ≤ ∑' x, ∑' q, B q x := Summable.tsum_le_tsum hax hW hBs
    have e2 : ∑' x, ∑' q, B q x = ∑' q, ∑' x, B q x := Summable.tsum_comm hB
    rw [e2, tsum_congr hBt] at e1
    exact e1.trans (Summable.tsum_le_tsum hle hs hg)
  · have hT : Summable (Function.uncurry fun q (x : ℕ × ℕ) => g q * A q x * (p.1 ^ x.1 * p.2 ^ x.2)) := by
      refine Summable.of_norm_bounded hB fun y => ?_
      obtain ⟨q, x⟩ := y
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, ← hb, Real.norm_eq_abs, abs_mul,
        abs_mul (p.1 ^ x.1), abs_pow, abs_pow, pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) p1 _)
        (pow_le_pow_left₀ (abs_nonneg _) p2 _) (by positivity) (by positivity)) (abs_nonneg _)
    have e1 : ev (fun x => ∑' q, g q * A q x) p = ∑' x : ℕ × ℕ, ∑' q, g q * A q x * (p.1 ^ x.1 * p.2 ^ x.2) :=
      tsum_congr fun x => tsum_mul_right.symm
    have e2 : ∑' x : ℕ × ℕ, ∑' q, g q * A q x * (p.1 ^ x.1 * p.2 ^ x.2) =
        ∑' q, ∑' x : ℕ × ℕ, g q * A q x * (p.1 ^ x.1 * p.2 ^ x.2) := Summable.tsum_comm hT
    rw [e1, e2]
    refine tsum_congr fun q => ?_
    rw [ev, ← tsum_mul_left]
    exact tsum_congr fun x => mul_assoc _ _ _

end ExB

end

end KerrPerfectFluid
