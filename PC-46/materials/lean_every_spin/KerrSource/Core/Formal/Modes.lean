import KerrSource.Core.Setup.Fields
import KerrSource.Analysis.Radial
import KerrSource.Analysis.CutOff

/-! # Fields and their modes: algebra -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace ModeAlg

noncomputable section

/-! ## One variable: entire series -/

def Ent (c : ℕ → ℝ) : Prop := ∀ q : ℝ, Summable fun i => |c i| * q ^ i

theorem Ent.of_one {c : ℕ → ℝ} (h : ∀ q : ℝ, 1 ≤ q → Summable fun i => |c i| * q ^ i) : Ent c := fun q => by
  refine Summable.of_norm_bounded (h (max |q| 1) (le_max_right _ _)) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_pow]
  gcongr
  exact le_max_left _ _

theorem Ent.of_le {c : ℕ → ℝ} (h : ∀ q : ℝ, 1 ≤ q → ∃ u : ℕ → ℝ, Summable u ∧ ∀ i, |c i| * q ^ i ≤ u i) : Ent c :=
  Ent.of_one fun q hq => by
    obtain ⟨u, hu, hl⟩ := h q hq
    exact Summable.of_nonneg_of_le (fun i => by positivity) hl hu

theorem Ent.zero : Ent (fun _ => 0) := fun q => by simp

theorem Ent.add {c d : ℕ → ℝ} (hc : Ent c) (hd : Ent d) : Ent (fun i => c i + d i) := Ent.of_le fun q hq =>
  ⟨_, (hc q).add (hd q), fun i => by
    have := abs_add_le (c i) (d i)
    have h2 : 0 ≤ q ^ i := by positivity
    nlinarith⟩

theorem Ent.smul {c : ℕ → ℝ} (r : ℝ) (hc : Ent c) : Ent (fun i => r * c i) := fun q => by
  refine ((hc q).mul_left |r|).congr fun i => ?_
  rw [abs_mul]; ring

theorem Ent.sub {c d : ℕ → ℝ} (hc : Ent c) (hd : Ent d) : Ent (fun i => c i - d i) := by
  have h := hc.add (hd.smul (-1))
  have e : (fun i => c i + -1 * d i) = fun i => c i - d i := funext fun i => by ring
  rwa [e] at h

theorem Ent.sum {ι : Type} (s : Finset ι) {c : ι → ℕ → ℝ} (h : ∀ j ∈ s, Ent (c j)) : Ent (fun i => ∑ j ∈ s, c j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ent.zero
  | insert a s ha ih =>
    have e : (fun i => ∑ j ∈ insert a s, c j i) = fun i => c a i + ∑ j ∈ s, c j i := funext fun i => Finset.sum_insert ha
    rw [e]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Ent.shift {c : ℕ → ℝ} (h : Ent c) (j : ℕ) : Ent (fun i => if j ≤ i then c (i - j) else 0) := Ent.of_one fun q hq => by
  refine (summable_nat_add_iff j).mp (((h q).mul_right (q ^ j)).congr fun i => ?_)
  rw [ite_eq_left (Nat.le_add_left j i), Nat.add_sub_cancel, pow_add]; ring

theorem tri_eq (h : ℕ → ℕ → ℝ) (J : ℕ) (h0 : ∀ j, J ≤ j → ∀ i, h j i = 0) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), h j (i - j) = ∑ j ∈ Finset.range J, if j ≤ i then h j (i - j) else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun j hj => ?_) fun j hj hn => ?_
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hj hn
    exact h0 j (by omega) _

theorem Ent.tri {h : ℕ → ℕ → ℝ} (J : ℕ) (h0 : ∀ j, J ≤ j → ∀ i, h j i = 0) (hE : ∀ j, Ent (h j)) :
    Ent (fun i => ∑ j ∈ Finset.range (i + 1), h j (i - j)) := by
  simp only [tri_eq h J h0]
  exact Ent.sum _ fun j _ => (hE j).shift j

theorem Ent.fin {c : ℕ → ℝ} (N : ℕ) (h : ∀ i, N ≤ i → c i = 0) : Ent c := fun q =>
  summable_of_ne_finset_zero (s := Finset.range N) fun i hi => by
    rw [h i (by simpa using hi)]; simp

theorem Ent.deriv {c : ℕ → ℝ} (h : Ent c) : Ent (ExB.Cut_D c) := Ent.of_one fun q hq =>
  (ExB.Cut_D_le (by linarith : (0:ℝ) < q) (by linarith : q < q + 1) (h (q + 1))).1

theorem Ent.mul_id {c : ℕ → ℝ} (h : Ent c) : Ent (fun i => (i:ℝ) * c i) := Ent.of_one fun q hq => by
  refine (summable_nat_add_iff 1).mp (((h.deriv q).mul_right q).congr fun i => ?_)
  unfold ExB.Cut_D; push_cast; ring

/-- Cauchy product. -/
def cv (c d : ℕ → ℝ) : ℕ → ℝ := fun i => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, c p.1 * d p.2

theorem cv_term (c d : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, (c p.1 * x ^ p.1) * (d p.2 * x ^ p.2) = cv c d i * x ^ i := by
  rw [cv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]; ring

theorem Ent.nrm {c : ℕ → ℝ} (h : Ent c) (x : ℝ) : Summable fun i => ‖c i * x ^ i‖ := by
  refine (h |x|).congr fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]

theorem Ent.sm {c : ℕ → ℝ} (h : Ent c) : Summable c := (h.nrm 1).of_norm.congr fun i => by simp

theorem Ent.cv {c d : ℕ → ℝ} (hc : Ent c) (hd : Ent d) : Ent (cv c d) := Ent.of_one fun q hq => by
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm (hc.nrm q) (hd.nrm q)).congr fun i => ?_
  rw [cv_term, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ q ^ i)]

theorem ev_cv {c d : ℕ → ℝ} (hc : Ent c) (hd : Ent d) (x : ℝ) : ExB.ev1 (cv c d) x = ExB.ev1 c x * ExB.ev1 d x := by
  unfold ExB.ev1
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hc.nrm x) (hd.nrm x)]
  exact tsum_congr fun i => (cv_term c d x i).symm

theorem Ent.hasDeriv {c : ℕ → ℝ} (h : Ent c) (x : ℝ) : HasDerivAt (ExB.ev1 c) (ExB.ev1 (ExB.Cut_D c) x) x :=
  ExB.Cut_deriv (h (|x| + 1)) (by linarith)

theorem ev_zero_at (c : ℕ → ℝ) : ExB.ev1 c 0 = c 0 := by
  unfold ExB.ev1
  rw [tsum_eq_single 0 fun i hi => by simp [hi]]; simp

/-- Identity theorem. -/
theorem ev_inj (n : ℕ) : ∀ c : ℕ → ℝ, Ent c → (∀ x, ExB.ev1 c x = 0) → c n = 0 := by
  induction n with
  | zero => intro c _ h; rw [← ev_zero_at c]; exact h 0
  | succ n ih =>
    intro c hc h
    have h1 : ∀ x, ExB.ev1 (ExB.Cut_D c) x = 0 := fun x => by
      have h2 := hc.hasDeriv x
      have h3 : ExB.ev1 c = fun _ => 0 := funext h
      rw [h3] at h2
      exact h2.unique (hasDerivAt_const x 0)
    have h4 := ih _ hc.deriv h1
    unfold ExB.Cut_D at h4
    have h5 : ((n:ℝ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h4).resolve_left h5

theorem ev_uniq {c d : ℕ → ℝ} (hc : Ent c) (hd : Ent d) (h : ∀ x, ExB.ev1 c x = ExB.ev1 d x) : c = d := by
  funext n
  have h1 := ev_inj n _ (hc.sub hd) fun x => by
    have h2 := ((hc.nrm x).of_norm.hasSum.sub (hd.nrm x).of_norm.hasSum).tsum_eq
    have h3 := h x
    unfold ExB.ev1 at h3 ⊢
    rw [show (fun i => (c i - d i) * x ^ i) = fun i => c i * x ^ i - d i * x ^ i from funext fun i => by ring, h2, h3, sub_self]
  linarith

/-- The solution operator is linear. -/
theorem radSol_lin (κ Λ a b : ℝ) (s s' : ℕ → ℝ) (x y : ℝ) (i : ℕ) :
    ExB.radSol κ Λ (fun i => a * s i + b * s' i) (a * x + b * y) i = a * ExB.radSol κ Λ s x i + b * ExB.radSol κ Λ s' y i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [ExB.radSol]; rw [ih]; ring

theorem Ent.radSol {κ Λ : ℝ} (hκ : 0 < κ) (hΛ : 0 ≤ Λ) {s : ℕ → ℝ} (hs : Ent s) (x : ℝ) : Ent (ExB.radSol κ Λ s x) := by
  have h1 : Ent (ExB.radSol κ Λ s 0) := Ent.of_one fun q hq => (ExB.radSol_zero_le hκ (by linarith) hΛ (hs q)).1
  have h2 : Ent (ExB.radSol κ Λ 0 1) := Ent.of_one fun q hq => (ExB.radSol_hom_le hκ (by linarith) hΛ).1
  have h3 := h1.add (h2.smul x)
  have e : ExB.radSol κ Λ s x = fun i => ExB.radSol κ Λ s 0 i + x * ExB.radSol κ Λ 0 1 i := by
    funext i
    have := radSol_lin κ Λ 1 x s 0 0 1 i
    simpa using this
  rwa [e]

/-- The recursion that `radSol` solves. -/
theorem radSol_eq {κ : ℝ} (hκ : 0 < κ) (Λ : ℝ) (s : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    4 * ((i:ℝ) + 1) * (i + κ) * ExB.radSol κ Λ s x (i + 1) + Λ * ExB.radSol κ Λ s x i = s i :=
  congrFun (ExB.radOp_radSol hκ Λ s x) i

end

end ModeAlg

end ExA

end KerrPerfectFluid
