import Ring.Geo
/-! Ricci tensor and Maxwell equation of a block-diagonal metric (3 + 2) that depends on the last two coordinates. -/
set_option linter.unusedSimpArgs false
namespace Ring5
namespace Sm
variable {Ω : Set (ℝ × ℝ)}
/-- Killing directions. -/
def io (m : Fin 3) : Fin 5 := Fin.castAdd 2 m
/-- Directions `u`, `v`. -/
def ka (i : Fin 2) : Fin 5 := Fin.natAdd 3 i
theorem sum5 {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) : ∑ a, f a = ∑ m, f (io m) + ∑ i, f (ka i) := Fin.sum_univ_add (a := 3) (b := 2) f
theorem forall5 {p : Fin 5 → Prop} (h1 : ∀ m, p (io m)) (h2 : ∀ i, p (ka i)) (a : Fin 5) : p a := by
  fin_cases a
  · exact h1 0
  · exact h1 1
  · exact h1 2
  · exact h2 0
  · exact h2 1
/-- Block matrix. -/
def blk (g : Matrix (Fin 3) (Fin 3) (Sm Ω)) (h : Fin 2 → Sm Ω) : M5 Ω := fun a b =>
  ![![g 0 0, g 0 1, g 0 2, 0, 0], ![g 1 0, g 1 1, g 1 2, 0, 0], ![g 2 0, g 2 1, g 2 2, 0, 0], ![0, 0, 0, h 0, 0], ![0, 0, 0, 0, h 1]] a b
/-- The one-form with components `a` along the Killing directions. -/
def vec (a : Fin 3 → Sm Ω) : Fin 5 → Sm Ω := ![a 0, a 1, a 2, 0, 0]
section tables
variable (g : Matrix (Fin 3) (Fin 3) (Sm Ω)) (h : Fin 2 → Sm Ω) (a : Fin 3 → Sm Ω)
@[simp] theorem blk_ii (m n) : blk g h (io m) (io n) = g m n := by fin_cases m <;> fin_cases n <;> rfl
@[simp] theorem blk_ik (m i) : blk g h (io m) (ka i) = 0 := by fin_cases m <;> fin_cases i <;> rfl
@[simp] theorem blk_ki (m i) : blk g h (ka i) (io m) = 0 := by fin_cases m <;> fin_cases i <;> rfl
@[simp] theorem blk_kk (i j) : blk g h (ka i) (ka j) = if i = j then h i else 0 := by fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem vec_i (m) : vec a (io m) = a m := by fin_cases m <;> rfl
@[simp] theorem vec_k (i) : vec a (ka i) = 0 := by fin_cases i <;> rfl
@[simp] theorem dd_i (hΩ : IsOpen Ω) (m) (f : Sm Ω) : dd hΩ (io m) f = 0 := by fin_cases m <;> rfl
end tables
variable (hΩ : IsOpen Ω)
/-- `∂_u` and `∂_v`. -/
noncomputable def dk (i : Fin 2) : Derivation ℝ (Sm Ω) (Sm Ω) := dd hΩ (ka i)
@[simp] theorem dd_k (i) (f : Sm Ω) : dd hΩ (ka i) f = dk hΩ i f := rfl
theorem two_half : (2 : Sm Ω) * half = 1 := by ext p; show (2 : Sm Ω) p * (1 / 2 : ℝ) = 1; rw [ofNat_ap]; norm_num
section chris
variable (g K : Matrix (Fin 3) (Fin 3) (Sm Ω)) (h H : Fin 2 → Sm Ω)
/-- `(1/2) K ∂_i g`. -/
noncomputable def PP (i : Fin 2) (m n : Fin 3) : Sm Ω := ∑ l, half * K m l * dk hΩ i (g l n)
/-- Christoffel symbols of the two-dimensional block. -/
noncomputable def G2 (i j l : Fin 2) : Sm Ω :=
  half * H i * (dk hΩ j (if i = l then h i else 0) + dk hΩ l (if i = j then h i else 0) - dk hΩ i (if j = l then h j else 0))
local notation "Γ" => chris hΩ (blk g h) (blk K H)
theorem c1 (m n l) : Γ (io m) (io n) (io l) = 0 := by simp [chris, sum5]
theorem c2 (m n i) : Γ (io m) (io n) (ka i) = PP hΩ g K i m n := by simp [chris, sum5, PP]
theorem c3 (m n i) : Γ (io m) (ka i) (io n) = PP hΩ g K i m n := by simp [chris, sum5, PP]
theorem c4 (m i j) : Γ (io m) (ka i) (ka j) = 0 := by simp [chris, sum5]
theorem c5 (i m n) : Γ (ka i) (io m) (io n) = -(half * H i * dk hΩ i (g m n)) := by
  simp [chris, sum5]; ring
theorem c6 (i m j) : Γ (ka i) (io m) (ka j) = 0 := by simp [chris, sum5]
theorem c7 (i j m) : Γ (ka i) (ka j) (io m) = 0 := by simp [chris, sum5]
theorem c8 (i j l) : Γ (ka i) (ka j) (ka l) = G2 hΩ h H i j l := by simp [chris, sum5, G2]
/-- `∂_i ln √|g|`. -/
noncomputable def SS (i : Fin 2) : Sm Ω := ∑ m, PP hΩ g K i m m + ∑ j, G2 hΩ h H j j i
theorem ric_ik (m i) : ricci hΩ (blk g h) (blk K H) (io m) (ka i) = 0 := by
  simp [ricci, sum5, c1, c2, c3, c4, c5, c6, c7, c8]
theorem ric_ki (m i) : ricci hΩ (blk g h) (blk K H) (ka i) (io m) = 0 := by
  simp [ricci, sum5, c1, c2, c3, c4, c5, c6, c7, c8]
theorem G2_symm (i j l) : G2 hΩ h H i j l = G2 hΩ h H i l j := by
  have : (if j = l then h j else 0) = if l = j then h l else 0 := by
    by_cases e : j = l
    · subst e; simp
    · simp [e, Ne.symm e]
  rw [G2, G2, this, add_comm (dk hΩ j _)]
theorem ric_kk (i j) : ricci hΩ (blk g h) (blk K H) (ka i) (ka j) =
    ∑ l, dk hΩ l (G2 hΩ h H l i j) - dk hΩ j (SS hΩ g K h H i) + ∑ l, SS hΩ g K h H l * G2 hΩ h H l i j
     - ∑ l, ∑ n, G2 hΩ h H l j n * G2 hΩ h H n i l - ∑ m, ∑ n, PP hΩ g K j m n * PP hΩ g K i n m := by
  have hs : SS hΩ g K h H i = ∑ m, PP hΩ g K i m m + ∑ l, G2 hΩ h H l i l := by
    rw [SS]; congr 1; exact Finset.sum_congr rfl fun l _ => G2_symm hΩ h H l l i
  rw [hs]
  simp only [ricci, sum5, c1, c2, c3, c4, c5, c6, c7, c8, SS, dd_i, dd_k]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, map_add, map_zero]
  ring
theorem ric_ii (m n) : ricci hΩ (blk g h) (blk K H) (io m) (io n) =
    ∑ i, (dk hΩ i (-(half * H i * dk hΩ i (g m n))) + SS hΩ g K h H i * (-(half * H i * dk hΩ i (g m n)))
      + half * H i * (∑ l, (dk hΩ i (g m l) * PP hΩ g K i l n + dk hΩ i (g n l) * PP hΩ g K i l m))) := by
  simp only [ricci, sum5, c1, c2, c3, c4, c5, c6, c7, c8, SS, dd_i, dd_k]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, map_zero]
  ring
end chris
section field
variable (K : Matrix (Fin 3) (Fin 3) (Sm Ω)) (H : Fin 2 → Sm Ω) (a : Fin 3 → Sm Ω)
theorem f1 (m n) : fs hΩ (vec a) (io m) (io n) = 0 := by simp [fs]
theorem f2 (m i) : fs hΩ (vec a) (io m) (ka i) = -dk hΩ i (a m) := by simp [fs]
theorem f3 (m i) : fs hΩ (vec a) (ka i) (io m) = dk hΩ i (a m) := by simp [fs]
theorem f4 (i j) : fs hΩ (vec a) (ka i) (ka j) = 0 := by simp [fs]
theorem f5 (m n) : fsUp hΩ (blk K H) (vec a) (io m) (io n) = 0 := by simp [fsUp, sum5, f1, f2, f3, f4]
theorem f6 (m i) : fsUp hΩ (blk K H) (vec a) (io m) (ka i) = -(H i * ∑ n, K m n * dk hΩ i (a n)) := by
  simp only [fsUp, sum5, f1, f2, f3, f4, blk_ii, blk_ik, blk_ki, blk_kk, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring
theorem f7 (m i) : fsUp hΩ (blk K H) (vec a) (ka i) (io m) = H i * ∑ n, K m n * dk hΩ i (a n) := by
  simp only [fsUp, sum5, f1, f2, f3, f4, blk_ii, blk_ik, blk_ki, blk_kk, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring
theorem f8 (i j) : fsUp hΩ (blk K H) (vec a) (ka i) (ka j) = 0 := by simp [fsUp, sum5, f1, f2, f3, f4]
/-- `∂_i a · K · ∂_j a`. -/
noncomputable def Ph (i j : Fin 2) : Sm Ω := ∑ m, ∑ n, dk hΩ i (a m) * K m n * dk hΩ j (a n)
theorem fsSq_eq : fsSq hΩ (blk K H) (vec a) = 2 * ∑ i, H i * Ph hΩ K a i i := by
  simp only [fsSq, sum5, f1, f2, f3, f4, f5, f6, f7, f8, Ph, Fin.sum_univ_three, Fin.sum_univ_two]; ring
/-- `F_{ac} F_b^c`. -/
noncomputable def FF (b c : Fin 5) : Sm Ω := ∑ p, ∑ q, blk K H p q * fs hΩ (vec a) b p * fs hΩ (vec a) c q
theorem FF_ii (m n) : FF hΩ K H a (io m) (io n) = ∑ i, H i * dk hΩ i (a m) * dk hΩ i (a n) := by
  simp [FF, sum5, f1, f2, f3, f4]; ring
theorem FF_ik (m i) : FF hΩ K H a (io m) (ka i) = 0 := by simp [FF, sum5, f1, f2, f3, f4]
theorem FF_ki (m i) : FF hΩ K H a (ka i) (io m) = 0 := by simp [FF, sum5, f1, f2, f3, f4]
theorem FF_kk (i j) : FF hΩ K H a (ka i) (ka j) = Ph hΩ K a i j := by
  simp only [FF, sum5, f1, f2, f3, f4, Ph, blk_ii, blk_ik, blk_ki]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]; ring
theorem eps_i (n : Fin 3) (F : Fin 5 → Fin 5 → Sm Ω) (f : Fin 2 → Fin 3 → Sm Ω) (h1 : ∀ m n, F (io m) (io n) = 0)
    (h2 : ∀ m i, F (io m) (ka i) = -f i m) (h3 : ∀ m i, F (ka i) (io m) = f i m) (h4 : ∀ i j, F (ka i) (ka j) = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, ((eps (io n) a b c d : ℤ) : Sm Ω) * F a b * F c d =
      8 * (f 1 (n + 1) * f 0 (n + 2) - f 0 (n + 1) * f 1 (n + 2)) := by
  fin_cases n <;>
  · simp only [sum5, h1, h2, h3, h4, Fin.sum_univ_three, Fin.sum_univ_two, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    simp [eps, io, ka, show Int.sign 2 = 1 from rfl, show Int.sign 3 = 1 from rfl, show Int.sign 4 = 1 from rfl]
    ring
theorem eps0 : ∀ (n b d : Fin 2) (a c : Fin 3), eps (ka n) (io a) (ka b) (io c) (ka d) = 0 ∧ eps (ka n) (io a) (ka b) (ka d) (io c) = 0 ∧
    eps (ka n) (ka b) (io a) (io c) (ka d) = 0 ∧ eps (ka n) (ka b) (io a) (ka d) (io c) = 0 := by decide
theorem eps_k (n : Fin 2) (F : Fin 5 → Fin 5 → Sm Ω) (h1 : ∀ m n, F (io m) (io n) = 0) (h4 : ∀ i j, F (ka i) (ka j) = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, ((eps (ka n) a b c d : ℤ) : Sm Ω) * F a b * F c d = 0 := by
  simp only [sum5, h1, h4, (eps0 _ _ _ _ _).1, (eps0 _ _ _ _ _).2.1, (eps0 _ _ _ _ _).2.2.1, (eps0 _ _ _ _ _).2.2.2, Int.cast_zero,
    mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
end field
end Sm
end Ring5
