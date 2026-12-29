import Ring.Ein
/-! The field equations for a solution of the first-order system, for functions on `ℝ⁵`. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Ring5
namespace Sm
open Matrix
variable {Ω : Set (ℝ × ℝ)} {hΩ : IsOpen Ω}
theorem fin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
namespace Sol
variable (S : Sol hΩ) {k : ℝ}
theorem ric_vu (hk : k ≠ 0) : ricci hΩ (blk S.gm (S.hh k)) (blk S.Km (S.HH k)) (ka 1) (ka 0) = 3 * half * Ph hΩ S.Km S.Av 1 0 := by
  rw [Ph_symm hΩ S.Ksym S.Av 1 0, ← S.ric_uv hk, ric_kk, ric_kk, PPPP hΩ S.gK S.gsym S.Ksym, PPPP hΩ S.gK S.gsym S.Ksym, TT_symm hΩ S.gK S.gsym S.Ksym 1 0]
  simp only [Fin.sum_univ_two, S.g000 hk, S.g001 hk, S.g010 hk, S.g011 hk, S.g100 hk, S.g101 hk, S.g110 hk, S.g111 hk, S.SS0 hk, S.SS1 hk]
  have d2 : ∀ i, dk hΩ i (2 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 2
  have d4 : ∀ i, dk hΩ i (4 : Sm Ω) = 0 := fun i => (dk hΩ i).map_natCast 4
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, dk_half, d2, d4, S.dsi0, S.dsi1, S.La01]
  ring
/-- metric in `Sm` -/
noncomputable def g5 (k : ℝ) : M5 Ω := blk S.gm (S.hh k)
noncomputable def K5 (k : ℝ) : M5 Ω := blk S.Km (S.HH k)
noncomputable def A5 : Fin 5 → Sm Ω := vec S.Av
theorem einstein (hk : k ≠ 0) (a b) : ricci hΩ (S.g5 k) (S.K5 k) a b =
    algebraMap ℝ _ (3 / 2) * (∑ c, ∑ d, S.K5 k c d * fs hΩ S.A5 a c * fs hΩ S.A5 b d - algebraMap ℝ _ (1 / 6) * S.g5 k a b * fsSq hΩ (S.K5 k) S.A5) := by
  show ricci hΩ (blk S.gm (S.hh k)) (blk S.Km (S.HH k)) a b = rhs hΩ S.gm S.Km (S.hh k) (S.HH k) S.Av a b
  revert a b
  refine forall5 (fun m => forall5 (fun n => ?_) (fun j => ?_)) (fun i => forall5 (fun n => ?_) (fun j => ?_))
  · refine ein_ii hΩ S.gK S.gsym S.Ksym (V := S.ch k * S.si ^ 2) (V' := S.chi k * S.s ^ 2) (W := S.Wv) ?_ ?_ ?_ S.Av S.hM m n
    · linear_combination S.s ^ 2 * S.si ^ 2 * S.hch hk + S.hs2
    · intro i
      rcases fin2 i with h | h <;> subst h
      · show S.ch k * S.si ^ 2 * -(S.gu * S.chi k) = -(S.gu * S.si ^ 2); linear_combination -(S.gu * S.si ^ 2) * S.hch hk
      · show S.ch k * S.si ^ 2 * (S.gv * S.chi k) = S.gv * S.si ^ 2; linear_combination (S.gv * S.si ^ 2) * S.hch hk
    · intro i
      rw [show S.ch k * S.si ^ 2 = S.ch k * (S.si * S.si) by ring]
      rcases fin2 i with h | h <;> subst h
      · rw [S.SS0 hk, ch]; simp only [Derivation.leibniz, smul_eq_mul, dk_alg, S.dsi0, S.hLa]; ring
      · rw [S.SS1 hk, ch]; simp only [Derivation.leibniz, smul_eq_mul, dk_alg, S.dsi1, S.hLa]; ring
  · rw [ric_ik, rhs, FF_ik, blk_ik]; ring
  · rw [ric_ki, rhs, FF_ki, blk_ki]; ring
  · rcases fin2 i with h | h <;> subst h <;> rcases fin2 j with h | h <;> subst h
    · exact S.ein_uu hk
    · rw [S.ric_uv hk, S.rhs_uv hk _ _ (by decide)]
    · rw [S.ric_vu hk, S.rhs_uv hk _ _ (by decide)]
    · exact S.ein_vv hk
theorem maxwell (hk : k ≠ 0) (n) : ∑ a, dd hΩ a (S.ch k * S.si ^ 2 * fsUp hΩ (S.K5 k) S.A5 n a) =
    algebraMap ℝ _ (1 / 4) * ∑ a, ∑ b, ∑ c, ∑ d, ((eps n a b c d : ℤ) : Sm Ω) * fs hΩ S.A5 a b * fs hΩ S.A5 c d := by
  revert n
  refine forall5 (fun n => ?_) (fun i => ?_)
  · rw [sum5]
    simp only [dd_i, dd_k, Finset.sum_const_zero, zero_add]
    rw [eps_i n (fs hΩ S.A5) (fun i m => dk hΩ i (S.Av m)) (f1 hΩ S.Av) (f2 hΩ S.Av) (f3 hΩ S.Av) (f4 hΩ S.Av)]
    have hW : ∀ i, S.ch k * S.si ^ 2 * fsUp hΩ (S.K5 k) S.A5 (io n) (ka i) = -(S.Wv i * Jc hΩ S.Av S.Km i n) := by
      intro i
      rw [K5, A5, f6]
      rcases fin2 i with h | h <;> subst h
      · show S.ch k * S.si ^ 2 * -(-(S.gu * S.chi k) * Jc hΩ S.Av S.Km 0 n) = -(-(S.gu * S.si ^ 2) * Jc hΩ S.Av S.Km 0 n)
        linear_combination (S.gu * S.si ^ 2 * Jc hΩ S.Av S.Km 0 n) * S.hch hk
      · show S.ch k * S.si ^ 2 * -((S.gv * S.chi k) * Jc hΩ S.Av S.Km 1 n) = -((S.gv * S.si ^ 2) * Jc hΩ S.Av S.Km 1 n)
        linear_combination -(S.gv * S.si ^ 2 * Jc hΩ S.Av S.Km 1 n) * S.hch hk
    simp only [Fin.sum_univ_two, hW, map_neg]
    have h := max_i hΩ S.mb n
    have q : algebraMap ℝ (Sm Ω) (1 / 4) * 4 = 1 := by
      ext p; show (1 / 4 : ℝ) * (4 : Sm Ω) p = 1; rw [ofNat_ap]; norm_num
    linear_combination -h - 2 * (dk hΩ 1 (S.Av (n + 1)) * dk hΩ 0 (S.Av (n + 2)) - dk hΩ 0 (S.Av (n + 1)) * dk hΩ 1 (S.Av (n + 2))) * q
  · rw [sum5, eps_k i (fs hΩ S.A5) (f1 hΩ S.Av) (f4 hΩ S.Av), mul_zero]
    simp only [dd_i, dd_k, Finset.sum_const_zero, zero_add]
    simp only [K5, A5, f8, mul_zero, map_zero, Finset.sum_const_zero]
theorem hgK (hk : k ≠ 0) : ∀ i j, ∑ l, S.g5 k i l * S.K5 k l j = if i = j then 1 else 0 := by
  have h := fun m n => congrFun (congrFun S.gK m) n
  simp only [Matrix.mul_apply] at h
  refine forall5 (fun m => forall5 (fun n => ?_) (fun j => ?_)) (fun i => forall5 (fun n => ?_) (fun j => ?_)) <;> rw [sum5] <;>
    simp only [g5, K5, blk_ii, blk_ik, blk_ki, blk_kk, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  · rw [h, Matrix.one_apply]; revert m n; intro m n; fin_cases m <;> fin_cases n <;> rfl
  · rw [if_neg]; revert m j; decide
  · rw [if_neg]; revert n i; decide
  · have e1 : S.hh k 0 * S.HH k 0 = 1 := by
      show -(S.ch k * S.gui) * -(S.gu * S.chi k) = 1; linear_combination S.gu * S.gui * S.hch hk + S.hgu
    have e2 : S.hh k 1 * S.HH k 1 = 1 := by
      show S.ch k * S.gvi * (S.gv * S.chi k) = 1; linear_combination S.gv * S.gvi * S.hch hk + S.hgv
    rcases fin2 i with h | h <;> subst h <;> rcases fin2 j with h | h <;> subst h <;> simp [e1, e2, ka]
theorem det5 (p : Ω) : (Matrix.of fun a b => S.g5 k a b p).det = -(S.ch k p * S.si p ^ 2) ^ 2 := by
  have hd : (S.gm.det) * S.Km.det = 1 := by rw [← Matrix.det_mul, S.gK, Matrix.det_one]
  rw [S.detK] at hd
  have hd' : S.gm.det = S.si ^ 4 * (S.gu * S.gv) := by linear_combination (S.si ^ 4 * (S.gu * S.gv)) * hd - S.gm.det * S.uK
  have e : (Matrix.of fun a b => S.g5 k a b p).det = S.gm.det p * (S.hh k 0 p * S.hh k 1 p) := by
    have : (Matrix.of fun a b => S.g5 k a b p) = !![S.gm 0 0 p, S.gm 0 1 p, S.gm 0 2 p, 0, 0; S.gm 1 0 p, S.gm 1 1 p, S.gm 1 2 p, 0, 0;
        S.gm 2 0 p, S.gm 2 1 p, S.gm 2 2 p, 0, 0; 0, 0, 0, S.hh k 0 p, 0; 0, 0, 0, 0, S.hh k 1 p] := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    rw [this, Matrix.det_fin_three]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [e, hd']
  have e1 := congrArg (fun f : Sm Ω => f p) S.hgu
  have e2 := congrArg (fun f : Sm Ω => f p) S.hgv
  show S.si p ^ 4 * (S.gu p * S.gv p) * (-(S.ch k p * S.gui p) * (S.ch k p * S.gvi p)) = _
  simp only [mul_ap, one_ap] at e1 e2
  linear_combination -(S.si p ^ 4 * S.ch k p ^ 2) * (S.gv p * S.gvi p * e1 + e2)
/-- **Transfer to functions on `ℝ⁵`.** -/
theorem field_eqs (hk : k ≠ 0) (hpos : ∀ p, 0 < S.ch k p) {g : Mf} {A : Fin 5 → (Fin 5 → ℝ) → ℝ} (hg : ∀ i j, Rep (g i j) (S.g5 k i j)) (hA : ∀ i, Rep (A i) (S.A5 i))
    (x : Fin 5 → ℝ) (hx : (x 3, x 4) ∈ Ω) : Einstein g A x ∧ Maxwell g A x := by
  have hK := S.hgK hk
  constructor
  · intro a b
    have r : Rep (fun x => 3 / 2 * (∑ c, ∑ d, ginv g c d x * Ring5.fs A a c x * Ring5.fs A b d x - 1 / 6 * g a b x * Ring5.fsSq g A x)) _ :=
      (Rep.const (3 / 2)).mul ((Rep.sum _ fun c => Rep.sum _ fun d => ((rep_ginv hg hK c d).mul (rep_fs hΩ hA a c)).mul (rep_fs hΩ hA b d)).sub
        (((Rep.const (1 / 6)).mul (hg a b)).mul (rep_fsSq hΩ hg hK hA)))
    rw [rep_ricci hΩ hg hK a b x hx, S.einstein hk a b]
    exact (r x hx).symm
  · have hv : Rep (vol g) (S.ch k * S.si ^ 2) := by
      intro y hy
      have : (Matrix.of fun a b => g a b y) = Matrix.of fun a b => S.g5 k a b ⟨(y 3, y 4), hy⟩ := by
        ext a b; exact hg a b y hy
      rw [vol, this, S.det5, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq]
      · rfl
      · exact mul_nonneg (hpos _).le (sq_nonneg _)
    intro n
    have l : Rep (fun x => ∑ a, pd a (fun y => vol g y * Ring5.fsUp g A n a y) x) _ :=
      Rep.sum _ fun a => (hv.mul (rep_fsUp hΩ hg hK hA n a)).pd hΩ a
    have r : Rep (fun x => 1 / 4 * ∑ a, ∑ b, ∑ c, ∑ d, (eps n a b c d : ℝ) * Ring5.fs A a b x * Ring5.fs A c d x) _ :=
      (Rep.const (1 / 4)).mul (Rep.sum _ fun a => Rep.sum _ fun b => Rep.sum _ fun c => Rep.sum _ fun d =>
        ((Rep.int (eps n a b c d)).mul (rep_fs hΩ hA a b)).mul (rep_fs hΩ hA c d))
    refine (l x hx).trans ?_
    rw [S.maxwell hk n]
    exact (r x hx).symm
end Sol
end Sm
end Ring5
