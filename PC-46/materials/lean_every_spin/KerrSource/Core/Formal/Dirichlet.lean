import KerrSource.Core.Formal.FieldModes

/-! # Downward induction over the modes, the Dirichlet problem, fields with given values on `S` -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace ModeAlg

noncomputable section

/-- Downward induction over the modes. -/
theorem down {α : Type} (M : ℕ) (d : α) (R : ℕ → (ℕ → α) → Prop)
    (hloc : ∀ m f f', (∀ k, m ≤ k → f k = f' k) → R m f → R m f')
    (hstep : ∀ m, m ≤ M → ∀ f : ℕ → α, (∀ k, m < k → k ≤ M → R k f) → (∀ k, M < k → f k = d) → ∃ x, R m (Function.update f m x)) :
    ∃ f : ℕ → α, (∀ k, M < k → f k = d) ∧ ∀ m, m ≤ M → R m f := by
  have key : ∀ j, j ≤ M + 1 → ∃ f : ℕ → α, (∀ k, M < k → f k = d) ∧ ∀ m, m ≤ M → M + 1 - j ≤ m → R m f := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨fun _ => d, fun _ _ => rfl, fun m h1 h2 => absurd h2 (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨f, h1, h2⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := hstep (M - j) (by omega) f (fun k h3 h4 => h2 k h4 (by omega)) h1
      refine ⟨Function.update f (M - j) x, fun k hk => ?_, fun m h3 h4 => ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact h1 k hk
      · rcases Nat.lt_or_ge (M - j) m with h5 | h5
        · refine hloc m f _ (fun k hk => ?_) (h2 m h3 (by omega))
          rw [Function.update_of_ne (by omega)]
        · obtain rfl : m = M - j := by omega
          exact hx
  obtain ⟨f, h1, h2⟩ := key (M + 1) le_rfl
  exact ⟨f, h1, fun m hm => h2 m hm (by omega)⟩

/-- Even and symmetric on `S`. -/
def Ev (x : ℤ → ℝ) : Prop := (∀ d, x d = x (-d)) ∧ ∀ d, Odd d → x d = 0

theorem ev_eq {x y : ℤ → ℝ} (hx : Ev x) (hy : Ev y) (h : ∀ m : ℕ, x (2 * m) = y (2 * m)) (d : ℤ) : x d = y d := by
  rcases Int.even_or_odd d with hd | hd
  · obtain ⟨r, rfl⟩ := hd
    obtain ⟨n, rfl | rfl⟩ := r.eq_nat_or_neg
    · rw [← two_mul]; exact h n
    · rw [show -(n:ℤ) + -n = -(2 * n) by ring, ← hx.1, ← hy.1]; exact h n
  · rw [hx.2 d hd, hy.2 d hd]

theorem ev_sym {F : Fld} (h : Sym F) : Ev fun d => rL d F := by
  refine ⟨fun d => ?_, fun d hd => (rL_odd h hd).1⟩
  rcases Int.even_or_odd d with hd | hd
  · obtain ⟨r, rfl⟩ := hd
    obtain ⟨n, rfl | rfl⟩ := r.eq_nat_or_neg
    · show rL _ F = rL _ F
      rw [← two_mul, rL_md h, rL_md']
    · show rL _ F = rL _ F
      rw [show -(-(n:ℤ) + -n) = 2 * n by ring, show -(n:ℤ) + -n = -(2 * n) by ring, rL_md h, rL_md']
  · show rL _ F = rL _ F
    rw [(rL_odd h hd).1, (rL_odd h hd.neg).1]

/-- The Dirichlet problem with a bound for the modes. -/
theorem dirichletM (n : ℕ) (h2 : 2 ≤ n) (S : Fld) (x : ℤ → ℝ) (hS : Sym S) (hx : Ev x) (M : ℕ)
    (hSM : ∀ m, M < m → ∀ i, md S.1 m i = 0) (hxM : ∀ m : ℕ, M < m → x (2 * m) = 0) :
    ∃ F : Fld, Sym F ∧ La n F = S ∧ (∀ d, rL d F = x d) ∧ ∀ m, M < m → ∀ i, md F.1 m i = 0 := by
  obtain ⟨g, g0, hg⟩ := down (α := ℕ → ℝ) M (fun _ => 0) (fun m g => Ent (g m) ∧
      (∀ i : ℕ, 4 * ((i:ℝ) + 1) * (i + 2 * m + n / 2) * g m (i + 1)
        - 4 * ((n:ℝ) - 2) * ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * g (m + 1 + j) (i - j) = md S.1 m i) ∧
      ∑' i, g m i = x (2 * m))
    (by
      intro m f f' h ⟨h3, h4, h5⟩
      have e := h m le_rfl
      refine ⟨e ▸ h3, fun i => ?_, e ▸ h5⟩
      rw [← e, ← h4 i]
      congr 2
      exact Finset.sum_congr rfl fun j _ => by rw [h (m + 1 + j) (by omega)])
    (by
      intro m hm f hf f0
      have hE : ∀ k, m < k → Ent (f k) := fun k hk => by
        rcases Nat.lt_or_ge M k with h | h
        · rw [f0 k h]; exact Ent.zero
        · exact (hf k hk h).1
      set s : ℕ → ℝ := fun i => md S.1 m i + 4 * ((n:ℝ) - 2) * ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * f (m + 1 + j) (i - j) with hs
      have sE : Ent s := (ent_md S.2 m).add (Ent.smul _ (Ent.tri (h := fun j i => ((m:ℝ) + 1 + j) * f (m + 1 + j) i) M
        (fun j hj i => by rw [f0 _ (by omega), mul_zero]) fun j => (hE _ (by omega)).smul _))
      have hκ : (0:ℝ) < 2 * m + n / 2 := by
        have : (2:ℝ) ≤ n := by exact_mod_cast h2
        positivity
      set p := ExB.radSol (2 * m + n / 2) 0 s 0 with hp
      have pE : Ent p := Ent.radSol hκ le_rfl sE 0
      have dE : Ent (fun i : ℕ => if i = 0 then x (2 * m) - ∑' i, p i else 0) := Ent.fin 1 fun i hi => by simp; omega
      refine ⟨fun i => p i + if i = 0 then x (2 * m) - ∑' i, p i else 0, ?_⟩
      have hu : ∀ j, Function.update f m (fun i => p i + if i = 0 then x (2 * m) - ∑' i, p i else 0) (m + 1 + j) = f (m + 1 + j) :=
        fun j => Function.update_of_ne (by omega) _ _
      simp only [hu, Function.update_self]
      refine ⟨pE.add dE, fun i => ?_, ?_⟩
      · have h3 := radSol_eq hκ 0 s 0 i
        rw [← hp] at h3
        simp only [hs] at h3
        simp only [Nat.succ_ne_zero, ite_false, add_zero]
        linear_combination h3
      · rw [pE.sm.tsum_add dE.sm, tsum_ite_eq]; ring)
  have gE : ∀ m, Ent (g m) := fun m => by
    rcases Nat.lt_or_ge M m with h | h
    · rw [g0 m h]; exact Ent.zero
    · exact (hg m h).1
  have hF : FinE (mkS g) := mkS_fin (M := M) (fun m hm i => by rw [g0 m hm]) gE
  have sF := mkS_sym hF
  refine ⟨⟨mkS g, hF⟩, sF, sym_ext (La_sym n sF) hS fun m i => ?_, ev_eq (ev_sym sF) hx fun m => ?_, fun m hm i => ?_⟩
  · rw [La_md n sF]
    simp only [md_mkS]
    rcases Nat.lt_or_ge M m with h | h
    · rw [g0 m h, hSM m h, Finset.sum_eq_zero fun j _ => by rw [g0 _ (by omega)]; ring]; ring
    · exact (hg m h).2.1 i
  · show rL _ _ = _
    rw [rL_md sF]
    simp only [md_mkS]
    rcases Nat.lt_or_ge M m with h | h
    · rw [g0 m h, hxM m h, tsum_zero]
    · exact (hg m h).2.2
  · show md (mkS g) m i = 0
    rw [md_mkS, g0 m hm]

/-- A symmetric field with given values on `S`. -/
theorem exists_vals (x : ℤ → ℝ) (hx : Ev x) (M : ℕ) (hxM : ∀ m : ℕ, M < m → x (2 * m) = 0) :
    ∃ F : Fld, Sym F ∧ ∀ d, rL d F = x d := by
  obtain ⟨F, h1, _, h3, _⟩ := dirichletM 2 le_rfl 0 x (symA.zero_mem) hx M (fun m _ i => cf_zero _ _) hxM
  exact ⟨F, h1, h3⟩

/-- Bounds for the modes of a field. -/
theorem bd_md (F : Fld) : ∃ M : ℕ, ∀ m, M < m → ∀ i, md F.1 m i = 0 := by
  obtain ⟨M, h⟩ := fin_md F.2
  exact ⟨M, fun m hm i => h _ _ (by omega)⟩

end

end ModeAlg

end ExA

end KerrPerfectFluid
