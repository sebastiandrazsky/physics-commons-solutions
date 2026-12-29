import KerrSource.Core.Real.EntryValues
import KerrSource.Core.Real.RowsWithoutEps
import KerrSource.Analysis.Conformal

/-! # The real solution from the formal one -/

open Polynomial Set
open Filter Topology
open scoped ENNReal NNReal ContDiff

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

/-- The core statement from a formal solution with uniform bounds. -/
theorem core_of_bounded' (fx : Fx) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (w : St) (ho : w.Over fx.b) (hw : ∀ n, w.Sol fx.t n) (R : Rd fx) (ϖ ν : ℝ) (h1 : 0 < ϖ)
    (h2 : ϖ ≤ 1) (h3 : 0 < ν) (h4 : ν ≤ 1) (u : Pth R) (r0 : ℝ≥0) (hr : r0 ≤ 1)
    (hb : ∀ N (h5 : 0 < N), Par.sz ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ u w ≤ r0 ∧ Par.Sm ⟨R, ϖ, ν, N, h1, h2, h3.le, h4, h5⟩ δ u),
    ExB.CoreExistence := by
  obtain ⟨δ, hδ, Hb⟩ := bds_of_sz fx
  refine ⟨δ, hδ, fun w ho hw R ϖ ν h1 h2 h3 h4 u r0 hr hb => ?_⟩
  obtain ⟨w', B0, o', s', b', E'⟩ := Hb w ho hw R ϖ ν h1 h2 h3 h4 u r0 hr hb
  obtain ⟨C, ν1, p1, l1, H1⟩ := raw_exists fx w' o' _ _ _ B0 b' (E'.trans (by exact_mod_cast hr))
  obtain ⟨ν2, p2, l2, H2⟩ := vals_int fx w' o' s' _ _ _ B0 b' C
  obtain ⟨ν3, p3, l3, H3⟩ := vals_bdy fx w' o' s' _ _ _ B0 b' C
  obtain ⟨e1, pe, le1, H4⟩ := eμ_onto (min ν1 (min ν2 ν3)) (lt_min p1 (lt_min p2 p3)) ((min_le_left _ _).trans_lt (l1.trans_le h4))
  refine ⟨C, 3 / 2, _, e1, by norm_num, b'.r0, pe, fun e he0 he1 => ?_⟩
  obtain ⟨μ, m0, m1, rfl⟩ := H4 e he0 he1
  obtain ⟨W, au, ok, rv⟩ := H1 μ m0 (m1.trans (min_le_left _ _))
  have I := H2 μ m0 (m1.trans ((min_le_right _ _).trans (min_le_left _ _))) W au ok rv
  obtain ⟨⟨th, q0, B⟩, cL, L0, cB⟩ := H3 μ m0 (m1.trans ((min_le_right _ _).trans (min_le_right _ _))) W au ok rv
  have e01 : eμ μ < 1 / 100 := he1.trans le1
  refine ⟨W, ok, ?_⟩
  have B5 : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → ∃ x : BA ℂ, BVal W.toScaled (eμ μ) μ p x ∧
      ∀ i : Fin 7, i.1 < 6 → Tendsto (fun K => x.rows K (5 / 8) i) atTop (𝓝 0) := fun p a b => by
    obtain ⟨x, _, bv, t⟩ := B p a b
    exact ⟨x, bv, fun i hi => (t i).congr fun K => rows_ep K x _ _ i hi⟩
  have CR : ∀ p : Pt, 0 ≤ p.1 → p.1 + p.2 ^ 2 = 1 → 2 * dy W.toScaled.P1 p = -dz W.toScaled.Q1 p ∧
      W.toScaled.Q1 p + 2 * p.1 * dy W.toScaled.Q1 p = dz W.toScaled.P1 p := fun p a b => by
    refine ExB.cPQ_cr (c := 3 / 2) (by norm_num) ok.hA.1 ok.hA'.1 ?_
    have h1 : p.1 ≤ 1 := by nlinarith [sq_nonneg p.2]
    have h2 : |p.2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have h3 : |p.1| < 3 / 2 := by rw [abs_of_nonneg a]; linarith
    have h4 : ExB.inv p = p := by simp [ExB.inv, b]
    have h5 : p ∈ ExB.box (3 / 2) := ⟨h3, h2.trans_lt (by norm_num)⟩
    exact ⟨h5, by rw [b]; norm_num, by rw [h4]; exact h5⟩
  refine { eqU := ?_, eqω := ?_, eqY := ?_, eqk := ?_, eqψ := ?_, bU := ?_, bα := ?_, bβ := ?_, bk := ?_, bχ := ?_, bp := ?_ }
  · intro p a b; obtain ⟨th, uf, Qf, L1f, x, r, v, t⟩ := I p a b; exact row_U r a v (t 4)
  · intro p a b; obtain ⟨th, uf, Qf, L1f, x, r, v, t⟩ := I p a b; exact row_ω r a v (t 1)
  · intro p a b; obtain ⟨th, uf, Qf, L1f, x, r, v, t⟩ := I p a b; exact row_Y r a v (t 2)
  · intro p a b; obtain ⟨th, uf, Qf, L1f, x, r, v, t⟩ := I p a b; exact row_k r a v (t 3)
  · intro p a b; obtain ⟨th, uf, Qf, L1f, x, r, v, t⟩ := I p a b; exact row_ψ r a v (t 0)
  · intro p a b; obtain ⟨x, v, t⟩ := B5 p a b; exact row_F he0 e01 a b v (CR p a b) fun i hi => t i (hi.trans (by norm_num))
  · intro p a b; obtain ⟨x, v, t⟩ := B5 p a b; exact row_a he0 e01 a b v (CR p a b) fun i hi => t i (hi.trans (by norm_num))
  · intro p a b; obtain ⟨x, v, t⟩ := B5 p a b; exact row_Q he0 v
  · intro p a b; obtain ⟨x, v, t⟩ := B5 p a b; exact row_E he0 e01 a b v (t 0 (by norm_num)) (t 5 (by norm_num))
  · intro p a b; obtain ⟨x, v, t⟩ := B5 p a b
    show Scaled.c0 _ * _ = 0; rw [v.ch.1, mul_zero]
  · intro p a b; obtain ⟨x, ht, v, t⟩ := B p a.le b
    refine row_p he0 e01 a b m0 rfl v ⟨?_, cL, L0, cB⟩ (t 6)
    rw [ht, Complex.ofReal_re]; exact q0

end

end ExA

end KerrPerfectFluid
