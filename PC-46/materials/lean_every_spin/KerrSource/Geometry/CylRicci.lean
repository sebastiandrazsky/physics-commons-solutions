import KerrSource.Geometry.Cyl

/-! `ricci` of the reduced metric in closed form. -/

open scoped BigOperators Matrix

namespace KerrPerfectFluid

namespace Cyl

variable {f : Fields} {s : Second} {x : Space}

set_option maxHeartbeats 4000000 in
theorem frame_curv (F0 : 0 < f.F x) (Y0 : 0 < f.Y x) (m0 : 0 < f.m x) :
    (Matrix.of fun d b => ∑ a, ((![0, 0, DA2 f x s, DA3 f x s] : Fin 4 → Fin 4 → Components) a b
      - (![0, 0, DA2 f x s, DA3 f x s] : Fin 4 → Fin 4 → Components) b a
      + Ah f x a * Ah f x b - Ah f x b * Ah f x a - ∑ e, cc f x e a b • Ah f x e) a d) = RR f x s := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp only [Ah, DA2, DA3, cc, RR] <;> mat_simp <;>
    (try simp only [Pi.zero_apply, Matrix.zero_apply]) <;> field_simp <;> ring1

theorem Ei_mul (y : Space) : Ei f y * E f y = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp only [E, Ei] <;> mat_simp <;> simp <;> ring1

theorem ricci_metric (h : ∀ᶠ y in nhds x, Ok f y) (h2 : Ok2 f s x) (i j : Fin 4) :
    ricci (metric f) x i j = ((E f x)ᵀ * RR f x s * E f x) i j := by
  have h0 := h.self_of_nhds
  have hG : ∀ y, G f y = Matrix.diagonal ![-f.F y, f.Y y ^ 2 / f.F y, f.m y, f.m y] := by
    intro y; ext p q
    fin_cases p <;> fin_cases q <;> simp [G]
  have hd : ∀ i, (fun y => dM i (E f) y) =ᶠ[nhds x] fun y => (![0, 0, E2 f y, E3 f y] : Fin 4 → Components) i :=
    fun i => h.mono fun y hy => (E_grad hy).dM i
  have hz : ∀ y, MGr (fun _ : Space => (0 : Components)) 0 0 y := fun y a b => Gr.const 0
  have hEE : ∀ i, DM (fun y => dM i (E f) y) x := by
    intro i a b
    have : (fun y => dM i (E f) y a b) =ᶠ[nhds x]
        fun y => (![0, 0, E2 f y, E3 f y] : Fin 4 → Components) i a b :=
      (hd i).mono fun y hy => by simp only [hy]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ this
    fin_cases i
    · exact (hz x).DM a b
    · exact (hz x).DM a b
    · exact (E2_grad h0 h2).DM a b
    · exact (E3_grad h0 h2).DM a b
  have hEg : ∀ i, MGr (fun y => (![0, 0, E2 f y, E3 f y] : Fin 4 → Components) i)
      ((![0, 0, EE f x s.om22 (f.om2 x) (f.om2 x) s.Kp22 (f.Kp2 x) (f.Kp2 x) s.Kt22,
        EE f x s.om23 (f.om2 x) (f.om3 x) s.Kp23 (f.Kp2 x) (f.Kp3 x) s.Kt23] : Fin 4 → Components) i)
      ((![0, 0, EE f x s.om23 (f.om2 x) (f.om3 x) s.Kp23 (f.Kp2 x) (f.Kp3 x) s.Kt23,
        EE f x s.om33 (f.om3 x) (f.om3 x) s.Kp33 (f.Kp3 x) (f.Kp3 x) s.Kt33] : Fin 4 → Components) i) x := by
    intro i
    fin_cases i
    · exact hz x
    · exact hz x
    · exact E2_grad h0 h2
    · exact E3_grad h0 h2
  have key := ricci_frame' (g := metric f) (G := G f) (E := E f) (Ei := Ei f)
    (Ah := fun a y => Ah f y a) (x := x) (DA := ![0, 0, DA2 f x s, DA3 f x s]) (cc := cc f x)
    (Filter.Eventually.of_forall fun y => rfl)
    (Filter.Eventually.of_forall fun y => by rw [hG, Matrix.diagonal_transpose])
    (h.mono fun y hy => by
      have := hy.F0; have := hy.Y0; have := hy.m0
      rw [hG, Matrix.det_diagonal, isUnit_iff_ne_zero, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have : 0 < f.F y * (f.Y y ^ 2 / f.F y) * f.m y * f.m y := by positivity
      intro hh; linarith)
    (Filter.Eventually.of_forall Ei_mul) (h.mono fun y hy => (E_grad hy).DM)
    (h.mono fun y hy => (G_grad hy).DM)
    (by
      obtain ⟨F, om, Y, m, Kt, Kp, F0, Y0, m0, -, -⟩ := h0
      intro a b
      fin_cases a <;> fin_cases b <;> simp [Ei] <;>
        first | exact om.diff | exact Kt.diff | exact Kp.diff)
    (fun a => (Ah_grad h0 h2 a).DM) hEE
    (by
      intro i j
      rw [dM_congr (hd i), dM_congr (hd j)]
      rw [(hEg i).dM, (hEg j).dM]
      fin_cases i <;> fin_cases j <;> rfl)
    (h.mono fun y hy => compat hy) (h.mono fun y hy => torsion hy)
    (by
      intro i a
      rw [(Ah_grad h0 h2 a).dM i]
      fin_cases i <;> simp [Fin.sum_univ_four, E])
    (by
      intro i j a
      rw [(E_grad h0).dM, (E_grad h0).dM]
      have ha := h0.a; have hb := h0.b
      fin_cases i <;> fin_cases j <;> fin_cases a <;> simp only [E, E2, E3, cc] <;> mat_simp <;>
        (try simp only [Matrix.zero_apply, ha, hb]) <;> ring1)
    i j
  rw [key, frame_curv h0.F0 h0.Y0 h0.m0]

end Cyl

end KerrPerfectFluid
