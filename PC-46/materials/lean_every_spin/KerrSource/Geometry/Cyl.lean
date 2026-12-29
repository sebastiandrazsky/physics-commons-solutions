import KerrSource.Geometry.CylDefs

/-! Ricci tensor of the reduced metric, from the registered definitions. -/

open scoped BigOperators Matrix

namespace KerrPerfectFluid

/-- `f` is differentiable at `x`, does not depend on `x 0` to first order, and has partials `p, q` in `x 1, x 2`. -/
structure Gr (f : Space → ℝ) (p q : ℝ) (x : Space) : Prop where
  diff : DifferentiableAt ℝ f x
  s0 : sp 1 f x = 0
  s1 : sp 2 f x = p
  s2 : sp 3 f x = q

namespace Gr

variable {f g : Space → ℝ} {p q p' q' : ℝ} {x : Space}

theorem of_eq (h : Gr f p q x) (hp : p = p') (hq : q = q') : Gr f p' q' x := hp ▸ hq ▸ h

theorem const (c : ℝ) : Gr (fun _ => c) 0 0 x := by
  constructor <;> first | exact differentiableAt_const c | (simp [sp, sp_eq])

theorem add (h : Gr f p q x) (h' : Gr g p' q' x) : Gr (fun y => f y + g y) (p + p') (q + q') x where
  diff := h.diff.add h'.diff
  s0 := by rw [sp_add h.diff h'.diff, h.s0, h'.s0, add_zero]
  s1 := by rw [sp_add h.diff h'.diff, h.s1, h'.s1]
  s2 := by rw [sp_add h.diff h'.diff, h.s2, h'.s2]

theorem mul (h : Gr f p q x) (h' : Gr g p' q' x) :
    Gr (fun y => f y * g y) (p * g x + f x * p') (q * g x + f x * q') x where
  diff := h.diff.mul h'.diff
  s0 := by rw [sp_mul h.diff h'.diff, h.s0, h'.s0]; ring
  s1 := by rw [sp_mul h.diff h'.diff, h.s1, h'.s1]
  s2 := by rw [sp_mul h.diff h'.diff, h.s2, h'.s2]

theorem neg (h : Gr f p q x) : Gr (fun y => -f y) (-p) (-q) x := by
  have e : ∀ i, sp i (fun y => -f y) x = - sp i f x := fun i => by
    simp only [sp, sp_eq]; rw [fderiv_fun_neg]; rfl
  exact ⟨h.diff.neg, by rw [e, h.s0, neg_zero], by rw [e, h.s1], by rw [e, h.s2]⟩

theorem sub (h : Gr f p q x) (h' : Gr g p' q' x) : Gr (fun y => f y - g y) (p - p') (q - q') x := by
  simpa only [sub_eq_add_neg] using! h.add h'.neg

theorem pow (h : Gr f p q x) (n : ℕ) :
    Gr (fun y => f y ^ n) (n * f x ^ (n - 1) * p) (n * f x ^ (n - 1) * q) x := by
  have e : ∀ i, sp i (fun y => f y ^ n) x = n * f x ^ (n - 1) * sp i f x := fun i => by
    simp only [sp, sp_eq]; rw [(h.diff.hasFDerivAt.pow n).fderiv]; simp
  exact ⟨h.diff.pow n, by rw [e, h.s0, mul_zero], by rw [e, h.s1], by rw [e, h.s2]⟩

theorem inv (h : Gr f p q x) (h0 : f x ≠ 0) :
    Gr (fun y => (f y)⁻¹) (-p / f x ^ 2) (-q / f x ^ 2) x := by
  have e : ∀ i, sp i (fun y => (f y)⁻¹) x = - sp i f x / f x ^ 2 := fun i => by
    simp only [sp, sp_eq]
    rw [show (fun y => (f y)⁻¹) = (fun t : ℝ => t⁻¹) ∘ f from rfl,
      ((hasDerivAt_inv h0).comp_hasFDerivAt x h.diff.hasFDerivAt).fderiv]
    simp; ring
  exact ⟨h.diff.inv h0, by rw [e, h.s0]; simp, by rw [e, h.s1], by rw [e, h.s2]⟩

theorem div (h : Gr f p q x) (h' : Gr g p' q' x) (h0 : g x ≠ 0) :
    Gr (fun y => f y / g y) (p * (g x)⁻¹ + f x * (-p' / g x ^ 2)) (q * (g x)⁻¹ + f x * (-q' / g x ^ 2)) x := by
  simpa only [div_eq_mul_inv] using! h.mul (h'.inv h0)

theorem congr (h : Gr f p q x) (e : g =ᶠ[nhds x] f) : Gr g p q x :=
  ⟨h.diff.congr_of_eventuallyEq e, by rw [sp_congr e, h.s0], by rw [sp_congr e, h.s1],
    by rw [sp_congr e, h.s2]⟩

end Gr

/-- Matrix version. -/
def MGr (M : Space → Components) (P Q : Components) (x : Space) : Prop :=
  ∀ a b, Gr (fun y => M y a b) (P a b) (Q a b) x

theorem MGr.dM {M : Space → Components} {P Q : Components} {x : Space} (h : MGr M P Q x) (i : Fin 4) :
    dM i M x = (![0, 0, P, Q] : Fin 4 → Components) i := by
  ext a b
  fin_cases i
  · rfl
  · exact (h a b).s0
  · exact (h a b).s1
  · exact (h a b).s2

theorem MGr.DM {M : Space → Components} {P Q : Components} {x : Space} (h : MGr M P Q x) : DM M x :=
  fun a b => (h a b).diff

macro "grad_step" : tactic => `(tactic| first
  | assumption
  | exact Gr.const _
  | with_reducible apply Gr.div
  | with_reducible apply Gr.pow
  | with_reducible apply Gr.mul
  | with_reducible apply Gr.add
  | with_reducible apply Gr.sub
  | with_reducible apply Gr.neg)

namespace Cyl

/-- Hypotheses on the fields at a point. -/
structure Ok (f : Fields) (y : Space) : Prop where
  F : Gr f.F (f.F2 y) (f.F3 y) y
  om : Gr f.om (f.om2 y) (f.om3 y) y
  Y : Gr f.Y (f.Y2 y) (f.Y3 y) y
  m : Gr f.m (f.m2 y) (f.m3 y) y
  Kt : Gr f.Kt (f.Kt2 y) (f.Kt3 y) y
  Kp : Gr f.Kp (f.Kp2 y) (f.Kp3 y) y
  F0 : 0 < f.F y
  Y0 : 0 < f.Y y
  m0 : 0 < f.m y
  a : f.a y = f.Kt2 y - f.om y * f.Kp2 y
  b : f.b y = f.Kp2 y

structure Ok2 (f : Fields) (s : Second) (x : Space) : Prop where
  F2 : Gr f.F2 s.F22 s.F23 x
  F3 : Gr f.F3 s.F23 s.F33 x
  om2 : Gr f.om2 s.om22 s.om23 x
  om3 : Gr f.om3 s.om23 s.om33 x
  Y2 : Gr f.Y2 s.Y22 s.Y23 x
  Y3 : Gr f.Y3 s.Y23 s.Y33 x
  m2 : Gr f.m2 s.m22 s.m23 x
  m3 : Gr f.m3 s.m23 s.m33 x
  Kt2 : Gr f.Kt2 s.Kt22 s.Kt23 x
  Kt3 : Gr f.Kt3 s.Kt23 s.Kt33 x
  Kp2 : Gr f.Kp2 s.Kp22 s.Kp23 x
  Kp3 : Gr f.Kp3 s.Kp23 s.Kp33 x
  a : Gr f.a s.a2 s.a3 x
  b : Gr f.b s.b2 s.b3 x

variable {f : Fields} {s : Second} {x : Space}

theorem Ah_grad (h : Ok f x) (h2 : Ok2 f s x) (c : Fin 4) :
    MGr (fun y => Ah f y c) (DA2 f x s c) (DA3 f x s c) x := by
  obtain ⟨F, om, Y, m, Kt, Kp, F0, Y0, m0, -, -⟩ := h
  obtain ⟨F2, F3, om2, om3, Y2, Y3, m2, m3, Kt2, Kt3, Kp2, Kp3, a, b⟩ := h2
  intro i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp only [Ah, DA2, DA3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
    (eapply Gr.of_eq
     · (repeat' grad_step) <;> positivity
     · first | (simp; done) | (field_simp; ring_nf; done) | (field_simp; done) | skip
     · first | (simp; done) | (field_simp; ring_nf; done) | (field_simp; done) | skip)

def E2 (f : Fields) (y : Space) : Components :=
  !![0, -f.om2 y, 0, f.Kt2 y - f.Kp2 y * f.om y - f.Kp y * f.om2 y; 0, 0, 0, f.Kp2 y; 0, 0, 0, 0; 0, 0, 0, 0]
def E3 (f : Fields) (y : Space) : Components :=
  !![0, -f.om3 y, 0, f.Kt3 y - f.Kp3 y * f.om y - f.Kp y * f.om3 y; 0, 0, 0, f.Kp3 y; 0, 0, 0, 0; 0, 0, 0, 0]
/-- `∂_i ∂_j` of the `(0,3)` entry of `E`. -/
def EE (f : Fields) (x : Space) (o o2 o2' K' K2 K2' Kij : ℝ) : Components :=
  !![0, -o, 0, Kij - K' * f.om x - K2 * o2' - K2' * o2 - f.Kp x * o; 0, 0, 0, K'; 0, 0, 0, 0; 0, 0, 0, 0]

theorem E_grad {y : Space} (h : Ok f y) : MGr (E f) (E2 f y) (E3 f y) y := by
  obtain ⟨F, om, Y, m, Kt, Kp, F0, Y0, m0, -, -⟩ := h
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [E, E2, E3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    (eapply Gr.of_eq
     · repeat' grad_step
     · ring
     · ring)

theorem E2_grad (h : Ok f x) (h2 : Ok2 f s x) : MGr (E2 f)
    (EE f x s.om22 (f.om2 x) (f.om2 x) s.Kp22 (f.Kp2 x) (f.Kp2 x) s.Kt22)
    (EE f x s.om23 (f.om2 x) (f.om3 x) s.Kp23 (f.Kp2 x) (f.Kp3 x) s.Kt23) x := by
  obtain ⟨F, om, Y, m, Kt, Kp, F0, Y0, m0, -, -⟩ := h
  obtain ⟨F2, F3, om2, om3, Y2, Y3, m2, m3, Kt2, Kt3, Kp2, Kp3, a, b⟩ := h2
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [E2, EE, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    (eapply Gr.of_eq
     · repeat' grad_step
     · ring
     · ring)

theorem E3_grad (h : Ok f x) (h2 : Ok2 f s x) : MGr (E3 f)
    (EE f x s.om23 (f.om2 x) (f.om3 x) s.Kp23 (f.Kp2 x) (f.Kp3 x) s.Kt23)
    (EE f x s.om33 (f.om3 x) (f.om3 x) s.Kp33 (f.Kp3 x) (f.Kp3 x) s.Kt33) x := by
  obtain ⟨F, om, Y, m, Kt, Kp, F0, Y0, m0, -, -⟩ := h
  obtain ⟨F2, F3, om2, om3, Y2, Y3, m2, m3, Kt2, Kt3, Kp2, Kp3, a, b⟩ := h2
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [E3, EE, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    (eapply Gr.of_eq
     · repeat' grad_step
     · ring
     · ring)

noncomputable def G2 (f : Fields) (y : Space) : Components :=
  !![-f.F2 y, 0, 0, 0; 0, 2 * f.Y y * f.Y2 y / f.F y - f.Y y ^ 2 * f.F2 y / f.F y ^ 2, 0, 0; 0, 0, f.m2 y, 0; 0, 0, 0, f.m2 y]
noncomputable def G3 (f : Fields) (y : Space) : Components :=
  !![-f.F3 y, 0, 0, 0; 0, 2 * f.Y y * f.Y3 y / f.F y - f.Y y ^ 2 * f.F3 y / f.F y ^ 2, 0, 0; 0, 0, f.m3 y, 0; 0, 0, 0, f.m3 y]

theorem G_grad {y : Space} (h : Ok f y) : MGr (G f) (G2 f y) (G3 f y) y := by
  obtain ⟨F, om, Y, m, Kt, Kp, F0, Y0, m0, -, -⟩ := h
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [G, G2, G3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    (eapply Gr.of_eq
     · (repeat' grad_step) <;> positivity
     · first | ring1 | (field_simp; ring1) | (field_simp; done)
     · first | ring1 | (field_simp; ring1) | (field_simp; done))

/-- The reduced metric in the coordinates `(t, φ, ϖ, z)`. -/
noncomputable def metric (f : Fields) (y : Space) : Components := (E f y)ᵀ * G f y * E f y

macro "mat_simp" : tactic => `(tactic| simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
  Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
  Matrix.zero_apply])

set_option maxHeartbeats 2000000 in
theorem compat {y : Space} (h : Ok f y) (i : Fin 4) :
    dM i (G f) y = ∑ a, E f y a i • ((Ah f y a)ᵀ * G f y + G f y * Ah f y a) := by
  rw [(G_grad h).dM]
  obtain ⟨-, -, -, -, -, -, F0, Y0, m0, ha, hb⟩ := h
  ext p q
  fin_cases i <;> fin_cases p <;> fin_cases q <;> simp only [G, G2, G3, E, Ah] <;> mat_simp <;>
    first | ring1 | (field_simp; ring1) | (field_simp; done)

set_option maxHeartbeats 2000000 in
theorem torsion {y : Space} (h : Ok f y) (i j a : Fin 4) :
    ((∑ b, E f y b i • Ah f y b) * E f y + dM i (E f) y) a j
      = ((∑ b, E f y b j • Ah f y b) * E f y + dM j (E f) y) a i := by
  rw [(E_grad h).dM, (E_grad h).dM]
  obtain ⟨-, -, -, -, -, -, F0, Y0, m0, ha, hb⟩ := h
  fin_cases i <;> fin_cases j <;> fin_cases a <;> first
    | rfl
    | (simp only [E, E2, E3, Ah]
       mat_simp
       first | ring1 | (field_simp; ring1) | (rw [ha, hb]; ring1) | (rw [ha, hb]; field_simp; ring1) | (rw [ha]; field_simp; ring1) | (rw [hb]; field_simp; ring1))

end Cyl

end KerrPerfectFluid
