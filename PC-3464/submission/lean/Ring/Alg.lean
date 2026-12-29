import Ring.Refl
/-! Derivatives of the polynomials given by coefficient data, in any commutative ring with a derivation. -/
namespace Ring5
section
variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R)
theorem D_nat (n : ℕ) : D (n : R) = 0 := D.map_natCast n
theorem D_ofD {x : R} (hx : D x = 0) (l : List ℕ) : D (Nat.ofDigits x l) = 0 := by
  induction l with
  | nil => exact map_zero D
  | cons a l ih =>
    show D ((a : R) + x * Nat.ofDigits x l) = 0
    rw [map_add, D.leibniz, ih, hx, D_nat]; simp
theorem D_hor' {α : Type*} {f g : α → R} {x : R} (hf : ∀ a, D (f a) = g a) (hx : D x = 0) (l : List α) :
    D (hor f x l) = hor g x l := by
  induction l with
  | nil => exact map_zero D
  | cons a l ih => rw [hor, hor, map_add, D.leibniz, ih, hx, hf]; simp
theorem D_horD' {α : Type*} {f g : α → R} {x : R} (hf : ∀ a, D (f a) = g a) (hx : D x = 0) (l : List α) :
    D (horD f x l) = horD g x l := by
  induction l with
  | nil => exact map_zero D
  | cons a l ih => rw [horD, horD, map_add, D.leibniz, ih, hx, D_hor' D hf hx]; simp
theorem D_horDD' {α : Type*} {f g : α → R} {x : R} (hf : ∀ a, D (f a) = g a) (hx : D x = 0) (l : List α) :
    D (horDD f x l) = horDD g x l := by
  induction l with
  | nil => exact map_zero D
  | cons a l ih =>
    rw [horDD, horDD, map_add, D.leibniz, D.leibniz, ih, hx, D_horD' D hf hx, show D (2 : R) = 0 from by simpa using D_nat D 2]; simp
theorem D_horN' {α : Type*} (i : ℕ) {f g : α → R} {x : R} (hf : ∀ a, D (f a) = g a) (hx : D x = 0) (l : List α) :
    D (horN i f x l) = horN i g x l := by
  match i with
  | 0 => exact D_hor' D hf hx l
  | 1 => exact D_horD' D hf hx l
  | (i+2) => exact D_horDD' D hf hx l
theorem D_hor {α : Type*} {f : α → R} {x : R} (hf : ∀ a, D (f a) = 0) (hx : D x = 1) (l : List α) : D (hor f x l) = horD f x l := by
  induction l with
  | nil => exact map_zero D
  | cons a l ih => rw [hor, horD, map_add, D.leibniz, ih, hx, hf]; simp only [smul_eq_mul]; ring
theorem D_horD {α : Type*} {f : α → R} {x : R} (hf : ∀ a, D (f a) = 0) (hx : D x = 1) (l : List α) : D (horD f x l) = horDD f x l := by
  induction l with
  | nil => exact map_zero D
  | cons a l ih => rw [horD, horDD, map_add, D.leibniz, ih, hx, D_hor D hf hx]; simp only [smul_eq_mul]; ring
theorem D_horN {α : Type*} (i : ℕ) (hi : i < 2) {f : α → R} {x : R} (hf : ∀ a, D (f a) = 0) (hx : D x = 1) (l : List α) :
    D (horN i f x l) = horN (i + 1) f x l := by
  match i, hi with
  | 0, _ => exact D_hor D hf hx l
  | 1, _ => exact D_horD D hf hx l
theorem hor_zero {α : Type*} (x : R) (l : List α) : hor (fun _ => (0 : R)) x l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [hor, ih]; simp
theorem D_lf {x y : R} (hx : D x = 0) (hy : D y = 0) (n : ℕ) : D (lf x y n) = 0 :=
  (D_hor' D (g := fun _ => 0) (fun a => by rw [dg, D_ofD D hy]) hx _).trans (hor_zero _ _)
theorem D_leaf {x : Fin 7 → R} (h2 : D (x 2) = 0) (h3 : D (x 3) = 0) (h4 : D (x 4) = 0) (h5 : D (x 5) = 0) (h6 : D (x 6) = 0)
    (l : List (List (List (ℕ × ℕ)))) :
    D (hor (hor (hor (fun t : ℕ × ℕ => lf (x 2) (x 3) (lo t.1) - lf (x 2) (x 3) (lo t.2)) (x 6)) (x 5)) (x 4) l) = 0 := by
  have a0 : ∀ t : ℕ × ℕ, D (lf (x 2) (x 3) (lo t.1) - lf (x 2) (x 3) (lo t.2)) = 0 := fun t => by
    rw [map_sub, D_lf D h2 h3, D_lf D h2 h3, sub_zero]
  have a2 := fun l => (D_hor' D a0 h6 l).trans (hor_zero _ l)
  have a3 := fun l => (D_hor' D a2 h5 l).trans (hor_zero _ l)
  exact (D_hor' D a3 h4 l).trans (hor_zero _ l)
theorem Data.D_u (d : Data) (i j : ℕ) (hi : i < 2) {x : Fin 7 → R} (h0 : D (x 0) = 1) (h1 : D (x 1) = 0)
    (h2 : D (x 2) = 0) (h3 : D (x 3) = 0) (h4 : D (x 4) = 0) (h5 : D (x 5) = 0) (h6 : D (x 6) = 0) :
    D (d.ev i j x) = d.ev (i + 1) j x := by
  refine D_horN D i hi (fun a => ?_) h0 d
  refine (D_horN' D j (D_leaf D h2 h3 h4 h5 h6) h1 a).trans ?_
  have hz : ∀ l : List (List (List (List (ℕ × ℕ)))), horN j (fun _ => (0 : R)) (x 1) l = 0 := fun l => by
    have := D_horN' (0 : Derivation k R R) j (f := fun _ => (0 : R)) (g := fun _ => (0 : R)) (x := x 1) (fun _ => rfl) rfl l
    exact this.symm.trans rfl
  exact hz a
theorem Data.D_v (d : Data) (i j : ℕ) (hj : j < 2) {x : Fin 7 → R} (h0 : D (x 0) = 0) (h1 : D (x 1) = 1)
    (h2 : D (x 2) = 0) (h3 : D (x 3) = 0) (h4 : D (x 4) = 0) (h5 : D (x 5) = 0) (h6 : D (x 6) = 0) :
    D (d.ev i j x) = d.ev i (j + 1) x :=
  D_horN' D i (fun a => D_horN D j hj (D_leaf D h2 h3 h4 h5 h6) h1 a) h0 d
end
end Ring5
