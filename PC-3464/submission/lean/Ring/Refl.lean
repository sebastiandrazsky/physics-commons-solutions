import Ring.Kron
namespace Ring5
open MvPolynomial

/-! ### Size bounds for coefficient data -/
theorem dg_rec {R : Type*} [CommRing R] (x : R) (n : ℕ) : dg x n = ((n % 2 ^ 96 : ℕ) : R) + x * dg x (n / 2 ^ 96) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [dg, Nat.ofDigits]
  · unfold dg; rw [Nat.digits_def' (by norm_num) h]; rfl
theorem dg_zero {R : Type*} [CommRing R] (x : R) : dg x 0 = 0 := by simp [dg, Nat.ofDigits]
theorem lf_rec {R : Type*} [CommRing R] (x y : R) (n : ℕ) : lf x y n = dg y (n % 2 ^ 1632) + x * lf x y (n / 2 ^ 1632) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [lf, hor, dg_zero]
  · unfold lf; rw [Nat.digits_def' (by norm_num) h]; rfl
theorem lf_zero {R : Type*} [CommRing R] (x y : R) : lf x y 0 = 0 := by simp [lf, hor]
/-- `n` has at most `k` digits in base `2^96`. -/
noncomputable def d1 (k : ℕ) : ℕ → Bool :=
  Nat.rec (fun n => Nat.beq n 0) (fun _ ih n => ih (Nat.div n 79228162514264337593543950336)) k
theorem d1_succ (k n : ℕ) : d1 (k + 1) n = d1 k (n / 2 ^ 96) := rfl
/-- Sum of the lowest `k` base `2^96` digits. -/
noncomputable def ds (k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ ih n => Nat.add (Nat.mod n 79228162514264337593543950336) (ih (Nat.div n 79228162514264337593543950336))) k
theorem ds_succ (k n : ℕ) : ds (k + 1) n = n % 2 ^ 96 + ds k (n / 2 ^ 96) := rfl
/-- `n` has at most `k` digits in base `2^1632`, each with at most `j` digits in base `2^96`. -/
noncomputable def e1 (j k : ℕ) : ℕ → Bool :=
  Nat.rec (fun n => Nat.beq n 0) (fun _ ih n => and (d1 j (Nat.mod n (Nat.pow 2 1632))) (ih (Nat.div n (Nat.pow 2 1632)))) k
theorem e1_succ (j k n : ℕ) : e1 j (k + 1) n = (d1 j (n % 2 ^ 1632) && e1 j k (n / 2 ^ 1632)) := rfl
noncomputable def es (j k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ ih n => Nat.add (ds j (Nat.mod n (Nat.pow 2 1632))) (ih (Nat.div n (Nat.pow 2 1632)))) k
theorem es_succ (j k n : ℕ) : es j (k + 1) n = ds j (n % 2 ^ 1632) + es j k (n / 2 ^ 1632) := rfl
/-- Sum over a list. -/
noncomputable def sm {α : Type*} (f : α → ℕ) (l : List α) : ℕ := List.rec 0 (fun a _ ih => Nat.add (f a) ih) l
theorem sm_cons {α : Type*} (f : α → ℕ) (a : α) (l : List α) : sm f (a :: l) = f a + sm f l := rfl
/-- All entries satisfy `p`, and the length is at most `n`. -/
noncomputable def al {α : Type*} (p : α → Bool) (n : ℕ) (l : List α) : Bool :=
  and (Nat.ble (List.rec 0 (fun _ _ ih => Nat.succ ih) l) n) (List.rec true (fun a _ ih => and (p a) ih) l)
theorem al_iff {α : Type*} (p : α → Bool) (n : ℕ) (l : List α) : al p n l = true ↔ l.length ≤ n ∧ ∀ a ∈ l, p a = true := by
  have : ∀ l : List α, (List.rec true (fun a _ ih => and (p a) ih) l : Bool) = true ↔ ∀ a ∈ l, p a = true := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  have h2 : ∀ l : List α, (List.rec 0 (fun _ _ ih => Nat.succ ih) l : ℕ) = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => exact congrArg Nat.succ ih
  simp only [al, Bool.and_eq_true, Nat.ble_eq, this, h2]

/-- Bounds for `hor`, `horD`, `horDD` in the variable `X k`. -/
theorem bdHor {α : Type*} {f : α → MvPolynomial (Fin 7) ℤ} {D : Fin 7 → ℕ} {N : α → ℕ} {k : Fin 7} (hk : D k = 0)
    (l : List α) (hf : ∀ a ∈ l, Bd D (N a) (f a)) (n : ℕ) (hl : l.length ≤ n + 1) :
    Bd (Function.update D k n) (sm N l) (Ring5.hor f (X k) l) := by
  induction l generalizing n with
  | nil => exact ⟨fun i => by simp [Ring5.hor], by simp [Ring5.hor, L1_zero]⟩
  | cons a l ih =>
    have hle : ∀ m i, D i ≤ Function.update D k m i := fun m i => by
      by_cases h : i = k
      · subst h; simp [hk]
      · simp [h]
    have ha := (hf a (by simp)).mono (hle n) le_rfl
    rcases n with _ | n
    · have : l = [] := by simpa using hl
      subst this
      simpa [Ring5.hor, sm] using ha
    · have h2 := (bdX k).mul (ih (fun b hb => hf b (by simp [hb])) n (by simpa using hl))
      refine Bd.mono (n := N a + 1 * sm N l) (ha.add h2) (fun i => ?_) (by simp [sm_cons])
      by_cases h : i = k
      · subst h; simp; omega
      · simp [h]
theorem horD_nil {α : Type*} (f : α → MvPolynomial (Fin 7) ℤ) (x) (l : List α) (hl : l.length ≤ 1) : Ring5.horD f x l = 0 := by
  match l, hl with
  | [], _ => rfl
  | [a], _ => simp [Ring5.horD, Ring5.hor]
theorem horDD_nil {α : Type*} (f : α → MvPolynomial (Fin 7) ℤ) (x) (l : List α) (hl : l.length ≤ 2) : Ring5.horDD f x l = 0 := by
  match l, hl with
  | [], _ => rfl
  | [a], _ => simp [Ring5.horDD, Ring5.horD]
  | [a, b], _ => simp [Ring5.horDD, Ring5.horD, Ring5.hor]
theorem bdZero (d n) : Bd d n 0 := ⟨fun i => by simp, by simp [L1_zero]⟩
theorem bdHorD {α : Type*} {f : α → MvPolynomial (Fin 7) ℤ} {D : Fin 7 → ℕ} {N : α → ℕ} {k : Fin 7} (hk : D k = 0)
    (l : List α) (hf : ∀ a ∈ l, Bd D (N a) (f a)) (n : ℕ) (hl : l.length ≤ n + 2) :
    Bd (Function.update D k n) ((n + 1) * sm N l) (Ring5.horD f (X k) l) := by
  induction l generalizing n with
  | nil => exact bdZero _ _
  | cons a l ih =>
    have hf' : ∀ b ∈ l, Bd D (N b) (f b) := fun b hb => hf b (by simp [hb])
    have h1 := bdHor hk l hf' n (by simpa using hl)
    rcases n with _ | n
    · have : Ring5.horD f (X k) (a :: l) = Ring5.hor f (X k) l := by
        rw [Ring5.horD, horD_nil f _ l (by simp at hl; omega), mul_zero, add_zero]
      rw [this]; exact h1.mono (fun _ => le_rfl) (by simp [sm_cons])
    · have h2 := (bdX k).mul (ih hf' n (by simpa using hl))
      refine Bd.mono (n := sm N l + 1 * ((n + 1) * sm N l)) (h1.add h2) (fun i => ?_) (by rw [sm_cons]; nlinarith [Nat.zero_le (N a), Nat.zero_le (n * N a)])
      by_cases h : i = k
      · subst h; simp; omega
      · simp [h]
theorem bdHorDD {α : Type*} {f : α → MvPolynomial (Fin 7) ℤ} {D : Fin 7 → ℕ} {N : α → ℕ} {k : Fin 7} (hk : D k = 0)
    (l : List α) (hf : ∀ a ∈ l, Bd D (N a) (f a)) (n : ℕ) (hl : l.length ≤ n + 3) :
    Bd (Function.update D k n) ((n + 2) * (n + 1) * sm N l) (Ring5.horDD f (X k) l) := by
  induction l generalizing n with
  | nil => exact bdZero _ _
  | cons a l ih =>
    have hf' : ∀ b ∈ l, Bd D (N b) (f b) := fun b hb => hf b (by simp [hb])
    have h1 := (bdNat 2).mul (bdHorD hk l hf' n (by simpa using hl))
    rcases n with _ | n
    · have : Ring5.horDD f (X k) (a :: l) = 2 * Ring5.horD f (X k) l := by
        rw [Ring5.horDD, horDD_nil f _ l (by simp at hl; omega), mul_zero, add_zero]
      rw [this]; exact Bd.mono (n := 2 * ((0 + 1) * sm N l)) h1 (fun i => by simp) (by rw [sm_cons]; omega)
    · have h2 := (bdX k).mul (ih hf' n (by simpa using hl))
      refine Bd.mono (n := 2 * ((n + 1 + 1) * sm N l) + 1 * ((n + 2) * (n + 1) * sm N l)) (h1.add h2) (fun i => ?_) (by rw [sm_cons]; nlinarith [Nat.zero_le (N a), Nat.zero_le (n * N a), Nat.zero_le (n * n * N a)])
      by_cases h : i = k
      · subst h; simp; omega
      · simp [h]
theorem bdHorN {α : Type*} {f : α → MvPolynomial (Fin 7) ℤ} {D : Fin 7 → ℕ} {N : α → ℕ} {k : Fin 7} (hk : D k = 0)
    (l : List α) (hf : ∀ a ∈ l, Bd D (N a) (f a)) (m : ℕ) (hl : l.length ≤ m + 1) (i : ℕ) (hi : i ≤ 2) :
    Bd (Function.update D k (m - i)) (m ^ i * sm N l) (Ring5.horN i f (X k) l) := by
  match i, hi with
  | 0, _ => show Bd _ _ (hor f (X k) l); simpa using bdHor hk l hf m hl
  | 1, _ =>
    rcases m with _ | m
    · show Bd _ _ (horD f (X k) l); rw [horD_nil f _ l hl]; exact bdZero _ _
    · show Bd _ _ (horD f (X k) l); simpa using bdHorD hk l hf m hl
  | 2, _ =>
    rcases m with _ | _ | m
    · show Bd _ _ (horDD f (X k) l); rw [horDD_nil f _ l (by omega)]; exact bdZero _ _
    · show Bd _ _ (horDD f (X k) l); rw [horDD_nil f _ l (by omega)]; exact bdZero _ _
    · refine (bdHorDD hk l hf m hl).mono (fun _ => by simp) (Nat.mul_le_mul_right _ ?_)
      nlinarith
theorem bdDg (k n : ℕ) (h : d1 k n = true) : Bd (Function.update 0 3 (k - 1)) (ds k n) (Ring5.dg (X 3) n) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := Nat.eq_of_beq_eq_true h
    subst this; rw [dg_zero]; exact bdZero _ _
  | succ k ih =>
    rw [d1_succ] at h
    rw [dg_rec, ds_succ]
    rcases k with _ | k
    · have : n / 2 ^ 96 = 0 := Nat.eq_of_beq_eq_true h
      rw [this, dg_zero, mul_zero, add_zero]
      exact (bdNat _).mono (fun i => by simp) (Nat.le_add_right _ _)
    · refine ((bdNat _).add ((bdX 3).mul (ih _ h))).mono (fun i => ?_) (by simp)
      by_cases hi : i = 3
      · subst hi; simp; omega
      · simp [hi]
theorem bdLf (j k n : ℕ) (h : e1 j k n = true) : Bd (Function.update (Function.update 0 3 (j - 1)) 2 (k - 1)) (es j k n) (lf (X 2) (X 3) n) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := Nat.eq_of_beq_eq_true h
    subst this; rw [lf_zero]; exact bdZero _ _
  | succ k ih =>
    rw [e1_succ, Bool.and_eq_true] at h
    rw [lf_rec, es_succ]
    rcases k with _ | k
    · have : n / 2 ^ 1632 = 0 := Nat.eq_of_beq_eq_true h.2
      rw [this, lf_zero, mul_zero, add_zero]
      refine (bdDg _ _ h.1).mono (fun i => ?_) (Nat.le_add_right _ _)
      by_cases hi : i = 2
      · subst hi; simp
      · simp [hi]
    · refine ((bdDg _ _ h.1).add ((bdX 2).mul (ih _ h.2))).mono (fun i => ?_) (by simp)
      by_cases hi : i = 2
      · subst hi; simp; omega
      · simp [hi]

/-- Checks `degrees ≤ D` and `ℓ¹` norm `≤ n`. -/
noncomputable def Data.ok (d : Data) (D : Fin 7 → ℕ) (n : ℕ) : Bool :=
  and (al (al (al (al (al (fun t : ℕ × ℕ => and (e1 (Nat.succ (D 3)) (Nat.succ (D 2)) (lo t.1)) (e1 (Nat.succ (D 3)) (Nat.succ (D 2)) (lo t.2)))
    (D 6 + 1)) (D 5 + 1)) (D 4 + 1)) (D 1 + 1)) (D 0 + 1) d)
    (Nat.ble (sm (sm (sm (sm (sm (fun t : ℕ × ℕ => Nat.add (es (Nat.succ (D 3)) (Nat.succ (D 2)) (lo t.1)) (es (Nat.succ (D 3)) (Nat.succ (D 2)) (lo t.2))))))) d) n)

theorem Data.bd {d : Data} {D : Fin 7 → ℕ} {n : ℕ} (h : d.ok D n = true) (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 2) :
    Bd (Function.update (Function.update D 1 (D 1 - j)) 0 (D 0 - i)) (D 0 ^ i * D 1 ^ j * n) (d.ev i j X) := by
  simp only [Data.ok, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h0, hn⟩ := h
  let D3 : Fin 7 → ℕ := Function.update 0 3 (D 3)
  let D2 := Function.update D3 2 (D 2)
  let D6 := Function.update D2 6 (D 6)
  let D5 := Function.update D6 5 (D 5)
  let D4 := Function.update D5 4 (D 4)
  let D1 := Function.update D4 1 (D 1 - j)
  let N2 : ℕ × ℕ → ℕ := fun t => es (D 3 + 1) (D 2 + 1) (lo t.1) + es (D 3 + 1) (D 2 + 1) (lo t.2)
  have s2 : ∀ t : ℕ × ℕ, (and (e1 (Nat.succ (D 3)) (Nat.succ (D 2)) (lo t.1)) (e1 (Nat.succ (D 3)) (Nat.succ (D 2)) (lo t.2))) = true →
      Bd D2 (N2 t) (lf (X 2) (X 3) (lo t.1) - lf (X 2) (X 3) (lo t.2)) := fun t ht => by
    simp only [Bool.and_eq_true] at ht
    exact ((bdLf _ _ _ ht.1).sub (bdLf _ _ _ ht.2)).mono (fun i => by simp [D2, D3]) le_rfl
  have s6 := fun l h => (bdHor (k := 6) (D := D2) (N := N2) (by simp [D2, D3]) l (fun a ha => s2 a (((al_iff _ _ l).1 h).2 a ha)) (D 6) ((al_iff _ _ l).1 h).1)
  have s5 := fun l h => (bdHor (k := 5) (D := D6) (by simp [D6, D2, D3]) l (fun a ha => s6 a (((al_iff _ _ l).1 h).2 a ha)) (D 5) ((al_iff _ _ l).1 h).1)
  have s4 := fun l h => (bdHor (k := 4) (D := D5) (by simp [D5, D6, D2, D3]) l (fun a ha => s5 a (((al_iff _ _ l).1 h).2 a ha)) (D 4) ((al_iff _ _ l).1 h).1)
  have s1 := fun l h => (bdHorN (k := 1) (D := D4) (by simp [D4, D5, D6, D2, D3]) l (fun a ha => s4 a (((al_iff _ _ l).1 h).2 a ha)) (D 1) ((al_iff _ _ l).1 h).1 j hj)
  have s0 := (bdHorN (k := 0) (D := D1) (by simp [D1, D4, D5, D6, D2, D3]) d (fun a ha => s1 a (((al_iff _ _ d).1 h0).2 a ha)) (D 0) ((al_iff _ _ d).1 h0).1 i hi)
  refine s0.mono (fun k => ?_) ?_
  · fin_cases k <;> simp [D1, D4, D5, D6, D2, D3]
  · have hsm : ∀ {α : Type} (c : ℕ) (f : α → ℕ) (l : List α), sm (fun a => c * f a) l = c * sm f l := fun c f l => by
      induction l with
      | nil => rfl
      | cons a l ih => rw [sm_cons, sm_cons, ih, mul_add]
    rw [hsm, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)

/-- Entries at positions whose parity differs from `ε` satisfy `Q true`, the others `Q false`. -/
noncomputable def pl {α : Type*} (Q : Bool → α → Bool) (l : List α) : Bool → Bool :=
  List.rec (fun _ => true) (fun a _ ih ε => and (Q ε a) (ih (not ε))) l
/-- All monomials have total degree in `q c b` of parity `ε`. -/
noncomputable def Data.par (d : Data) (ε : Bool) : Bool :=
  List.rec true (fun a _ ih => and (List.rec true (fun a _ ih => and
    (pl (fun ε a => pl (fun ε a => pl (fun ε (t : ℕ × ℕ) => Bool.rec true (and (Nat.beq t.1 0) (Nat.beq t.2 0)) ε) a ε) a ε) a ε) ih) a) ih) d
/-- Coefficient data with certified bounds. -/
structure At where
  d : Data
  deg : Fin 7 → ℕ
  n : ℕ
  ok : d.ok deg n = true
  par : Bool
  pok : d.par par = true

/-- Polynomial expressions in the variables and in the (derivatives of the) polynomials given by data. -/
inductive E
  | con (z : ℤ) | var (i : Fin 7) | «at» (A : At) (i j : ℕ) | add (a b : E) | sub (a b : E) | mul (a b : E)
def E.ev {R : Type*} [CommRing R] (x : Fin 7 → R) : E → R
  | .con z => z
  | .var i => x i
  | .«at» A i j => A.d.ev i j x
  | .add a b => a.ev x + b.ev x
  | .sub a b => a.ev x - b.ev x
  | .mul a b => a.ev x * b.ev x
theorem E.map_ev {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 7 → R) (e : E) : φ (e.ev x) = e.ev (fun i => φ (x i)) := by
  induction e with
  | con z => simp [E.ev]
  | var i => rfl
  | «at» A i j => exact A.d.map_ev φ i j x
  | add a b iha ihb => simp only [E.ev, map_add, iha, ihb]
  | sub a b iha ihb => simp only [E.ev, map_sub, iha, ihb]
  | mul a b iha ihb => simp only [E.ev, map_mul, iha, ihb]
noncomputable def E.deg : E → Fin 7 → ℕ := fun e => E.rec (fun _ _ => 0) (fun i j => if j = i then 1 else 0)
  (fun A i j => fun k => if k = 0 then A.deg 0 - i else if k = 1 then A.deg 1 - j else A.deg k)
  (fun _ _ a b k => Nat.max (a k) (b k)) (fun _ _ a b k => Nat.max (a k) (b k)) (fun _ _ a b k => Nat.add (a k) (b k)) e
noncomputable def E.nrm : E → ℕ := fun e => E.rec (fun z => z.natAbs) (fun _ => 1) (fun A i j => A.deg 0 ^ i * A.deg 1 ^ j * A.n)
  (fun _ _ a b => Nat.add a b) (fun _ _ a b => Nat.add a b) (fun _ _ a b => Nat.mul a b) e
noncomputable def E.wf : E → Bool := fun e => E.rec (fun _ => true) (fun _ => true) (fun _ i j => and (Nat.ble i 2) (Nat.ble j 2))
  (fun _ _ a b => and a b) (fun _ _ a b => and a b) (fun _ _ a b => and a b) e
theorem E.bd (e : E) (h : e.wf = true) : Bd e.deg e.nrm (e.ev X) := by
  induction e with
  | con z =>
    have h := bdC z
    rw [show (C z : MvPolynomial (Fin 7) ℤ) = (z : MvPolynomial (Fin 7) ℤ) by simp] at h
    exact h
  | var i => exact (bdX i).mono (fun j => by simp [E.deg, Pi.single_apply]) le_rfl
  | «at» A i j =>
    have h' : i ≤ 2 ∧ j ≤ 2 := by simpa [E.wf] using h
    refine (Data.bd A.ok i j h'.1 h'.2).mono (fun k => ?_) le_rfl
    simp only [E.deg]
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h1 : k = 1
      · subst h1; simp
      · simp [h0, h1]
  | add a b iha ihb =>
    have h' : a.wf = true ∧ b.wf = true := by simpa [E.wf] using h
    exact (iha h'.1).add (ihb h'.2)
  | sub a b iha ihb =>
    have h' : a.wf = true ∧ b.wf = true := by simpa [E.wf] using h
    exact (iha h'.1).sub (ihb h'.2)
  | mul a b iha ihb =>
    have h' : a.wf = true ∧ b.wf = true := by simpa [E.wf] using h
    exact (iha h'.1).mul (ihb h'.2)

/-! ### Fast evaluation: Kronecker point for `u v w m`, small integers for `q c b` -/
noncomputable def kH {α : Type*} (f : α → ℕ) (s : ℕ) (l : List α) : ℕ :=
  List.rec 0 (fun a _ ih => Nat.add (f a) (Nat.shiftLeft ih s)) l
noncomputable def kHD {α : Type*} (f : α → ℕ) (s : ℕ) (l : List α) : ℕ :=
  List.rec 0 (fun _ l ih => Nat.add (kH f s l) (Nat.shiftLeft ih s)) l
noncomputable def kHDD {α : Type*} (f : α → ℕ) (s : ℕ) (l : List α) : ℕ :=
  List.rec 0 (fun _ l ih => Nat.add (Nat.mul 2 (kHD f s l)) (Nat.shiftLeft ih s)) l
noncomputable def kHN {α : Type*} (i : ℕ) (f : α → ℕ) (s : ℕ) (l : List α) : ℕ :=
  Nat.rec (kH f s l) (fun j _ => Nat.rec (kHD f s l) (fun _ _ => kHDD f s l) j) i
/-- Horner evaluation at `A` or `-A`; `f a false - f a true` is the coefficient. -/
noncomputable def kP {α : Type*} (A : ℕ) (σ : Bool) (f : α → Bool → ℕ) (l : List α) : Bool → ℕ :=
  List.rec (fun _ => 0) (fun a _ ih τ => Nat.add (f a τ) (Nat.mul A (ih (xor τ σ)))) l
/-- A point: exponents of `2` for `u v w m`, and absolute value and sign of `q c b`. -/
structure Pt where
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
  a4 : ℕ
  a5 : ℕ
  a6 : ℕ
  σ4 : Bool
  σ5 : Bool
  σ6 : Bool
noncomputable def sg (A : ℕ) (σ : Bool) : ℤ := Bool.rec (Int.ofNat A) (Int.neg (Int.ofNat A)) σ
noncomputable def Pt.z (s : Pt) (i : Fin 7) : ℤ :=
  ![Int.ofNat (Nat.shiftLeft 1 s.s0), Int.ofNat (Nat.shiftLeft 1 s.s1), Int.ofNat (Nat.shiftLeft 1 s.s2), Int.ofNat (Nat.shiftLeft 1 s.s3),
    sg s.a4 s.σ4, sg s.a5 s.σ5, sg s.a6 s.σ6] i
/-- Positive (`τ = false`) or negative part of the value of a polynomial. -/
noncomputable def Data.kv (d : Data) (i j : ℕ) (s : Pt) (τ : Bool) : ℕ :=
  kHN i (kHN j (fun l => kP s.a4 s.σ4 (kP s.a5 s.σ5 (kP s.a6 s.σ6 (fun t τ => Bool.rec (lo t.1) (lo t.2) τ))) l τ) s.s1) s.s0 d
noncomputable def E.kv (s : Pt) : E → ℤ := fun e => E.rec (fun z => z) (fun i => s.z i)
  (fun A i j => Int.subNatNat (A.d.kv i j s false) (A.d.kv i j s true))
  (fun _ _ a b => Int.add a b) (fun _ _ a b => Int.sub a b) (fun _ _ a b => Int.mul a b) e

theorem kH_eq {α : Type*} (f : α → ℕ) (s : ℕ) (l : List α) : ((kH f s l : ℕ) : ℤ) = hor (fun a => (f a : ℤ)) (2 ^ s) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ((f a + (kH f s l) <<< s : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, hor, ← ih]; push_cast; ring
theorem kHD_eq {α : Type*} (f : α → ℕ) (s : ℕ) (l : List α) : ((kHD f s l : ℕ) : ℤ) = horD (fun a => (f a : ℤ)) (2 ^ s) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ((kH f s l + (kHD f s l) <<< s : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, horD, ← ih, ← kH_eq]; push_cast; ring
theorem kHDD_eq {α : Type*} (f : α → ℕ) (s : ℕ) (l : List α) : ((kHDD f s l : ℕ) : ℤ) = horDD (fun a => (f a : ℤ)) (2 ^ s) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ((2 * kHD f s l + (kHDD f s l) <<< s : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, horDD, ← ih, ← kHD_eq]; push_cast; ring
theorem kHN_eq {α : Type*} (i : ℕ) (f : α → ℕ) (s : ℕ) (l : List α) : ((kHN i f s l : ℕ) : ℤ) = horN i (fun a => (f a : ℤ)) (2 ^ s) l := by
  match i with
  | 0 => exact kH_eq f s l
  | 1 => exact kHD_eq f s l
  | (i+2) => exact kHDD_eq f s l
section sub
variable {α R : Type*} [CommRing R] (f g : α → R) (x : R)
theorem hor_sub (l : List α) : hor (fun a => f a - g a) x l = hor f x l - hor g x l := by
  induction l with
  | nil => simp [hor]
  | cons a l ih => simp only [hor, ih]; ring
theorem horD_sub (l : List α) : horD (fun a => f a - g a) x l = horD f x l - horD g x l := by
  induction l with
  | nil => simp [horD]
  | cons a l ih => simp only [horD, ih, hor_sub]; ring
theorem horDD_sub (l : List α) : horDD (fun a => f a - g a) x l = horDD f x l - horDD g x l := by
  induction l with
  | nil => simp [horDD]
  | cons a l ih => simp only [horDD, ih, horD_sub]; ring
theorem horN_sub (i : ℕ) (l : List α) : horN i (fun a => f a - g a) x l = horN i f x l - horN i g x l := by
  match i with
  | 0 => exact hor_sub f g x l
  | 1 => exact horD_sub f g x l
  | (i+2) => exact horDD_sub f g x l
end sub
theorem kP_eq {α : Type*} (A : ℕ) (σ : Bool) (f : α → Bool → ℕ) (l : List α) :
    ((kP A σ f l false : ℕ) : ℤ) - (kP A σ f l true : ℕ) = hor (fun a => ((f a false : ℕ) : ℤ) - (f a true : ℕ)) (sg A σ) l := by
  induction l with
  | nil => simp [kP, hor]
  | cons a l ih =>
    show ((f a false + A * kP A σ f l (xor false σ) : ℕ) : ℤ) - ((f a true + A * kP A σ f l (xor true σ) : ℕ) : ℤ) = _
    rw [hor, ← ih]
    cases σ
    · show ((f a false + A * kP A false f l false : ℕ) : ℤ) - ((f a true + A * kP A false f l true : ℕ) : ℤ) = _ + (A : ℤ) * _
      push_cast; ring
    · show ((f a false + A * kP A true f l true : ℕ) : ℤ) - ((f a true + A * kP A true f l false : ℕ) : ℤ) = _ + (-(A : ℤ)) * _
      push_cast; ring
theorem cast_ofD (b : ℕ) (l : List ℕ) : ((Nat.ofDigits b l : ℕ) : ℤ) = Nat.ofDigits (b : ℤ) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ((a + b * Nat.ofDigits b l : ℕ) : ℤ) = (a : ℤ) + (b : ℤ) * Nat.ofDigits (b : ℤ) l
    rw [← ih]; push_cast; ring
theorem dg_self (n : ℕ) : dg (2 ^ 96 : ℤ) n = n := by
  have := Nat.ofDigits_digits (2 ^ 96) n
  unfold dg
  conv_rhs => rw [← this]
  rw [cast_ofD]; norm_num
theorem lf_self (n : ℕ) : lf (2 ^ 1632 : ℤ) (2 ^ 96 : ℤ) n = n := by
  have := Nat.ofDigits_digits (2 ^ 1632) n
  unfold lf
  conv_rhs => rw [← this]
  rw [cast_ofD]; simp only [dg_self]
  generalize Nat.digits (2 ^ 1632) n = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (a : ℤ) + 2 ^ 1632 * _ = (a : ℤ) + ((2 ^ 1632 : ℕ) : ℤ) * _
    rw [ih, Nat.cast_pow, Nat.cast_ofNat]
theorem Data.kv_eq (d : Data) (i j : ℕ) (s : Pt) (h2 : s.s2 = 1632) (h3 : s.s3 = 96) :
    d.ev i j s.z = (d.kv i j s false : ℤ) - (d.kv i j s true : ℤ) := by
  have z0 : s.z 0 = 2 ^ s.s0 := by show ((1 <<< s.s0 : ℕ) : ℤ) = _; rw [Nat.shiftLeft_eq]; push_cast; ring
  have z1 : s.z 1 = 2 ^ s.s1 := by show ((1 <<< s.s1 : ℕ) : ℤ) = _; rw [Nat.shiftLeft_eq]; push_cast; ring
  have z2 : s.z 2 = 2 ^ 1632 := by show ((1 <<< s.s2 : ℕ) : ℤ) = _; rw [Nat.shiftLeft_eq, h2, one_mul, Nat.cast_pow, Nat.cast_ofNat]
  have z3 : s.z 3 = 2 ^ 96 := by show ((1 <<< s.s3 : ℕ) : ℤ) = _; rw [Nat.shiftLeft_eq, h3, one_mul, Nat.cast_pow, Nat.cast_ofNat]
  have z4 : s.z 4 = sg s.a4 s.σ4 := rfl
  have z5 : s.z 5 = sg s.a5 s.σ5 := rfl
  have z6 : s.z 6 = sg s.a6 s.σ6 := rfl
  have q6 : (fun l => hor (fun t : ℕ × ℕ => lf (s.z 2) (s.z 3) (lo t.1) - lf (s.z 2) (s.z 3) (lo t.2)) (s.z 6) l) = fun l =>
      ((kP s.a6 s.σ6 (fun t τ => Bool.rec (lo t.1) (lo t.2) τ) l false : ℕ) : ℤ) - (kP s.a6 s.σ6 (fun t τ => Bool.rec (lo t.1) (lo t.2) τ) l true : ℕ) := by
    funext l; rw [kP_eq, z6, z2, z3]; simp only [lf_self]
  have q5 : (fun l => hor (hor (fun t : ℕ × ℕ => lf (s.z 2) (s.z 3) (lo t.1) - lf (s.z 2) (s.z 3) (lo t.2)) (s.z 6)) (s.z 5) l) = fun l =>
      ((kP s.a5 s.σ5 (kP s.a6 s.σ6 (fun t τ => Bool.rec (lo t.1) (lo t.2) τ)) l false : ℕ) : ℤ) - (kP s.a5 s.σ5 (kP s.a6 s.σ6 (fun t τ => Bool.rec (lo t.1) (lo t.2) τ)) l true : ℕ) := by
    funext l; rw [kP_eq, z5]; exact congrArg (fun f => hor f _ l) q6
  have q4 : (fun l => hor (hor (hor (fun t : ℕ × ℕ => lf (s.z 2) (s.z 3) (lo t.1) - lf (s.z 2) (s.z 3) (lo t.2)) (s.z 6)) (s.z 5)) (s.z 4) l) = fun l =>
      ((kP s.a4 s.σ4 (kP s.a5 s.σ5 (kP s.a6 s.σ6 (fun t τ => Bool.rec (lo t.1) (lo t.2) τ))) l false : ℕ) : ℤ) - (kP s.a4 s.σ4 (kP s.a5 s.σ5 (kP s.a6 s.σ6 (fun t τ => Bool.rec (lo t.1) (lo t.2) τ))) l true : ℕ) := by
    funext l; rw [kP_eq, z4]; exact congrArg (fun f => hor f _ l) q5
  have r1 : (fun l => horN j (hor (hor (hor (fun t : ℕ × ℕ => lf (s.z 2) (s.z 3) (lo t.1) - lf (s.z 2) (s.z 3) (lo t.2)) (s.z 6)) (s.z 5)) (s.z 4)) (s.z 1) l) = fun l =>
      ((kHN j (fun l => kP s.a4 s.σ4 (kP s.a5 s.σ5 (kP s.a6 s.σ6 (fun t τ => Bool.rec (lo t.1) (lo t.2) τ))) l false) s.s1 l : ℕ) : ℤ)
      - ((kHN j (fun l => kP s.a4 s.σ4 (kP s.a5 s.σ5 (kP s.a6 s.σ6 (fun t τ => Bool.rec (lo t.1) (lo t.2) τ))) l true) s.s1 l : ℕ) : ℤ) := by
    funext l; rw [kHN_eq, kHN_eq, ← horN_sub, z1]; exact congrArg (fun f => horN j f _ l) q4
  unfold Data.ev Data.kv
  rw [kHN_eq, kHN_eq, ← horN_sub, z0]
  exact congrArg (fun f => horN i f _ d) r1
theorem E.kv_eq (e : E) (s : Pt) (h2 : s.s2 = 1632) (h3 : s.s3 = 96) : e.ev s.z = e.kv s := by
  induction e with
  | con z => exact Int.cast_id
  | var i => rfl
  | «at» A i j =>
    show _ = Int.subNatNat _ _
    rw [Int.subNatNat_eq_coe]; exact A.d.kv_eq i j s h2 h3
  | add a b iha ihb => show _ + _ = _; rw [iha, ihb]; rfl
  | sub a b iha ihb => show _ - _ = _; rw [iha, ihb]; rfl
  | mul a b iha ihb => show _ * _ = _; rw [iha, ihb]; rfl

/-- Evaluation point for the sizes `D1`, `D2` of the exponents of `v`, `w`. -/
def mkPt (D1 D2 : ℕ) (a c b : ℕ × Bool) : Pt :=
  ⟨Nat.mul 1632 (Nat.mul D2 D1), Nat.mul 1632 D2, 1632, 96, a.1, c.1, b.1, a.2, c.2, b.2⟩
/-- Value at a grid point is zero. -/
noncomputable def E.zr (e : E) (D1 D2 : ℕ) (a c b : ℕ × Bool) : Bool :=
  Int.rec (fun n => Nat.beq n 0) (fun _ => false) (e.kv (mkPt D1 D2 a c b))
theorem E.zr_iff {e : E} {D1 D2 a c b} (h : e.zr D1 D2 a c b = true) : e.kv (mkPt D1 D2 a c b) = 0 := by
  unfold E.zr at h
  generalize e.kv (mkPt D1 D2 a c b) = z at h
  match z, h with
  | Int.ofNat n, h => rw [show n = 0 from Nat.eq_of_beq_eq_true h]; rfl
/-- Size check. -/
noncomputable def E.sz (e : E) (D1 D2 k : ℕ) : Bool :=
  and (and e.wf (Nat.blt (Nat.mul e.nrm (Nat.mul 1048576 (Nat.pow k (Nat.mul 2 k)))) 79228162514264337593543950336))
    (and (Nat.blt (e.deg 1) D1) (and (Nat.blt (e.deg 2) D2) (and (Nat.blt (e.deg 3) 17)
      (and (Nat.ble (e.deg 4) 8) (and (Nat.ble (e.deg 5) 4) (Nat.ble (e.deg 6) (Nat.mul 2 k)))))))
/-- `0, 1, -1, …, k, -k` as absolute value and sign. -/
def nds (k : ℕ) (z : ℤ) : Prop := z.natAbs ≤ k
theorem sg_z (z : ℤ) : sg z.natAbs (decide (z < 0)) = z := by
  by_cases h : z < 0
  · rw [decide_eq_true h]; show -((z.natAbs : ℕ) : ℤ) = z; omega
  · rw [decide_eq_false h]; show ((z.natAbs : ℕ) : ℤ) = z; omega
theorem E.sound {e : E} {D1 D2 k : ℕ} (hk : 1 ≤ k) (hs : e.sz D1 D2 k = true)
    (h : ∀ a c b : ℤ, a.natAbs ≤ 4 → c.natAbs ≤ 2 → b.natAbs ≤ k →
      e.zr D1 D2 (a.natAbs, decide (a < 0)) (c.natAbs, decide (c < 0)) (b.natAbs, decide (b < 0)) = true)
    {R : Type*} [CommRing R] (x : Fin 7 → R) : e.ev x = 0 := by
  simp only [E.sz, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hs
  obtain ⟨⟨hw, hn⟩, h1, h2, h3, h4, h5, h6⟩ := hs
  have hI : ∀ k : ℕ, ∀ z ∈ Finset.Icc (-(k : ℤ)) k, z.natAbs ≤ k := fun k z hz => by rw [Finset.mem_Icc] at hz; omega
  have hC : ∀ k : ℕ, (Finset.Icc (-(k : ℤ)) k).card = 2 * k + 1 := fun k => by rw [Int.card_Icc]; omega
  have hp : e.ev (X : Fin 7 → MvPolynomial (Fin 7) ℤ) = 0 := by
    refine kron_grid (e.bd hw) ![e.deg 0 + 1, D1, D2, 17, 9, 5, 2 * k + 1] (fun i => ?_) ![4, 2, k] (fun i => ?_)
      ![Finset.Icc (-((4 : ℕ) : ℤ)) (4 : ℕ), Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ), Finset.Icc (-(k : ℤ)) k] (fun i => ?_) ?_ ?_ ?_ ?_ ?_
    · fin_cases i
      exacts [Nat.lt_succ_self _, h1, h2, h3, Nat.lt_succ_of_le h4, Nat.lt_succ_of_le h5, Nat.lt_succ_of_le h6]
    · fin_cases i
      exacts [(by norm_num : 1 ≤ 4), (by norm_num : 1 ≤ 2), hk]
    · fin_cases i
      exacts [hI 4, hI 2, hI k]
    · exact lt_of_le_of_lt h4 (by rw [show (![Finset.Icc (-((4 : ℕ) : ℤ)) (4 : ℕ), Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ), Finset.Icc (-(k : ℤ)) k] : Fin 3 → Finset ℤ) 0 = Finset.Icc (-((4 : ℕ) : ℤ)) (4 : ℕ) from rfl, hC]; norm_num)
    · exact lt_of_le_of_lt h5 (by rw [show (![Finset.Icc (-((4 : ℕ) : ℤ)) (4 : ℕ), Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ), Finset.Icc (-(k : ℤ)) k] : Fin 3 → Finset ℤ) 1 = Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ) from rfl, hC]; norm_num)
    · exact lt_of_le_of_lt h6 (by rw [show (![Finset.Icc (-((4 : ℕ) : ℤ)) (4 : ℕ), Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ), Finset.Icc (-(k : ℤ)) k] : Fin 3 → Finset ℤ) 2 = Finset.Icc (-(k : ℤ)) k from rfl, hC]; exact Nat.lt_succ_self (2 * k))
    · refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hn
      show 4 ^ e.deg 4 * 2 ^ e.deg 5 * k ^ e.deg 6 ≤ 1048576 * k ^ (2 * k)
      calc _ ≤ 4 ^ 8 * 2 ^ 4 * k ^ (2 * k) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h4)
            (Nat.pow_le_pow_right (by norm_num) h5)) (Nat.pow_le_pow_right hk h6)
        _ = _ := by norm_num
    · intro y hy
      have hh := E.zr_iff (h (y 0) (y 1) (y 2) (hI 4 _ (hy 0)) (hI 2 _ (hy 1)) (hI k _ (hy 2)))
      rw [← E.kv_eq _ _ rfl rfl] at hh
      rw [e.map_ev]; simp only [eval_X]
      rw [← hh]; congr 1
      funext i
      have sh : ∀ n : ℕ, ((1 <<< n : ℕ) : ℤ) = 2 ^ n := fun n => by rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat]
      fin_cases i
      · show (2 : ℤ) ^ (96 * (17 * (D2 * (1 * (1 * (1 * D1)))))) = ((1 <<< (1632 * (D2 * D1)) : ℕ) : ℤ)
        rw [sh]; congr 1; ring
      · show (2 : ℤ) ^ (96 * (17 * (D2 * (1 * (1 * 1))))) = ((1 <<< (1632 * D2) : ℕ) : ℤ)
        rw [sh]; congr 1; ring
      · show (2 : ℤ) ^ (96 * 17) = ((1 <<< 1632 : ℕ) : ℤ)
        rw [sh]
      · show (2 : ℤ) ^ (96 * 1) = ((1 <<< 96 : ℕ) : ℤ)
        rw [sh]
      · exact (sg_z _).symm
      · exact (sg_z _).symm
      · exact (sg_z _).symm
  have := e.map_ev (eval₂Hom (Int.castRingHom R) x) X
  rw [hp, map_zero] at this
  simpa using this.symm

/-! ### Parity in `(q, c, b)` -/
def sn {R : Type*} [CommRing R] (ε : Bool) : R := if ε then -1 else 1
theorem hor_par {α R : Type*} [CommRing R] {Q : Bool → α → Bool} {f f' : α → R} (h : ∀ ε a, Q ε a = true → f' a = sn ε * f a)
    (x : R) (l : List α) (ε : Bool) (hl : pl Q l ε = true) : hor f' (-x) l = sn ε * hor f x l := by
  induction l generalizing ε with
  | nil => simp [hor]
  | cons a l ih =>
    have h' : Q ε a = true ∧ pl Q l (not ε) = true := by
      have : (Q ε a && pl Q l (not ε)) = true := hl
      simpa using this
    rw [hor, hor, h _ _ h'.1, ih _ h'.2]
    cases ε <;> simp [sn] <;> ring
theorem hor_lin {α R : Type*} [CommRing R] {f f' : α → R} (c x : R) (l : List α) (h : ∀ a ∈ l, f' a = c * f a) : hor f' x l = c * hor f x l := by
  induction l with
  | nil => simp [hor]
  | cons a l ih => rw [hor, hor, h a (by simp), ih fun b hb => h b (by simp [hb])]; ring
theorem horD_lin {α R : Type*} [CommRing R] {f f' : α → R} (c x : R) (l : List α) (h : ∀ a ∈ l, f' a = c * f a) : horD f' x l = c * horD f x l := by
  induction l with
  | nil => simp [horD]
  | cons a l ih => rw [horD, horD, hor_lin c x l fun b hb => h b (by simp [hb]), ih fun b hb => h b (by simp [hb])]; ring
theorem horDD_lin {α R : Type*} [CommRing R] {f f' : α → R} (c x : R) (l : List α) (h : ∀ a ∈ l, f' a = c * f a) : horDD f' x l = c * horDD f x l := by
  induction l with
  | nil => simp [horDD]
  | cons a l ih => rw [horDD, horDD, horD_lin c x l fun b hb => h b (by simp [hb]), ih fun b hb => h b (by simp [hb])]; ring
theorem horN_lin {α R : Type*} [CommRing R] {f f' : α → R} (i : ℕ) (c x : R) (l : List α) (h : ∀ a ∈ l, f' a = c * f a) : horN i f' x l = c * horN i f x l := by
  match i with
  | 0 => exact hor_lin c x l h
  | 1 => exact horD_lin c x l h
  | (i+2) => exact horDD_lin c x l h
/-- Changes the sign of the last three variables. -/
def flp {R : Type*} [CommRing R] (x : Fin 7 → R) : Fin 7 → R := ![x 0, x 1, x 2, x 3, -x 4, -x 5, -x 6]
theorem recAnd {α : Type*} (Q : α → Bool) (l : List α) (h : (List.rec true (fun a _ ih => and (Q a) ih) l : Bool) = true) : ∀ a ∈ l, Q a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' : Q a = true ∧ (List.rec true (fun a _ ih => and (Q a) ih) l : Bool) = true := by
      have : (Q a && (List.rec true (fun a _ ih => and (Q a) ih) l : Bool)) = true := h
      simpa using this
    intro b hb
    rcases List.mem_cons.1 hb with e | e
    · subst e; exact h'.1
    · exact ih h'.2 b e
theorem Data.par_ev {R : Type*} [CommRing R] {d : Data} {ε : Bool} (h : d.par ε = true) (i j : ℕ) (x : Fin 7 → R) :
    d.ev i j (flp x) = sn ε * d.ev i j x := by
  refine horN_lin i (sn ε) (x 0) d fun a ha => horN_lin j (sn ε) (x 1) a fun c hc => ?_
  refine hor_par (fun ε a h => hor_par (fun ε a h => hor_par (fun ε t h => ?_) (x 6) a ε h) (x 5) a ε h) (x 4) c ε (recAnd _ _ (recAnd _ _ h a ha) c hc)
  show lf (x 2) (x 3) (lo t.1) - lf (x 2) (x 3) (lo t.2) = sn ε * (lf (x 2) (x 3) (lo t.1) - lf (x 2) (x 3) (lo t.2))
  cases ε
  · simp [sn]
  · have h' : Nat.beq t.1 0 = true ∧ Nat.beq t.2 0 = true := by
      have : (Nat.beq t.1 0 && Nat.beq t.2 0) = true := h
      simpa using this
    have e1 : lo t.1 = 0 := by rw [Nat.eq_of_beq_eq_true h'.1]; simp [lo]
    have e2 : lo t.2 = 0 := by rw [Nat.eq_of_beq_eq_true h'.2]; simp [lo]
    rw [e1, e2, sub_self, mul_zero]
/-- Parity of an expression. -/
noncomputable def E.pv (e : E) : Bool := E.rec (fun _ => false) (fun i => Nat.ble 4 i.val) (fun A _ _ => A.par)
  (fun _ _ a _ => a) (fun _ _ a _ => a) (fun _ _ a b => xor a b) e
/-- The expression is homogeneous for the parity. -/
noncomputable def E.pc (e : E) : Bool := E.rec (fun _ => true) (fun _ => true) (fun _ _ _ => true)
  (fun x y a b => and (and a b) (Bool.rec (not y.pv) y.pv x.pv)) (fun x y a b => and (and a b) (Bool.rec (not y.pv) y.pv x.pv)) (fun _ _ a b => and a b) e
theorem E.par_ev {R : Type*} [CommRing R] (x : Fin 7 → R) (e : E) (h : e.pc = true) : e.ev (flp x) = sn e.pv * e.ev x := by
  have hb : ∀ a b : Bool, (Bool.rec (not b) b a : Bool) = true → a = b := by decide
  induction e with
  | con z => simp [E.ev, sn, E.pv]
  | var i =>
    show flp x i = sn (Nat.ble 4 i.val) * x i
    fin_cases i <;> simp [flp, sn]
  | «at» A i j => exact Data.par_ev A.pok i j x
  | add a b iha ihb =>
    have h' : (a.pc && b.pc && (Bool.rec (not b.pv) b.pv a.pv : Bool)) = true := h
    simp only [Bool.and_eq_true] at h'
    show a.ev (flp x) + b.ev (flp x) = sn a.pv * (a.ev x + b.ev x)
    rw [iha h'.1.1, ihb h'.1.2, hb _ _ h'.2]; ring
  | sub a b iha ihb =>
    have h' : (a.pc && b.pc && (Bool.rec (not b.pv) b.pv a.pv : Bool)) = true := h
    simp only [Bool.and_eq_true] at h'
    show a.ev (flp x) - b.ev (flp x) = sn a.pv * (a.ev x - b.ev x)
    rw [iha h'.1.1, ihb h'.1.2, hb _ _ h'.2]; ring
  | mul a b iha ihb =>
    have h' : (a.pc && b.pc) = true := h
    simp only [Bool.and_eq_true] at h'
    show a.ev (flp x) * b.ev (flp x) = sn (xor a.pv b.pv) * (a.ev x * b.ev x)
    rw [iha h'.1, ihb h'.2]
    cases a.pv <;> cases b.pv <;> simp [sn]
theorem flp_lit {R : Type*} [CommRing R] (a b c d e f g : R) : flp ![a, b, c, d, e, f, g] = ![a, b, c, d, -e, -f, -g] := by
  funext i; fin_cases i <;> simp [flp]
theorem E.zr_neg {e : E} (hp : e.pc = true) {D1 D2 : ℕ} {a c b : ℤ}
    (h : e.zr D1 D2 (a.natAbs, decide (a < 0)) (c.natAbs, decide (c < 0)) (b.natAbs, decide (b < 0)) = true) :
    e.zr D1 D2 ((-a).natAbs, decide (-a < 0)) ((-c).natAbs, decide (-c < 0)) ((-b).natAbs, decide (-b < 0)) = true := by
  have h1 := E.zr_iff h
  rw [← E.kv_eq _ _ rfl rfl] at h1
  have h2 := E.par_ev (mkPt D1 D2 (a.natAbs, decide (a < 0)) (c.natAbs, decide (c < 0)) (b.natAbs, decide (b < 0))).z e hp
  rw [h1, mul_zero] at h2
  have h3 : flp (mkPt D1 D2 (a.natAbs, decide (a < 0)) (c.natAbs, decide (c < 0)) (b.natAbs, decide (b < 0))).z =
      (mkPt D1 D2 ((-a).natAbs, decide (-a < 0)) ((-c).natAbs, decide (-c < 0)) ((-b).natAbs, decide (-b < 0))).z := by
    have q : ∀ z : ℤ, -sg z.natAbs (decide (z < 0)) = sg (-z).natAbs (decide (-z < 0)) := fun z => by rw [sg_z, sg_z]
    have e1 : ∀ s : Pt, s.z = ![Int.ofNat (Nat.shiftLeft 1 s.s0), Int.ofNat (Nat.shiftLeft 1 s.s1), Int.ofNat (Nat.shiftLeft 1 s.s2),
      Int.ofNat (Nat.shiftLeft 1 s.s3), sg s.a4 s.σ4, sg s.a5 s.σ5, sg s.a6 s.σ6] := fun s => rfl
    rw [e1, e1, flp_lit]
    simp only [mkPt, q]
  rw [h3, E.kv_eq _ _ rfl rfl] at h2
  unfold E.zr; rw [h2]; rfl
/-- Check of a list of values of `b`. -/
noncomputable def E.zl (e : E) (D1 D2 : ℕ) (a c : ℕ × Bool) (l : List (ℕ × Bool)) : Bool :=
  List.rec true (fun b _ ih => and (e.zr D1 D2 a c b) ih) l
theorem E.zl_mem {e : E} {D1 D2 a c l} (h : e.zl D1 D2 a c l = true) : ∀ b ∈ l, e.zr D1 D2 a c b = true := recAnd _ _ h
/-- Final form of the check: by parity it is enough to take `q ≥ 0`. -/
theorem E.sound' {e : E} {D1 D2 k : ℕ} (hk : 1 ≤ k) (hs : e.sz D1 D2 k = true) (hp : e.pc = true)
    (h : ∀ a c b : ℤ, 0 ≤ a → a ≤ 4 → c.natAbs ≤ 2 → b.natAbs ≤ k → 
      e.zr D1 D2 (a.natAbs, decide (a < 0)) (c.natAbs, decide (c < 0)) (b.natAbs, decide (b < 0)) = true)
    {R : Type*} [CommRing R] (x : Fin 7 → R) : e.ev x = 0 := by
  refine E.sound hk hs (fun a c b ha hc hb => ?_) x
  by_cases h0 : 0 ≤ a
  · exact h a c b h0 (by omega) hc hb
  · have := E.zr_neg hp (h (-a) (-c) (-b) (by omega) (by omega) (by omega) (by omega))
    simpa only [neg_neg] using this
end Ring5
