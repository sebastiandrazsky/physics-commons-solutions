import KerrSource.Analysis.CoreStatement

/-! # Evaluation of double power series -/

open scoped ContDiff

namespace KerrPerfectFluid

variable [Spin]

noncomputable section

namespace ExB

/-! Auxiliary facts -/

theorem Ev_mono_le {c x y : ℝ} (h1 : |x| ≤ c) (h2 : |y| ≤ c) (i j : ℕ) : |x ^ i * y ^ j| ≤ c ^ (i + j) := by
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  have hc : 0 ≤ c := (abs_nonneg x).trans h1
  gcongr

theorem Ev_term_le {c : ℝ} (a : Arr) {p : Pt} (h1 : |p.1| ≤ c) (h2 : |p.2| ≤ c) (q : ℕ × ℕ) :
    ‖a q * (p.1 ^ q.1 * p.2 ^ q.2)‖ ≤ |a q| * c ^ (q.1 + q.2) := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (Ev_mono_le h1 h2 _ _) (abs_nonneg _)

theorem ev_summable {c : ℝ} {a : Arr} (ha : WS c a) {p : Pt} (h1 : |p.1| ≤ c) (h2 : |p.2| ≤ c) :
    Summable fun q : ℕ × ℕ => a q * (p.1 ^ q.1 * p.2 ^ q.2) :=
  Summable.of_norm_bounded ha (Ev_term_le a h1 h2)

theorem ev_abs_le {c : ℝ} {a : Arr} (ha : WS c a) {p : Pt} (h1 : |p.1| ≤ c) (h2 : |p.2| ≤ c) : |ev a p| ≤ wn c a :=
  tsum_of_norm_bounded ha.hasSum (Ev_term_le a h1 h2)

theorem Ev_WS_mono {c c' : ℝ} (h0 : 0 ≤ c') (h : c' ≤ c) {a : Arr} (ha : WS c a) : WS c' a ∧ wn c' a ≤ wn c a := by
  have hle : ∀ q : ℕ × ℕ, |a q| * c' ^ (q.1 + q.2) ≤ |a q| * c ^ (q.1 + q.2) := fun q => by gcongr
  have hs : WS c' a := Summable.of_nonneg_of_le (fun q => by positivity) hle ha
  exact ⟨hs, Summable.tsum_le_tsum hle hs ha⟩

theorem Ev_wn_nonneg {c : ℝ} (h0 : 0 ≤ c) (a : Arr) : 0 ≤ wn c a := tsum_nonneg fun q => by positivity

theorem Ev_pow {c c' : ℝ} (h0 : 0 < c') (h : c' < c) (n : ℕ) : (n + 1) * c' ^ n ≤ c ^ (n + 1) / (c - c') := by
  rw [le_div_iff₀ (by linarith)]
  have key : ((n : ℝ) + 1) * c' ^ n * (c - c') ≤ c ^ (n + 1) - c' ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 0 ≤ ((n : ℝ) + 1) * c' ^ n * (c - c') := by
        have : 0 ≤ c - c' := by linarith
        positivity
      have h2 : c' * (((n : ℝ) + 1) * c' ^ n * (c - c')) ≤ c * (c ^ (n + 1) - c' ^ (n + 1)) :=
        mul_le_mul h.le ih h1 (h0.trans h).le
      push_cast
      calc ((n : ℝ) + 1 + 1) * c' ^ (n + 1) * (c - c')
          = c' * (((n : ℝ) + 1) * c' ^ n * (c - c')) + c' ^ (n + 1) * (c - c') := by ring
        _ ≤ c * (c ^ (n + 1) - c' ^ (n + 1)) + c' ^ (n + 1) * (c - c') := by linarith
        _ = _ := by ring
  have : 0 < c' ^ (n + 1) := by positivity
  linarith

theorem Ev_pow' {c c' : ℝ} (h0 : 0 < c') (h : c' < c) (i j : ℕ) :
    (i + 1) * c' ^ (i + j) ≤ c ^ (i + 1 + j) / (c - c') := by
  have h1 := Ev_pow h0 h (i + j)
  have h2 : ((i : ℝ) + 1) * c' ^ (i + j) ≤ (((i + j : ℕ) : ℝ) + 1) * c' ^ (i + j) := by
    push_cast
    have : 0 ≤ (j : ℝ) := by positivity
    gcongr
    linarith
  rw [show i + 1 + j = i + j + 1 by ring]
  exact h2.trans h1

/-- Shift along an injection, with a loss. -/
theorem Ev_shift {c c' : ℝ} (h0 : 0 < c') (h : c' < c) {a b : Arr} (ha : WS c a) {φ : ℕ × ℕ → ℕ × ℕ}
    (hφ : Function.Injective φ)
    (hb : ∀ q, |b q| * c' ^ (q.1 + q.2) ≤ |a (φ q)| * c ^ ((φ q).1 + (φ q).2) / (c - c')) :
    WS c' b ∧ wn c' b ≤ wn c a / (c - c') := by
  have hc : 0 < c := h0.trans h
  have hd : 0 < c - c' := by linarith
  have hs : Summable fun q => |a (φ q)| * c ^ ((φ q).1 + (φ q).2) := ha.comp_injective hφ
  have hs' := hs.div_const (c - c')
  have hw : WS c' b := Summable.of_nonneg_of_le (fun q => by positivity) hb hs'
  refine ⟨hw, (Summable.tsum_le_tsum hb hw hs').trans ?_⟩
  rw [tsum_div_const]
  have : ∑' q, |a (φ q)| * c ^ ((φ q).1 + (φ q).2) ≤ wn c a :=
    tsum_comp_le_tsum_of_inj ha (fun q => by positivity) hφ
  gcongr

theorem Dy_le {c c' : ℝ} (h0 : 0 < c') (h : c' < c) {a : Arr} (ha : WS c a) :
    WS c' (Dy a) ∧ wn c' (Dy a) ≤ wn c a / (c - c') := by
  refine Ev_shift h0 h ha (φ := fun q => (q.1 + 1, q.2)) (fun p q hpq => ?_) fun q => ?_
  · simp only [Prod.mk.injEq, add_left_inj] at hpq
    exact Prod.ext hpq.1 hpq.2
  · have h1 := mul_le_mul_of_nonneg_left (Ev_pow' h0 h q.1 q.2) (abs_nonneg (a (q.1 + 1, q.2)))
    have h2 : |Dy a q| = (q.1 + 1) * |a (q.1 + 1, q.2)| := by
      rw [Dy, abs_mul, abs_of_nonneg (by positivity)]
    rw [h2, mul_div_assoc]
    linarith

theorem Dz_le {c c' : ℝ} (h0 : 0 < c') (h : c' < c) {a : Arr} (ha : WS c a) :
    WS c' (Dz a) ∧ wn c' (Dz a) ≤ wn c a / (c - c') := by
  refine Ev_shift h0 h ha (φ := fun q => (q.1, q.2 + 1)) (fun p q hpq => ?_) fun q => ?_
  · simp only [Prod.mk.injEq, add_left_inj] at hpq
    exact Prod.ext hpq.1 hpq.2
  · have h1 := mul_le_mul_of_nonneg_left (Ev_pow' h0 h q.2 q.1) (abs_nonneg (a (q.1, q.2 + 1)))
    have h2 : |Dz a q| = (q.2 + 1) * |a (q.1, q.2 + 1)| := by
      rw [Dz, abs_mul, abs_of_nonneg (by positivity)]
    rw [h2, mul_div_assoc, add_comm q.1 q.2]
    rw [show q.1 + (q.2 + 1) = q.2 + 1 + q.1 by ring]
    linarith

theorem Ev_box (c : ℝ) : box c = Metric.ball (0 : ℝ × ℝ) c := by
  ext p
  simp [box, Prod.norm_def, Real.norm_eq_abs]

theorem Ev_isOpen_box (c : ℝ) : IsOpen (box c) := Ev_box c ▸ Metric.isOpen_ball

theorem Ev_box_exists {c : ℝ} {p : Pt} (hp : p ∈ box c) : ∃ c', 0 < c' ∧ c' < c ∧ p ∈ box c' := by
  have h : max |p.1| |p.2| < c := max_lt hp.1 hp.2
  obtain ⟨c', h1, h2⟩ := exists_between h
  exact ⟨c', ((abs_nonneg _).trans (le_max_left _ _)).trans_lt h1, h2, (le_max_left _ _).trans_lt h1,
    (le_max_right _ _).trans_lt h1⟩

theorem Ev_pow_pred {c c' : ℝ} (h0 : 0 < c') (h : c' < c) (i j : ℕ) :
    i * c' ^ (i - 1 + j) ≤ c ^ (i + j) / (c - c') := by
  have hd : 0 < c - c' := by linarith
  have hc : 0 < c := h0.trans h
  cases i with
  | zero => simp only [Nat.cast_zero, zero_mul]; positivity
  | succ n => push_cast; exact Ev_pow' h0 h n j

theorem hasFDerivAt_ev {c : ℝ} {a : Arr} (ha : WS c a) {p : Pt} (hp : p ∈ box c) :
    HasFDerivAt (ev a) (ev (Dy a) p • ContinuousLinearMap.fst ℝ ℝ ℝ + ev (Dz a) p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  obtain ⟨c', h0, h, hp'⟩ := Ev_box_exists hp
  have hd : 0 < c - c' := by linarith
  have hc : 0 < c := h0.trans h
  let f1 : ℕ × ℕ → Pt → ℝ := fun q x => a q * (q.1 * (x.1 ^ (q.1 - 1) * x.2 ^ q.2))
  let f2 : ℕ × ℕ → Pt → ℝ := fun q x => a q * (q.2 * (x.1 ^ q.1 * x.2 ^ (q.2 - 1)))
  have b1 : ∀ q, ∀ x ∈ box c', ‖f1 q x‖ ≤ |a q| * c ^ (q.1 + q.2) / (c - c') := by
    intro q x hx
    rw [Real.norm_eq_abs, abs_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (Ev_mono_le hx.1.le hx.2.le _ _) (by positivity)).trans (Ev_pow_pred h0 h _ _)
  have b2 : ∀ q, ∀ x ∈ box c', ‖f2 q x‖ ≤ |a q| * c ^ (q.1 + q.2) / (c - c') := by
    intro q x hx
    rw [Real.norm_eq_abs, abs_mul, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left (Ev_mono_le hx.1.le hx.2.le _ _) (by positivity)).trans ?_
    rw [add_comm q.1, add_comm q.1]
    exact Ev_pow_pred h0 h _ _
  have hu := ha.div_const (c - c')
  have s1 : Summable fun q => f1 q p := Summable.of_norm_bounded hu fun q => b1 q p hp'
  have s2 : Summable fun q => f2 q p := Summable.of_norm_bounded hu fun q => b2 q p hp'
  have e1 : ∑' q, f1 q p = ev (Dy a) p := by
    have hi : Function.Injective fun q : ℕ × ℕ => (q.1 + 1, q.2) := fun p q hpq => by
      simp only [Prod.mk.injEq, add_left_inj] at hpq
      exact Prod.ext hpq.1 hpq.2
    rw [ev, ← hi.tsum_eq]
    · refine tsum_congr fun q => ?_
      simp only [f1, Dy, Nat.add_sub_cancel]
      push_cast; ring
    · rintro ⟨i, j⟩ hq
      cases i with
      | zero => simp [f1] at hq
      | succ i => exact ⟨(i, j), rfl⟩
  have e2 : ∑' q, f2 q p = ev (Dz a) p := by
    have hi : Function.Injective fun q : ℕ × ℕ => (q.1, q.2 + 1) := fun p q hpq => by
      simp only [Prod.mk.injEq, add_left_inj] at hpq
      exact Prod.ext hpq.1 hpq.2
    rw [ev, ← hi.tsum_eq]
    · refine tsum_congr fun q => ?_
      simp only [f2, Dz, Nat.add_sub_cancel]
      push_cast; ring
    · rintro ⟨i, j⟩ hq
      cases j with
      | zero => simp [f2] at hq
      | succ j => exact ⟨(i, j), rfl⟩
  have key := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (f := fun q (x : Pt) => a q * (x.1 ^ q.1 * x.2 ^ q.2))
    (f' := fun q x => f1 q x • ContinuousLinearMap.fst ℝ ℝ ℝ + f2 q x • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (hu.add hu) (Ev_isOpen_box c') (by rw [Ev_box]; exact (convex_ball _ _).isPreconnected)
    (fun q x _ => ?_) (fun q x hx => ?_) hp' (ev_summable ha hp.1.le hp.2.le) hp'
  · rw [Summable.tsum_add (s1.smul_const _) (s2.smul_const _), s1.tsum_smul_const, s2.tsum_smul_const, e1, e2] at key
    exact key
  · have h1 : HasFDerivAt (fun x : Pt => x.1 ^ q.1) ((q.1 * x.1 ^ (q.1 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
      (hasDerivAt_pow q.1 x.1).comp_hasFDerivAt x hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : Pt => x.2 ^ q.2) ((q.2 * x.2 ^ (q.2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
      (hasDerivAt_pow q.2 x.2).comp_hasFDerivAt x hasFDerivAt_snd
    refine ((h1.mul h2).const_mul (a q)).congr_fderiv ?_
    simp only [f1, f2]
    module
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans (b1 q x hx)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans (b2 q x hx)

theorem dy_ev {c : ℝ} {a : Arr} (ha : WS c a) {p : Pt} (hp : p ∈ box c) : dy (ev a) p = ev (Dy a) p := by
  simp [dy, (hasFDerivAt_ev ha hp).fderiv]

theorem dz_ev {c : ℝ} {a : Arr} (ha : WS c a) {p : Pt} (hp : p ∈ box c) : dz (ev a) p = ev (Dz a) p := by
  simp [dz, (hasFDerivAt_ev ha hp).fderiv]

/-- Summable on all smaller boxes; closed under `Dy`, `Dz`. -/
def Ev_loc (c : ℝ) (a : Arr) : Prop := ∀ c', 0 < c' → c' < c → WS c' a

theorem Ev_loc_of {c : ℝ} {a : Arr} (ha : WS c a) : Ev_loc c a := fun _ h0 h => (Ev_WS_mono h0.le h.le ha).1

theorem Ev_loc_D {c : ℝ} {a : Arr} (ha : Ev_loc c a) : Ev_loc c (Dy a) ∧ Ev_loc c (Dz a) := by
  constructor <;> intro c' h0 h <;> obtain ⟨c'', h1, h2⟩ := exists_between h
  · exact (Dy_le h0 h1 (ha c'' (h0.trans h1) h2)).1
  · exact (Dz_le h0 h1 (ha c'' (h0.trans h1) h2)).1

theorem Ev_loc_fderiv {c : ℝ} {a : Arr} (ha : Ev_loc c a) {p : Pt} (hp : p ∈ box c) :
    HasFDerivAt (ev a) (ev (Dy a) p • ContinuousLinearMap.fst ℝ ℝ ℝ + ev (Dz a) p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  obtain ⟨c', h0, h, hp'⟩ := Ev_box_exists hp
  exact hasFDerivAt_ev (ha c' h0 h) hp'

theorem Ev_contDiffOn_nat {c : ℝ} (n : ℕ) : ∀ a : Arr, Ev_loc c a → ContDiffOn ℝ n (ev a) (box c) := by
  have hd : ∀ a : Arr, Ev_loc c a → DifferentiableOn ℝ (ev a) (box c) := fun a ha p hp =>
    (Ev_loc_fderiv ha hp).differentiableAt.differentiableWithinAt
  induction n with
  | zero => intro a ha; simpa using (hd a ha).continuousOn
  | succ n ih =>
    intro a ha
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen (Ev_isOpen_box c)]
    refine ⟨hd a ha, fun h => absurd h (by simp), ?_⟩
    refine ContDiffOn.congr (f := fun p => ev (Dy a) p • ContinuousLinearMap.fst ℝ ℝ ℝ
      + ev (Dz a) p • ContinuousLinearMap.snd ℝ ℝ ℝ) ?_ fun p hp => (Ev_loc_fderiv ha hp).fderiv
    exact ((ih _ (Ev_loc_D ha).1).smul contDiffOn_const).add ((ih _ (Ev_loc_D ha).2).smul contDiffOn_const)

theorem contDiffOn_ev {c : ℝ} {a : Arr} (ha : WS c a) : ContDiffOn ℝ ∞ (ev a) (box c) :=
  contDiffOn_infty.2 fun n => Ev_contDiffOn_nat n a (Ev_loc_of ha)

end ExB

end

end KerrPerfectFluid
