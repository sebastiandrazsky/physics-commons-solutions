import KerrSource.Core.Formal.Dirichlet
import KerrSource.Core.Formal.OneMode

/-! # The two laws from the overdetermined data -/

open Polynomial

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

namespace ModeAlg

noncomputable section

/-! ## The leading mode of a product -/

/-- No mode above `n`; the mode `n` has the coefficients `T`. -/
def Top (n : ℕ) (F : FR) (T : PowerSeries ℝ) : Prop :=
  (∀ a b, b + 2 * n < a → cf F a b = 0) ∧ ∀ i, cf F (i + 2 * n) i = PowerSeries.coeff i T

theorem Top.mul {m n : ℕ} {F G : FR} {A B : PowerSeries ℝ} (hF : Top m F A) (hG : Top n G B) : Top (m + n) (F * G) (A * B) := by
  refine ⟨fun a b h => ?_, fun i => ?_⟩
  · rw [cf_mul]
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => ?_
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    by_cases h3 : p.1 + 2 * m < q.1
    · rw [hF.1 _ _ h3, zero_mul]
    · rw [hG.1 _ _ (by omega), mul_zero]
  · rw [cf_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [Finset.sum_eq_single (p.1 + 2 * m, p.2 + 2 * n)]
    · rw [hF.2, hG.2]
    · intro q hq hn
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      by_cases h3 : p.1 + 2 * m < q.1
      · rw [hF.1 _ _ h3, zero_mul]
      · by_cases h4 : p.2 + 2 * n < q.2
        · rw [hG.1 _ _ h4, mul_zero]
        · exact absurd (Prod.ext (by show q.1 = p.1 + 2 * m; omega) (by show q.2 = p.2 + 2 * n; omega)) hn
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by show p.1 + 2 * m + (p.2 + 2 * n) = _; omega)) h

theorem Top.one : Top 0 1 1 := by
  have h : ∀ a b, cf (1 : FR) a b = if a = 0 ∧ b = 0 then 1 else 0 := fun a b => by rw [← cf_alg, map_one]
  refine ⟨fun a b hab => by rw [h, ite_eq_right (by omega)], fun i => ?_⟩
  rw [h, PowerSeries.coeff_one]; simp

theorem Top.pow {F : FR} {A : PowerSeries ℝ} (h : Top 1 F A) (n : ℕ) : Top n (F ^ n) (A ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Top.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem cf_yF (a b : ℕ) : cf yF.1 a b = -(1 / 4) * (if a = 2 ∧ b = 0 then 1 else 0) + 1 / 2 * (if a = 1 ∧ b = 1 then 1 else 0)
    - 1 / 4 * (if a = 0 ∧ b = 2 then 1 else 0) := by
  have h : yF = (-1 / 4 : ℝ) • (ze * ze - ze * et - et * ze + et * et) := by unfold yF; congr 1; ring
  have h2 : cf yF.1 a b = -1 / 4 * (cf (ze * ze).1 a b - cf (ze * et).1 a b - cf (et * ze).1 a b + cf (et * et).1 a b) := by
    rw [h]
    show cf ((-1 / 4 : ℝ) • ((ze * ze).1 - (ze * et).1 - (et * ze).1 + (et * et).1)) a b = _
    rw [cf_smul, cf_add, cf_sub, cf_sub]
  rw [h2, cf_ze_mul', cf_ze_mul', cf_et_mul', cf_et_mul', cf_ze, cf_et, cf_ze, cf_et]
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> simp <;> norm_num

theorem yF_sym : Sym yF := by
  refine ⟨fun a b => ?_, fun a b h => ?_⟩
  · rw [cf_yF, cf_yF]; simp only [and_comm]; ring
  · rw [Nat.odd_iff] at h
    rw [cf_yF, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring

theorem Top.yF : Top 1 yF.1 (PowerSeries.C (-1 / 4 : ℝ)) := by
  refine ⟨fun a b h => ?_, fun i => ?_⟩
  · rw [cf_yF, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · rw [cf_yF, PowerSeries.coeff_C]
    by_cases h : i = 0
    · subst h; norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]; ring

theorem Top.rad {F : FR} (h : ∀ a b, a ≠ b → cf F a b = 0) : Top 0 F (PowerSeries.mk fun i => cf F i i) :=
  ⟨fun a b hab => h a b (by omega), fun i => by simp⟩

theorem rad_sym {F : Fld} (h : ∀ a b, a ≠ b → cf F.1 a b = 0) : Sym F :=
  ⟨fun a b => by
    by_cases hab : a = b
    · rw [hab]
    · rw [h a b hab, h b a (Ne.symm hab)], fun a b hab => h a b (by rintro rfl; rw [Nat.odd_iff] at hab; omega)⟩

/-- Powers of a series. -/
theorem pow_ent {G : ℕ → ℝ} (hG : Ent G) (m : ℕ) : Ent (fun i => PowerSeries.coeff i ((PowerSeries.mk G) ^ m)) ∧
    (∀ x, ExB.ev1 (fun i => PowerSeries.coeff i ((PowerSeries.mk G) ^ m)) x = ExB.ev1 G x ^ m) ∧
    ∀ i, PowerSeries.coeff i ((PowerSeries.mk G) ^ (m + 1)) = cv G (fun i => PowerSeries.coeff i ((PowerSeries.mk G) ^ m)) i := by
  have h3 : ∀ m i, PowerSeries.coeff i ((PowerSeries.mk G) ^ (m + 1)) = cv G (fun i => PowerSeries.coeff i ((PowerSeries.mk G) ^ m)) i :=
    fun m i => by rw [pow_succ', PowerSeries.coeff_mul]; simp [cv]
  suffices H : Ent (fun i => PowerSeries.coeff i ((PowerSeries.mk G) ^ m)) ∧
    ∀ x, ExB.ev1 (fun i => PowerSeries.coeff i ((PowerSeries.mk G) ^ m)) x = ExB.ev1 G x ^ m from ⟨H.1, H.2, h3 m⟩
  induction m with
  | zero =>
    have e : (fun i => PowerSeries.coeff i ((PowerSeries.mk G) ^ 0)) = fun i => if i = 0 then (1:ℝ) else 0 := by
      funext i; rw [pow_zero, PowerSeries.coeff_one]
    rw [e]
    refine ⟨Ent.fin 1 fun i hi => ite_eq_right (by omega), fun x => ?_⟩
    unfold ExB.ev1
    rw [tsum_eq_single 0 fun i hi => by simp [hi]]; simp
  | succ m ih =>
    have e : (fun i => PowerSeries.coeff i ((PowerSeries.mk G) ^ (m + 1))) = cv G (fun i => PowerSeries.coeff i ((PowerSeries.mk G) ^ m)) :=
      funext (h3 m)
    rw [e]
    exact ⟨hG.cv ih.1, fun x => by rw [ev_cv hG ih.1, ih.2, pow_succ']⟩

/-! ## Downward induction for the coupled problem -/

theorem mode_split {M m : ℕ} (hm : m ≤ M) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.range (M + 1), f n = f m + ∑ n ∈ (Finset.range (M + 1)).erase m, f n :=
  (Finset.add_sum_erase _ _ (Finset.mem_range.2 (by omega))).symm

theorem laws_core {t : ℝ} (ht : Analytic.IsT1 t) (M : ℕ) (P Q : ℕ → Fld) (G : ℕ → ℝ) (hG : Ent G)
    (hGv : ∀ ρ, ∑' i, G i * ρ ^ i = Analytic.G t ρ) (Mm : ℕ → ℕ → ℝ) (hM : ∀ m, Ent (Mm m))
    (hMv : ∀ m ρ, ∑' i, Mm m i * ρ ^ i = Analytic.G t ρ ^ m) (p q : ℕ → ℝ) (hp : ∀ m, p m ≠ 0) (hq : ∀ m, q m ≠ 0)
    (P0 : ∀ n m, n < m → ∀ i, md (P n).1 m i = 0) (Q0 : ∀ n m, n < m → ∀ i, md (Q n).1 m i = 0)
    (P1 : ∀ m i, md (P m).1 m i = p m * cv G (Mm m) i) (Q1 : ∀ m i, md (Q m).1 m i = q m * Mm m i)
    (S1 S2 : Fld) (v1 v2 v3 : ℕ → ℝ) :
    ∃ f : ℕ → (ℕ → ℝ) × (ℕ → ℝ) × ℝ × ℝ, (∀ k, M < k → f k = (fun _ => 0, fun _ => 0, 0, 0)) ∧ ∀ m, m ≤ M →
      Ent (f m).1 ∧ Ent (f m).2.1 ∧
      (∀ i : ℕ, 4 * ((i:ℝ) + 1) * (i + 2 * m + 5 / 2) * (f m).1 (i + 1)
        - 12 * ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * (f (m + 1 + j)).1 (i - j) + Analytic.lam t ^ 2 * (f m).1 i
        + Analytic.lam t * ∑ n ∈ Finset.range (M + 1), ((n:ℝ) + 2) * (f n).2.2.1 * md (P n).1 m i
        - ∑ n ∈ Finset.range (M + 1), (f n).2.2.2 * md (Q n).1 m i = md S1.1 m i) ∧
      (∀ i : ℕ, 4 * ((i:ℝ) + 1) * (i + 2 * m + 5 / 2) * (f m).2.1 (i + 1)
        - 12 * ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * (f (m + 1 + j)).2.1 (i - j) - 12 * Analytic.lam t * (f m).1 i
        - 12 * ∑ n ∈ Finset.range (M + 1), (f n).2.2.1 * md (P n).1 m i = md S2.1 m i) ∧
      ∑' i, (f m).1 i = 0 ∧ ∑' i : ℕ, (i:ℝ) * (f m).1 i = v1 m ∧ ∑' i, (f m).2.1 i = v2 m ∧ ∑' i : ℕ, (i:ℝ) * (f m).2.1 i = v3 m := by
  refine down M _ _ ?_ ?_
  · intro m f f' h
    have e := h m le_rfl
    have a1 : ∀ i, ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * (f (m + 1 + j)).1 (i - j) =
        ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * (f' (m + 1 + j)).1 (i - j) := fun i =>
      Finset.sum_congr rfl fun j _ => by rw [h (m + 1 + j) (by omega)]
    have a2 : ∀ i, ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * (f (m + 1 + j)).2.1 (i - j) =
        ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * (f' (m + 1 + j)).2.1 (i - j) := fun i =>
      Finset.sum_congr rfl fun j _ => by rw [h (m + 1 + j) (by omega)]
    have a3 : ∀ i, ∑ n ∈ Finset.range (M + 1), ((n:ℝ) + 2) * (f n).2.2.1 * md (P n).1 m i =
        ∑ n ∈ Finset.range (M + 1), ((n:ℝ) + 2) * (f' n).2.2.1 * md (P n).1 m i := fun i =>
      Finset.sum_congr rfl fun n _ => by
        rcases Nat.lt_or_ge n m with h1 | h1
        · rw [P0 n m h1, mul_zero, mul_zero]
        · rw [h n h1]
    have a4 : ∀ i, ∑ n ∈ Finset.range (M + 1), (f n).2.2.2 * md (Q n).1 m i =
        ∑ n ∈ Finset.range (M + 1), (f' n).2.2.2 * md (Q n).1 m i := fun i =>
      Finset.sum_congr rfl fun n _ => by
        rcases Nat.lt_or_ge n m with h1 | h1
        · rw [Q0 n m h1, mul_zero, mul_zero]
        · rw [h n h1]
    have a5 : ∀ i, ∑ n ∈ Finset.range (M + 1), (f n).2.2.1 * md (P n).1 m i =
        ∑ n ∈ Finset.range (M + 1), (f' n).2.2.1 * md (P n).1 m i := fun i =>
      Finset.sum_congr rfl fun n _ => by
        rcases Nat.lt_or_ge n m with h1 | h1
        · rw [P0 n m h1, mul_zero, mul_zero]
        · rw [h n h1]
    simp only [a1, a2, a3, a4, a5, e]
    exact id
  · intro m hm f hf f0
    have gE : ∀ k, m < k → Ent (f k).1 := fun k hk => by
      rcases Nat.lt_or_ge M k with h | h
      · rw [f0 k h]; exact Ent.zero
      · exact (hf k hk h).1
    have aE : ∀ k, m < k → Ent (f k).2.1 := fun k hk => by
      rcases Nat.lt_or_ge M k with h | h
      · rw [f0 k h]; exact Ent.zero
      · exact (hf k hk h).2.1
    set l := Analytic.lam t with hl
    let K1 : ℕ → ℝ := fun i => md S1.1 m i + 12 * ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * (f (m + 1 + j)).1 (i - j)
      + ((-l) * ∑ n ∈ (Finset.range (M + 1)).erase m, ((n:ℝ) + 2) * (f n).2.2.1 * md (P n).1 m i
        + ∑ n ∈ (Finset.range (M + 1)).erase m, (f n).2.2.2 * md (Q n).1 m i)
    let K2 : ℕ → ℝ := fun i => md S2.1 m i + 12 * ∑ j ∈ Finset.range (i + 1), ((m:ℝ) + 1 + j) * (f (m + 1 + j)).2.1 (i - j)
      + 12 * ∑ n ∈ (Finset.range (M + 1)).erase m, (f n).2.2.1 * md (P n).1 m i
    have K1E : Ent K1 := ((ent_md S1.2 m).add (Ent.smul _ (Ent.tri (h := fun j i => ((m:ℝ) + 1 + j) * (f (m + 1 + j)).1 i) M
        (fun j hj i => by rw [f0 _ (by omega), mul_zero]) fun j => (gE _ (by omega)).smul _))).add
      (((Ent.sum _ fun n _ => (ent_md (P n).2 m).smul _).smul _).add (Ent.sum _ fun n _ => (ent_md (Q n).2 m).smul _))
    have K2E : Ent K2 := ((ent_md S2.2 m).add (Ent.smul _ (Ent.tri (h := fun j i => ((m:ℝ) + 1 + j) * (f (m + 1 + j)).2.1 i) M
        (fun j hj i => by rw [f0 _ (by omega), mul_zero]) fun j => (aE _ (by omega)).smul _))).add
      ((Ent.sum _ fun n _ => (ent_md (P n).2 m).smul _).smul _)
    obtain ⟨g, a, E, β, c1, c2, c3, c4, c5, c6, c7, c8⟩ := mode_solve ht m K1 K2 K1E K2E G hG hGv (Mm m) (hM m) (hMv m) (v1 m) (v2 m) (v3 m)
    refine ⟨(g, a, E / p m, β / q m), ?_⟩
    have hu : ∀ j, Function.update f m (g, a, E / p m, β / q m) (m + 1 + j) = f (m + 1 + j) := fun j => Function.update_of_ne (by omega) _ _
    have hn : ∀ n ∈ (Finset.range (M + 1)).erase m, Function.update f m (g, a, E / p m, β / q m) n = f n := fun n h =>
      Function.update_of_ne (Finset.ne_of_mem_erase h) _ _
    have b1 : ∀ i, ∑ n ∈ (Finset.range (M + 1)).erase m, ((n:ℝ) + 2) * (Function.update f m (g, a, E / p m, β / q m) n).2.2.1 * md (P n).1 m i =
        ∑ n ∈ (Finset.range (M + 1)).erase m, ((n:ℝ) + 2) * (f n).2.2.1 * md (P n).1 m i := fun i =>
      Finset.sum_congr rfl fun n h => by rw [hn n h]
    have b2 : ∀ i, ∑ n ∈ (Finset.range (M + 1)).erase m, (Function.update f m (g, a, E / p m, β / q m) n).2.2.2 * md (Q n).1 m i =
        ∑ n ∈ (Finset.range (M + 1)).erase m, (f n).2.2.2 * md (Q n).1 m i := fun i =>
      Finset.sum_congr rfl fun n h => by rw [hn n h]
    have b3 : ∀ i, ∑ n ∈ (Finset.range (M + 1)).erase m, (Function.update f m (g, a, E / p m, β / q m) n).2.2.1 * md (P n).1 m i =
        ∑ n ∈ (Finset.range (M + 1)).erase m, (f n).2.2.1 * md (P n).1 m i := fun i =>
      Finset.sum_congr rfl fun n h => by rw [hn n h]
    simp only [hu, Function.update_self]
    refine ⟨c1, c2, fun i => ?_, fun i => ?_, c5, c6, c7, c8⟩
    · have h3 := c3 i
      rw [mode_split hm, mode_split hm, b1, b2]
      simp only [Function.update_self, P1, Q1]
      have e1 : ((m:ℝ) + 2) * (E / p m) * (p m * cv G (Mm m) i) = (m + 2) * E * cv G (Mm m) i := by field_simp [hp m]
      have e2 : β / q m * (q m * Mm m i) = β * Mm m i := by field_simp [hq m]
      rw [e1, e2]
      simp only [K1] at h3
      unfold cv
      linear_combination h3
    · have h3 := c4 i
      rw [mode_split hm, b3]
      simp only [Function.update_self, P1]
      have e1 : E / p m * (p m * cv G (Mm m) i) = E * cv G (Mm m) i := by field_simp [hp m]
      rw [e1]
      simp only [K2] at h3
      unfold cv
      linear_combination h3

/-- `md` as a linear map. -/
def mdL (m i : ℕ) : Fld →ₗ[ℝ] ℝ where
  toFun F := md F.1 m i
  map_add' _ _ := cf_add _ _ _ _
  map_smul' _ _ := cf_smul _ _ _ _
theorem mdL_def (m i : ℕ) (F : Fld) : md F.1 m i = mdL m i F := rfl

theorem laws_fld {t : ℝ} (ht : Analytic.IsT1 t) (M : ℕ) (P Q : ℕ → Fld) (hPs : ∀ n, Sym (P n)) (hQs : ∀ n, Sym (Q n)) (G : ℕ → ℝ) (hG : Ent G)
    (hGv : ∀ ρ, ∑' i, G i * ρ ^ i = Analytic.G t ρ) (Mm : ℕ → ℕ → ℝ) (hM : ∀ m, Ent (Mm m))
    (hMv : ∀ m ρ, ∑' i, Mm m i * ρ ^ i = Analytic.G t ρ ^ m) (p q : ℕ → ℝ) (hp : ∀ m, p m ≠ 0) (hq : ∀ m, q m ≠ 0)
    (P0 : ∀ n m, n < m → ∀ i, md (P n).1 m i = 0) (Q0 : ∀ n m, n < m → ∀ i, md (Q n).1 m i = 0)
    (P1 : ∀ m i, md (P m).1 m i = p m * cv G (Mm m) i) (Q1 : ∀ m i, md (Q m).1 m i = q m * Mm m i)
    (S1 S2 : Fld) (h1 : Sym S1) (h2 : Sym S2) (h1M : ∀ m, M < m → ∀ i, md S1.1 m i = 0) (h2M : ∀ m, M < m → ∀ i, md S2.1 m i = 0)
    (v1 v2 v3 : ℕ → ℝ) (hv1 : ∀ m, M < m → v1 m = 0) (hv2 : ∀ m, M < m → v2 m = 0) (hv3 : ∀ m, M < m → v3 m = 0) :
    ∃ (dc da : Fld) (E be : ℕ → ℝ), Sym dc ∧ Sym da ∧ (∀ m, ∑' i, md dc.1 m i = 0 ∧ ∑' i : ℕ, (i:ℝ) * md dc.1 m i = v1 m ∧
        ∑' i, md da.1 m i = v2 m ∧ ∑' i : ℕ, (i:ℝ) * md da.1 m i = v3 m) ∧
      La 5 dc + (Analytic.lam t ^ 2) • dc + (Analytic.lam t) • ∑ n ∈ Finset.range (M + 1), (((n:ℝ) + 2) * E n) • P n
        - ∑ n ∈ Finset.range (M + 1), be n • Q n = S1 ∧
      La 5 da - (12 * Analytic.lam t) • dc - (12:ℝ) • ∑ n ∈ Finset.range (M + 1), E n • P n = S2 := by
  obtain ⟨f, f0, hf⟩ := laws_core ht M P Q G hG hGv Mm hM hMv p q hp hq P0 Q0 P1 Q1 S1 S2 v1 v2 v3
  have gE : ∀ m, Ent (f m).1 := fun m => by
    rcases Nat.lt_or_ge M m with h | h
    · rw [f0 m h]; exact Ent.zero
    · exact (hf m h).1
  have aE : ∀ m, Ent (f m).2.1 := fun m => by
    rcases Nat.lt_or_ge M m with h | h
    · rw [f0 m h]; exact Ent.zero
    · exact (hf m h).2.1
  have F1 : FinE (mkS fun m => (f m).1) := mkS_fin (M := M) (fun m hm i => by rw [f0 m hm]) gE
  have F2 : FinE (mkS fun m => (f m).2.1) := mkS_fin (M := M) (fun m hm i => by rw [f0 m hm]) aE
  have s1 := mkS_sym F1
  have s2 := mkS_sym F2
  have sP : ∀ c : ℕ → ℝ, Sym (∑ n ∈ Finset.range (M + 1), c n • P n) := fun c => symA.sum_mem fun n _ => symA.smul_mem (hPs n) _
  have sQ : ∀ c : ℕ → ℝ, Sym (∑ n ∈ Finset.range (M + 1), c n • Q n) := fun c => symA.sum_mem fun n _ => symA.smul_mem (hQs n) _
  have m1 : ∀ m i, mdL m i ⟨_, F1⟩ = (f m).1 i := fun m i => md_mkS (fun m => (f m).1) m i
  have m2 : ∀ m i, mdL m i ⟨_, F2⟩ = (f m).2.1 i := fun m i => md_mkS (fun m => (f m).2.1) m i
  refine ⟨⟨_, F1⟩, ⟨_, F2⟩, fun n => (f n).2.2.1, fun n => (f n).2.2.2, s1, s2, fun m => ?_, ?_, ?_⟩
  · simp only [md_mkS]
    rcases Nat.lt_or_ge M m with h | h
    · rw [f0 m h, hv1 m h, hv2 m h, hv3 m h]; simp
    · exact (hf m h).2.2.2.2
  · refine sym_ext (symA.sub_mem (symA.add_mem (symA.add_mem (La_sym 5 s1) (symA.smul_mem s1 _)) (symA.smul_mem (sP _) _)) (sQ _)) h1 fun m i => ?_
    rw [mdL_def, map_sub, map_add, map_add, map_smul, map_smul, map_sum, map_sum, ← mdL_def, La_md 5 s1]
    simp only [map_smul, smul_eq_mul, mdL_def, m1]
    simp only [← mdL_def, md_mkS]
    rcases Nat.lt_or_ge M m with h | h
    · rw [h1M m h, f0 m h, Finset.sum_eq_zero fun j _ => by rw [f0 _ (by omega)]; ring,
        Finset.sum_eq_zero fun n hn => by rw [P0 n m (by have := Finset.mem_range.1 hn; omega)]; ring,
        Finset.sum_eq_zero fun n hn => by rw [Q0 n m (by have := Finset.mem_range.1 hn; omega)]; ring]
      ring
    · rw [← (hf m h).2.2.1 i]; push_cast; ring
  · refine sym_ext (symA.sub_mem (symA.sub_mem (La_sym 5 s2) (symA.smul_mem s1 _)) (symA.smul_mem (sP _) _)) h2 fun m i => ?_
    rw [mdL_def, map_sub, map_sub, map_smul, map_smul, map_sum, ← mdL_def, La_md 5 s2]
    simp only [map_smul, smul_eq_mul, mdL_def, m1]
    simp only [← mdL_def, md_mkS]
    rcases Nat.lt_or_ge M m with h | h
    · rw [h2M m h, f0 m h, Finset.sum_eq_zero fun j _ => by rw [f0 _ (by omega)]; ring,
        Finset.sum_eq_zero fun n hn => by rw [P0 n m (by have := Finset.mem_range.1 hn; omega)]; ring]
      ring
    · rw [← (hf m h).2.2.2.1 i]; push_cast; ring

theorem scl_coeff (c : ℕ → ℝ) (p : ℝ[X]) (k : ℕ) : (scl c p).coeff k = c k * p.coeff k := by
  unfold scl
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : k ∈ p.support
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, Polynomial.notMem_support_iff.1 h, mul_zero]

theorem scl_sum (c e : ℕ → ℝ) (s : Finset ℕ) : scl c (∑ n ∈ s, monomial n (e n)) = ∑ n ∈ s, monomial n (c n * e n) := by
  ext k
  rw [scl_coeff, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  split <;> simp

theorem aeval_mono (x : Fld) (e : ℕ → ℝ) (s : Finset ℕ) : aeval x (∑ n ∈ s, monomial n (e n)) = ∑ n ∈ s, e n • x ^ n := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [aeval_monomial, Algebra.smul_def]

/-- Values of `F` and `V F` on `S` from the modes. -/
theorem vals_of_modes {F : Fld} (h : Sym F) {x y : ℤ → ℝ} (hx : Ev x) (hy : ∀ d, y d - y (-d) = -d * x d) (hy' : ∀ d, Odd d → y d = 0)
    (h1 : ∀ m : ℕ, ∑' i, md F.1 m i = x (2 * m)) (h2 : ∀ m : ℕ, ∑' i : ℕ, (i:ℝ) * md F.1 m i = y (2 * m)) :
    (∀ d, rL d F = x d) ∧ ∀ d, rL d (V F) = y d := by
  refine ⟨ev_eq (ev_sym h) hx fun m => (rL_md h m).trans (h1 m), fun d => ?_⟩
  rcases Int.even_or_odd d with hd | hd
  · obtain ⟨r, rfl⟩ := hd
    obtain ⟨n, rfl | rfl⟩ := r.eq_nat_or_neg
    · rw [← two_mul, rL_V h, h2]
    · rw [show -(n:ℤ) + -n = -(2 * n) by ring, rL_V', h2, h1]
      have := hy (2 * n)
      push_cast at this
      linarith
  · rw [(rL_odd h hd).2, hy' d hd]

/-- The two laws, in terms of `rL`. -/
theorem laws_solve {t : ℝ} (ht : Analytic.IsT1 t) (ch : Fld) (hr : ∀ a b, a ≠ b → cf ch.1 a b = 0)
    (hv : ∀ ρ, ∑' a, cf ch.1 a a * ρ ^ a = Analytic.Amp t * Analytic.G t ρ) (S1 S2 ψ φ2 ψ2 : Fld) (h1 : Sym S1) (h2 : Sym S2)
    (hψ : Ev fun d => rL d ψ) (hφ : Ev fun d => rL d φ2) (hp : ∀ d, rL d ψ2 - rL (-d) ψ2 = -d * rL d φ2) (hp' : ∀ d, Odd d → rL d ψ2 = 0) :
    ∃ (dc da : Fld) (E be : ℝ[X]), Sym dc ∧ Sym da ∧ (∀ d, rL d dc = 0) ∧ (∀ d, rL d (V dc) = rL d ψ) ∧ (∀ d, rL d da = rL d φ2) ∧
      (∀ d, rL d (V da) = rL d ψ2) ∧
      La 5 dc + (Analytic.lam t ^ 2) • dc + (Analytic.lam t) • (ch * aeval (yF * ch) (scl (fun n => n + 2) E)) - aeval (yF * ch) be = S1 ∧
      La 5 da - (12 * Analytic.lam t) • dc - (12:ℝ) • (ch * aeval (yF * ch) E) = S2 := by
  have hl : 0 < Analytic.lam t := mul_pos two_pos (Real.sqrt_pos.2 ht.1)
  set A := Analytic.Amp t with hAd
  have hA : 0 < A := by rw [hAd]; unfold Analytic.Amp; positivity
  set c : ℕ → ℝ := fun i => cf ch.1 i i with hc
  have cE : Ent c := ent_md ch.2 0
  set G : ℕ → ℝ := fun i => A⁻¹ * c i with hG
  have GE : Ent G := cE.smul _
  have Gv : ∀ ρ, ∑' i, G i * ρ ^ i = Analytic.G t ρ := fun ρ => by
    have h3 : ∀ i, G i * ρ ^ i = A⁻¹ * (cf ch.1 i i * ρ ^ i) := fun i => by simp only [hG, hc]; ring
    rw [tsum_congr h3, tsum_mul_left, hv]; field_simp
  have cG : PowerSeries.mk c = PowerSeries.C A * PowerSeries.mk G := by
    ext i; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]; simp only [hG]; field_simp
  set Mm : ℕ → ℕ → ℝ := fun m i => PowerSeries.coeff i ((PowerSeries.mk G) ^ m) with hMm
  have sch : Sym ch := rad_sym hr
  have ss : yF * ch ∈ symA := symA.mul_mem yF_sym sch
  set s := yF * ch with hs
  have T1 : Top 1 s.1 (PowerSeries.C (-1 / 4 : ℝ) * PowerSeries.mk c) := Top.yF.mul (Top.rad hr)
  set q : ℕ → ℝ := fun n => (-1 / 4 * A) ^ n with hq
  have Tq : ∀ n, (PowerSeries.C (-1 / 4 : ℝ) * PowerSeries.mk c) ^ n = PowerSeries.C (q n) * PowerSeries.mk G ^ n := fun n => by
    rw [cG, ← mul_assoc, ← map_mul, mul_pow, ← map_pow]
  have T2 : ∀ n, Top n (s ^ n).1 (PowerSeries.C (q n) * PowerSeries.mk G ^ n) := fun n => by
    rw [← Tq]; exact T1.pow n
  have T3 : ∀ n, Top n (ch * s ^ n).1 (PowerSeries.C (A * q n) * PowerSeries.mk G ^ (n + 1)) := fun n => by
    have h3 := (Top.rad hr).mul (T2 n)
    rw [zero_add] at h3
    have e : PowerSeries.C (A * q n) * PowerSeries.mk G ^ (n + 1) = PowerSeries.mk (fun i => cf ch.1 i i) * (PowerSeries.C (q n) * PowerSeries.mk G ^ n) := by
      rw [show (PowerSeries.mk fun i => cf ch.1 i i) = PowerSeries.C A * PowerSeries.mk G from cG, map_mul, pow_succ]; ring
    rw [e]; exact h3
  have hz : ∀ n m, n < m → ∀ {F : Fld} {T : PowerSeries ℝ}, Top n F.1 T → ∀ i, md F.1 m i = 0 := fun n m hnm F T h i => h.1 _ _ (by omega)
  obtain ⟨M1, b1⟩ := bd_md S1
  obtain ⟨M2, b2⟩ := bd_md S2
  obtain ⟨M3, b3⟩ := rL_bd ψ
  obtain ⟨M4, b4⟩ := rL_bd φ2
  obtain ⟨M5, b5⟩ := rL_bd ψ2
  have ab : ∀ m : ℕ, |(2 * (m:ℤ))| = 2 * m := fun m => abs_of_nonneg (by positivity)
  obtain ⟨dc, da, E, be, s1, s2, hm, e1, e2⟩ := laws_fld ht (M1 + M2 + M3 + M4 + M5) (fun n => ch * s ^ n) (fun n => s ^ n)
    (fun n => symA.mul_mem sch (symA.pow_mem ss n)) (fun n => symA.pow_mem ss n) G GE Gv Mm (fun m => (pow_ent GE m).1)
    (fun m ρ => ((pow_ent GE m).2.1 ρ).trans (by rw [← Gv]; rfl)) (fun n => A * q n) q
    (fun n => mul_ne_zero hA.ne' (pow_ne_zero _ (by have := hA.ne'; simpa using this)))
    (fun n => pow_ne_zero _ (by have := hA.ne'; simpa using this))
    (fun n m hnm => hz n m hnm (T3 n)) (fun n m hnm => hz n m hnm (T2 n))
    (fun m i => ((T3 m).2 i).trans (by rw [PowerSeries.coeff_C_mul, (pow_ent GE m).2.2]))
    (fun m i => ((T2 m).2 i).trans (by rw [PowerSeries.coeff_C_mul]))
    S1 S2 h1 h2 (fun m hm => b1 m (by omega)) (fun m hm => b2 m (by omega))
    (fun m => rL (2 * m) ψ) (fun m => rL (2 * m) φ2) (fun m => rL (2 * m) ψ2)
    (fun m hm => b3 _ (by rw [ab]; omega)) (fun m hm => b4 _ (by rw [ab]; omega)) (fun m hm => b5 _ (by rw [ab]; omega))
  have r1 := vals_of_modes s1 (x := fun _ => 0) (y := fun d => rL d ψ) ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun d => by have := hψ.1 d; simp only at this ⊢; rw [this]; ring) hψ.2 (fun m => (hm m).1) (fun m => (hm m).2.1)
  have r2 := vals_of_modes s2 (x := fun d => rL d φ2) (y := fun d => rL d ψ2) hφ hp hp' (fun m => (hm m).2.2.1) (fun m => (hm m).2.2.2)
  refine ⟨dc, da, ∑ n ∈ Finset.range (M1 + M2 + M3 + M4 + M5 + 1), monomial n (E n),
    ∑ n ∈ Finset.range (M1 + M2 + M3 + M4 + M5 + 1), monomial n (be n), s1, s2, r1.1, r1.2, r2.1, r2.2, ?_, ?_⟩
  · rw [← e1, scl_sum, aeval_mono, aeval_mono, Finset.mul_sum]
    simp only [mul_smul_comm]
  · rw [← e2, aeval_mono, Finset.mul_sum]
    simp only [mul_smul_comm]

end

end ModeAlg

end ExA

end KerrPerfectFluid
