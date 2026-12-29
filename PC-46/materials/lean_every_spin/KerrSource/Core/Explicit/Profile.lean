import KerrSource.Core.Estimate.Identities
import KerrSource.Core.Formal.FieldModes
import KerrSource.Analysis.Profile

/-! # The explicit solution: series of the profile, radial fields -/

open Polynomial Set
open scoped ENNReal NNReal

namespace KerrPerfectFluid

variable [Spin]

namespace ExA

noncomputable section

/-- A field that depends on `ρ` only, `Σ c_i ρ^i`; and one with a factor `ζ² + η²`. -/
def rF (c : ℕ → ℝ) : FR := mkF fun a b => if a = b then c a else 0

namespace BaseA

open ModeAlg (Ent)

/-! ## The series of `Φ_{5/2}` -/

def co (k : ℕ) : ℝ := (-1) ^ k / (k.factorial * (ascPochhammer ℝ k).eval (5 / 2))
theorem co_zero : co 0 = 1 := by simp [co]
theorem co_step (i : ℕ) : ((i:ℝ) + 1) * (i + 5 / 2) * co (i + 1) = - co i := by
  have h3 : 0 < (ascPochhammer ℝ i).eval (5 / 2) := ascPochhammer_pos i _ (by norm_num)
  have h4 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h5 : 5 / 2 + (i:ℝ) ≠ 0 := by positivity
  have h2 : (i:ℝ) + 1 ≠ 0 := by positivity
  unfold co
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, add_comm (i:ℝ) (5 / 2)]
  field_simp
theorem co_bound {R : ℝ} (hR : 0 ≤ R) (i : ℕ) : |co i| * R ^ i ≤ R ^ i / (i.factorial : ℝ) := by
  induction i with
  | zero => simp [co_zero]
  | succ i ih =>
    have h1 := congrArg abs (co_step i)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1),
      abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 5 / 2)] at h1
    have h2 : ((i:ℝ) + 1) * |co (i + 1)| ≤ |co i| := by
      rw [← h1]
      have : (0:ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ) + 1) (abs_nonneg (co (i + 1)))]
    have h3 : 0 < (i:ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ h3
    calc _ = (((i:ℝ) + 1) * |co (i + 1)|) * R ^ i * R := by rw [pow_succ]; ring
      _ ≤ |co i| * R ^ i * R := by gcongr
      _ ≤ R ^ i / (i.factorial : ℝ) * R := by gcongr
      _ = _ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp
theorem co_ent : Ent co := ModeAlg.Ent.of_one fun q hq =>
  Summable.of_nonneg_of_le (fun i => by positivity) (co_bound (by linarith)) (Real.summable_pow_div_factorial q)
theorem co_val (s : ℝ) : ExB.ev1 co s = Analytic.Phi (5 / 2) s := by
  unfold ExB.ev1 Analytic.Phi
  exact tsum_congr fun i => by rw [co, neg_pow s i]; ring

theorem g_ex {t : ℝ} (ht : Analytic.IsT1 t) : ∃ g : ℕ → ℝ, Ent g ∧ (∀ ρ, ExB.ev1 g ρ = Analytic.G t ρ) ∧
    ∀ i : ℕ, 4 * ((i:ℝ) + 1) * (i + 5 / 2) * g (i + 1) = -(4 * t) * g i + if i = 0 then 4 * t else 0 := by
  have hP : Analytic.Phi (5 / 2) t ≠ 0 := ((Analytic.t1_facts'.2 t ht).2).ne
  set P := Analytic.Phi (5 / 2) t with hPd
  have e1 : Ent fun i => co i * t ^ i := fun q => (co_ent (|t| * q)).congr fun i => by
    rw [abs_mul, abs_pow, mul_pow]; ring
  have e2 : Ent fun i => if i = 0 then (1:ℝ) else 0 := ModeAlg.Ent.fin 1 fun i hi => ite_eq_right (by omega)
  refine ⟨fun i => (if i = 0 then (1:ℝ) else 0) - 1 / P * (co i * t ^ i), e2.sub (e1.smul _), fun ρ => ?_, fun i => ?_⟩
  · have s1 := ((e1.smul (1 / P)).nrm ρ).of_norm
    have s2 := (e2.nrm ρ).of_norm
    unfold ExB.ev1
    simp only [sub_mul]
    rw [s2.tsum_sub s1, tsum_eq_single 0 fun i hi => by simp [hi]]
    unfold Analytic.G
    rw [← hPd, ← co_val, ExB.ev1]
    simp only [ite_true, pow_zero, mul_one]
    rw [← tsum_div_const]
    congr 1
    exact tsum_congr fun i => by rw [mul_pow]; ring
  · have h := co_step i
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    have : 4 * ((i:ℝ) + 1) * (i + 5 / 2) * (0 - 1 / P * (co (i + 1) * t ^ (i + 1))) = 4 / P * t ^ (i + 1) * co i := by
      linear_combination (-4 / P * t ^ (i + 1)) * h
    rw [this]
    split
    · next h0 => subst h0; rw [co_zero]; ring
    · rw [pow_succ]; ring

/-! ## Radial fields -/

theorem cf_rF (c : ℕ → ℝ) (a b : ℕ) : cf (rF c) a b = if a = b then c a else 0 := by rw [rF, cf_mkF]
theorem fld (c : ℕ → ℝ) (hc : Ent c) : FinE (rF c) := by
  refine Fields.mk (m := 0) (fun a b h => ?_) fun Z hZ => ⟨∑' i, |c i| * (Z ^ 2) ^ i, fun a b => ?_⟩
  · rw [cf_rF, ite_eq_right (by omega)]
  · rw [cf_rF]
    split
    · next h => subst h; rw [← two_mul, pow_mul]; exact (hc (Z ^ 2)).le_tsum a fun i _ => by positivity
    · rw [abs_zero, zero_mul]; exact tsum_nonneg fun i => by positivity
def R (c : ℕ → ℝ) (h : Ent c) : Fld := ⟨rF c, fld c h⟩
theorem R_sym (c : ℕ → ℝ) (h : Ent c) : Sym (R c h) := by
  refine ⟨fun a b => ?_, fun a b hab => ?_⟩
  · show cf (rF c) a b = cf (rF c) b a
    rw [cf_rF, cf_rF]
    by_cases hh : a = b
    · subst hh; rfl
    · rw [ite_eq_right hh, ite_eq_right (Ne.symm hh)]
  · show cf (rF c) a b = 0
    rw [cf_rF, ite_eq_right]; rintro rfl; rw [Nat.odd_iff] at hab; omega
theorem Dz_R (c : ℕ → ℝ) (h : Ent c) : Dz (R c h) = et * R (ExB.Cut_D c) h.deriv := Subtype.ext <| FR.ext fun a b => by
  rw [ModeAlg.cf_Dz]
  show ((a:ℝ) + 1) * cf (rF c) (a + 1) b = cf (et.1 * rF _) a b
  rw [ModeAlg.cf_et_mul, cf_rF, cf_rF]
  cases b with
  | zero => simp
  | succ b => by_cases hh : a = b <;> simp [hh, ExB.Cut_D]
theorem Dn_R (c : ℕ → ℝ) (h : Ent c) : Dn (R c h) = ze * R (ExB.Cut_D c) h.deriv := Subtype.ext <| FR.ext fun a b => by
  rw [ModeAlg.cf_Dn]
  show ((b:ℝ) + 1) * cf (rF c) a (b + 1) = cf (ze.1 * rF _) a b
  rw [ModeAlg.cf_ze_mul, cf_rF, cf_rF]
  cases a with
  | zero => simp
  | succ a => by_cases hh : a = b <;> simp [hh, ExB.Cut_D]
/-- Division by `ρ - 1`. -/
theorem tl1 (c : ℕ → ℝ) (h : Summable c) (h0 : ∑' i, c i = 0) (i : ℕ) :
    -∑ j ∈ Finset.range (i + 1), c j = ∑' j, c (j + (i + 1)) := by
  have := h.sum_add_tsum_nat_add (i + 1)
  linarith
theorem tl2 (c : ℕ → ℝ) (Y : ℝ) (hY1 : 1 ≤ Y) (h : Summable fun i => |c i| * Y ^ i) (hs : Summable fun i => |c i|) (i : ℕ) :
    |∑' j, c (j + (i + 1))| * Y ^ i ≤ ∑' j, |c j| * Y ^ j := by
  have hY : 0 ≤ Y := by linarith
  have s1 : Summable fun j => |c (j + (i + 1))| := (summable_nat_add_iff (f := fun j => |c j|) (i + 1)).2 hs
  have s2 : Summable fun j => |c (j + (i + 1))| * Y ^ (j + (i + 1)) := (summable_nat_add_iff (f := fun j => |c j| * Y ^ j) (i + 1)).2 h
  have e2 : |∑' j, c (j + (i + 1))| ≤ ∑' j, |c (j + (i + 1))| := by
    have := norm_tsum_le_tsum_norm (f := fun j => c (j + (i + 1))) (by simpa only [Real.norm_eq_abs] using s1)
    simpa only [Real.norm_eq_abs] using this
  have h2 : ∑ j ∈ Finset.range (i + 1), |c j| * Y ^ j + ∑' j, |c (j + (i + 1))| * Y ^ (j + (i + 1)) = ∑' j, |c j| * Y ^ j :=
    h.sum_add_tsum_nat_add (i + 1)
  have h3 : 0 ≤ ∑ j ∈ Finset.range (i + 1), |c j| * Y ^ j := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg hY _)
  have h4 : ∑' j, |c (j + (i + 1))| * Y ^ i ≤ ∑' j, |c (j + (i + 1))| * Y ^ (j + (i + 1)) :=
    (s1.mul_right _).tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY1 (by omega)) (abs_nonneg _)) s2
  have h5 := mul_le_mul_of_nonneg_right e2 (pow_nonneg hY i)
  rw [← tsum_mul_right] at h5
  linarith
theorem tail_ent (c : ℕ → ℝ) (h : Ent c) (h0 : ∑' i, c i = 0) : Ent fun i => -∑ j ∈ Finset.range (i + 1), c j := by
  refine ModeAlg.Ent.of_le fun q hq => ⟨fun i => (∑' j, |c j| * (2 * q) ^ j) * (1 / 2) ^ i,
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _, fun i => ?_⟩
  have e3 := tl2 c (2 * q) (by linarith) (h _) h.sm.abs i
  rw [← tl1 c h.sm h0] at e3
  calc _ = |-∑ j ∈ Finset.range (i + 1), c j| * (2 * q) ^ i * (1 / 2) ^ i := by rw [mul_assoc, ← mul_pow]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right e3 (by positivity)
theorem R_div (c : ℕ → ℝ) (h : Ent c) (h1 : ExB.ev1 c 1 = 0) : ∃ H : Fld, R c h = (rhF - 1) * H := by
  have h0 : ∑' i, c i = 0 := by rw [← h1]; exact tsum_congr fun i => by simp
  have hE := tail_ent c h h0
  set d : ℕ → ℝ := fun i => -∑ j ∈ Finset.range (i + 1), c j with hd
  refine ⟨R d hE, Subtype.ext <| FR.ext fun a b => ?_⟩
  show cf (rF c) a b = cf ((ze.1 * et.1 - 1) * rF d) a b
  rw [sub_mul, one_mul, mul_assoc, ModeAlg.cf_sub, ModeAlg.cf_ze_mul, ModeAlg.cf_et_mul, cf_rF, cf_rF, cf_rF]
  cases a with
  | zero =>
    by_cases hb : 0 = b
    · subst hb; simp [hd]
    · simp [hb]
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      by_cases hb : a = b
      · subst hb
        simp [hd, Finset.sum_range_succ _ (a + 1)]
      · simp [hb]

/-! ## Calculus of radial fields -/

local notation "Al" => algebraMap ℝ Fld
/-- `F` depends on `ρ` only and `F1` is its derivative; `F` is symmetric. -/
structure Ra (F F1 : Fld) : Prop where
  z : Dz F = et * F1
  n : Dn F = ze * F1
  s : F ∈ ModeAlg.symA
theorem Ra.cong {F F1 F2 : Fld} (h : Ra F F1) (e : F1 = F2) : Ra F F2 := e ▸ h
theorem Ra.add {F F1 G G1 : Fld} (h : Ra F F1) (k : Ra G G1) : Ra (F + G) (F1 + G1) :=
  ⟨by rw [map_add, h.z, k.z, mul_add], by rw [map_add, h.n, k.n, mul_add], add_mem h.s k.s⟩
theorem Ra.sub {F F1 G G1 : Fld} (h : Ra F F1) (k : Ra G G1) : Ra (F - G) (F1 - G1) :=
  ⟨by rw [map_sub, h.z, k.z, mul_sub], by rw [map_sub, h.n, k.n, mul_sub], sub_mem h.s k.s⟩
theorem Ra.mul {F F1 G G1 : Fld} (h : Ra F F1) (k : Ra G G1) : Ra (F * G) (F1 * G + F * G1) :=
  ⟨by rw [Ids.Dz_mul, h.z, k.z]; ring, by rw [Ids.Dn_mul, h.n, k.n]; ring, mul_mem h.s k.s⟩
theorem Ra.al (c : ℝ) : Ra (Al c) 0 := ⟨by rw [Ids.Dz_alg, mul_zero], by rw [Ids.Dn_alg, mul_zero], ModeAlg.symA.algebraMap_mem c⟩
theorem Ra.sm (c : ℝ) {F F1 : Fld} (h : Ra F F1) : Ra (Al c * F) (Al c * F1) := ((Ra.al c).mul h).cong (by ring)
theorem w_sym : ze ^ 2 + et ^ 2 ∈ ModeAlg.symA := by
  have h : ∀ a b, cf (ze ^ 2 + et ^ 2).1 a b = (if a = 2 ∧ b = 0 then 1 else 0) + if a = 0 ∧ b = 2 then 1 else 0 := fun a b => by
    rw [sq, sq]
    show cf (ze.1 * ze.1 + et.1 * et.1) a b = _
    rw [cf_add, ModeAlg.cf_ze_mul, ModeAlg.cf_et_mul, ModeAlg.cf_ze, ModeAlg.cf_et]
    congr 1
    · split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  refine ⟨fun a b => ?_, fun a b hab => ?_⟩
  · rw [h, h, add_comm]; simp only [and_comm]
  · rw [Nat.odd_iff] at hab
    rw [h, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
theorem rh_sym : rhF ∈ ModeAlg.symA := by
  have h : ∀ a b, cf rhF.1 a b = if a = 1 ∧ b = 1 then 1 else 0 := fun a b => by
    show cf (ze.1 * et.1) a b = _
    rw [ModeAlg.cf_ze_mul, ModeAlg.cf_et]
    split_ifs <;> first | rfl | omega
  refine ⟨fun a b => ?_, fun a b hab => ?_⟩
  · rw [h, h]; simp only [and_comm]
  · rw [Nat.odd_iff] at hab
    rw [h, ite_eq_right (by omega)]
theorem Ra.rh : Ra rhF 1 := ⟨by rw [Ids.Dz_rh, mul_one], by rw [Ids.Dn_rh, mul_one], rh_sym⟩
theorem R_Ra (c : ℕ → ℝ) (h : Ent c) : Ra (R c h) (R (ExB.Cut_D c) h.deriv) := ⟨Dz_R c h, Dn_R c h, R_sym c h⟩
theorem sw_of {F : Fld} (h : F ∈ ModeAlg.symA) : Ids.sw F.1 = F.1 := FR.ext fun a b => by rw [Ids.cf_sw]; exact h.1 b a

/-- Fields `F + G (ζ² + η²)`. -/
theorem Dz_w {F F1 G G1 : Fld} (h : Ra F F1) (k : Ra G G1) :
    Dz (F + G * (ze ^ 2 + et ^ 2)) = et * F1 + et * G1 * (ze ^ 2 + et ^ 2) + 2 * ze * G := by
  rw [map_add, Ids.Dz_mul, map_add, sq, sq, Ids.Dz_mul, Ids.Dz_mul, Ids.Dz_ze, Ids.Dz_et, h.z, k.z]; ring
theorem Dn_w {F F1 G G1 : Fld} (h : Ra F F1) (k : Ra G G1) :
    Dn (F + G * (ze ^ 2 + et ^ 2)) = ze * F1 + ze * G1 * (ze ^ 2 + et ^ 2) + 2 * et * G := by
  rw [map_add, Ids.Dn_mul, map_add, sq, sq, Ids.Dn_mul, Ids.Dn_mul, Ids.Dn_ze, Ids.Dn_et, h.n, k.n]; ring
theorem V_w {F F1 G G1 : Fld} (h : Ra F F1) (k : Ra G G1) :
    V (F + G * (ze ^ 2 + et ^ 2)) = rhF * F1 + rhF * G1 * (ze ^ 2 + et ^ 2) + 2 * ze ^ 2 * G := by
  rw [Ids.V_eq, Dz_w h k, rhF]; ring
theorem sym_w {F F1 G G1 : Fld} (h : Ra F F1) (k : Ra G G1) : F + G * (ze ^ 2 + et ^ 2) ∈ ModeAlg.symA := add_mem h.s (mul_mem k.s w_sym)
theorem La_w (n : ℕ) {F F1 F2 G G1 G2 : Fld} (h : Ra F F1) (h' : Ra F1 F2) (k : Ra G G1) (k' : Ra G1 G2) :
    La n (F + G * (ze ^ 2 + et ^ 2)) = 4 * (rhF * F2) + Al (2 * n) * F1 - Al (4 * ((n:ℝ) - 2)) * G +
      (4 * (rhF * G2) + Al (2 * (n:ℝ) + 8) * G1) * (ze ^ 2 + et ^ 2) := by
  refine mul_left_cancel₀ Ids.et_ne ?_
  rw [Ids.La_mul n _ (sw_of (sym_w h k)), Dz_w h k, Dn_w h k]
  have e : Dz (ze * F1 + ze * G1 * (ze ^ 2 + et ^ 2) + 2 * et * G) =
      F1 + ze * et * F2 + (G1 + ze * et * G2) * (ze ^ 2 + et ^ 2) + 2 * ze ^ 2 * G1 + 2 * et ^ 2 * G1 := by
    rw [show (2:Fld) * et * G = et * G + et * G by ring]
    simp only [map_add, sq, Ids.Dz_mul, Ids.Dz_ze, Ids.Dz_et, h'.z, k.z, k'.z]; ring
  rw [e, rhF]; algebra

/-- Vanishing on `S`: vanishing for every homomorphism with `ρ ↦ 1`. -/
theorem VS_of {F : Fld} (H : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (φ : Fld →ₐ[ℝ] B), φ rhF = 1 → φ F = 0) : VS F := by
  let I : Ideal Fld := Ideal.span {rhF - 1}
  have h1 : Ideal.Quotient.mkₐ ℝ I rhF = 1 := by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mkₐ ℝ I), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have h := H (Fld ⧸ I) (Ideal.Quotient.mkₐ ℝ I) h1
  obtain ⟨G, hG⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have := Ids.VS_rh (E := K0 F) (K0 G) (by rw [← hG]; simp only [K0, map_mul, map_sub, map_one]; ring) 0
  rwa [PowerSeries.coeff_zero_C] at this

/-! ## The profile as a field -/

/-- `g0 = G`, `g1, g2, g3` its derivatives; `g0`, `g1` vanish on `S`. -/
structure Pr (κ : ℝ) (g0 g1 g2 g3 : Fld) : Prop where
  r0 : Ra g0 g1
  r1 : Ra g1 g2
  r2 : Ra g2 g3
  e0 : g0 = 1 - Al κ * (rhF * g2 + Al (5 / 2) * g1)
  e1 : g1 = -(Al κ * (rhF * g3 + Al (7 / 2) * g2))
  s0 : ∃ H, g0 = (rhF - 1) * H
  s1 : ∃ H, g1 = (rhF - 1) * H
theorem prof {t : ℝ} (ht : Analytic.IsT1 t) (ch : Fld) (hr : ∀ a b, a ≠ b → cf ch.1 a b = 0)
    (hv : ∀ ρ, ∑' a, cf ch.1 a a * ρ ^ a = Analytic.Amp t * Analytic.G t ρ) :
    ∃ g0 g1 g2 g3 : Fld, Pr (1 / t) g0 g1 g2 g3 ∧ ch = Al (Analytic.Amp t) * g0 := by
  obtain ⟨g, hg, hG, hrec⟩ := g_ex ht
  have t0 := ht.1
  have r0 := R_Ra g hg
  have r1 := R_Ra _ hg.deriv
  have r2 := R_Ra _ hg.deriv.deriv
  have hGf : ExB.ev1 g = Analytic.G t := funext hG
  have v0 : ExB.ev1 g 1 = 0 := by rw [hG]; exact Analytic.Profile_G_one ht
  have v1 : ExB.ev1 (ExB.Cut_D g) 1 = 0 := by
    have := (hg.hasDeriv 1).deriv
    rw [hGf, Analytic.Profile_G_deriv_one ht] at this
    exact this.symm
  have ode : Al t * R g hg = Al t - (rhF * R _ hg.deriv.deriv + Al (5 / 2) * R _ hg.deriv) := by
    rw [← Algebra.smul_def, ← Algebra.smul_def]
    refine Subtype.ext <| FR.ext fun a b => ?_
    show cf (t • rF g) a b = cf (algebraMap ℝ FR t - (ze.1 * et.1 * rF _ + (5 / 2 : ℝ) • rF _)) a b
    rw [mul_assoc, ModeAlg.cf_sub, cf_add, cf_smul, cf_smul, ModeAlg.cf_ze_mul, ModeAlg.cf_et_mul, ModeAlg.cf_alg, cf_rF, cf_rF, cf_rF]
    cases a with
    | zero =>
      by_cases hb : 0 = b
      · subst hb
        have := hrec 0
        simp [ExB.Cut_D] at this ⊢
        linarith
      · simp [hb, Ne.symm hb]
    | succ a =>
      cases b with
      | zero => simp
      | succ b =>
        by_cases hb : a = b
        · subst hb
          have := hrec (a + 1)
          simp [ExB.Cut_D] at this ⊢
          linarith
        · simp [hb]
  have tk : Al (1 / t) * Al t = 1 := by rw [← map_mul, one_div_mul_cancel t0.ne', map_one]
  have ode' := congrArg Dz ode
  rw [D_alg, map_sub, Ids.Dz_alg, map_add, D_alg, Ids.Dz_mul, Ids.Dz_rh, r0.z, r1.z, r2.z] at ode'
  have ode2 : Al t * R _ hg.deriv = -(rhF * R _ hg.deriv.deriv.deriv + Al (7 / 2) * R _ hg.deriv.deriv) := by
    have he : et ≠ 0 := fun h => by
      have := congrArg (fun F : Fld => cf F.1 0 1) h
      simp only [ModeAlg.cf_et] at this
      simp [show ((0 : Fld) : FR) = 0 from rfl, ModeAlg.cf_zero] at this
    refine mul_left_cancel₀ he ?_
    calc _ = Al t * (et * R _ hg.deriv) := by ring
      _ = _ := by rw [ode']; algebra
  refine ⟨_, _, _, _, ⟨r0, r1, r2, ?_, ?_, R_div g hg v0, R_div _ hg.deriv v1⟩, ?_⟩
  · linear_combination Al (1 / t) * ode + (1 - R g hg) * tk
  · linear_combination Al (1 / t) * ode2 - R _ hg.deriv * tk
  · have hc : Ent fun a => cf ch.1 a a := ModeAlg.Ent.of_le fun q hq => by
      refine ⟨fun a => |cf ch.1 a a| * q ^ (a + a), ?_, fun a => ?_⟩
      · exact (ch.2.2 q).comp_injective (i := fun a : ℕ => (a, a)) fun a b h => (Prod.ext_iff.1 h).1
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (abs_nonneg _)
    have hu := ModeAlg.ev_uniq hc (hg.smul (Analytic.Amp t)) fun x => by
      rw [show ExB.ev1 (fun a => cf ch.1 a a) x = _ from hv x, ← hG, ExB.ev1, ExB.ev1, ← tsum_mul_left]
      exact tsum_congr fun i => by ring
    rw [← Algebra.smul_def]
    refine Subtype.ext <| FR.ext fun a b => ?_
    show _ = cf (Analytic.Amp t • rF g) a b
    rw [cf_smul, cf_rF]
    by_cases hb : a = b
    · subst hb; rw [ite_eq_left rfl]; exact congrFun hu a
    · rw [hr a b hb, ite_eq_right hb, mul_zero]

end BaseA

end

end ExA

end KerrPerfectFluid
